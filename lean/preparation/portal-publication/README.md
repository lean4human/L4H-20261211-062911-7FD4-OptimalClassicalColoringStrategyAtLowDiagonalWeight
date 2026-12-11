# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    An explicit optimal classical strategy for complete graph coloring at low diagonal weight

## Original statement

    Give a uniform explicit optimal classical strategy for the game in the assumptions, for every admissible choice of the parameters. Prove the optimality of the following construction.
    
    Set
    $$
    t=\frac{p(n-1)}{1-p},\qquad d=m-2,\qquad s=\min\{n,d\lceil t/2\rceil\}.
    $$
    For $k>0$ and $u\ge 0$ integral, write $u=kq+r$ with $0\le r<k$ and put $B_k(u)=kq^2+(2q+1)r$. Set $B_0(0)=0$. Use the two scores
    $$
    U=(1+t)n-B_m(n),\qquad V=(1+t)s-B_d(s).
    $$
    
    - If $V\le U$, both players answer input $z$ with $z\bmod m$.
    - If $V>U$, both players answer $z<s$ with $2+(z\bmod d)$. On inputs $z\ge s$, Alice answers $0$ and Bob answers $1$. For $m=2$, the shared block is empty. On the shared block when it is nonempty, the specified color lies in $[m]$.
    
    Let $\sigma_*$ be the pair of tables returned by this rule. Show that
    $$
    \forall \rho\in\Delta(\mathcal T),\qquad
    \sum_{\sigma\in\mathcal T}\rho(\sigma)W_p(\sigma)
    \le W_p(\sigma_*).
    $$
    Here $\Delta(\mathcal T)$ denotes the set of all probability distributions on the finite set of table pairs.

## Source or original work

    Will Bolduc and Michael Jennings, Quantum Coloring Games on Complete Graphs, November 2026. The construction question is in the second sentence of the first paragraph of Open Problems on page twenty-eight. The earlier classical search is in the subsection Other Classical Strategies.

## Definitions and assumptions

    Let $n,m\in\mathbb N$ and $p\in\mathbb R$ satisfy $2\le m<n$ and $0<p<2/(m+2)$. Write $[k]=\{0,\ldots,k-1\}$ for positive $k$, and $[0]=\varnothing$. The referee samples an ordered pair $(x,y)\in[n]\times[n]$ with weights
    $$
    \pi_p(x,y)=
    \begin{cases}
    p/n,&x=y,\\
    (1-p)/(n(n-1)),&x\ne y.
    \end{cases}
    $$
    Alice sees $x$, Bob sees $y$, and each returns a color in $[m]$. They may share randomness before they receive their inputs. Once they receive them, each uses only their own input and their prearranged strategy. A deterministic strategy is a pair of tables $\sigma=(A,C)\in\mathcal T=([n]\to[m])^2$. Its winning probability is
    $$
    W_p(\sigma)=\sum_{x,y\in[n]}\pi_p(x,y)\,\mathbf 1\!\left[(x=y)\iff(A(x)=C(y))\right].
    $$
    For any probability distribution $\rho$ on $\mathcal T$ sampled independently of the referee, the mixed strategy wins with probability $\sum_{\sigma\in\mathcal T}\rho(\sigma)W_p(\sigma)$.
