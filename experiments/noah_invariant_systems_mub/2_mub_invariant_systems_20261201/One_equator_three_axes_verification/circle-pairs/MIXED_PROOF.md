# Separation of the eight ray circles and 384 boxes

Every unit vector in the listed boxes has quaternionic overlap of modulus greater than 1/20 with every ray on the eight circles. This bound holds over the full boxes and at every phase. It gives no lower bound for rays outside the listed regions. Separate checkers prove the existence of a root in each box and the circle-to-circle incidence relations.

## Label conventions

Write a quaternion as $a+bj$, with $a,b\in\mathbb C=\mathbb R+\mathbb R i$. Each normalized vector is $v=x/\sqrt 6$. The six raw quaternion coordinates are ordered by $r=0,1,2$ and then $k=0,1$. The right phase fixes $x_{00}=1$. The other twenty components lie within $10^{-9}$ of the listed integers divided by $10^{14}$.

Choose $T=P,Q$, $s=\pm1$, $\alpha=1,i$, and $|u|=1$ in the distinguished complex plane. Define $\omega=\exp(2\pi i/3)$, $\kappa_P=-\bar\omega$, $\kappa_Q=-1$, and
$$
 n=(0,1,1)/\sqrt2,\qquad d=(0,s,-s)/\sqrt2,\qquad e=(1,0,0).
$$
For type $P$ use $(p,q)=(e,d)$, and for $Q$ use $(p,q)=(d,e)$. Write $g=(\alpha,\alpha u,\alpha\kappa_T\bar u)$ and form the raw vector
$$
 Y_{r0}=g_r\bigl(i n_r+(p_r+i q_r)j\bigr),\qquad
 Y_{r1}=g_r\bigl((p_r-i q_r)-i n_r j\bigr).
$$
The normalized circle vector is $y(u)=Y(u)/\sqrt6$. In the 32-label convention $(m,l,h)$ of the separate circle checker, with $f=i^m$, the following chart uses its free parameter $u'=\alpha u$.

| Our label | $f$ | $l$ | $h$ |
|---|---|---|---|
| $P,+$ | $\alpha$ | 0 | 1 |
| $P,-$ | $-\alpha$ | 2 | 1 |
| $Q,+$ | $-\alpha$ | 1 | 1 |
| $Q,-$ | $\alpha$ | 3 | 1 |

Substitution gives the same six coordinates. The circle certificate identifies eight projectively distinct circles among the 32 labels.

## Extending the exact sampled bound

Let $N=48$. Use the phases $\exp(2i\arctan(j/N))$, $0\le j<N$, in all four quadrants by rotation. Their real and imaginary parts in the first quadrant are $(N^2-j^2)/(N^2+j^2)$ and $2Nj/(N^2+j^2)$. The derivative of arctangent has modulus at most one, and adjacent quadrants meet at their endpoints, so every phase is within chord distance $1/N$ of one of these 192 rational samples.

At $u=1$ the program approximates the raw components of $Y(1)$ on a grid of spacing $1/B$, $B=10^{14}$. Integer square roots give errors less than $1/B$ in $1/\sqrt2$ and $\sqrt3/2$. Multiplication of the two unit-size complex factors, including the final floor, yields component error below $12/B$. Any later left rotation mixes at most two components per row, giving component error below $24/B$ and normalized vector error below $48/B$.

The approximate inner product at each sample is an exactly evaluated rational quaternion. Its raw row contributions have the form $A+C\cos\theta+S\sin\theta$. The checker forms the sum, squares its norm, clears the positive denominator, and verifies that the modulus of every normalized sampled overlap exceeds $3/40$.

For each true unit vector in a listed box, the center error in normalized Euclidean norm is at most $2\cdot10^{-9}$. By Cauchy–Schwarz the total error in each sampled inner product is at most $2\cdot10^{-9}+(1+2\cdot10^{-9})48/B<3\cdot10^{-9}$. Only four of the six unit raw coordinates move with the circle phase. Thus $\|y(u)-y(u')\|=\sqrt{2/3}\,|u-u'|$, so extending to every phase costs at most $1/N$ in overlap modulus. The conclusion follows from $3/40-3\cdot10^{-9}-1/48>1/20$.

## Replay

With Python 3.11 or later, run the following from the directory holding the checker and the centers.

    python certify_mixed.py expanded-centers.json

All numerical proof comparisons use integers. The report gives the exact minimum sampled squared overlap as an integer ratio and identifies its input by SHA-256. The 384-center file has digest f367fb16f7907cf0e5b6f79bc3e4e1f842f7ba81732b220e6a6744b678a67d3a.
