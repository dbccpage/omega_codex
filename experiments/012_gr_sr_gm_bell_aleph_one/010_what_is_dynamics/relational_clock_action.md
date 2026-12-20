# Relational clock reading

**AuthorityEffect:** None.

`<>` is a witnessed difference. A duration, a mass, and a quadratic edge cost are further data.

Compare two changes on their own clocks. For arbitrary integers `u,v,h,k`, the cleared identity is

`u^2 k (h+k) + v^2 h (h+k) - (u+v)^2 h k = (k u - h v)^2`.

The square is nonnegative. It vanishes exactly when `k u = h v`, which is the rate agreement `u/h = v/k` once the clocks are nonzero. For nonzero `m,h,k` and `h+k != 0`, the rational defect equals `m (k u - h v)^2 / (2 h k (h+k))`. Dividing is not part of the Lean theorem. Nonnegativity and unique minimization over rational or real intermediate positions follow for `m,h,k > 0`. More generally the sign is that of `m/(h k (h+k))`. At `h=1,k=-1` division is undefined; at `m=2,u=v=1,h=-1,k=2` the defect is `-9/2` and the stationary midpoint is a maximum.

Example. `m = 2` and both clocks are `1`. Steps `1` then `1` cost `2`. Steps `0` then `2` cost `4`. The endpoint report is `(2, 2)` either way.

For positive `m,h,k`, `S_{h+k}(x,z) = min_y (S_h(x,y) + S_k(y,z))` attains `y = (k x + h z)/(h+k)` for this quadratic, with equal rates and `p_in = p_out`. That is a calculation inside the supplied quadratic, not a derivation from `<>`. Other convex edge costs compose as well. A parallelogram identity would be another admission.

The existing `best_append` theorem takes the edge cost as given. Recovering the action of the history that occurred is not the same statement as least action between the reported endpoints.
