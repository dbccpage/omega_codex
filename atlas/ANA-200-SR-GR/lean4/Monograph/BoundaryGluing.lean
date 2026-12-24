import Std

/-! Exact finite overlap calculation for §9.3 and Chandrasekaran, v1 (5.71).
Coordinates use orthonormal bases. Four operator entries are stored in row order. -/

namespace Monograph.BoundaryGluing

abbrev Scalar := Rat × Rat

private def pairing (a b : Scalar) : Scalar :=
  (a.1 * b.1 + a.2 * b.2, a.1 * b.2 - a.2 * b.1)

private def inner {n : Nat} (a b : Vector Scalar n) : Scalar :=
  (List.finRange n).foldl (fun s j =>
    let v := pairing a[j] b[j]
    (s.1 + v.1, s.2 + v.2)) (0, 0)

/-- Four entries in the order (11, 12, 21, 22). -/
private def form {n : Nat} (a b : Vector Scalar n) : Vector Scalar 4 :=
  #v[inner a a, inner a b, inner b a, inner b b]

private def boundaryForm : Vector Scalar 4 :=
  form #v[(1, 0), (0, 0), (0, 0), (0, 0)]
       #v[(1/2, 1), (1, 0), (0, 0), (0, 0)]

private def stateForm (x y : Scalar) : Vector Scalar 4 :=
  form #v[(1, 0), (0, 0), (0, 0), (0, 0), x]
       #v[(1/2, 1), (1, 0), (0, 0), (0, 0), y]

private def difference (a b : Vector Scalar 4) : Vector Scalar 4 :=
  Vector.ofFn (fun j => ((a[j]).1 - (b[j]).1, (a[j]).2 - (b[j]).2))

/-- The omitted coordinates account exactly for the nonzero rank-one Gram
difference. Setting them to zero gives the same four overlaps in both models. -/
theorem two_filling_gluing_forms :
    boundaryForm = #v[(1, 0), (1/2, 1), (1/2, -1), (9/4, 0)] ∧
    stateForm (1, 0) (0, 1) = #v[(2, 0), (1/2, 2), (1/2, -2), (13/4, 0)] ∧
    difference (stateForm (1, 0) (0, 1)) boundaryForm = form #v[(1, 0)] #v[(0, 1)] ∧
    form #v[(1, 0)] #v[(0, 1)] = #v[(1, 0), (0, 1), (0, -1), (1, 0)] ∧
    stateForm (0, 0) (0, 0) = boundaryForm := by decide +kernel

end Monograph.BoundaryGluing
