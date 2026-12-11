/-!
# Schatten profiles on singular-value lists

Source: PO-000 Schatten comparison, integer spectral profiles. The Schatten
1-norm adds on concatenation of singular-value lists. The square sum also adds,
while the unsquared Euclidean combination of `(3)` and `(4)` is `25`, which is
not the square of the sum of the 1-norms. The max norm likewise fails additivity.

These are list operations on singular values. They do not construct compact
operators.

AuthorityEffect: None.

Terms: the singular-value lists are supplied.
-/

namespace Aleph.SpectralSchatten

structure SpectralProfile where
  vals : List Nat

def schatten1 (s : SpectralProfile) : Nat :=
  s.vals.foldr (· + ·) 0

def schatten2Sq (s : SpectralProfile) : Nat :=
  s.vals.foldr (fun x acc => x * x + acc) 0

def schattenInf (s : SpectralProfile) : Nat :=
  s.vals.foldr Nat.max 0

def scale (c : Nat) (s : SpectralProfile) : SpectralProfile :=
  { vals := s.vals.map (fun x => c * x) }

def directSum (s1 s2 : SpectralProfile) : SpectralProfile :=
  { vals := s1.vals ++ s2.vals }

theorem foldr_add (l1 l2 : List Nat) :
    (l1 ++ l2).foldr (· + ·) 0 = l1.foldr (· + ·) 0 + l2.foldr (· + ·) 0 := by
  induction l1 with
  | nil => simp
  | cons h t ih =>
    simp [ih]
    omega

theorem schatten1_orthogonal_additive (s1 s2 : SpectralProfile) :
    schatten1 (directSum s1 s2) = schatten1 s1 + schatten1 s2 := by
  unfold schatten1 directSum
  exact foldr_add s1.vals s2.vals

theorem foldr_scale (c : Nat) (l : List Nat) :
    (l.map (fun x => c * x)).foldr (· + ·) 0 = c * l.foldr (· + ·) 0 := by
  induction l with
  | nil => rfl
  | cons h t ih =>
    simp [ih, Nat.mul_add]

theorem schatten1_homogeneous (c : Nat) (s : SpectralProfile) :
    schatten1 (scale c s) = c * schatten1 s := by
  simp [schatten1, scale, foldr_scale]

theorem foldr_sq_add (l1 l2 : List Nat) :
    (l1 ++ l2).foldr (fun x acc => x * x + acc) 0 =
      l1.foldr (fun x acc => x * x + acc) 0 + l2.foldr (fun x acc => x * x + acc) 0 := by
  induction l1 with
  | nil => simp
  | cons h t ih =>
    simp [ih]
    omega

theorem schatten2Sq_orthogonal_additive (s1 s2 : SpectralProfile) :
    schatten2Sq (directSum s1 s2) = schatten2Sq s1 + schatten2Sq s2 := by
  unfold schatten2Sq directSum
  exact foldr_sq_add s1.vals s2.vals

theorem schatten2_not_sum_of_norms :
    schatten2Sq { vals := [3] } = 9 ∧ schatten2Sq { vals := [4] } = 16 ∧
      schatten2Sq (directSum { vals := [3] } { vals := [4] }) = 25 ∧
      (schatten1 { vals := [3] } + schatten1 { vals := [4] }) ^ 2 ≠
        schatten2Sq (directSum { vals := [3] } { vals := [4] }) := by
  decide

theorem schattenInf_not_additive :
    schattenInf (directSum { vals := [3] } { vals := [4] }) ≠
      schattenInf { vals := [3] } + schattenInf { vals := [4] } := by
  decide

#print axioms schatten1_orthogonal_additive
#print axioms schatten1_homogeneous
#print axioms schatten2_not_sum_of_norms

end Aleph.SpectralSchatten
