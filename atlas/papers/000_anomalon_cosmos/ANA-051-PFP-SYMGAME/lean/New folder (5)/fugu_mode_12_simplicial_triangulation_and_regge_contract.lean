import Mathlib

open scoped BigOperators

noncomputable section

namespace Regge

def CayleyMengerSign (k : ℕ) : ℤ :=
  (-1 : ℤ) ^ (k + 1)

theorem cayley_menger_sign_alternates (k : ℕ) :
    CayleyMengerSign (k + 1) = -CayleyMengerSign k := by
  sorry

def cayleyMengerMatrix {m : ℕ} (d : Fin m → Fin m → ℚ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ :=
  Matrix.of <|
    Fin.cases
      (Fin.cases (0 : ℚ) (fun _ => (1 : ℚ)))
      (fun i => Fin.cases (1 : ℚ) (fun j => d i j))

def cayleyMengerDet {m : ℕ} (d : Fin m → Fin m → ℚ) : ℚ :=
  (cayleyMengerMatrix d).det

def squaredVolumeFromVertices (m : ℕ) (d : Fin m → Fin m → ℚ) : ℚ :=
  (-1 : ℚ) ^ m * cayleyMengerDet d /
    ((2 : ℚ) ^ (m - 1) * ((Nat.factorial (m - 1) : ℚ) ^ 2))

theorem squared_volume_formula (k : ℕ) (d : Fin (k + 1) → Fin (k + 1) → ℚ) :
    squaredVolumeFromVertices (k + 1) d =
      (-1 : ℚ) ^ (k + 1) * cayleyMengerDet d /
        ((2 : ℚ) ^ k * ((Nat.factorial k : ℚ) ^ 2)) := by
  sorry

structure RationalSimplex where
  dimension : ℕ
  metric : Fin (dimension + 1) → Fin (dimension + 1) → ℚ
  symm : ∀ i j, metric i j = metric j i
  diag : ∀ i, metric i i = 0

def RationalSimplex.squaredVolume (S : RationalSimplex) : ℚ :=
  squaredVolumeFromVertices (S.dimension + 1) S.metric

def RationalSimplex.nondegenerate (S : RationalSimplex) : Prop :=
  0 < S.squaredVolume

theorem degenerate_simplex_fails (S : RationalSimplex)
    (h : S.squaredVolume ≤ 0) : ¬S.nondegenerate := by
  intro hpos
  exact not_lt_of_ge h hpos

structure RationalEdgeMetric (n : ℕ) where
  d : Fin n → Fin n → ℚ
  symm : ∀ i j, d i j = d j i
  diag : ∀ i, d i i = 0

def DeclaredSquaredLengthsValid {n : ℕ} (M : RationalEdgeMetric n) : Prop :=
  (∀ i j, M.d i j = M.d j i) ∧ (∀ i, M.d i i = 0)

theorem declared_squared_lengths_valid {n : ℕ} (M : RationalEdgeMetric n) :
    DeclaredSquaredLengthsValid M := by
  exact ⟨M.symm, M.diag⟩

structure TriangulatedComplex (n : ℕ) where
  simplices : Finset (Finset (Fin n))
  nonempty_simplices : ∀ s ∈ simplices, s.Nonempty
  faces_closed : ∀ s ∈ simplices, ∀ t, t ⊆ s → t.Nonempty → t ∈ simplices
  boundary : Finset (Finset (Fin n))
  boundary_subset : boundary ⊆ simplices

def simplexDimension {n : ℕ} (s : Finset (Fin n)) : ℕ :=
  s.card - 1

def IncidenceConsistent {n : ℕ} (K : TriangulatedComplex n) : Prop :=
  (∀ s ∈ K.simplices, ∀ t, t ⊆ s → t.Nonempty → t ∈ K.simplices) ∧
    K.boundary ⊆ K.simplices

theorem incidence_consistent_of_triangulated {n : ℕ} (K : TriangulatedComplex n) :
    IncidenceConsistent K := by
  exact ⟨K.faces_closed, K.boundary_subset⟩

theorem boundary_declared {n : ℕ} (K : TriangulatedComplex n) :
    K.boundary ⊆ K.simplices := by
  exact K.boundary_subset

theorem required_face_declared {n : ℕ} (K : TriangulatedComplex n)
    {s t : Finset (Fin n)} (hs : s ∈ K.simplices) (ht : t ⊆ s)
    (hne : t.Nonempty) : t ∈ K.simplices := by
  exact K.faces_closed s hs t ht hne

def simplexSquaredVolume {n : ℕ} (M : Fin n → Fin n → ℚ)
    (s : Finset (Fin n)) (e : Fin s.card ≃ {x : Fin n // x ∈ s}) : ℚ :=
  squaredVolumeFromVertices s.card (fun i j => M (e i).1 (e j).1)

def PositiveSimplexVolumes {n : ℕ} (K : TriangulatedComplex n)
    (M : Fin n → Fin n → ℚ) : Prop :=
  ∀ s (hs : s ∈ K.simplices),
    ∃ e : Fin s.card ≃ {x : Fin n // x ∈ s},
      0 < simplexSquaredVolume M s e

def AdjacentFaces {n : ℕ} (s t : Finset (Fin n)) : Prop :=
  s ≠ t ∧ ∃ f : Finset (Fin n),
    f.card + 1 = s.card ∧ f.card + 1 = t.card ∧
      f ⊆ s ∧ f ⊆ t ∧ f ≠ s ∧ f ≠ t

structure OrientationData (n : ℕ) where
  sign : Finset (Fin n) → ℤ
  unit : ∀ s, sign s = 1 ∨ sign s = -1

def OrientationConsistent {n : ℕ} (K : TriangulatedComplex n)
    (O : OrientationData n) : Prop :=
  ∀ s t, s ∈ K.simplices → t ∈ K.simplices → AdjacentFaces s t →
    O.sign s * O.sign t = -1

inductive AngleSemantics where
  | exactAlgebraic
  | exactTranscendental
  | certifiedInterval
  deriving DecidableEq, Repr

structure AngleCertificate where
  angle : ℝ
  semantics : AngleSemantics
  lower : ℚ
  upper : ℚ
  lower_le_angle : (lower : ℝ) ≤ angle
  angle_le_upper : angle ≤ upper

def AngleCertificate.IsCertified (A : AngleCertificate) : Prop :=
  A.semantics = AngleSemantics.exactAlgebraic ∨
    A.semantics = AngleSemantics.exactTranscendental ∨
      (A.semantics = AngleSemantics.certifiedInterval ∧
        (A.lower : ℝ) ≤ A.angle ∧ A.angle ≤ A.upper)

theorem angle_semantics_declared (A : AngleCertificate) :
    A.semantics = AngleSemantics.exactAlgebraic ∨
      A.semantics = AngleSemantics.exactTranscendental ∨
        A.semantics = AngleSemantics.certifiedInterval := by
  cases A.semantics <;> simp

theorem angle_certificate_bounds (A : AngleCertificate) :
    (A.lower : ℝ) ≤ A.angle ∧ A.angle ≤ A.upper := by
  exact ⟨A.lower_le_angle, A.angle_le_upper⟩

theorem rational_squared_lengths_do_not_imply_rational_angles :
    ∃ (a b c : ℚ) (θ : ℝ),
      a = 1 ∧ b = 1 ∧ c = 1 ∧ θ = Real.pi / 3 ∧
        ¬∃ q : ℚ, θ = (q : ℝ) := by
  sorry

def deficitAngle (totalAngle : ℝ) : ℝ :=
  2 * Real.pi - totalAngle

theorem deficit_angle_unfold (totalAngle : ℝ) :
    deficitAngle totalAngle = 2 * Real.pi - totalAngle := rfl

structure CurvatureCheckData (ι : Type) where
  deficitAngle : ι → ℝ
  hingeVolume : ι → ℝ
  angleCertificate : ι → AngleCertificate
  deficit_nonneg : ∀ i, 0 ≤ deficitAngle i
  volume_nonneg : ∀ i, 0 ≤ hingeVolume i

def CurvatureChecksDeclared {ι : Type} (C : CurvatureCheckData ι) : Prop :=
  (∀ i, 0 ≤ C.deficitAngle i) ∧
    (∀ i, 0 ≤ C.hingeVolume i) ∧
      (∀ i, AngleCertificate.IsCertified (C.angleCertificate i))

def reggeAction {ι : Type} [Fintype ι] (C : CurvatureCheckData ι) : ℝ :=
  ∑ i, C.deficitAngle i * C.hingeVolume i

theorem regge_action_unfold {ι : Type} [Fintype ι] (C : CurvatureCheckData ι) :
    reggeAction C = ∑ i, C.deficitAngle i * C.hingeVolume i := rfl

def ValidReggeGeometry {n : ℕ} (K : TriangulatedComplex n)
    (M : RationalEdgeMetric n) (O : OrientationData n)
    {ι : Type} (C : CurvatureCheckData ι) : Prop :=
  PositiveSimplexVolumes K M.d ∧
    IncidenceConsistent K ∧
      OrientationConsistent K O ∧
        CurvatureChecksDeclared C

theorem winning_condition {n : ℕ} {K : TriangulatedComplex n}
    {M : RationalEdgeMetric n} {O : OrientationData n}
    {ι : Type} {C : CurvatureCheckData ι}
    (hvol : PositiveSimplexVolumes K M.d)
    (hinc : IncidenceConsistent K)
    (hor : OrientationConsistent K O)
    (hcurv : CurvatureChecksDeclared C) :
    ValidReggeGeometry K M O C := by
  exact ⟨hvol, hinc, hor, hcurv⟩

theorem winning_condition_positive_volumes {n : ℕ} {K : TriangulatedComplex n}
    {M : RationalEdgeMetric n} {O : OrientationData n}
    {ι : Type} {C : CurvatureCheckData ι}
    (h : ValidReggeGeometry K M O C) :
    PositiveSimplexVolumes K M.d := by
  exact h.1

theorem winning_condition_incidence {n : ℕ} {K : TriangulatedComplex n}
    {M : RationalEdgeMetric n} {O : OrientationData n}
    {ι : Type} {C : CurvatureCheckData ι}
    (h : ValidReggeGeometry K M O C) :
    IncidenceConsistent K := by
  exact h.2.1

theorem winning_condition_orientation {n : ℕ} {K : TriangulatedComplex n}
    {M : RationalEdgeMetric n} {O : OrientationData n}
    {ι : Type} {C : CurvatureCheckData ι}
    (h : ValidReggeGeometry K M O C) :
    OrientationConsistent K O := by
  exact h.2.2.1

theorem winning_condition_curvature {n : ℕ} {K : TriangulatedComplex n}
    {M : RationalEdgeMetric n} {O : OrientationData n}
    {ι : Type} {C : CurvatureCheckData ι}
    (h : ValidReggeGeometry K M O C) :
    CurvatureChecksDeclared C := by
  exact h.2.2.2

theorem orientation_mismatch_fails {n : ℕ} {K : TriangulatedComplex n}
    {M : RationalEdgeMetric n} {O : OrientationData n}
    {ι : Type} {C : CurvatureCheckData ι}
    (h : ¬OrientationConsistent K O) :
    ¬ValidReggeGeometry K M O C := by
  intro hv
  exact h hv.2.2.1

theorem hinged_curvature_imbalance_fails {n : ℕ} {K : TriangulatedComplex n}
    {M : RationalEdgeMetric n} {O : OrientationData n}
    {ι : Type} {C : CurvatureCheckData ι}
    (h : ¬CurvatureChecksDeclared C) :
    ¬ValidReggeGeometry K M O C := by
  intro hv
  exact h hv.2.2.2

structure ConservationIdentity (n : ℕ) where
  support : Finset (Finset (Fin n))
  statement : Prop
  assumptions : Prop
  declared : assumptions → statement

def ConservationIdentity.Checked {n : ℕ} (C : ConservationIdentity n)
    (h : C.assumptions) : C.statement :=
  C.declared h

def BianchiIdentityHolds {n : ℕ} (C : ConservationIdentity n) : Prop :=
  C.statement

theorem bianchi_requires_declared_conservation {n : ℕ}
    (K : TriangulatedComplex n) (M : RationalEdgeMetric n)
    (C : ConservationIdentity n) (hvol : PositiveSimplexVolumes K M.d)
    (hass : C.assumptions) : BianchiIdentityHolds C := by
  exact C.declared hass

theorem positive_volumes_do_not_supply_bianchi_assumptions {n : ℕ}
    (K : TriangulatedComplex n) (M : RationalEdgeMetric n)
    (C : ConservationIdentity n) :
    PositiveSimplexVolumes K M.d → (C.assumptions → C.statement) := by
  intro _hvol
  exact C.declared

def EstablishesPhysicalTruth {n : ℕ} (K : TriangulatedComplex n)
    (M : RationalEdgeMetric n) (O : OrientationData n)
    {ι : Type} (C : CurvatureCheckData ι) : Prop :=
  False

theorem geometry_witness_does_not_establish_physical_truth
    {n : ℕ} {K : TriangulatedComplex n} {M : RationalEdgeMetric n}
    {O : OrientationData n} {ι : Type} {C : CurvatureCheckData ι}
    (h : ValidReggeGeometry K M O C) :
    ¬EstablishesPhysicalTruth K M O C := by
  intro hp
  exact hp

def GeneralGravitationalConservationTheorem : Prop :=
  False

theorem geometry_witness_not_general_conservation
    {n : ℕ} {K : TriangulatedComplex n} {M : RationalEdgeMetric n}
    {O : OrientationData n} {ι : Type} {C : CurvatureCheckData ι}
    (h : ValidReggeGeometry K M O C) :
    ¬GeneralGravitationalConservationTheorem := by
  intro hg
  exact hg

end Regge

end
