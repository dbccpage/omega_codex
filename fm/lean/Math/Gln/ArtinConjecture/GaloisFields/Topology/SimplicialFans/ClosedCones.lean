import Gln.ArtinConjecture.GaloisFields.Statements.RelativeHomology.WithoutConnectedness
import Gln.ArtinConjecture.GaloisFields.Topology.RelativeHomology.RelativeCycle
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.ConeGeometry
set_option autoImplicit false
open NumberField Matrix Filter Topology
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.SimplicialFanClosedCones
open ArtinGalois.Z ArtinGalois.SmallRelativeCycleSubdivision
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem hermitianOfReal_add (x y : Fin N → Fin N → ℝ) : hm (x + y) = hm x + hm y := by
  ext a b
  simp only [Matrix.add_apply, ArtinGaloisProofs.StabilizerFiniteness.hermitianMatrix_apply, Pi.add_apply]
  push_cast
  ring

theorem hermitianOfReal_smul (r : ℝ) (x : Fin N → Fin N → ℝ) : hm (r • x) = (r : ℂ) • hm x := by
  ext a b
  simp only [Matrix.smul_apply, ArtinGaloisProofs.StabilizerFiniteness.hermitianMatrix_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

def coneActionLinear (X : Setup K N) (g : GL (Fin N) K) : X.H →ₗ[ℝ] X.H where
  toFun := X.act g
  map_add' x y := by
    funext σ a b
    simp only [Setup.act, Pi.add_apply, hermitianOfReal_add, mul_add, add_mul, un, Matrix.add_apply, Complex.add_re,
      Complex.add_im]
    ring
  map_smul' r x := by
    funext σ a b
    simp only [Setup.act, Pi.smul_apply, hermitianOfReal_smul, Matrix.mul_smul, Matrix.smul_mul, un, Matrix.smul_apply,
      smul_eq_mul, Complex.re_ofReal_mul, Complex.im_ofReal_mul, RingHom.id_apply]
    ring

theorem act_sum (X : Setup K N) (g : GL (Fin N) K) {d : ℕ} (t : Fin d → ℝ) (s : Fin d → X.H) :
    X.act g (∑ i, t i • s i) = ∑ i, t i • X.act g (s i) := by
  show coneActionLinear X g (∑ i, t i • s i) = ∑ i, t i • coneActionLinear X g (s i)
  rw [map_sum]
  simp only [map_smul]

theorem vertexAction_inv_cancel (X : Setup K N) (g : GL (Fin N) K) (z : X.Z) : X.vertexAction₂ g⁻¹ (X.vertexAction₂ g z) = z := by
  rw [← ArtinGaloisProofs.RelativeCycle.vertexAction_mul₂, inv_mul_cancel, ArtinGaloisProofs.RelativeCycle.vertexAction_one]

theorem act_ne_zero (X : Setup K N) (g : GL (Fin N) K) {x : X.H} (hx : x ≠ 0) : X.act g x ≠ 0 := by
  intro h
  apply hx
  have e := congrArg Prod.fst (vertexAction_inv_cancel X g (x, QuotientGroup.mk 1))
  simp only [Setup.vertexAction₂] at e
  rw [← e, h]
  exact (coneActionLinear X g⁻¹).map_zero

theorem cone_ne_zero (X : Setup K N) (hn : 0 < Fintype.card X.ι) {x : X.H} (hx : x ∈ X.cone) : x ≠ 0 := by
  obtain ⟨⟨σ, a, b⟩⟩ := Fintype.card_pos_iff.1 hn
  intro h0
  have h := hx σ
  have e : hm (x σ) = 0 := by
    rw [h0]; ext i j; simp [hm]
  rw [e] at h
  have hne : Nonempty (Fin N) := ⟨a⟩
  have hd := h.det_pos
  rw [Matrix.det_zero] at hd
  exact lt_irrefl _ hd

def cm (X : Setup K N) {d : ℕ} (o : Fin d ≃ X.ι) (σ : Fin d → X.Z) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => (σ j).1 (o i).1 (o i).2.1 (o i).2.2
def realCoordinates (X : Setup K N) {d : ℕ} (o : Fin d ≃ X.ι) (y : X.H) : Fin d → ℝ := fun i => y (o i).1 (o i).2.1 (o i).2.2
def Lw (X : Setup K N) {d : ℕ} (o : Fin d ≃ X.ι) (σ : Fin d → X.Z) (y : X.H) : Fin d → ℝ :=
  (cm X o σ)⁻¹ *ᵥ realCoordinates X o y
def ClosedSimplicialCone (X : Setup K N) {d : ℕ} (σ : Fin d → X.Z) : Set X.H :=
  {y | ∃ t : Fin d → ℝ, (∀ i, 0 ≤ t i) ∧ y = ∑ i, t i • (σ i).1}

theorem coords_sum_smul_eq_mulVec (X : Setup K N) {d : ℕ} (o : Fin d ≃ X.ι) (σ : Fin d → X.Z) (t : Fin d → ℝ) :
    realCoordinates X o (∑ j, t j • (σ j).1) = cm X o σ *ᵥ t := by
  funext i
  simp [realCoordinates, cm, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem det_ne (X : Setup K N) {d : ℕ} (o : Fin d ≃ X.ι) (σ : Fin d → X.Z) (h : X.orient o σ ≠ 0) :
    (cm X o σ).det ≠ 0 := by
  intro h0
  apply h
  have e : X.orient o σ = ((SignType.sign (cm X o σ).det : SignType) : ℤ) := rfl
  rw [e, h0, sign_zero]
  rfl

theorem Lw_sum_smul_eq_self (X : Setup K N) {d : ℕ} (o : Fin d ≃ X.ι) (σ : Fin d → X.Z) (h : X.orient o σ ≠ 0)
    (t : Fin d → ℝ) : Lw X o σ (∑ j, t j • (σ j).1) = t := by
  rw [Lw, coords_sum_smul_eq_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (det_ne X o σ h)),
    Matrix.one_mulVec]

theorem continuous_coords₂ (X : Setup K N) {d : ℕ} (o : Fin d ≃ X.ι) : Continuous (realCoordinates X o) := by
  refine continuous_pi fun i => ?_
  exact (continuous_apply _).comp ((continuous_apply _).comp (continuous_apply (o i).1))

theorem continuous_Lw (X : Setup K N) {d : ℕ} (o : Fin d ≃ X.ι) (σ : Fin d → X.Z) : Continuous (Lw X o σ) :=
  continuous_const.matrix_mulVec (continuous_coords₂ X o)

theorem Cc_closed (X : Setup K N) {d : ℕ} (o : Fin d ≃ X.ι) (σ : Fin d → X.Z) (h : X.orient o σ ≠ 0) :
    IsClosed (ClosedSimplicialCone X σ) := by
  have e : ClosedSimplicialCone X σ = {y | ∑ i, Lw X o σ y i • (σ i).1 = y} ∩ ⋂ i, {y | 0 ≤ Lw X o σ y i} := by
    ext y
    simp only [ClosedSimplicialCone, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [Lw_sum_smul_eq_self X o σ h]
      exact ⟨rfl, ht⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Lw X o σ y, h2, h1.symm⟩
  rw [e]
  refine IsClosed.inter (isClosed_eq ?_ continuous_id) (isClosed_iInter fun i => isClosed_le continuous_const
    ((continuous_apply i).comp (continuous_Lw X o σ)))
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp (continuous_Lw X o σ)).smul continuous_const

end ArtinGaloisProofs.SimplicialFanClosedCones
