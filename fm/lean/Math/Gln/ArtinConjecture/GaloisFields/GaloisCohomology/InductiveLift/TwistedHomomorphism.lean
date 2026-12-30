import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.InductiveLift.CompleteQuotient
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.InductiveLift.Agreement
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.InductiveLift.MovingElement
import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.IntermediateStatements
set_option autoImplicit false
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton
noncomputable section
namespace ArtinGaloisProofs.LiftingIterationStep

section glue
variable {n : ℕ} {R : Type} [CommRing R]

theorem factor_comp {I K L : Ideal R} (h1 : I ≤ K) (h2 : K ≤ L) :
    (Ideal.Quotient.factor h2).comp (Ideal.Quotient.factor h1) = Ideal.Quotient.factor (h1.trans h2) :=
  Ideal.Quotient.ringHom_ext (by ext; simp)

theorem push_factor {I K L : Ideal R} (h1 : I ≤ K) (h2 : K ≤ L) (ρ : Rep n (R ⧸ I)) :
    push (Ideal.Quotient.factor h2) (push (Ideal.Quotient.factor h1) ρ) = push (Ideal.Quotient.factor (h1.trans h2)) ρ := by
  rw [push_push, factor_comp]

theorem quotQuotEquivQuot_comp_mk_eq_factor {I K : Ideal R} (h : I ≤ K) :
    ((DoubleQuot.quotQuotEquivQuotOfLE h : (R ⧸ I) ⧸ K.map (Ideal.Quotient.mk I) ≃+* R ⧸ K) : _ →+* R ⧸ K).comp
      (Ideal.Quotient.mk (K.map (Ideal.Quotient.mk I))) = Ideal.Quotient.factor h :=
  Ideal.Quotient.ringHom_ext (by ext x; exact DoubleQuot.quotQuotEquivQuotOfLE_quotQuotMk x h)

theorem over_iff {H : Subgroup G} {I K : Ideal R} (h : I ≤ K) (σ : Rep n (R ⧸ I)) (ρ : Rep n (R ⧸ K)) :
    ArtinGalois.DeformationLinkStatements.Over H (K.map (Ideal.Quotient.mk I)) σ
      (push ((DoubleQuot.quotQuotEquivQuotOfLE h).symm : R ⧸ K →+* _) ρ) ↔
      ∀ g ∈ H, push (Ideal.Quotient.factor h) σ g = ρ g := by
  have key : ∀ g, push (Ideal.Quotient.mk (K.map (Ideal.Quotient.mk I))) σ g =
      push ((DoubleQuot.quotQuotEquivQuotOfLE h).symm : R ⧸ K →+* _) ρ g ↔
      push (Ideal.Quotient.factor h) σ g = ρ g := by
    intro g
    constructor
    · intro e1; ext i j
      have := congrArg (fun X : GL (Fin n) _ => X.val i j) e1
      simp only [push, generalLinearGroup_map_val, Matrix.map_apply] at this ⊢
      rw [← quotQuotEquivQuot_comp_mk_eq_factor h, RingHom.comp_apply, this]; simp
    · intro e1; ext i j
      have := congrArg (fun X : GL (Fin n) _ => X.val i j) e1
      simp only [push, generalLinearGroup_map_val, Matrix.map_apply] at this ⊢
      rw [← this, ← quotQuotEquivQuot_comp_mk_eq_factor h, RingHom.comp_apply]; simp
  exact forall₂_congr fun g _ => key g

theorem ker_factor_le {I K : Ideal R} (h : I ≤ K) [IsLocalRing R] (hK : K ≠ ⊤) :
    RingHom.ker (Ideal.Quotient.factor h) ≤ Ring.jacobson (R ⧸ I) := by
  have hI : I ≠ ⊤ := fun e => hK (top_le_iff.1 (e ▸ h))
  rw [← jac_quot I hI]
  intro x hx
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at hx
  refine Ideal.mem_map_of_mem _ ?_
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
  exact IsLocalRing.le_maximalIdeal hK hx

theorem unit_of_ker {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (hf : Function.Surjective f)
    (hk : RingHom.ker f ≤ Ring.jacobson A) {a : A} (ha : IsUnit (f a)) : IsUnit a := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hf (↑u⁻¹ : B)
  have h1 : a * v - 1 ∈ Ring.jacobson A := hk (by simp [RingHom.mem_ker, hv, ← hu])
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_bot] at h1
  have h2 := h1 1
  simp only [mul_one, sub_add_cancel] at h2
  exact isUnit_of_mul_isUnit_left h2

theorem gl_lift {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (hf : Function.Surjective f)
    (hk : RingHom.ker f ≤ Ring.jacobson A) (Y : GL (Fin n) B) :
    ∃ X : GL (Fin n) A, Matrix.GeneralLinearGroup.map f X = Y := by
  choose s hs using hf
  let M : Matrix (Fin n) (Fin n) A := fun i j => s (Y.val i j)
  have hM : M.map f = Y.val := by ext i j; exact hs _
  have hdet : IsUnit M.det := by
    refine unit_of_ker f (fun b => ⟨s b, hs b⟩) hk ?_
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hM]
    exact (Matrix.isUnits_det_units Y)
  refine ⟨Matrix.nonsingInvUnit M hdet, ?_⟩
  ext i j
  show f (M i j) = Y.val i j
  exact hs _

theorem th_one (X : GL (Fin n) R) : th 1 X = X := if_pos rfl

theorem invTranspose_mul₇ (X Y : GL (Fin n) R) : inverseTranspose₆ (X * Y) = inverseTranspose₆ X * inverseTranspose₆ Y := by
  ext i j
  simp only [inverseTranspose₆, mul_inv_rev, Units.val_mul, Matrix.transpose_mul]

theorem th_mul (u : ℤˣ) (X Y : GL (Fin n) R) : th u (X * Y) = th u X * th u Y := by
  unfold th; split_ifs
  · rfl
  · exact invTranspose_mul₇ X Y

theorem th_inv (u : ℤˣ) (X : GL (Fin n) R) : th u X⁻¹ = (th u X)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← th_mul, inv_mul_cancel]
  unfold th; split_ifs
  · rfl
  · ext i j; simp [inverseTranspose₆]

theorem twistedHom_map_one {δ : Qb} {H : Subgroup G} {ρ : Rep n R} (h : IsTwistedGroupHom (chi δ) H ρ) : ρ 1 = 1 := by
  have := h 1 (one_mem _) 1 (one_mem _)
  rw [mul_one, chi_one (by rfl), th_one] at this
  exact (mul_eq_left.1 this.symm)

theorem twistedHom_conj {δ : Qb} {H : Subgroup G} {ρ : Rep n R} (h : IsTwistedGroupHom (chi δ) H ρ) {c x : G} (hc : c ∈ H)
    (hx : x ∈ H) (hxd : x δ = δ) : ρ (c * x * c⁻¹) = ρ c * th (chi δ c) (ρ x) * (ρ c)⁻¹ := by
  have h1 : th (chi δ c) (ρ c⁻¹) = (ρ c)⁻¹ := by
    have := h c hc c⁻¹ (inv_mem hc)
    rw [mul_inv_cancel, twistedHom_map_one h] at this
    exact (eq_inv_of_mul_eq_one_right this.symm)
  rw [mul_assoc, h c hc _ (mul_mem hx (inv_mem hc)), h x hx _ (inv_mem hc), chi_one hxd, th_one,
    th_mul, h1, mul_assoc]

end glue
end ArtinGaloisProofs.LiftingIterationStep
