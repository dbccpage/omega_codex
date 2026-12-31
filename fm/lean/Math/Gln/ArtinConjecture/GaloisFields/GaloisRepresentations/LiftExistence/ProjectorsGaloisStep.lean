import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.PolarisedLifts.ComplexConjugation
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingTower.PlaceRepresentatives
import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.FormsCorrespondence
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.WeightStep
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InitialLift.CoefficientRing
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftExistence.AutomorphicRepresentationHypotheses
set_option autoImplicit false
open scoped Matrix Classical Pointwise
open DworkFamily.St ArtinGalois.Data ArtinGalois.Lift LocalLiftingRing

noncomputable section
namespace ArtinGaloisProofs.B3pre1

theorem totReal_normalClosure {K : Fld} (hK : TotReal K) : TotReal (IntermediateField.normalClosure ℚ K Qb) := by
  intro c hc x hx
  suffices h : IntermediateField.normalClosure ℚ K Qb ≤ IntermediateField.fixedField (Subgroup.zpowers c) from
    (IntermediateField.mem_fixedField_iff _ _).1 (h hx) c (Subgroup.mem_zpowers c)
  rw [normalClosure_le_iff]
  intro f
  rintro _ ⟨y, rfl⟩
  let σ : AbsGaloisRat := (Algebra.IsAlgebraic.algEquivEquivAlgHom ℚ Qb).symm (f.liftNormal Qb)
  have hσ : (σ : Qb →ₐ[ℚ] Qb) = f.liftNormal Qb := (Algebra.IsAlgebraic.algEquivEquivAlgHom ℚ Qb).apply_symm_apply _
  have hfy : f y = σ (y : Qb) := by
    have e1 := AlgHom.liftNormal_commutes f Qb y
    rw [Algebra.algebraMap_self, RingHom.id_apply] at e1
    rw [← e1]
    exact (DFunLike.congr_fun hσ (y : Qb)).symm
  show f y ∈ _
  rw [hfy]
  have hy : (y : Qb) ∈ K := y.2
  obtain ⟨φ, hφ⟩ := hc
  have hcc : RegularReciprocity.St.IsComplexConjugationElement (σ⁻¹ * c * σ) := ⟨φ.comp (σ : Qb →+* Qb), fun w => by
    have := hφ (σ w)
    simpa [AlgEquiv.mul_apply] using this⟩
  have e : (σ⁻¹ * c * σ) (y : Qb) = y := hK _ hcc _ hy
  have e' : c (σ y) = σ y := by
    have := congrArg σ e
    simpa [AlgEquiv.mul_apply] using this
  have hs : c ∈ MulAction.stabilizer AbsGaloisRat (σ y) := e'
  rw [IntermediateField.mem_fixedField_iff]
  intro f hf
  exact (Subgroup.zpowers_le.2 hs) hf

theorem galOver_sup {base B S : Fld} (hbB : base ≤ B) (hS : ∀ g ∈ Gal base, ∀ x ∈ S, g x ∈ S) :
    CharactersWithLocalConditions.GalOver B (B ⊔ S) := by
  refine ⟨le_sup_left, fun g hg h hh => ?_⟩
  have e : ∀ K L : Fld, Gal (K ⊔ L) = Gal K ⊓ Gal L := fun K L => IntermediateField.fixingSubgroup_sup
  have hh' : h ∈ Gal B ⊓ Gal S := by rw [← e]; exact hh
  show g * h * g⁻¹ ∈ Gal (B ⊔ S)
  rw [e]
  refine ⟨Subgroup.mul_mem _ (Subgroup.mul_mem _ hg hh'.1) (Subgroup.inv_mem _ hg), CharactersWithLocalConditions.mem_Gal.2 fun x hx => ?_⟩
  have hgb : g⁻¹ ∈ Gal base := CharactersWithLocalConditions.Gal_anti hbB (Subgroup.inv_mem _ hg)
  have h1 : h (g⁻¹ x) = g⁻¹ x := CharactersWithLocalConditions.mem_Gal.1 hh'.2 _ (hS _ hgb x hx)
  show g (h (g⁻¹ x)) = x
  rw [h1]
  exact AlgEquiv.apply_symm_apply g x

theorem galOver_of_stable {B B' : Fld} (hle : B ≤ B') (hst : ∀ g ∈ Gal B, ∀ x ∈ B', g x ∈ B') :
    CharactersWithLocalConditions.GalOver B B' := by
  refine ⟨hle, fun g hg h hh => CharactersWithLocalConditions.mem_Gal.2 fun x hx => ?_⟩
  have h1 : h (g⁻¹ x) = g⁻¹ x := CharactersWithLocalConditions.mem_Gal.1 hh _ (hst _ (Subgroup.inv_mem _ hg) x hx)
  show g (h (g⁻¹ x)) = x
  rw [h1]
  exact AlgEquiv.apply_symm_apply g x

variable {p : ℕ} [Fact p.Prime]

theorem projs_step (PF : ProjFacts) {E : Cf p} {δ s : Qb} {B B' B'' : Fld} {ρ : AutomorphyLiftingStatement.Rep p (OE E)} (h7 : 7 ≤ p)
    (fdE : FiniteDimensional ℚ_[p] E) (hvalidBase : Ok δ s B) (hl : IsLift δ s B ρ) (h1 : B ≤ B') (h2 : B' ≤ B'')
    (hg : CharactersWithLocalConditions.GalOver B B'') (hvalidTop : Ok δ s B'') :
    InvolutionProjectors (Gal (kF δ B')) ρ = InvolutionProjectors (Gal (kF δ B)) ρ :=
  (PF p δ s B (OE E) ρ h7 hvalidBase (ArtinGaloisProofs.InitialLiftForm.isComplete_coefficientRing E fdE) hl).2.2 B' B'' h1 h2 hg hvalidTop

end ArtinGaloisProofs.B3pre1
