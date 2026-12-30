import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.CoefficientModuleNaturality
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Duality.CharacterTwist
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FineGroupModule
open ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFields.EF.Op.DualOperator Topology

variable {p n M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {R F : Type} [CommRing R] [AddCommGroup F] [Module R F]

abbrev piTw (X : Side p K) (S T : Set (Pl K)) (χ : (Af K)ˣ →* Rˣ) (π₀ : Submodule R (GA K n → F)) : Submodule R (GA K n → F) :=
  tsub X T χ (pi p S T π₀)

theorem twist_mem_piTw (X : Side p K) {S T : Set (Pl K)} (le : S ⊆ T) {χ : (Af K)ˣ →* Rˣ} (c : IsClassFn T χ)
    (π₀ : Submodule R (GA K n → F)) (f : GA K n → F) :
    X.twist (fun z => (χ z : R)) f ∈ coef T (cong p K n) (piTw X S T χ π₀) ↔ f ∈ coef S (cong p K n) π₀ := by
  rw [← coef_pi le π₀]
  exact (tw_tsub X _ c).mem f

theorem piTw_one (X : Side p K) (S T : Set (Pl K)) (π₀ : Submodule R (GA K n → F)) : piTw X S T 1 π₀ = pi p S T π₀ := by
  ext f
  rw [piTw, mem_tsub]
  simp

theorem mem_piTw (X : Side p K) (S T : Set (Pl K)) (χ : (Af K)ˣ →* Rˣ) (π₀ : Submodule R (GA K n → F)) (f : GA K n → F) :
    f ∈ piTw X S T χ π₀ ↔ (fun a => ((χ (part T (X.cls a)))⁻¹ : Rˣ) • f a) ∈ pi p S T π₀ := by
  rw [piTw, mem_tsub]
  simp only [cls_part]

omit [Fact p.Prime] in
theorem lc_classFn {T : Set (Pl K)} {χ : (Af K)ˣ →* Rˣ} (c : IsClassFn T χ) : IsLocallyConstant (χ ∘ part T) :=
  c.smooth.comp_continuous (continuous_part T)

end ArtinAllFieldsProofs.FineGroupModule
