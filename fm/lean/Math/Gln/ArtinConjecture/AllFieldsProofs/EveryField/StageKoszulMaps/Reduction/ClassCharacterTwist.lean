import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.BasicTestDefs
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.Main
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ZetaOperator
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StageKoszulMapReduction.RedX
open CategoryTheory ArtinAllFields ArtinAllFields.Cx ArtinAllFields.Zeta ArtinAllFields.Zeta.FrameConstruction ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂

variable {p n : ℕ} {K R : Type} [Field K] [NumberField K] [CommRing R]

theorem isMap_twist_sys (X : Side p K) {T : Set (Pl K)} {W : Type} [AddCommGroup W] [Module R W]
    {𝒮 𝒮' : Submodule R (GA K n → W)} {A A' : Set (Pos K)} {χ : (Af K)ˣ →* Rˣ} (h : IsClassFn T χ)
    (sub : ∀ f ∈ 𝒮, X.twist (fun x => (χ x : R)) f ∈ 𝒮') (al : ∀ s : List (Ch.SubspaceFlagVertex K n), X.alive (N := n) A' s ⊆ X.alive A s) :
    (X.sys 𝒮 A).IsMap (X.sys 𝒮' A') id id (X.twist (fun x => (χ x : R))) := by
  refine ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => funext fun _ => smul_add .., fun _ _ _ => funext fun _ => smul_comm ..⟩,
    fun γ _ _ f _ => funext fun a => ?_, fun _ _ f m => sub f m, fun _ _ _ _ z => ?_⟩
  · change (χ _ : R) • f _ = (χ _ : R) • f _
    rw [id_eq, map_mul X.cls, ← map_inv, Side.cls_emb, mul_comm (princ _), h.princ]
  · rw [List.map_id]
    exact fun a m => smul_eq_zero_of_right _ (z a (al _ m))

theorem twist_inv (X : Side p K) {W : Type} [AddCommGroup W] [Module R W] (χ : (Af K)ˣ →* Rˣ) (f : GA K n → W) :
    X.twist (fun x => ((χ⁻¹) x : R)) (X.twist (fun x => (χ x : R)) f) = f := by
  funext a
  simp only [Side.twist, smul_smul, MonoidHom.inv_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

theorem twist_inv' (X : Side p K) {W : Type} [AddCommGroup W] [Module R W] (χ : (Af K)ˣ →* Rˣ) (f : GA K n → W) :
    X.twist (fun x => (χ x : R)) (X.twist (fun x => ((χ⁻¹) x : R)) f) = f := by
  funext a
  simp only [Side.twist, smul_smul, MonoidHom.inv_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]

end ArtinAllFieldsProofs.StageKoszulMapReduction.RedX
