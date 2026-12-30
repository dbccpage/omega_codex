import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.ResidueMapFinite

noncomputable section

namespace PadicSections
namespace G

open B Polynomial

theorem constExtPlaceOfResidueMap_holds : ConstExtPlaceOfResidueMap := by
  intro ka K _ _ _ _ hK V ψ h0 hc
  classical
  let ι : ConstantFieldCompositum₃ ka K →+* AlgebraicClosure K := (ConstantFieldCompositum₃ ka K).val.toRingHom
  let ψ' : V.1 →+* AlgebraicClosure K := (closureConstantSubfield ka K).subtype.comp ψ
  have h0' : ∀ a : V.1, V.1.valuation (a : K) < 1 → ψ' a = 0 := fun a ha => by
    simp [ψ', h0 a ha]
  have hc' : ∀ c : ka, ψ' ⟨algebraMap ka K c, V.2.1 c⟩ = algebraMap ka (AlgebraicClosure K) c :=
    fun c => hc c
  obtain ⟨b, N, hN, hbN, hv⟩ := exists_generator_of_finite_range ψ' (finite_range_place_residueHom hK V ψ' h0' hc')
  let βL : ConstantFieldCompositum₃ ka K := ⟨ψ' b, glCst_le ka K (ψ b).2⟩
  have hβ : ι βL = ψ' b := rfl
  have hint : IsIntegral ka (ψ' b) :=
    ⟨X ^ N - C 1, monic_X_pow_sub_C 1 hN.ne', by simp [hbN]⟩
  have hcomp : ι.comp (algebraMap K (ConstantFieldCompositum₃ ka K)) = algebraMap K (AlgebraicClosure K) := by
    ext x; rfl
  obtain ⟨W, hW, hval⟩ := exists_valuationSubring_over_residueMap ι V.1 ψ' βL
    (fun f hf => by
      rw [hcomp, hβ] at hf
      rw [hβ]
      exact residueHom_eval_eq_zero_of_eval_eq_zero hK.2.2 V.1 V.2.1 ψ' hc' hint f hf)
    h0' (fun a => by rw [hβ]; exact hv a)
  exact ⟨W, hW, fun a => hval a _ rfl⟩

end G
end PadicSections

end
