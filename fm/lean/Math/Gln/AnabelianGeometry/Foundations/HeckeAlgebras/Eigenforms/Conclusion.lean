import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.LFunctions.RankinSelberg.HoweDegreeTwist
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Twists.CharacterTwist
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralSide.TwistVanishing
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
theorem heckeClosureImplication_holds : CuspidalClosureImplication := by
  intro wd xp r0 tw g0 _ gu l _ ka K _ _ _ C _ S j sq h hl hs k A
  obtain ⟨⟨V₀, hV₀⟩, -⟩ := xp l ka K C S j sq h hl hs
  obtain ⟨T, hT⟩ : ∃ T : Finset (P ka K), ∀ x, x ∈ T ↔ x.1 ∈ S :=
    ⟨(h.2.2.2.2.1.preimage (f := fun x : P ka K => x.1) Subtype.val_injective.injOn).toFinset, by simp⟩
  have hc : Nat.card ka = C.p ^ C.f := by unfold IsAdmissibleCurveCoordinates at h; tauto
  have hF : B.IsFunField ka K := by unfold IsAdmissibleCurveCoordinates at h; tauto
  have fin : Finite ka := Nat.finite_of_card_ne_zero (hc ▸ pow_ne_zero _ (Fact.out : C.p.Prime).ne_zero)
  rw [← hc] at hs
  obtain ⟨gen, K0, om, hW⟩ := wd ka K hF
  obtain ⟨ψ, hψ⟩ := ConstantExtensionBaseChange.exists_addChar_ne_one ka (PadicAlgCl l)
  have fr : IsGlobalCharacterFrame ka K (PadicAlgCl l) gen K0 om ψ := ⟨fin, hF, inferInstance, inferInstance, hW, hψ⟩
  have a : ∀ V : P ka K, V.1 ∈ S → V.1 ∈ sS T := fun V e => val_mem_sS_iff_mem.2 ((hT V).2 e)
  have b : ∀ V : P ka K, V.1 ∈ sS T → V.1 ∈ S := fun V e => (hT V).1 (val_mem_sS_iff_mem.1 e)
  have c : ∀ v V : P ka K, V.1 ∈ insert v.1 S → V.1 ∈ sS (insert v T) := fun v V e =>
    val_mem_sS_iff_mem.2 (Finset.mem_insert.2 (Or.imp Subtype.ext (hT V).2 e))
  refine ⟨fun hA => ?_, fun v v' n p q => ConstantExtensionBaseChange.cusp_mono₂ b
    (gu ka K _ gen K0 om ψ k fr sq T A v v' hs n (ConstantExtensionBaseChange.cusp_mono₂ (c v) p) (ConstantExtensionBaseChange.cusp_mono₂ (c v') q))⟩
  obtain ⟨i, hE⟩ := r0 ka K _ gen K0 om ψ k fr sq T A hs ⟨V₀, (hT _).2 hV₀⟩ (ConstantExtensionBaseChange.cusp_mono₂ a hA)
  obtain ⟨E, -, hE⟩ := hE
  refine ⟨ConstantExtensionBaseChange.cusp_mono₂ b i, fun u hu => ?_, fun V hV => (hE V (mt (hT V).1 hV)).1⟩
  obtain ⟨hk, φ, N, cf, ⟨x, ax, nx⟩, e⟩ := hA
  have u0 : u ≠ 0 := hu.isUnit.ne_zero
  exact ⟨hk, _, N, isFiniteOrderCuspForm_degree_twist g0 fr (isOfFinOrder_iff_pow_eq_one.1 hu) cf, ⟨x, ax, mul_ne_zero (zpow_ne_zero _ u0) nx⟩, fun V hV =>
    ⟨(e V hV).1, (tw ka K _ gen K0 om ψ k fr sq N φ φ V _ hs (au_top_of_isFiniteOrderCuspForm cf) (e V hV).1 (e V hV).2).1 u u0⟩⟩
end PadicSections.G.FunctionFieldLanglands.B2
