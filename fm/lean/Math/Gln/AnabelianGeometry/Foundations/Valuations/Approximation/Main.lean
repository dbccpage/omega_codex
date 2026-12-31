import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerTransfer.ApproximationStatement
import Gln.AnabelianGeometry.Foundations.Valuations.Approximation.FiniteSubextension
import Gln.AnabelianGeometry.Foundations.Valuations.Approximation.FrobeniusCongruence
import Gln.AnabelianGeometry.Foundations.Valuations.Approximation.GeneratorRoots
import Gln.AnabelianGeometry.Foundations.Valuations.Approximation.Lemmas
import Gln.AnabelianGeometry.Foundations.Valuations.Approximation.ApproximatingFunction
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesAboveCount.Conjugacy

noncomputable section

namespace PadicSections
namespace G

theorem fixedFieldApproximation_holds : FixedFieldApproximation := by
  classical
  intro p _ N hN W hIn hDN
  have hW := ne_top_of_exists_inertAt hIn
  refine ⟨p, fun r hr hpr N₁ hN₁ hN₁N hidx hμ => ?_⟩
  obtain ⟨ζ, hζr, hζ1⟩ := exists_pow_eq_one_ne_one p r hr hpr
  obtain ⟨L, hLf, hζL, hLfix, hLN⟩ := exists_finite_fixedField_of_isOpen N₁ hN₁.1 ζ (fun σ hσ => hμ σ hσ ζ hζr)
  have := hLf
  obtain ⟨m, hm, hfr⟩ := exists_uniform_frobenius_congr p L W hW
  obtain ⟨R, hRfin, hRmem, hRL⟩ := exists_finite_residue_subfield p L W m hm
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow hr.ne_zero] at hζr
    exact zero_ne_one hζr
  have hζW : ζ ∈ W := by
    rw [← W.valuation_le_one_iff, valuation_eq_one_of_pow_eq_self₂ W (q := r + 1) (by have := hr.two_le; omega)
      (by rw [pow_succ, hζr, one_mul]) hζ0]
  have hζq : ζ ^ (p ^ m) = ζ := rootOfUnity_frobenius_fixed_of_congr p r hr hpr W ζ hζr m (hfr ζ hζL hζW)
  have hζR := hRL ζ hζL hζq
  have := charP_ratFuncClosure p
  obtain ⟨c₀, hc₀R, hc₀0, hβ⟩ := exists_dvd_of_root_frobenius_fixed p r hr R ζ hζR hζr hζ1
  obtain ⟨hc₀q, x₀, hx₀L, hx₀W, hx₀⟩ := hRmem c₀ hc₀R
  obtain ⟨T, hT⟩ := exists_finset_agree_on_finite_extension L
  set S := (T.image (fun g => HE.act g W)).filter (fun U => ∃ x ∈ L, ¬ (x ∈ W ↔ x ∈ U)) with hSdef
  obtain ⟨f, hfL, hfW, hfS⟩ := exists_approx_at_place_one_at_finset p L W hW S
    (fun U hU => by
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hU).1
      exact act_ne_top₄ g hW)
    (fun U hU => (Finset.mem_filter.1 hU).2) x₀ c₀ hx₀L hx₀W hx₀
  refine ⟨c₀, f, ⟨m, hm, hc₀q⟩, hc₀0, hβ, fun σ hσ => hLfix σ hσ f hfL, hfW, ?_⟩
  intro h hh
  have hdiff : ∃ x ∈ L, ¬ (x ∈ W ↔ x ∈ HE.act h W) := by
    by_contra hno
    push Not at hno
    have hcm : W.comap L.val.toRingHom = (HE.act h W).comap L.val.toRingHom := by
      ext x
      simp only [ValuationSubring.mem_comap]
      exact hno x x.2
    obtain ⟨g, hgL, hgW⟩ := valuationSubringsConjugate_holds (RatFunc (ZMod p)) L W (HE.act h W) hcm
    refine hh g (hLN g hgL) (g⁻¹ * h) (fun a => ?_) (by group)
    have h1 : h a ∈ HE.act g W ↔ h a ∈ HE.act h W := by rw [hgW]
    rw [mem_act_iff_symm_mem₂, mem_act_iff_symm_mem₂, AlgEquiv.symm_apply_apply] at h1
    exact h1
  obtain ⟨g, hgT, hg⟩ := hT h
  have hU : HE.act g W ∈ S := by
    refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨g, hgT, rfl⟩, ?_⟩
    obtain ⟨x, hxL, hx⟩ := hdiff
    refine ⟨x, hxL, ?_⟩
    rw [mem_act_iff_symm_mem₂, hg x hxL, ← mem_act_iff_symm_mem₂]
    exact hx
  have hf1 : f - 1 ∈ L := L.sub_mem hfL L.one_mem
  refine (valuation_lt_one_congr₂ (HE.act g W) (HE.act h W) ?_ ?_).1 (hfS _ hU)
  · rw [mem_act_iff_symm_mem₂, mem_act_iff_symm_mem₂, hg _ hf1]
  · rw [mem_act_iff_symm_mem₂, mem_act_iff_symm_mem₂, hg _ (L.inv_mem hf1)]

end G
end PadicSections
