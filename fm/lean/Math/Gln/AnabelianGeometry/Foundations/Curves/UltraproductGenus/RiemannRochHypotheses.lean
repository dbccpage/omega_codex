import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductGenus.PlaceDegree
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.RiemannRoch
import Gln.AnabelianGeometry.Foundations.Curves.DivisorNormalForm.BasePoints
import Gln.AnabelianGeometry.Foundations.WildCovers.FunctionFields.PoleDegreeBound
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma

noncomputable section
namespace PadicSections
namespace G
namespace UltralimitFunctionField
open PadicSections.B

theorem placeDegreeOne_holds : PlaceDegreeOne := by
  intro K F _ _ _ hK hF P
  haveI := hK
  exact (PadicSections.V.CBaseT_base K F hF).2.2.2.2.2.1 P

theorem funFieldHasPlace_holds₂ : FunFieldHasPlace₂ := by
  intro K F _ _ _ hK hF
  haveI := hK
  haveI := (PadicSections.V.CBaseT_base K F hF).2.2.2.2.1
  infer_instance

theorem isGenus_unique₁₀ {K F : Type} [Field K] [Field F] [Algebra K F] {g g' : ℤ}
    (hg : IsGenus K F g) (hg' : IsGenus K F g') : g = g' := by
  obtain ⟨D, hD⟩ := hg.2
  obtain ⟨D', hD'⟩ := hg'.2
  have h1 := (hg'.1 D).2
  have h2 := (hg.1 D').2
  omega

theorem riemannRochUpperBound_holds : RiemannRochUpperBound := by
  intro K F _ _ _ hK hF D
  haveI := hK
  obtain ⟨⟨g, hg⟩, -, -, hL0, -, -, -⟩ := PadicSections.V.CBaseT_base K F hF
  obtain ⟨Kc, hKc⟩ := PadicSections.K.riemannRoch_by_repartitions K F hF g hg
  by_cases hb : LSp D = ⊥
  · rw [hb, finrank_bot]; simp
  · obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff _).1 hb
    exact (PadicSections.Y.finrank_riemannRochSpace_le_deg_add_one (g : ℤ) Kc (fun E => (hg.1 E).1) hKc hL0 D hf0
      ((PadicSections.V.CPMove_mem D f).1 hf)).trans (le_max_right _ _)

theorem riemannRochLargeDegree_holds : RiemannRochDegreeGeTwoGenusSubOne := by
  intro K F _ _ _ hK hF g hg D hD
  haveI := hK
  obtain ⟨⟨g', hg'⟩, -, -, hL0, -, -, -⟩ := PadicSections.V.CBaseT_base K F hF
  have he : g = g' := isGenus_unique₁₀ hg hg'
  subst he
  obtain ⟨Kc, hKc⟩ := PadicSections.K.riemannRoch_by_repartitions K F hF g' hg'
  have h0 := hKc 0
  have hK1 := hKc Kc
  rw [hL0, sub_zero] at h0
  rw [sub_self, hL0] at hK1
  have hdeg0 : HDiv.deg (0 : HDiv K F) = 0 := PadicSections.Y.deg_zero_divisor₂
  have hsub : HDiv.deg (Kc - D) = HDiv.deg Kc - HDiv.deg D := (degHom K F).map_sub Kc D
  have hneg : (Kc - D).deg < 0 := by rw [hsub]; push_cast at *; omega
  have hz := PadicSections.G.riemannRochSpace_eq_bot_of_deg_neg hF hneg
  have hD' := hKc D
  rw [hz, finrank_bot] at hD'
  push_cast at *
  omega

end UltralimitFunctionField
end G
end PadicSections
