import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.PlaceBasics
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.BasePoints
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.StatementsFiniteField
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.RiemannRochResidueMaps

namespace PadicSections
namespace O
open PadicSections.B

theorem differentialZerosFiniteFbar_of_riemannRochCanonical (h : PadicSections.V.CurveBasicProperties.{0}) (h' : PadicSections.V.RiemannRochCanonicalFiniteClosure) :
    DifferentialZerosFiniteFbar := by
  intro k F _ _ _ _ hk hF ω hω
  obtain ⟨g, hg⟩ := (h k F hF).1
  obtain ⟨K, ω0, hω0, hK, -, -⟩ := h' k F hk hF g hg
  have hr : Module.finrank F (KaehlerDifferential k F) = 1 := (h k F hF).2.2.2.2.2.2
  obtain ⟨f, rfl⟩ := (finrank_eq_one_iff_of_nonzero' ω0 hω0).1 hr ω
  have hf : f ≠ 0 := by
    rintro rfl
    exact hω (zero_smul _ _)
  have hK0 : FormIn (-K) ω0 := (hK (-K)).2 le_rfl
  refine ((functionZerosFinite_of_base h k F hF f hf).union K.support.finite_toSet).subset ?_
  intro V hV
  simp only [Set.mem_ofPred_eq] at hV
  by_contra hn
  rw [Set.mem_union, not_or] at hn
  have hfV : ¬ V.1.valuation f < 1 := hn.1
  have hKV : K V = 0 := by
    have := hn.2
    rwa [Finset.mem_coe, Finsupp.mem_support_iff, not_not] at this
  have hE : ¬ FormIn (-K - Finsupp.single V 1) ω0 := by
    intro hE
    have h2 : (-K) V ≤ (-K - Finsupp.single V 1 : HDiv k F) V := (hK _).1 hE V
    simp at h2
  unfold FormIn at hE
  push Not at hE
  obtain ⟨V', t, ht, hall⟩ := hE
  have hVV : V' = V := by
    by_contra hne
    obtain ⟨h0, e0, b0⟩ := hK0 V' t ht
    have h3 := hall h0 e0
    have hEV : (-K - Finsupp.single V 1 : HDiv k F) V' = (-K) V' := by
      simp [hne]
    rw [hEV] at h3
    exact absurd b0 (not_le.2 h3)
  subst hVV
  obtain ⟨h1, e1, b1⟩ := hV t ht
  obtain ⟨h0, e0, -⟩ := hK0 V' t ht
  have hlt := hall h0 e0
  have hEV : -((-K - Finsupp.single V' 1 : HDiv k F) V') = 1 := by simp [hKV]
  rw [hEV, zpow_one] at hlt
  have hh0 : ¬ V'.1.valuation h0 < 1 := fun hl => absurd (ht.2 _ hl) (not_le.2 hlt)
  have hdt : dd (k := k) t ≠ 0 := by
    intro hz
    apply hω0
    rw [e0, hz, smul_zero]
  have he : h1 = f * h0 := by
    have hz : (h1 - f * h0) • dd (k := k) t = 0 := by
      rw [sub_smul, ← e1, mul_smul, ← e0, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 hz).resolve_right hdt)
  rw [he, map_mul] at b1
  exact absurd b1 (not_lt.2 (one_le_mul (not_lt.1 hfV) (not_lt.1 hh0)))

end O
end PadicSections
