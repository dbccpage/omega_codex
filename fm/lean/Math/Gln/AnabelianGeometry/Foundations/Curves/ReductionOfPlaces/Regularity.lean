import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.Statements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma

noncomputable section

namespace PadicSections
namespace G
namespace K

open PadicSections.K

open B V

section
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem valuation_pos_of_isUnif₄ {V : HPlace K L} {t : L} (ht : IsUnif V t) : 0 < V.1.valuation t :=
  zero_lt_iff.2 (Voc_unif_ne_zero V ht)

theorem inL_mono_of_le {D D' : HDiv K L} (h : D ≤ D') {f : L} (hf : InL D f) :
    InL D' f := by
  intro V t ht
  refine (hf V t ht).trans ?_
  exact zpow_le_zpow_right_of_le_one₀ (valuation_pos_of_isUnif₄ ht) ht.1.le (by linarith [h V])

theorem inL_pow_zsmul {D : HDiv K L} {f : L} (hf : InL D f) (j : ℕ) :
    InL ((j : ℤ) • D) (f ^ j) := by
  intro V t ht
  have e : V.1.valuation t ^ (-(((j : ℤ) • D) V)) = (V.1.valuation t ^ (-(D V))) ^ j := by
    rw [Finsupp.smul_apply, smul_eq_mul, ← zpow_natCast, ← zpow_mul]
    congr 1
    ring
  rw [map_pow, e]
  exact pow_le_pow_left₀ zero_le (hf V t ht) j

end

theorem riemannRochPowerMono_holds : RiemannRochPowerMono := by
  intro K L _ _ _ V m m' j f hmm hf
  rw [CPMove_mem] at hf ⊢
  have h1 : InL (PlaceMultipleDivisor₂ V m') f :=
    inL_mono_of_le (by
      unfold PlaceMultipleDivisor₂
      exact Finsupp.single_mono (by exact_mod_cast hmm)) hf
  have h2 := inL_pow_zsmul h1 j
  have e : ((j : ℤ) • PlaceMultipleDivisor₂ V m') = PlaceMultipleDivisor₂ V (j * m') := by
    unfold PlaceMultipleDivisor₂
    rw [Finsupp.smul_single, smul_eq_mul]
    push_cast
    rfl
  rw [e] at h2
  exact h2

theorem placesDegreeOneOverAlgClosed_holds : PlacesDegreeOneOverAlgClosed := by
  intro K L _ _ _ _ hF W
  exact (CBaseT_base K L hF).2.2.2.2.2.1 W

theorem riemannRochRegularOffPlace_holds : RiemannRochRegularOffPlace := by
  intro K L _ _ _ _ hF V n f hf V' hne
  rw [CPMove_mem] at hf
  obtain ⟨t, ht⟩ := (CBaseT_base K L hF).2.1 V'
  have h := hf V' t ht
  have e : (PlaceMultipleDivisor₂ V n) V' = 0 := by
    unfold PlaceMultipleDivisor₂
    exact Finsupp.single_eq_of_ne hne
  rw [e, neg_zero, zpow_zero] at h
  exact (V'.1.valuation_le_one_iff f).1 h

theorem regularOffPlaceMemRiemannRoch_holds : RegularOffPlaceMemRiemannRoch := by
  intro K L _ _ _ _ hF V f hoff
  by_cases hf0 : f = 0
  · exact ⟨0, hf0 ▸ Submodule.zero_mem _⟩
  obtain ⟨D, hD⟩ := (CBaseT_base K L hF).2.2.1 f hf0
  refine ⟨(-(D V)).toNat, ?_⟩
  rw [CPMove_mem]
  intro V' t ht
  by_cases hV : V' = V
  · subst hV
    rw [hD V' t ht]
    unfold PlaceMultipleDivisor₂
    rw [Finsupp.single_eq_same]
    exact zpow_le_zpow_right_of_le_one₀ (valuation_pos_of_isUnif₄ ht) ht.1.le (by omega)
  · have e : (PlaceMultipleDivisor₂ V (-(D V)).toNat) V' = 0 := by
      unfold PlaceMultipleDivisor₂
      exact Finsupp.single_eq_of_ne hV
    rw [e, neg_zero, zpow_zero]
    exact (V'.1.valuation_le_one_iff f).2 (hoff V' hV)

end K
end G
end PadicSections
