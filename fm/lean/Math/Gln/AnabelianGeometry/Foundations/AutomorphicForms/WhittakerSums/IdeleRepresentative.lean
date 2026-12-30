import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.WeylElement
import Gln.AnabelianGeometry.Foundations.Curves.RepartitionDuality.Membership

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem valuation_eq_of_isUnif₁₅ {V : B.HPlace ka K} {t s : K} (ht : B.IsUnif V t) (hs : B.IsUnif V s) :
    V.1.valuation t = V.1.valuation s :=
  le_antisymm (hs.2 t ht.1) (ht.2 s hs.1)

open Classical in
theorem exists_idele_congr_mod_adeleSpace (d : AD l ka K) (hpi : ∀ V, B.IsUnif V (d.pi V : K)) (hb : FunctionFieldBasicProperties ka K)
    (D : B.HDiv ka K) (ξ : B.HPlace ka K → K) (hξ : ξ ∈ PadicSections.K.RepartitionSpace ka K) :
    ∃ (x : Ide ka K) (Dx : B.HDiv ka K),
      IsIdDiv x Dx ∧ 0 ≤ -Dx - D ∧ ξ - ideleComponentFamily x ∈ PadicSections.K.RrA D := by
  obtain ⟨D0, hD0⟩ := (mem_holds ka K hb).2.2 ξ hξ
  let big : B.HPlace ka K → Prop := fun V =>
    V.1.valuation (d.pi V : K) ^ (-(D V)) < V.1.valuation (ξ V)
  have hbig0 : ∀ V, big V → ξ V ≠ 0 := fun V h h0 => by
    simp only [big, h0, map_zero] at h
    exact not_lt_zero' h
  let xf : B.HPlace ka K → Kˣ := fun V =>
    if h : big V then Units.mk0 (ξ V) (hbig0 V h) else (d.pi V) ^ (-(D V))
  have hxf : xf ∈ Ide ka K := by
    show {V : B.HPlace ka K | V.1.valuation (xf V : K) ≠ 1}.Finite
    refine (D.support.finite_toSet.union D0.support.finite_toSet).subset ?_
    intro V hV
    by_contra hn
    simp only [Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff, not_or, not_not] at hn
    apply hV
    have hbV : ¬ big V := by
      intro hB
      simp only [big, hn.1, neg_zero, zpow_zero] at hB
      have h2 := hD0 V _ (hpi V)
      rw [hn.2, neg_zero, zpow_zero] at h2
      exact absurd hB (not_lt.2 h2)
    simp only [xf, dif_neg hbV, hn.1, neg_zero, zpow_zero, Units.val_one, map_one]
  let x : Ide ka K := ⟨xf, hxf⟩
  obtain ⟨Dx, hDx⟩ := hb.2.2.2.2.2.2.2.2 x
  have hπ0 : ∀ V : B.HPlace ka K, 0 < V.1.valuation (d.pi V : K) := fun V =>
    zero_lt_iff.2 (B.Voc_unif_ne_zero V (hpi V))
  refine ⟨x, Dx, hDx, fun V => ?_, fun V t ht => ?_⟩
  · have hv := hDx V _ (hpi V)
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_sub, Finsupp.coe_neg, Pi.sub_apply,
      Pi.neg_apply]
    by_cases hB : big V
    · have e : ((x : B.HPlace ka K → Kˣ) V : K) = ξ V := by
        simp only [x, xf, dif_pos hB, Units.val_mk0]
      rw [e] at hv
      have hB' := hB
      simp only [big, hv] at hB'
      have := (zpow_lt_zpow_iff_right_of_lt_one₀ (hπ0 V) (hpi V).1).1 hB'
      omega
    · have e : ((x : B.HPlace ka K → Kˣ) V : K) = (d.pi V : K) ^ (-(D V)) := by
        simp only [x, xf, dif_neg hB, Units.val_zpow_eq_zpow_val]
      rw [e, map_zpow₀] at hv
      have := zpow_right_injective₀ (hπ0 V) (ne_of_lt (hpi V).1) hv
      omega
  · have htπ := valuation_eq_of_isUnif₁₅ ht (hpi V)
    rw [htπ]
    show V.1.valuation (ξ V - ((x : B.HPlace ka K → Kˣ) V : K)) ≤ _
    by_cases hB : big V
    · have e : ((x : B.HPlace ka K → Kˣ) V : K) = ξ V := by
        simp only [x, xf, dif_pos hB, Units.val_mk0]
      rw [e, sub_self, map_zero]
      exact zero_le'
    · have e : ((x : B.HPlace ka K → Kˣ) V : K) = (d.pi V : K) ^ (-(D V)) := by
        simp only [x, xf, dif_neg hB, Units.val_zpow_eq_zpow_val]
      rw [e]
      refine (Valuation.map_sub _ _ _).trans (max_le (not_lt.1 hB) ?_)
      rw [map_zpow₀]

theorem ideleRepresentative_a1aL_holds : WeylRelationForWhittakerData := by
  intro l _ ka K _ _ _ d hok
  have hpi := hok.2.2.2.2.2.2.2.2.1
  have hb := hok.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨fun D Dx x hx hM => rel_swap_idele_inv d hpi D Dx x hx hM,
    fun D ξ hξ => exists_idele_congr_mod_adeleSpace d hpi hb D ξ hξ⟩

end FunctionFieldLFunctionRoots
end G
end PadicSections
