import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassLevel.Part01
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCovers.PlacesAbove
import Gln.AnabelianGeometry.Foundations.FunctionFields.Places.Discrete

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {κ F : Type} [Field κ] [Field F] [Algebra κ F]

theorem place_uniformizer_ne_zero (x : B.HPlace κ F) {t : F} (ht : B.IsUnif x t) : t ≠ 0 := by
  intro h0
  apply x.2.2
  ext f
  simp only [ValuationSubring.mem_top, iff_true]
  by_contra hf
  have hf0 : f ≠ 0 := fun h => hf (h ▸ x.1.zero_mem)
  have h1 : x.1.valuation f⁻¹ < 1 := by
    rw [valuation_lt_one_iff_mem_and_inv_not_mem₄]
    refine ⟨?_, Or.inr (by rwa [inv_inv])⟩
    rcases x.1.mem_or_inv_mem f with h | h
    · exact absurd h hf
    · exact h
  have h2 := ht.2 _ h1
  rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h2
  exact inv_ne_zero hf0 h2

theorem valuation_unif_pos_and_lt_one (x : B.HPlace κ F) {t : F} (ht : B.IsUnif x t) :
    0 < x.1.valuation t ∧ x.1.valuation t < 1 :=
  ⟨zero_lt_iff.2 (by rw [Ne, Valuation.zero_iff]; exact place_uniformizer_ne_zero x ht), ht.1⟩

theorem valuation_eq_uniformizer_zpow_functionDivisor (hF : B.IsFunField κ F) (x : B.HPlace κ F) {G : F} (hG : G ≠ 0) {t : F}
    (ht : B.IsUnif x t) : x.1.valuation G = x.1.valuation t ^ dvF κ G x :=
  isDivOf_functionDivisor_of_ne_zero hF hG x t ht

theorem principalDivisor_apply_eq_of_valuation_eq (hF : B.IsFunField κ F) (x : B.HPlace κ F) {G g : F} (hG : G ≠ 0) (hg : g ≠ 0)
    (h : x.1.valuation G = x.1.valuation g) : dvF κ G x = dvF κ g x := by
  obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₃ hF x
  have h1 := valuation_unif_pos_and_lt_one x ht
  rw [valuation_eq_uniformizer_zpow_functionDivisor hF x hG ht, valuation_eq_uniformizer_zpow_functionDivisor hF x hg ht] at h
  exact zpow_right_injective₀ h1.1 (ne_of_lt h1.2) h

theorem functionDivisor_nonneg_iff_mem (hF : B.IsFunField κ F) (x : B.HPlace κ F) {G : F} (hG : G ≠ 0) :
    0 ≤ dvF κ G x ↔ G ∈ x.1 := by
  obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₃ hF x
  have h1 := valuation_unif_pos_and_lt_one x ht
  rw [← x.1.valuation_le_one_iff, valuation_eq_uniformizer_zpow_functionDivisor hF x hG ht, ← zpow_zero (x.1.valuation t),
    (zpow_right_strictAnti₀ h1.1 h1.2).le_iff_ge]

theorem functionDivisor_pos_iff_valuation_lt_one (hF : B.IsFunField κ F) (x : B.HPlace κ F) {G : F} (hG : G ≠ 0) :
    0 < dvF κ G x ↔ x.1.valuation G < 1 := by
  obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₃ hF x
  have h1 := valuation_unif_pos_and_lt_one x ht
  rw [valuation_eq_uniformizer_zpow_functionDivisor hF x hG ht]
  conv_rhs => rw [← zpow_zero (x.1.valuation t)]
  rw [(zpow_right_strictAnti₀ h1.1 h1.2).lt_iff_gt]

theorem place_eq_of_forall_mem_imp_mem (hF : B.IsFunField κ F) (A Bp : B.HPlace κ F) (h : ∀ f, f ∈ A.1 → f ∈ Bp.1) :
    A = Bp := by
  rw [← place_mem_iff_iff_eq]
  intro f
  refine ⟨h f, fun hf => ?_⟩
  by_contra hfA
  obtain ⟨⟨t, ht, hn⟩, -⟩ := PadicSections.H.placesDiscreteFiniteDegree_holds κ F hF A
  have htv := valuation_unif_pos_and_lt_one A ht
  have htne : A.1.valuation t ≠ 0 := ne_of_gt htv.1
  have hf0 : f ≠ 0 := fun h0 => hfA (h0 ▸ A.1.zero_mem)
  obtain ⟨n, hnf⟩ := hn f hf0
  have hn0 : n < 0 := by
    by_contra hn0
    push Not at hn0
    apply hfA
    rw [← A.1.valuation_le_one_iff, hnf]
    exact zpow_le_one₀ htv.1 htv.2.le hn0
  apply Bp.2.2
  ext g
  simp only [ValuationSubring.mem_top, iff_true]
  by_cases hg0 : g = 0
  · rw [hg0]; exact Bp.1.zero_mem
  obtain ⟨m, hm⟩ := hn g hg0
  set N := m.natAbs
  have hgA : g * (f ^ N)⁻¹ ∈ A.1 := by
    rw [← A.1.valuation_le_one_iff, map_mul, map_inv₀, map_pow, hm, hnf, ← zpow_natCast,
      ← zpow_mul, ← zpow_neg, ← zpow_add₀ htne]
    apply zpow_le_one₀ htv.1 htv.2.le
    have : (m.natAbs : ℤ) ≥ -m := by omega
    nlinarith
  have hgB := h _ hgA
  have : g = g * (f ^ N)⁻¹ * f ^ N := by
    field_simp
  rw [this]
  exact Bp.1.mul_mem _ _ hgB (Bp.1.pow_mem hf N)

end

section
variable {k L κ F : Type} [Field k] [Field L] [Algebra k L] [Field κ] [Field F] [Algebra k κ]
  [Algebra κ F] [Algebra L F]

theorem placeLift_injective {up : B.HPlace k L → B.HPlace κ F}
    (hup : ∀ y : B.HPlace k L, (up y).1.comap (algebraMap L F) = y.1) : Function.Injective up := by
  intro y y' h
  rw [← place_mem_iff_iff_eq]
  intro f
  rw [← hup y, ← hup y', h]

theorem placeReduction_placeLift (hL : B.IsFunField k L) {w : ValuationSubring κ} {u : ValuationSubring F}
    {rd : u →+* L} {rp : B.HPlace κ F → B.HPlace k L} (hR : IsConstantReduction (k := k) (L := L) w u rd rp)
    {up : B.HPlace k L → B.HPlace κ F}
    (hup : ∀ y : B.HPlace k L, (up y).1.comap (algebraMap L F) = y.1) (y : B.HPlace k L) :
    rp (up y) = y :=
  place_eq_of_forall_mem_imp_mem hL (rp (up y)) y (fun f hf => by
    rw [← hup y, ValuationSubring.mem_comap]
    exact (hR.2.2.2.2.1 (up y) f hf).1)

theorem functionDivisor_uniformizer_eq_one (hL : B.IsFunField k L) (y : B.HPlace k L) {π : L} (hπ : B.IsUnif y π) :
    dvF k π y = 1 := by
  have h1 := valuation_unif_pos_and_lt_one y hπ
  have h2 := valuation_eq_uniformizer_zpow_functionDivisor hL y (place_uniformizer_ne_zero y hπ) hπ
  refine (zpow_right_injective₀ h1.1 (ne_of_lt h1.2) ?_).symm
  simp only
  rw [zpow_one]
  exact h2

theorem constantReduction_divisor_uniformizer (hL : B.IsFunField k L) {w : ValuationSubring κ} {u : ValuationSubring F}
    {rd : u →+* L} {rp : B.HPlace κ F → B.HPlace k L} (hR : IsConstantReduction (k := k) (L := L) w u rd rp)
    {up : B.HPlace k L → B.HPlace κ F}
    (hup : ∀ y : B.HPlace k L, (up y).1.comap (algebraMap L F) = y.1)
    (hdv : ∀ f : L, f ≠ 0 → dvF κ (algebraMap L F f) = Finsupp.mapDomain up (dvF k f))
    (y : B.HPlace k L) {π : L} (hπ : B.IsUnif y π) (x : B.HPlace κ F) (hx : rp x = y) :
    dvF κ (algebraMap L F π) x = if x = up y then 1 else 0 := by
  rw [hdv π (place_uniformizer_ne_zero y hπ)]
  split_ifs with hxu
  · rw [hxu, Finsupp.mapDomain_apply_of_injective (placeLift_injective hup)]
    exact functionDivisor_uniformizer_eq_one hL y hπ
  · by_cases hr : x ∈ Set.range up
    · obtain ⟨y', rfl⟩ := hr
      rw [placeReduction_placeLift hL hR hup y'] at hx
      exact absurd (hx ▸ rfl) hxu
    · exact Finsupp.mapDomain_notin_range _ _ hr

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
