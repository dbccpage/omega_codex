import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerLocalStatements
import Gln.AnabelianGeometry.Foundations.Curves.PrimeDegreeFunction.PlacesAndDivisors
import Gln.AnabelianGeometry.Foundations.Curves.PrimeDegreeFunction.CyclicCoverAutomorphism

namespace PadicSections
namespace G

open B

section Fix
variable {k F : Type} [Field k] [Field F] [Algebra k F] {n : ℕ} {f : F} (C : KummerCover k F n f)

theorem mem_iff_aut_mem_of_unique_place_over (ta : C.E ≃ₐ[F] C.E) (V : HPlace k F) (W : HPlace k C.E)
    (hW : FunctionFieldPlaceLiesOver W V) (hu : ∀ W' : HPlace k C.E, FunctionFieldPlaceLiesOver W' V → W' = W) (x : C.E) :
    x ∈ W.1 ↔ ta x ∈ W.1 := by
  have hne : W.1.comap (ta : C.E →+* C.E) ≠ ⊤ := by
    intro h
    apply W.2.2
    ext x
    simp only [ValuationSubring.mem_top, iff_true]
    have : ta.symm x ∈ W.1.comap (ta : C.E →+* C.E) := by rw [h]; trivial
    rw [ValuationSubring.mem_comap] at this
    simpa using this
  let W' : HPlace k C.E := ⟨W.1.comap (ta : C.E →+* C.E), fun c => by
    rw [ValuationSubring.mem_comap]
    change ta (algebraMap k C.E c) ∈ W.1
    rw [cyclicCover_aut_const C ta c]; exact W.2.1 c, hne⟩
  have hW' : FunctionFieldPlaceLiesOver W' V := by
    unfold FunctionFieldPlaceLiesOver at hW ⊢
    rw [← hW]
    ext a
    simp only [ValuationSubring.mem_comap, W']
    change ta (algebraMap F C.E a) ∈ W.1 ↔ _
    rw [ta.commutes]
  have h := hu W' hW'
  have h2 : W.1.comap (ta : C.E →+* C.E) = W.1 := congrArg Subtype.val h
  constructor
  · intro hx
    have : x ∈ W.1.comap (ta : C.E →+* C.E) := by rw [h2]; exact hx
    exact ValuationSubring.mem_comap.1 this
  · intro hx
    have : x ∈ W.1.comap (ta : C.E →+* C.E) := ValuationSubring.mem_comap.2 hx
    rwa [h2] at this

theorem valuation_lt_one_iff_aut_of_unique_place_over (ta : C.E ≃ₐ[F] C.E) (V : HPlace k F) (W : HPlace k C.E)
    (hW : FunctionFieldPlaceLiesOver W V) (hu : ∀ W' : HPlace k C.E, FunctionFieldPlaceLiesOver W' V → W' = W) (x : C.E) :
    W.1.valuation x < 1 ↔ W.1.valuation (ta x) < 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx' : ta x ≠ 0 := (map_ne_zero ta).2 hx
  rw [valuation_lt_one_iff_inv_notMem₁₀ _ hx, valuation_lt_one_iff_inv_notMem₁₀ _ hx', ← map_inv₀, ← mem_iff_aut_mem_of_unique_place_over C ta V W hW hu]

end Fix

section Tr
variable {k F E : Type} [Field k] [Field F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]

theorem valuation_algebraMap_eq_one_iff₂ {V : HPlace k F} {W : HPlace k E}
    (hmem : ∀ a : F, algebraMap F E a ∈ W.1 ↔ a ∈ V.1) {a : F} (ha : a ≠ 0) :
    W.1.valuation (algebraMap F E a) = 1 ↔ V.1.valuation a = 1 := by
  have ha' : algebraMap F E a ≠ 0 := (map_ne_zero _).2 ha
  rw [valuation_eq_one_iff_mem_and_inv_mem₁₉ _ ha', valuation_eq_one_iff_mem_and_inv_mem₁₉ _ ha, ← map_inv₀, hmem, hmem]

theorem valuation_eq_pow_of_algebraMap_eq_pow {V : HPlace k F} {W : HPlace k E}
    (hmem : ∀ a : F, algebraMap F E a ∈ W.1 ↔ a ∈ V.1) {t x : F} {s z : E} (n : ℕ) (e : ℤ)
    (ht0 : t ≠ 0) (hx0 : x ≠ 0)
    (hts : W.1.valuation (algebraMap F E t) = W.1.valuation s ^ n)
    (hz : W.1.valuation z = W.1.valuation s ^ e) (hxz : algebraMap F E x = z ^ n) :
    V.1.valuation x = V.1.valuation t ^ e := by
  have hte : t ^ e ≠ 0 := zpow_ne_zero _ ht0
  rw [← map_zpow₀, valuation_eq_iff_valuation_mul_inv_eq_one _ hte, ← valuation_algebraMap_eq_one_iff₂ hmem (mul_ne_zero hx0 (inv_ne_zero hte)),
    map_mul, map_inv₀, map_zpow₀, Valuation.map_mul, map_inv₀, map_zpow₀, hxz, map_pow, hz, hts,
    ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, show (n : ℤ) * e = e * n by ring]
  have h0 : W.1.valuation s ^ (e * n) ≠ 0 := by
    intro h
    have : W.1.valuation (algebraMap F E x) = 0 := by
      rw [hxz, map_pow, hz, ← zpow_natCast, ← zpow_mul, h]
    exact ((map_ne_zero _).2 hx0) ((Valuation.zero_iff _).1 this)
  exact mul_inv_cancel₀ h0

end Tr

end G
end PadicSections
