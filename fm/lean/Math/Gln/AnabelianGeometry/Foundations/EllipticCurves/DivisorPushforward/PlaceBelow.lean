import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DivisorPushforward.SumOverDivisor
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
namespace LtL_E2_C
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem aeval_mem (W : HPlace K L) {g : L} (hg : g ∈ W.1) (r : K[X]) : aeval g r ∈ W.1 := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact W.1.mul_mem _ _ (W.2.1 _) (W.1.pow_mem hg _)

theorem unit_val (W : HPlace K L) {g : L} (hg : W.1.valuation g < 1) (q : K[X]) (hq : q.coeff 0 ≠ 0) :
    W.1.valuation (aeval g q) = 1 := by
  have hgm : g ∈ W.1 := (W.1.valuation_le_one_iff _).1 hg.le
  have e : aeval g q = g * aeval g (divX q) + algebraMap K L (q.coeff 0) := by
    have := congrArg (aeval g) (X_mul_divX_add q)
    simp only [map_add, map_mul, aeval_X, aeval_C] at this
    exact this.symm
  rw [e, Valuation.map_add_eq_of_lt_right]
  · exact LtL_E2_A.cst_one W hq
  · rw [LtL_E2_A.cst_one W hq, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((W.1.valuation_le_one_iff _).2 (aeval_mem W hgm _))) hg

theorem pol_val (W : HPlace K L) {g : L} (hg : W.1.valuation g < 1) (p : K[X]) (hp : p ≠ 0) :
    W.1.valuation (aeval g p) = W.1.valuation g ^ p.rootMultiplicity 0 := by
  obtain ⟨q, hpq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  simp only [map_zero, sub_zero] at hpq hnd
  rw [X_dvd_iff] at hnd
  conv_lhs => rw [hpq]
  rw [map_mul, map_pow, aeval_X, map_mul, map_pow, unit_val W hg q hnd, mul_one]

theorem frac_val {g : L} (hg0 : g ≠ 0) {f : L} (hf : f ∈ IntermediateField.adjoin K {g}) (hf0 : f ≠ 0) :
    ∃ k : ℤ, ∀ W : HPlace K L, W.1.valuation g < 1 → W.1.valuation f = W.1.valuation g ^ k := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K _).1 hf
  have hr : r ≠ 0 := by rintro rfl; simp at hf0
  have hs : s ≠ 0 := by rintro rfl; simp at hf0
  refine ⟨(r.rootMultiplicity 0 : ℤ) - s.rootMultiplicity 0, fun W hW => ?_⟩
  have hv0 : W.1.valuation g ≠ 0 := by simpa using hg0
  rw [map_div₀, pol_val W hW r hr, pol_val W hW s hs, zpow_sub₀ hv0, zpow_natCast, zpow_natCast]

end LtL_E2_C
end PadicSections.G.LocalCurveModels

namespace PadicSections.G.LocalCurveModels
open PadicSections.B
namespace LtL_E2_C
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem lt_one_iff {M : Type} [Field M] (A : ValuationSubring M) {x : M} (hx : x ≠ 0) : A.valuation x < 1 ↔ x⁻¹ ∉ A := by
  have h0 : 0 < A.valuation x := zero_lt_iff.2 (by simpa using hx)
  rw [← A.valuation_le_one_iff, map_inv₀, inv_le_one₀ h0, not_le]

theorem le_iff {M : Type} [Field M] (A : ValuationSubring M) (x : M) {y : M} (hy : y ≠ 0) :
    A.valuation x ≤ A.valuation y ↔ x / y ∈ A := by
  have h0 : 0 < A.valuation y := zero_lt_iff.2 (by simpa using hy)
  rw [← A.valuation_le_one_iff, map_div₀, div_le_one₀ h0]

variable (F : IntermediateField K L)

theorem tr_lt (W : HPlace K L) (V : HPlace K F) (hV : W.1.comap F.val.toRingHom = V.1) {x : F} (hx : x ≠ 0) :
    V.1.valuation x < 1 ↔ W.1.valuation x.1 < 1 := by
  have hx' : x.1 ≠ 0 := by simpa using hx
  rw [lt_one_iff V.1 hx, lt_one_iff W.1 hx', ← hV, ValuationSubring.mem_comap]
  rfl

theorem tr_le (W : HPlace K L) (V : HPlace K F) (hV : W.1.comap F.val.toRingHom = V.1) (x : F) {y : F} (hy : y ≠ 0) :
    V.1.valuation x ≤ V.1.valuation y ↔ W.1.valuation x.1 ≤ W.1.valuation y.1 := by
  have hy' : y.1 ≠ 0 := by simpa using hy
  rw [le_iff V.1 x hy, le_iff W.1 x.1 hy', ← hV, ValuationSubring.mem_comap]
  rfl

variable {g : L} (hg0 : g ≠ 0) (hgF : F ≤ IntermediateField.adjoin K {g})
include hg0 hgF

theorem mem_iff (W W' : HPlace K L) (hW : W.1.valuation g < 1) (hW' : W'.1.valuation g < 1) (f : L) (hf : f ∈ F) :
    f ∈ W.1 ↔ f ∈ W'.1 := by
  by_cases hf0 : f = 0
  · subst hf0; simp only [zero_mem]
  obtain ⟨k, hk⟩ := frac_val hg0 (hgF hf) hf0
  have p1 : 0 < W.1.valuation g := zero_lt_iff.2 (by simpa using hg0)
  have p2 : 0 < W'.1.valuation g := zero_lt_iff.2 (by simpa using hg0)
  rw [← W.1.valuation_le_one_iff, ← W'.1.valuation_le_one_iff, hk W hW, hk W' hW',
    zpow_le_one_iff_right_of_lt_one₀ p1 hW, zpow_le_one_iff_right_of_lt_one₀ p2 hW']

theorem comap_eq (W W' : HPlace K L) (hW : W.1.valuation g < 1) (hW' : W'.1.valuation g < 1) :
    W.1.comap F.val.toRingHom = W'.1.comap F.val.toRingHom := by
  ext f
  simp only [ValuationSubring.mem_comap]
  exact mem_iff F hg0 hgF W W' hW hW' f.1 f.2

def plF (W : HPlace K L) (hW : W.1.valuation g < 1) (hg : g ∈ F) : HPlace K F :=
  ⟨W.1.comap F.val.toRingHom, fun c => by
      rw [ValuationSubring.mem_comap]; exact W.2.1 c, fun htop => by
      have hmem : (⟨g, hg⟩ : F)⁻¹ ∈ W.1.comap F.val.toRingHom := by rw [htop]; trivial
      rw [ValuationSubring.mem_comap] at hmem
      exact (lt_one_iff W.1 hg0).1 hW (by simpa using hmem)⟩


theorem unif_tr (W : HPlace K L) (hW : W.1.valuation g < 1) (hg : g ∈ F) (V : HPlace K F)
    (hV : W.1.comap F.val.toRingHom = V.1) (t : F) (ht : IsUnif V t) : W.1.valuation t.1 = W.1.valuation g := by
  have hg' : (⟨g, hg⟩ : F) ≠ 0 := by intro h; apply hg0; simpa using congrArg Subtype.val h
  have hgV : V.1.valuation ⟨g, hg⟩ < 1 := (tr_lt F W V hV hg').2 hW
  have ht0 : t ≠ 0 := by
    rintro rfl
    have := ht.2 _ hgV
    simp only [map_zero, le_zero_iff, Valuation.zero_iff] at this
    exact hg' this
  have ht0' : t.1 ≠ 0 := by simpa using ht0
  obtain ⟨k, hk⟩ := frac_val hg0 (hgF t.2) ht0'
  have p1 : 0 < W.1.valuation g := zero_lt_iff.2 (by simpa using hg0)
  have hlt : W.1.valuation t.1 < 1 := (tr_lt F W V hV ht0).1 ht.1
  have hle : W.1.valuation g ≤ W.1.valuation t.1 := (tr_le F W V hV ⟨g, hg⟩ ht0).1 (ht.2 _ hgV)
  rw [hk W hW] at hlt hle ⊢
  rw [zpow_lt_one_iff_right_of_lt_one₀ p1 hW] at hlt
  have hle' : W.1.valuation g ^ (1 : ℤ) ≤ W.1.valuation g ^ k := by rwa [zpow_one]
  rw [zpow_le_zpow_iff_right_of_lt_one₀ p1 hW] at hle'
  have : k = 1 := by omega
  rw [this, zpow_one]

end LtL_E2_C
end PadicSections.G.LocalCurveModels
