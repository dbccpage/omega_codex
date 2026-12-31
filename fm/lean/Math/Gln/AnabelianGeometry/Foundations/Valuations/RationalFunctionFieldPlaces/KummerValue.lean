import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.ChebotarevPoints
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.SpecializedRoots

noncomputable section

namespace PadicSections
namespace G
namespace KummerValuationApprox

open Polynomial HE LineArithmeticStep ConstantResidueUnique PolynomialResidueEval ResidueMapToConstants PlaceOverAlgebraicPoint

variable (p : ℕ) [Fact p.Prime]

theorem map_mem_kF (σ : RatFuncZModGaloisGroup p) {z : RatFuncZModClosure p} (hz : z ∈ kF p) : σ z ∈ kF p := by
  obtain ⟨n, hn, h⟩ := hz
  exact ⟨n, hn, by rw [← map_pow, h]⟩

theorem eq_of_close (W : ValuationSubring (RatFuncZModClosure p)) {c c' : RatFuncZModClosure p} (hc : c ∈ kF p)
    (hc' : c' ∈ kF p) (h : W.valuation (c - c') < 1) : c = c' := by
  by_contra hne
  rw [valuation_eq_one_of_mem_kF p W ((kF p).sub_mem hc hc') (sub_ne_zero.mpr hne)] at h
  exact lt_irrefl _ h

theorem close_trans (W : ValuationSubring (RatFuncZModClosure p)) {x y z : RatFuncZModClosure p} (h1 : W.valuation (x - y) < 1)
    (h2 : W.valuation (y - z) < 1) : W.valuation (x - z) < 1 := by
  have : x - z = (x - y) + (y - z) := by ring
  rw [this]; exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h1 h2)

theorem close_mul (W : ValuationSubring (RatFuncZModClosure p)) {x c y d : RatFuncZModClosure p} (hx : x ∈ W) (hd : d ∈ W)
    (h1 : W.valuation (x - c) < 1) (h2 : W.valuation (y - d) < 1) :
    W.valuation (x * y - c * d) < 1 := by
  have : x * y - c * d = x * (y - d) + d * (x - c) := by ring
  rw [this]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_) <;> rw [map_mul]
  · exact lt_of_le_of_lt (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).mpr hx)) h2
  · exact lt_of_le_of_lt (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).mpr hd)) h1

theorem val_one_of_close (W : ValuationSubring (RatFuncZModClosure p)) {x c : RatFuncZModClosure p} (hc : c ∈ kF p) (h0 : c ≠ 0)
    (h : W.valuation (x - c) < 1) : W.valuation x = 1 := by
  have hc1 := valuation_eq_one_of_mem_kF p W hc h0
  have : x = c + (x - c) := by ring
  rw [this, Valuation.map_add_eq_of_lt_left _ (by rw [hc1]; exact h), hc1]

theorem close_inv (W : ValuationSubring (RatFuncZModClosure p)) {x c : RatFuncZModClosure p} (hc : c ∈ kF p) (h0 : c ≠ 0)
    (h : W.valuation (x - c) < 1) : W.valuation (x⁻¹ - c⁻¹) < 1 := by
  have hx1 := val_one_of_close p W hc h0 h
  have hx0 : x ≠ 0 := by intro hx; rw [hx, map_zero] at hx1; exact zero_ne_one hx1
  have : x⁻¹ - c⁻¹ = (c - x) / (x * c) := by field_simp
  rw [this, map_div₀, map_mul, hx1, valuation_eq_one_of_mem_kF p W hc h0, mul_one, div_one, ← neg_sub,
    Valuation.map_neg]
  exact h

theorem close_pow_frob (W : ValuationSubring (RatFuncZModClosure p)) {x c : RatFuncZModClosure p} (h : W.valuation (x - c) < 1)
    (n : ℕ) : W.valuation (x ^ (p ^ n) - c ^ (p ^ n)) < 1 := by
  rw [← sub_pow_char_pow, map_pow]
  exact pow_lt_one₀ zero_le' h (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

theorem frob_const (W : ValuationSubring (RatFuncZModClosure p)) (σ : RatFuncZModGaloisGroup p) (m : ℕ)
    (L : IntermediateField (RatFunc (ZMod p)) (RatFuncZModClosure p))
    (hW : ∀ z : L, (z : RatFuncZModClosure p) ∈ W → W.valuation (σ z - (z : RatFuncZModClosure p) ^ (p ^ m)) < 1)
    {z : RatFuncZModClosure p} (hzL : z ∈ L) (hzk : z ∈ kF p) : σ z = z ^ (p ^ m) :=
  eq_of_close p W (map_mem_kF p σ hzk) ((kF p).pow_mem hzk _) (hW ⟨z, hzL⟩ (mem_valuationSubring_of_mem_kF p W hzk))

theorem roots_in (W : ValuationSubring (RatFuncZModClosure p)) {a : RatFuncZModClosure p} (hak : a ∈ kF p)
    (hα : W.valuation (cX p - a) < 1) (σ : RatFuncZModGaloisGroup p) {m : ℕ} (hO : ChebotarevFiniteFieldSplit.Orb p m a)
    (L : IntermediateField (RatFunc (ZMod p)) (RatFuncZModClosure p))
    (hW : ∀ z : L, (z : RatFuncZModClosure p) ∈ W → W.valuation (σ z - (z : RatFuncZModClosure p) ^ (p ^ m)) < 1)
    (F : Polynomial (Polynomial (ZMod p))) (hFm : F.Monic) (R : Multiset (RatFuncZModClosure p))
    (hF : F.map (aX p) = (R.map fun a => X - C a).prod) (hRL : ∀ ρ ∈ R, ρ ∈ L)
    (hfix : ∀ ρ ∈ R, σ ρ = ρ) : FixedOfSplitRoots.RootsIn p F a := by
  intro t htk ht0
  have htW : t ∈ W := mem_valuationSubring_of_mem_kF p W htk
  have hroot : ∀ ρ ∈ R, (F.map (aX p)).eval ρ = 0 := by
    intro ρ hρ
    rw [hF, Polynomial.eval_multiset_prod]
    exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨_, Multiset.mem_map.mpr ⟨ρ, hρ, rfl⟩,
      by simp⟩)
  have hRW : ∀ ρ ∈ R, ρ ∈ W := fun ρ hρ => root_mem p W hak hα F hFm (hroot ρ hρ)
  have hE : W.valuation ((F.map (aX p)).eval t) < 1 := by
    have e1 : (F.map (aX p)).eval t - (F.map (aeval a : Polynomial (ZMod p) →ₐ[ZMod p] RatFuncZModClosure p).toRingHom).eval t =
        ∑ i ∈ Finset.range (F.natDegree + 1), (aX p (F.coeff i) - aeval a (F.coeff i)) * t ^ i := by
      rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range,
        Polynomial.eval₂_eq_sum_range, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      ring
    rw [ht0, sub_zero] at e1
    rw [e1]
    apply Valuation.map_sum_lt _ one_ne_zero
    intro i _
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).mpr (W.pow_mem htW _)))
      (valuation_aX_sub_aeval_lt_one p W hak hα _)
  rw [hF, Polynomial.eval_multiset_prod, map_multiset_prod] at hE
  have hex : ∃ ρ ∈ R, W.valuation (t - ρ) < 1 := by
    by_contra hne
    push Not at hne
    apply (lt_irrefl (1 : W.ValueGroup))
    convert hE using 1
    symm
    apply Multiset.prod_eq_one
    intro x hx
    simp only [Multiset.map_map, Function.comp_apply] at hx
    obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.mp hx
    simp only [eval_sub, eval_X, eval_C]
    exact le_antisymm ((W.valuation_le_one_iff _).mpr (W.sub_mem htW (hRW ρ hρ))) (hne ρ hρ)
  obtain ⟨ρ, hρ, hρt⟩ := hex
  have h1 : W.valuation (ρ - ρ ^ (p ^ m)) < 1 := by
    have := hW ⟨ρ, hRL ρ hρ⟩ (hRW ρ hρ)
    simpa [hfix ρ hρ] using this
  have h2 := close_pow_frob p W (show W.valuation (ρ - t) < 1 by
    rw [← neg_sub, Valuation.map_neg]; exact hρt) m
  have h3 : W.valuation (t - t ^ (p ^ m)) < 1 :=
    close_trans p W hρt (close_trans p W h1 h2)
  have ht : t ^ (p ^ m) = t := (eq_of_close p W htk ((kF p).pow_mem htk _) h3).symm
  exact ((FiniteFieldFrobeniusOrbit.pow_eq_self_iff_aeval_and_card_roots_PX p hO).1 t).mp ht

theorem close_pow (W : ValuationSubring (RatFuncZModClosure p)) {x c : RatFuncZModClosure p} (hx : x ∈ W) (hc : c ∈ W)
    (h : W.valuation (x - c) < 1) (n : ℕ) : W.valuation (x ^ n - c ^ n) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact close_mul p W (W.pow_mem hx _) hc ih h

theorem val_eq_one_of_pow (W : ValuationSubring (RatFuncZModClosure p)) {y : RatFuncZModClosure p} {n : ℕ} (hn : n ≠ 0)
    (h : W.valuation y ^ n = 1) : W.valuation y = 1 := by
  rcases lt_trichotomy (W.valuation y) 1 with h1 | h1 | h1
  · exact absurd h (ne_of_lt (pow_lt_one₀ zero_le' h1 hn))
  · exact h1
  · exact absurd h (ne_of_gt (one_lt_pow₀ h1 hn))

theorem kummer_val (W : ValuationSubring (RatFuncZModClosure p)) {a : RatFuncZModClosure p} (hak : a ∈ kF p)
    (hα : W.valuation (cX p - a) < 1) (σ : RatFuncZModGaloisGroup p) {m : ℕ}
    (L : IntermediateField (RatFunc (ZMod p)) (RatFuncZModClosure p))
    (hW : ∀ z : L, (z : RatFuncZModClosure p) ∈ W → W.valuation (σ z - (z : RatFuncZModClosure p) ^ (p ^ m)) < 1)
    {N : ℕ} (hN : N ≠ 0) {y Phv Pha ζ : RatFuncZModClosure p} (hyL : y ∈ L) (hy : y ^ N = Phv)
    (hPha : Pha ∈ kF p) (hPha0 : Pha ≠ 0) (hcl : W.valuation (Phv - Pha) < 1) (hζ : ζ ∈ kF p)
    (hσy : σ y = ζ * y) (hdiv : N ∣ p ^ m - 1) (hm : 1 ≤ p ^ m) :
    Pha ^ ((p ^ m - 1) / N) = ζ := by
  have hPv := val_one_of_close p W hPha hPha0 hcl
  have hyv : W.valuation y = 1 := val_eq_one_of_pow p W hN (by rw [← map_pow, hy, hPv])
  have hyW : y ∈ W := (W.valuation_le_one_iff _).mp hyv.le
  obtain ⟨t, htk, hyt⟩ := residue p W hak hα hyW
  have htW := mem_valuationSubring_of_mem_kF p W htk
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [sub_zero, hyv] at hyt; exact lt_irrefl _ hyt
  have htN : t ^ N = Pha := by
    have h1 := close_pow p W hyW htW hyt N
    rw [hy] at h1
    exact (eq_of_close p W ((kF p).pow_mem htk _) hPha (close_trans p W
      (by rw [← neg_sub, Valuation.map_neg]; exact h1) hcl))
  have hζt : ζ * t = t ^ (p ^ m) := by
    have h1 := hW ⟨y, hyL⟩ hyW
    simp only [hσy] at h1
    have h2 : W.valuation (ζ * t - ζ * y) < 1 := by
      rw [← mul_sub, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).mpr
        (mem_valuationSubring_of_mem_kF p W hζ))) (by rw [← neg_sub, Valuation.map_neg]; exact hyt)
    have h3 := close_pow_frob p W hyt m
    exact eq_of_close p W ((kF p).mul_mem hζ htk) ((kF p).pow_mem htk _)
      (close_trans p W h2 (close_trans p W h1 h3))
  rw [← htN, ← pow_mul, Nat.mul_div_cancel' hdiv]
  have : t ^ (p ^ m - 1) * t = t ^ (p ^ m) := by rw [← pow_succ, Nat.sub_add_cancel hm]
  rw [← hζt] at this
  exact mul_right_cancel₀ ht0 this

end KummerValuationApprox
end G
end PadicSections
