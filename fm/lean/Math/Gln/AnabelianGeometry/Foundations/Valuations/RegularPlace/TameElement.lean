import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.RegularPlace.ValuationProperties
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerDatum.ConstantRoots

noncomputable section

namespace PadicSections
namespace G
namespace NormalisedValuationTameInertia

variable {K : Type} [Field K]

theorem powFix (τ : HE.GK K) {a : HE.Cl K} (h : τ a = a) (k : ℕ) : (τ ^ k) a = a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, AlgEquiv.mul_apply, h, ih]

theorem powMove (τ : HE.GK K) {ze w : HE.Cl K} (hze0 : ze ≠ 0) (hze : τ ze = ze) (n : ℤ)
    (h : τ w = ze ^ n * w) (k : ℕ) : (τ ^ k) w = ze ^ (n * k) * w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_zpow₀, hze, h, ← mul_assoc, ← zpow_add₀ hze0]
    congr 2
    push_cast; ring

theorem notDvd (p N : ℕ) (hp : p.Prime) (hc : Nat.Coprime N p) : ¬ p ∣ N := by
  intro hd
  exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.symm hc) hd)

theorem tame (p : ℕ) (hp : p.Prime) [CharP (HE.Cl K) p] {W : ValuationSubring (HE.Cl K)}
    (hN5 : TameInertiaGeneratorOverConstants p K (HE.Cl K)) (hW : W ≠ ⊤)
    (hT : ∀ s : Finset (HE.Cl K), ∃ t : HE.Cl K, t ∈ adj p s ∧ W.valuation t < 1 ∧
      ∀ x ∈ adj p s, x ≠ 0 → ∃ n : ℤ, W.valuation x = W.valuation t ^ n)
    {s0 : Finset (HE.Cl K)} {t0 : HE.Cl K} (h0 : t0 ∈ adj p s0) (ht0 : W.valuation t0 < 1)
    (ht00 : t0 ≠ 0) (F1 : Finset (HE.Cl K)) (U : Set (HE.GK K)) (hU : IsOpen U)
    (h1 : (1 : HE.GK K) ∈ U) :
    ∃ g ∈ U, (∀ a ∈ HE.kSet (K := K) p, g a = a) ∧ ∃ (M : ℕ) (nf : HE.Cl K → ℤ), 0 < M ∧
      (∀ f ∈ F1, f ≠ 0 → (nf f : ℚ) = M * vS W t0 f) ∧
      ∀ N : ℕ, 0 < N → Nat.Coprime N p → ∃ ze : HE.Cl K, IsPrimitiveRoot ze N ∧
        ∀ f ∈ F1, f ≠ 0 → ∀ w : HE.Cl K, w ^ N = f → g w = ze ^ nf f * w := by
  classical
  obtain ⟨t1, ht1m, ht1l, hd1⟩ := hT (F1 ∪ s0)
  have h0' : t0 ∈ adj p (F1 ∪ s0) := adj_mono p Finset.subset_union_right h0
  obtain ⟨ht10, e, he, hte⟩ := param_ne hd1 ht1l h0' ht00 ht0
  obtain ⟨τ, hτI, hτfix, hτprim⟩ := (hN5 W hW).1 (F1 ∪ s0) t1 ht1m ht1l hd1
  have hN5b := (hN5 W hW).2
  obtain ⟨M0, hM0, hτU⟩ := powIn τ U hU h1
  have hfix : ∀ a ∈ adj p (F1 ∪ s0), τ a = a := hτfix
  refine ⟨τ ^ M0, hτU, fun a ha => powFix τ (hfix a (const_adj p _ ha)) M0, e * M0,
    fun f => if h : f ∈ adj p (F1 ∪ s0) ∧ f ≠ 0 then Classical.choose (hd1 f h.1 h.2) * M0 else 0,
    Nat.mul_pos he hM0, ?_, ?_⟩
  · intro f hf hf0
    have hfm : f ∈ adj p (F1 ∪ s0) := mem_adj p (Finset.mem_union_left _ hf)
    dsimp only
    rw [dif_pos (⟨hfm, hf0⟩ : f ∈ adj p (F1 ∪ s0) ∧ f ≠ 0)]
    have hn := Classical.choose_spec (hd1 f hfm hf0)
    set n := Classical.choose (hd1 f hfm hf0)
    rw [vS, if_neg hf0, normalisedRatValuation_eq ht0 ht00 (m := n) (b := e) he (by
      rw [hn, hte, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm])]
    have he0 : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
    push_cast
    field_simp
  · intro N hN hc
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq t1 hN
    have hnd := notDvd p N hp hc
    have hprim := hτprim N hN hnd y hy
    refine ⟨τ y / y, hprim, fun f hf hf0 w hw => ?_⟩
    have hfm : f ∈ adj p (F1 ∪ s0) := mem_adj p (Finset.mem_union_left _ hf)
    dsimp only
    rw [dif_pos (⟨hfm, hf0⟩ : f ∈ adj p (F1 ∪ s0) ∧ f ≠ 0)]
    have hn := Classical.choose_spec (hd1 f hfm hf0)
    set n := Classical.choose (hd1 f hfm hf0)
    have hy0 : y ≠ 0 := by rintro rfl; rw [zero_pow hN.ne'] at hy; exact ht10 hy.symm
    set ze := τ y / y with hzedef
    have hze0 : ze ≠ 0 := hprim.ne_zero hN.ne'
    have hzek : ze ∈ HE.kSet (K := K) p := exists_pow_pow_eq_self_of_pow_eq_one p N hN (Nat.Coprime.symm hc) ze
      (hprim.pow_eq_one)
    have hzefix : τ ze = ze := hfix ze (const_adj p _ hzek)
    have hτy : τ y = ze * y := by rw [hzedef, div_mul_cancel₀ _ hy0]
    set u := f / t1 ^ n with hu
    have hum : u ∈ adj p (F1 ∪ s0) := div_mem hfm (zpow_mem ht1m n)
    have hWu : W.valuation u = 1 := by
      rw [hu, map_div₀, map_zpow₀, ← hn, div_self ((Valuation.ne_zero_iff _).2 hf0)]
    have hu0 : u ≠ 0 := div_ne_zero hf0 (zpow_ne_zero _ ht10)
    have huW : u ∈ W := (W.valuation_le_one_iff u).1 hWu.le
    have huW' : u⁻¹ ∈ W := (W.valuation_le_one_iff _).1 (by rw [map_inv₀, hWu, inv_one])
    set u' := w / y ^ n with hu'
    have hyn : (y ^ n) ^ N = t1 ^ n := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hy]
    have hu'N : u' ^ N = u := by
      rw [hu', div_pow, hw, hu, hyn]
    have hτu' : τ u' = u' := hN5b τ hτI u huW huW' hu0 (hfix u hum) N hN hnd u' hu'N
    have hwe : w = u' * y ^ n := by rw [hu', div_mul_cancel₀ _ (zpow_ne_zero _ hy0)]
    have hτw : τ w = ze ^ n * w := by
      rw [hwe, map_mul, map_zpow₀, hτu', hτy, mul_zpow]; ring
    rw [powMove τ hze0 hzefix n hτw M0]

end NormalisedValuationTameInertia
end G
end PadicSections
