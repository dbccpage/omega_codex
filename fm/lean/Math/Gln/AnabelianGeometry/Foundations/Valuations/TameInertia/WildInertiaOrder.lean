import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.Averaging

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

variable {K : Type} [Field K]

theorem charP_closure_of_charP (p : ℕ) (ka : Type) [Field ka] [CharP ka p] [Algebra ka K] :
    CharP (HE.Cl K) p := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  exact charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p

theorem natCast_ne_zero_and_valuation_eq_one_of_not_dvd (p : ℕ) (hp : p.Prime) [CharP (HE.Cl K) p] (w : ValuationSubring (HE.Cl K))
    (r : ℕ) (hr : ¬ p ∣ r) : (r : HE.Cl K) ≠ 0 ∧ w.valuation (r : HE.Cl K) = 1 := by
  have := Fact.mk hp
  have h0 : (r : HE.Cl K) ≠ 0 := by rwa [Ne, CharP.cast_eq_zero_iff (HE.Cl K) p]
  refine ⟨h0, ?_⟩
  have hz : ((r : ZMod p)) ≠ 0 := by rwa [Ne, CharP.cast_eq_zero_iff (ZMod p) p]
  have hpow : (r : HE.Cl K) ^ (p - 1) = 1 := by
    have := congrArg (ZMod.castHom (dvd_refl p) (HE.Cl K)) (ZMod.pow_card_sub_one_eq_one hz)
    simpa using this
  have hle : w.valuation (r : HE.Cl K) ≤ 1 := (w.valuation_le_one_iff _).2 (natCast_mem w r)
  rcases hle.lt_or_eq with h | h
  · exfalso
    have : w.valuation ((r : HE.Cl K) ^ (p - 1)) < 1 := by
      rw [map_pow]; exact pow_lt_one₀ zero_le h (by have := hp.two_le; omega)
    rw [hpow, map_one] at this; exact lt_irrefl _ this
  · exact h

theorem exists_finite_normal_fixing_mem (N' : Subgroup (HE.GK K)) (hN : IsOpen (N' : Set (HE.GK K))) :
    ∃ E : IntermediateField K (HE.Cl K), FiniteDimensional K E ∧ Normal K E ∧
      ∀ g : HE.GK K, (∀ y ∈ E, g y = y) → g ∈ N' := by
  obtain ⟨E, h1, h2, h3⟩ :=
    (krullTopology_mem_nhds_one_iff_of_normal K (HE.Cl K) _).1 (hN.mem_nhds N'.one_mem)
  refine ⟨E, h1, h2, fun g hg => h3 ?_⟩
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]; exact hg

theorem galois_apply_mem_of_normal (E : IntermediateField K (HE.Cl K)) [Normal K E] (g : HE.GK K)
    (y : HE.Cl K) (hy : y ∈ E) : g y ∈ E := by
  have := AlgEquiv.restrictNormal_commutes g E ⟨y, hy⟩
  rw [← show algebraMap E (HE.Cl K) ⟨y, hy⟩ = y from rfl, ← this]
  exact (g.restrictNormal E ⟨y, hy⟩).2

theorem exists_pow_fixes_finite_extension (E : IntermediateField K (HE.Cl K)) [FiniteDimensional K E]
    (a : HE.GK K) : ∃ N, 1 ≤ N ∧ ∀ y ∈ E, (a ^ N) y = y := by
  let b := Module.finBasis K E
  choose M hM1 hM using fun i => exists_galois_pow_apply_eq_self₃ a ((b i : E) : HE.Cl K)
  refine ⟨∏ i, M i, Nat.succ_le_of_lt (Finset.prod_pos fun i _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (hM1 i)), ?_⟩
  have hpow : ∀ (g : HE.GK K) (y : HE.Cl K), g y = y → ∀ c : ℕ, (g ^ c) y = y := by
    intro g y hgy c; induction c with
    | zero => simp
    | succ c ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hgy]
  have hb : ∀ i, (a ^ ∏ j, M j) ((b i : E) : HE.Cl K) = b i := by
    intro i
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem M (Finset.mem_univ i)
    rw [hc, pow_mul]; exact hpow _ _ (hM i) c
  intro y hy
  have hs := b.sum_repr ⟨y, hy⟩
  have hy' : y = ∑ i, (b.repr ⟨y, hy⟩ i) • ((b i : E) : HE.Cl K) := by
    have := congrArg (fun e : E => (e : HE.Cl K)) hs
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at this
    exact this.symm
  rw [hy', map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, hb i]

theorem key_mem_of_pow_mem_of_wild_inertia (p : ℕ) (hp : p.Prime) [CharP (HE.Cl K) p] (N' : Subgroup (HE.GK K))
    (E : IntermediateField K (HE.Cl K)) [FiniteDimensional K E] [Normal K E]
    (hEN : ∀ g : HE.GK K, (∀ y ∈ E, g y = y) → g ∈ N')
    (w : ValuationSubring (HE.Cl K)) (a : HE.GK K)
    (hW : ∀ y ∈ E, y ≠ 0 → w.valuation (a y - y) < w.valuation y) (n : ℕ) (hn : ¬ p ∣ n)
    (han : a ^ n ∈ N') : a ∈ N' := by
  obtain ⟨N, hN1, hN⟩ := exists_pow_fixes_finite_extension E a
  obtain ⟨e, r, hr, hNe⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : N ≠ 0) p hp.one_lt.ne'
  have hEs : ∀ (g : HE.GK K), ∀ y ∈ (E : Set (HE.Cl K)), g y ∈ (E : Set (HE.Cl K)) :=
    fun g y hy => galois_apply_mem_of_normal E g y hy
  have hWh := wild_condition_pow w a E (hEs a) hW (p ^ e)
  obtain ⟨hr0, hrv⟩ := natCast_ne_zero_and_valuation_eq_one_of_not_dvd p hp w r hr
  have hfix : ∀ y ∈ E, (a ^ p ^ e) y = y := by
    intro y hy
    refine apply_eq_self_of_pow_apply_eq_self w (a ^ p ^ e) E (hEs _) (fun y hy y' hy' => E.sub_mem hy hy')
      (fun c y hy => E.mul_mem (natCast_mem E c) hy) (fun s f hf => E.sum_mem hf) hWh r hrv hr0
      y hy ?_
    rw [← pow_mul, ← hNe]; exact hN y hy
  have h1 : a ^ p ^ e ∈ N' := hEN _ hfix
  have hcop : Nat.gcd (p ^ e) n = 1 :=
    Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).2 hn)
  have hg := Nat.gcd_eq_gcd_ab (p ^ e) n
  rw [hcop, Nat.cast_one] at hg
  have : a = (a ^ p ^ e) ^ (Nat.gcdA (p ^ e) n) * (a ^ n) ^ (Nat.gcdB (p ^ e) n) := by
    rw [← zpow_natCast a (p ^ e), ← zpow_natCast a n, ← zpow_mul, ← zpow_mul, ← zpow_add, ← hg,
      zpow_one]
  rw [this]; exact N'.mul_mem (N'.zpow_mem h1 _) (N'.zpow_mem han _)

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
