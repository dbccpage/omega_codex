import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusElements.InertiaMultiple
import Gln.AnabelianGeometry.Foundations.Valuations.ConjugacyOfPlaces.IntegralValuePower

noncomputable section
namespace PadicSections.G.InertiaGroupOfValuation
open HE IsLocalRing
variable {K : Type} [Field K] {s : ValuationSubring (Cl K)} {l : ℕ}

theorem res_iff (x y : s) : residue s x = residue s y ↔ s.valuation ((x : Cl K) - y) < 1 := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, s.valuation_lt_one_iff]; rfl

theorem res_nat {N : ℕ} (hN : s.valuation (N : Cl K) = 1) : (N : ResidueField s) ≠ 0 := fun h => by
  rw [← map_natCast (residue s), ← map_zero (residue s), res_iff] at h
  simp [hN] at h

theorem root_val {z : Cl K} {N : ℕ} (hN : N ≠ 0) (h : z ^ N = 1) : s.valuation z = 1 :=
  (pow_eq_one_iff_of_nonneg zero_le hN).1 (by rw [← map_pow, h, map_one])

theorem root_eq {z z' : Cl K} {N : ℕ} (hN : s.valuation (N : Cl K) = 1) (h : z ^ N = 1) (h' : z' ^ N = 1)
    (hv : s.valuation (z - z') < 1) : z = z' := by
  have hN0 : N ≠ 0 := by rintro rfl; simp at hN
  have v1 := root_val (s := s) hN0 h
  have v2 := root_val (s := s) hN0 h'
  have h0 : z' ≠ 0 := fun h0 => by simp [h0] at v2
  by_contra hne
  let x : s := ⟨z / z', (s.valuation_le_one_iff _).1 (by rw [map_div₀, v1, v2, div_one])⟩
  have hx1 : residue s x = residue s 1 := (res_iff _ _).2 (by
    show s.valuation (z / z' - 1) < 1
    rw [div_sub_one h0, map_div₀, v2, div_one]; exact hv)
  have hx : x ≠ 1 := fun e => hne ((div_eq_one_iff_eq h0).1 (congrArg Subtype.val e))
  have hxN : x ^ N = 1 := Subtype.ext (by show (z / z') ^ N = 1; rw [div_pow, h, h', div_one])
  have h3 := geom_sum_mul x N
  rw [hxN, sub_self] at h3
  have h4 := congrArg (residue s) ((mul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 hx))
  simp only [map_sum, map_pow, hx1, map_one, one_pow, map_zero] at h4
  exact res_nat hN (by simpa using h4)

theorem apply_rootOfUnity_eq_pow {z : Cl K} {N Q : ℕ} {g : GK K} (hN : s.valuation (N : Cl K) = 1) (h : z ^ N = 1)
    (hg : ∀ a ∈ s, s.valuation (g a - a ^ Q) < 1) : g z = z ^ Q := by
  have hN0 : N ≠ 0 := by rintro rfl; simp at hN
  exact root_eq hN (by rw [← map_pow, h, map_one]) (by rw [← pow_mul, mul_comm, pow_mul, h, one_pow])
    (hg z ((s.valuation_le_one_iff _).1 (root_val hN0 h).le))

theorem root_in {z : Cl K} {N : ℕ} {g : GK K} (hN : s.valuation (N : Cl K) = 1) (h : z ^ N = 1)
    (hg : InertAt g s) : g z = z := by
  simpa using apply_rootOfUnity_eq_pow (Q := 1) hN h (by simpa using hg.2)

theorem lt_one {g : GK K} (hg : ∀ a, g a ∈ s ↔ a ∈ s) {x : Cl K} (h : s.valuation (g x) < 1) : s.valuation x < 1 := by
  by_contra hc
  have h0 : x ≠ 0 := fun h0 => hc (by simp [h0])
  have h1 : x⁻¹ ∈ s := (s.valuation_le_one_iff _).1 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ (not_lt.1 hc))
  have h2 := (s.valuation_le_one_iff _).2 ((hg _).2 h1)
  rw [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using h0))] at h2
  exact h2.not_gt h

theorem stab_inv {g : GK K} (hg : ∀ a, g a ∈ s ↔ a ∈ s) (a : Cl K) : g⁻¹ a ∈ s ↔ a ∈ s := by
  rw [← hg, ← AlgEquiv.mul_apply, mul_inv_cancel]; rfl

theorem conj {g a : GK K} (hg : ∀ a, g a ∈ s ↔ a ∈ s) (ha : InertAt a s) : InertAt (g⁻¹ * a * g) s := by
  refine ⟨fun x => ?_, fun x hx => lt_one hg ?_⟩
  · rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, stab_inv hg, ha.1, hg]
  · rw [map_sub, ← AlgEquiv.mul_apply, show g * (g⁻¹ * a * g) = a * g by group]
    exact ha.2 _ ((hg x).2 hx)

def ValuationInertiaSubgroup₂ (s : ValuationSubring (Cl K)) : Subgroup (GK K) where
  carrier := {g | InertAt g s}
  one_mem' := InertiaFrobeniusProduct.one s
  mul_mem' := InertiaFrobeniusProduct.mul
  inv_mem' := InertiaFrobeniusProduct.inv

theorem key (hp : l.Prime) (ρ : ℕ → Cl K) (hρ : ∀ n, ρ n ^ l ^ n = ρ 0)
    (hv : ∀ c : K, c ≠ 0 → ∃ z : ℤ, s.valuation (algebraMap K (Cl K) c) = s.valuation (ρ 0) ^ z) (h0 : ρ 0 ≠ 0)
    {a : GK K} (ha : InertAt a s) (haρ : ∀ n, a (ρ n) = ρ n) {y : Cl K} (hy : y ≠ 0) :
    ∃ m, ¬ l ∣ m ∧ s.valuation ((a y / y) ^ m - 1) < 1 := by
  obtain ⟨N, hN, c, hc, h⟩ := exists_valuation_pow_eq_algebraMap_of_isIntegral (E := K) s hy (Algebra.IsIntegral.isIntegral y)
  obtain ⟨z, hz⟩ := hv c hc
  obtain ⟨n, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : N ≠ 0) l hp.ne_one
  have hn : ρ n ≠ 0 := fun e => h0 (by rw [← hρ n, e, zero_pow (pow_ne_zero _ hp.ne_zero)])
  have hu : s.valuation (y ^ m / ρ n ^ z) = 1 := by
    refine (pow_eq_one_iff_of_nonneg zero_le (pow_ne_zero n hp.ne_zero)).1 ?_
    rw [map_div₀, div_pow, map_pow, ← pow_mul, mul_comm, h, hz, map_zpow₀, ← zpow_natCast, ← zpow_mul, mul_comm,
      zpow_mul, zpow_natCast, ← map_pow, hρ]
    exact div_self (zpow_ne_zero _ (by simpa using h0))
  refine ⟨m, hm, ?_⟩
  have h1 := ha.2 _ ((s.valuation_le_one_iff _).1 hu.le)
  have hz0 := zpow_ne_zero z hn
  have e : a (y ^ m / ρ n ^ z) - y ^ m / ρ n ^ z = ((a y / y) ^ m - 1) * (y ^ m / ρ n ^ z) := by
    rw [map_div₀, map_pow, map_zpow₀, haρ, div_pow]; field_simp
  rwa [e, map_mul, hu, mul_one] at h1

theorem step (hp : l.Prime) (hl : s.valuation (l : Cl K) = 1) {a : GK K} (ha : InertAt a s)
    (hk : ∀ y, y ≠ 0 → ∃ m, ¬ l ∣ m ∧ s.valuation ((a y / y) ^ m - 1) < 1) {x : Cl K} (hx : (a ^ l) x = x) :
    a x = x := by
  by_contra hne
  have hy : a x - x ≠ 0 := sub_ne_zero.2 hne
  have hsum : ∑ i ∈ Finset.range l, (a ^ i) (a x - x) = 0 := by
    have := Finset.sum_range_sub (fun i => (a ^ i) x) l
    simp only [pow_succ, AlgEquiv.mul_apply, hx, pow_zero, AlgEquiv.one_apply, sub_self] at this
    simpa only [map_sub] using this
  have hl' : (a ^ l) (a x - x) = a x - x := by
    rw [map_sub, hx, ← AlgEquiv.mul_apply, ← pow_succ, pow_succ', AlgEquiv.mul_apply, hx]
  generalize a x - x = y at hy hsum hl'
  obtain ⟨m, hm, hb⟩ := hk y hy
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hb1 : s.valuation (a y / y) = 1 := by
    refine (pow_eq_one_iff_of_nonneg zero_le hm0).1 ?_
    have := s.valuation.map_one_add_of_lt hb
    rwa [add_sub_cancel, map_pow] at this
  let B : s := ⟨a y / y, (s.valuation_le_one_iff _).1 hb1.le⟩
  have hay : a y ≠ 0 := by simpa using hy
  have e : ∀ i, (a ^ (i + 1)) y / y = a ((a ^ i) y / y) * (a y / y) := fun i => by
    rw [pow_succ', AlgEquiv.mul_apply, map_div₀]; field_simp
  have hT : ∀ i, (a ^ i) y / y ∈ s := fun i => by
    induction i with
    | zero => simp [hy]
    | succ i ih => rw [e]; exact s.mul_mem _ _ ((ha.1 _).2 ih) B.2
  let T : ℕ → s := fun i => ⟨_, hT i⟩
  have hr : ∀ i, residue s (T i) = residue s B ^ i := fun i => by
    induction i with
    | zero => rw [show T 0 = 1 from Subtype.ext (by simp [T, hy])]; simp
    | succ i ih =>
      rw [show T (i + 1) = ⟨_, (ha.1 _).2 (hT i)⟩ * B from Subtype.ext (e i), map_mul, pow_succ, ← ih]
      congr 1
      exact (res_iff _ _).2 (ha.2 _ (hT i))
  have h1 : residue s B ^ l = 1 := by
    rw [← hr, show T l = 1 from Subtype.ext (by simp [T, hy, hl']), map_one]
  have h2 : residue s B ^ m = 1 := by
    rw [← map_pow, ← map_one (residue s), res_iff]; exact hb
  have h3 : residue s B = 1 := by
    have := pow_gcd_eq_one.2 ⟨h1, h2⟩
    rwa [(hp.coprime_iff_not_dvd.2 hm).gcd_eq_one, pow_one] at this
  have h4 : ∑ i ∈ Finset.range l, T i = 0 := Subtype.ext (by
    rw [AddSubmonoidClass.coe_finsetSum]
    simp only [T]
    rw [← Finset.sum_div, hsum, zero_div]; rfl)
  have h5 := congrArg (residue s) h4
  simp only [map_sum, hr, h3, one_pow, map_zero] at h5
  exact res_nat hl (by simpa using h5)

end PadicSections.G.InertiaGroupOfValuation
