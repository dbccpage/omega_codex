import Mathlib
import Gln.Functoriality.SmallRank.Statements.DiagonalCurves.EntireLFunctions
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.Stickelberger
section
open Finset
open scoped Classical
noncomputable section
namespace DiagonalCurves.JacobiSumHasseDavenport
variable {k : Type} [Field k] [Fintype k]

instance fintypeChar : Fintype (MulChar k ℂ) := Fintype.ofFinite _

def CharsOrderDividing (k : Type) [Field k] [Fintype k] (m : ℕ) : Finset (MulChar k ℂ) := univ.filter (· ^ m = 1)

theorem mem_Cm {m : ℕ} {θ : MulChar k ℂ} : θ ∈ CharsOrderDividing k m ↔ θ ^ m = 1 := by simp [CharsOrderDividing]

theorem G_ne : (Fintype.card k : ℂ) - 1 ≠ 0 := by
  have : (1 : ℝ) < Fintype.card k := by exact_mod_cast Fintype.one_lt_card
  intro h
  have h2 : ((Fintype.card k : ℝ) : ℂ) = 1 := by push_cast; linear_combination h
  have := Complex.ofReal_injective (h2.trans Complex.ofReal_one.symm)
  linarith

theorem orth {g : k} (hg : g ≠ 0) : ∑ θ : MulChar k ℂ, θ g = if g = 1 then (Fintype.card k : ℂ) - 1 else 0 := by
  split_ifs with h1
  · subst h1
    simp only [map_one, sum_const, card_univ, nsmul_eq_mul, mul_one]
    rw [Fintype.card_eq_nat_card, MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity k ℂ, Nat.card_eq_fintype_card,
      Fintype.card_units, Nat.cast_sub Fintype.card_pos]
    simp
  · obtain ⟨θ₀, h0⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity k ℂ h1
    have : ∑ θ : MulChar k ℂ, θ g = θ₀ g * ∑ θ : MulChar k ℂ, θ g := by
      rw [mul_sum]
      exact (Fintype.sum_equiv (Equiv.mulLeft θ₀) (fun θ => θ₀ g * θ g) (fun θ => θ g)
        fun θ => by simp [MulChar.mul_apply]).symm
    have h2 : (1 - θ₀ g) * ∑ θ : MulChar k ℂ, θ g = 0 := by rw [sub_mul, one_mul, ← this, sub_self]
    exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (Ne.symm h0))

theorem count {m : ℕ} (hm : 0 < m) {u : k} (hu : u ≠ 0) :
    ((univ.filter fun x : k => x ^ m = u).card : ℂ) = ∑ θ ∈ CharsOrderDividing k m, θ u := by
  have hG := G_ne (k := k)
  set G : ℂ := (Fintype.card k : ℂ) - 1 with hGd
  have hA : ∑ θ : MulChar k ℂ, ∑ x : k, θ u * θ⁻¹ (x ^ m) = G * (univ.filter fun x : k => x ^ m = u).card := by
    rw [sum_comm]
    have : ∀ x : k, ∑ θ : MulChar k ℂ, θ u * θ⁻¹ (x ^ m) = if x ^ m = u then G else 0 := fun x => by
      by_cases hx : x = 0
      · subst hx
        have : (0 : k) ^ m ≠ u := by rw [zero_pow hm.ne']; exact hu.symm
        simp [zero_pow hm.ne', this, hu.symm, MulChar.map_zero]
      · have hxm : x ^ m ≠ 0 := pow_ne_zero _ hx
        have : ∀ θ : MulChar k ℂ, θ u * θ⁻¹ (x ^ m) = θ (u * (x ^ m)⁻¹) := fun θ => by
          rw [MulChar.inv_apply', map_mul]
        simp_rw [this]
        rw [orth (mul_ne_zero hu (inv_ne_zero hxm))]
        have : u * (x ^ m)⁻¹ = 1 ↔ x ^ m = u := by
          rw [mul_inv_eq_one₀ hxm, eq_comm]
        by_cases h : x ^ m = u
        · rw [if_pos (this.2 h), if_pos h]
        · rw [if_neg (fun e => h (this.1 e)), if_neg h]
    simp_rw [this]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have hB : ∑ θ : MulChar k ℂ, ∑ x : k, θ u * θ⁻¹ (x ^ m) = G * ∑ θ ∈ CharsOrderDividing k m, θ u := by
    have : ∀ θ : MulChar k ℂ, ∑ x : k, θ u * θ⁻¹ (x ^ m) = if θ ^ m = 1 then G * θ u else 0 := fun θ => by
      have e : ∀ x : k, θ⁻¹ (x ^ m) = (θ⁻¹ ^ m) x := fun x => by
        rw [MulChar.pow_apply' _ hm.ne', map_pow]
      simp_rw [e]
      rw [← mul_sum]
      split_ifs with h
      · rw [inv_pow, h, inv_one, MulChar.sum_one_eq_card_units, Fintype.card_units, Nat.cast_sub Fintype.card_pos]
        simp [hGd, mul_comm]
      · rw [MulChar.sum_eq_zero_of_ne_one (by rwa [inv_pow, Ne, inv_eq_one]), mul_zero]
    simp_rw [this]
    rw [CharsOrderDividing, sum_filter, mul_sum]
    refine sum_congr rfl fun θ _ => ?_
    split_ifs <;> simp
  exact mul_left_cancel₀ hG (hA.symm.trans hB)

theorem inv_app (θ : MulChar k ℂ) {a : k} (ha : a ≠ 0) : θ a⁻¹ = (θ a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel₀ ha, map_one])

theorem app_ne (θ : MulChar k ℂ) {a : k} (ha : a ≠ 0) : θ a ≠ 0 := fun h => by
  have := (IsUnit.mk0 a ha).map θ
  simp [h] at this

theorem countA {m : ℕ} (hm : 0 < m) {a : k} (ha : a ≠ 0) (u : k) :
    ((univ.filter fun x : k => a * x ^ m = u).card : ℂ) =
      ∑ θ ∈ CharsOrderDividing k m, (θ a)⁻¹ * θ u + if u = 0 then 1 else 0 := by
  by_cases hu : u = 0
  · subst hu
    have : (univ.filter fun x : k => a * x ^ m = 0) = {0} := by
      ext x; simp [ha, hm.ne']
    rw [this]
    simp [MulChar.map_zero]
  · have : (univ.filter fun x : k => a * x ^ m = u) = univ.filter fun x : k => x ^ m = a⁻¹ * u := by
      ext x; simp only [mem_filter, mem_univ, true_and]
      rw [eq_inv_mul_iff_mul_eq₀ ha]
    rw [this, count hm (mul_ne_zero (inv_ne_zero ha) hu), if_neg hu, add_zero]
    exact sum_congr rfl fun θ _ => by rw [map_mul, inv_app θ ha]
end DiagonalCurves.JacobiSumHasseDavenport
end
end
section
open Polynomial
noncomputable section
namespace DiagonalCurves.JacobiSumHeckeCharacter
abbrev PadicAlgClosureField (p : ℕ) [Fact p.Prime] := PadicAlgCl p
variable {p : ℕ} [Fact p.Prime]

lemma padicComplex_norm_le_one_of_isIntegral {z : PadicAlgClosureField p} (h : IsIntegral ℤ z) : ‖z‖ ≤ 1 := by
  have hv : (Valued.v : Valuation (PadicAlgClosureField p) NNReal).Integers (Valued.v : Valuation (PadicAlgClosureField p) NNReal).valuationSubring :=
    Valuation.valuationSubring.integers _
  have := hv.mem_of_integral h.tower_top
  have h2 : (Valued.v z : NNReal) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 this
  have h3 : ((Valued.v z : NNReal) : ℝ) ≤ 1 := by exact_mod_cast h2
  rwa [PadicAlgCl.valuation_coe] at h3

lemma padicComplex_norm_add_lt₂ {a b : PadicAlgClosureField p} {c : ℝ} (ha : ‖a‖ < c) (hb : ‖b‖ < c) : ‖a + b‖ < c :=
  (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt ha hb)

lemma padicComplex_norm_sub_lt {a b : PadicAlgClosureField p} {c : ℝ} (ha : ‖a‖ < c) (hb : ‖b‖ < c) : ‖a - b‖ < c := by
  rw [sub_eq_add_neg]; exact padicComplex_norm_add_lt₂ ha (by rwa [norm_neg])

lemma padicComplex_norm_sum_lt_one {α : Type*} (s : Finset α) (f : α → PadicAlgClosureField p) (h : ∀ i ∈ s, ‖f i‖ < 1) : ‖∑ i ∈ s, f i‖ < 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · obtain ⟨i, hi, h2⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs f
    exact h2.trans_lt (h i hi)

lemma norm_root {e : ℕ} (he : e ≠ 0) {a : PadicAlgClosureField p} (h : a ^ e = 1) : ‖a‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg _) he).1 (by rw [← norm_pow, h, norm_one])

lemma pow_close {a b : PadicAlgClosureField p} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (h : ‖a - b‖ < 1) (m : ℕ) : ‖a ^ m - b ^ m‖ < 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have : a ^ (m + 1) - b ^ (m + 1) = a * (a ^ m - b ^ m) + (a - b) * b ^ m := by ring
    rw [this]
    refine padicComplex_norm_add_lt₂ ?_ ?_
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans_lt ih
    · rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hb)).trans_lt h

lemma eq_of_close {e : ℕ} (he0 : 0 < e) (he : ‖(e : PadicAlgClosureField p)‖ = 1) {a b : PadicAlgClosureField p} (ha : a ^ e = 1) (hb : b ^ e = 1)
    (h : ‖a - b‖ < 1) : a = b := by
  by_contra hne
  have hb0 : b ≠ 0 := fun h0 => by simp [h0, he0.ne'] at hb
  have hnb : ‖b‖ = 1 := norm_root he0.ne' hb
  set η := a / b with hηd
  have hη : η ^ e = 1 := by rw [hηd, div_pow, ha, hb, div_one]
  have hη1 : η ≠ 1 := fun h1 => hne ((div_eq_one_iff_eq hb0).1 h1)
  have hn : ‖η‖ = 1 := norm_root he0.ne' hη
  have h1 : ‖η - 1‖ < 1 := by
    have : η - 1 = (a - b) / b := by rw [hηd]; field_simp
    rw [this, norm_div, hnb, div_one]; exact h
  have hs : ∑ k ∈ Finset.range e, η ^ k = 0 := by
    have := mul_geom_sum η e
    rw [hη, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hη1)
  have h2 := padicComplex_norm_sum_lt_one (Finset.range e) (fun k => η ^ k - 1) (fun k _ => by
    have := pow_close hn.le (norm_one (α := PadicAlgClosureField p)).le (by simpa using h1) k
    simpa using this)
  rw [Finset.sum_sub_distrib, hs] at h2
  simp [he] at h2

lemma exists_close (f : (PadicAlgClosureField p)[X]) (hm : f.Monic) (a : PadicAlgClosureField p) (h : ‖f.eval a‖ < 1) : ∃ r ∈ f.roots, ‖a - r‖ < 1 := by
  by_contra hc
  push Not at hc
  have hs : f.Splits := IsAlgClosed.splits f
  rw [hs.eval_eq_prod_roots_of_monic hm] at h
  have key : ∀ s : Multiset (PadicAlgClosureField p), (∀ r ∈ s, 1 ≤ ‖a - r‖) → 1 ≤ ‖(s.map (fun r => a - r)).prod‖ := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons r s ih =>
      intro h2
      rw [Multiset.map_cons, Multiset.prod_cons, norm_mul]
      exact one_le_mul_of_one_le_of_one_le (h2 r (Multiset.mem_cons_self _ _))
        (ih fun x hx => h2 x (Multiset.mem_cons_of_mem hx))
  exact absurd h (not_lt.2 (key _ hc))

lemma exists_root {n : ℕ} (hn : 0 < n) (a : PadicAlgClosureField p) (h : ‖a ^ n - 1‖ < 1) : ∃ ξ : PadicAlgClosureField p, ξ ^ n = 1 ∧ ‖a - ξ‖ < 1 := by
  obtain ⟨r, hr, h2⟩ := exists_close (X ^ n - 1) (monic_X_pow_sub_C 1 hn.ne') a (by simpa using h)
  refine ⟨r, ?_, h2⟩
  have := (mem_roots'.1 hr).2
  simpa [IsRoot, sub_eq_zero] using this

lemma norm_one_of_sub {a b : PadicAlgClosureField p} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ < 1) (h : a + b = 1) : ‖a‖ = 1 := by
  refine le_antisymm ha (not_lt.1 fun h2 => ?_)
  have := padicComplex_norm_add_lt₂ h2 hb
  simp [h] at this

lemma norm_p_lt : ‖(p : PadicAlgClosureField p)‖ < 1 := by
  have : ‖(p : PadicAlgClosureField p)‖ = ‖(p : ℚ_[p])‖ := by rw [← PadicAlgCl.norm_extends, map_natCast]
  rw [this]; exact Padic.norm_p_lt_one
end DiagonalCurves.JacobiSumHeckeCharacter
end
end
section
open Polynomial
noncomputable section
namespace DiagonalCurves.JacobiSumHeckeCharacter
variable {p : ℕ} [Fact p.Prime]

lemma teich (k : Type) [Field k] [Fintype k] {f : ℕ} (hc : Fintype.card k = p ^ f) {R : Type} [CommRing R] (φ : R →+* k)
    (hφ : Function.Surjective φ) (θ : R →+* PadicAlgClosureField p) (hθ : ∀ y, ‖θ y‖ ≤ 1) (hk : ∀ y, φ y = 0 ↔ ‖θ y‖ < 1) :
    ∃ ω : MulChar k (PadicAlgClosureField p), (∀ y, φ y ≠ 0 → ‖ω (φ y) - θ y‖ < 1) ∧ orderOf ω = p ^ f - 1 ∧
      (∀ x y, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → ‖ω (x + y) - ω x - ω y‖ < 1) ∧ ‖ω (-1) + 1‖ < 1 := by
  classical
  have hq : 2 ≤ p ^ f := by rw [← hc]; exact Fintype.one_lt_card
  set n := p ^ f - 1 with hn
  have hn0 : 0 < n := by omega
  obtain ⟨γ, hg⟩ := IsCyclic.exists_generator (α := kˣ)
  obtain ⟨c, hcγ⟩ := hφ (γ : k)
  have hpow : ∀ u : kˣ, u ^ n = 1 := fun u => by
    have := pow_card_eq_one (x := u)
    rwa [Fintype.card_units, hc] at this
  have hclose : ∀ y z, φ y = φ z → ‖θ y - θ z‖ < 1 := fun y z h => by
    rw [← map_sub]; exact (hk _).1 (by rw [map_sub, h, sub_self])
  have h1 : ‖θ c ^ n - 1‖ < 1 := by
    have := hclose (c ^ n) 1 (by rw [map_pow, hcγ, map_one, ← Units.val_pow_eq_pow_val, hpow, Units.val_one])
    simpa using this
  obtain ⟨ξ, hξ, hξ2⟩ := exists_root hn0 _ h1
  have hξ0 : ξ ≠ 0 := fun h0 => by simp [h0, hn0.ne'] at hξ
  have hnξ := norm_root hn0.ne' hξ
  have hmem : Units.mk0 ξ hξ0 ∈ rootsOfUnity (Fintype.card kˣ) (PadicAlgClosureField p) := by
    rw [mem_rootsOfUnity, Fintype.card_units, hc]; ext; simpa using hξ
  set ω := MulChar.ofRootOfUnity hmem hg
  have hω : ω γ = ξ := by simpa using MulChar.ofRootOfUnity_spec hmem hg
  have key : ∀ y, φ y ≠ 0 → ‖ω (φ y) - θ y‖ < 1 := fun y hy => by
    obtain ⟨m, hm⟩ := mem_powers_iff_mem_zpowers.2 (hg (Units.mk0 _ hy))
    have hm' : (γ : k) ^ m = φ y := by simpa using congrArg Units.val hm
    have e1 : ω (φ y) = ξ ^ m := by rw [← hm', map_pow, hω]
    rw [e1]
    have h2 := pow_close hnξ.le (hθ c) (by rw [norm_sub_rev]; exact hξ2) m
    have h3 := hclose (c ^ m) y (by rw [map_pow, hcγ, hm'])
    rw [map_pow] at h3
    have : ξ ^ m - θ y = (ξ ^ m - θ c ^ m) + (θ c ^ m - θ y) := by ring
    rw [this]; exact padicComplex_norm_add_lt₂ h2 h3
  refine ⟨ω, key, ?_, ?_, ?_⟩
  · apply Nat.dvd_antisymm
    · apply orderOf_dvd_of_pow_eq_one
      ext u
      rw [MulChar.pow_apply_coe, ← map_pow, ← Units.val_pow_eq_pow_val, hpow, Units.val_one, map_one, MulChar.one_apply_coe]
    · have h2 : ω ^ orderOf ω = 1 := pow_orderOf_eq_one ω
      generalize orderOf ω = d at h2
      have h3 : ξ ^ d = 1 := by
        have := congrArg (fun χ : MulChar k (PadicAlgClosureField p) => χ γ) h2
        simpa [MulChar.pow_apply_coe, hω] using this
      have h4 : ‖θ c ^ d - 1‖ < 1 := by
        have := pow_close (hθ c) hnξ.le hξ2 d
        rwa [h3] at this
      have h5 : φ (c ^ d - 1) = 0 := (hk _).2 (by simpa using h4)
      have h6 : γ ^ d = 1 := by
        ext; simpa [hcγ, sub_eq_zero] using h5
      have h7 := orderOf_dvd_of_pow_eq_one h6
      rwa [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units, hc] at h7
  · intro x y hx hy hxy
    obtain ⟨a, rfl⟩ := hφ x
    obtain ⟨b, rfl⟩ := hφ y
    have h1 := key a hx
    have h2 := key b hy
    have h3 := key (a + b) (by rwa [map_add])
    have : ω (φ a + φ b) - ω (φ a) - ω (φ b) =
        (ω (φ (a + b)) - θ (a + b)) - (ω (φ a) - θ a) - (ω (φ b) - θ b) := by rw [map_add φ, map_add θ]; ring
    rw [this]; exact padicComplex_norm_sub_lt (padicComplex_norm_sub_lt h3 h1) h2
  · have := key (-1) (by simp)
    simpa using this

lemma conj_root {e : ℕ} (he0 : 0 < e) (he : ‖(e : PadicAlgClosureField p)‖ = 1) {z : PadicAlgClosureField p} (hz : z ^ e = 1) :
    aeval (z ^ p) (minpoly ℚ_[p] z) = 0 := by
  have hi : IsIntegral ℚ_[p] z := Algebra.IsIntegral.isIntegral z
  set f := minpoly ℚ_[p] z with hf
  have hm : f.Monic := minpoly.monic hi
  have hnz := norm_root he0.ne' hz
  have h1 : ∀ n, ‖f.coeff n‖ ≤ 1 := (spectralValue_le_one_iff hm).1 (by
    have : spectralNorm ℚ_[p] (PadicAlgClosureField p) z = ‖z‖ := rfl
    exact (this.trans hnz).le)
  obtain ⟨g, hg⟩ : ∃ g : ℤ_[p][X], g.map PadicInt.Coe.ringHom = f := by
    have : f ∈ lifts (PadicInt.Coe.ringHom (p := p)) :=
      (lifts_iff_coeff_lifts _).2 fun n => ⟨⟨f.coeff n, h1 n⟩, rfl⟩
    exact (mem_lifts _).1 this
  set ι0 : ℤ_[p] →+* PadicAlgClosureField p := (algebraMap ℚ_[p] (PadicAlgClosureField p)).comp PadicInt.Coe.ringHom with hι
  have hev : ∀ y, aeval y f = eval₂ ι0 y g := fun y => by
    rw [← hg, aeval_def, eval₂_map]
  have hzero : eval₂ ι0 z g = 0 := by rw [← hev]; exact minpoly.aeval _ _
  have hD : (expand ℤ_[p] p g - g ^ p).map (PadicInt.toZMod (p := p)) = 0 := by
    simp [Polynomial.map_expand, ZMod.expand_card]
  obtain ⟨H, hH⟩ : C (p : ℤ_[p]) ∣ expand ℤ_[p] p g - g ^ p := (C_dvd_iff_dvd_coeff _ _).2 fun n => by
    have : (expand ℤ_[p] p g - g ^ p).coeff n ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
      rw [RingHom.mem_ker]
      have := congrArg (fun q => coeff q n) hD
      simpa only [coeff_map, coeff_zero] using this
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p] at this
    exact Ideal.mem_span_singleton.1 this
  have hexp : eval₂ ι0 z (expand ℤ_[p] p g) = eval₂ ι0 (z ^ p) g := by
    rw [← eval_map, ← eval_map, Polynomial.map_expand, expand_eval]
  have h2 : eval₂ ι0 (z ^ p) g = p * eval₂ ι0 z H := by
    have := congrArg (eval₂ ι0 z) hH
    rw [eval₂_sub, eval₂_pow, hzero, eval₂_mul, eval₂_C, hexp, zero_pow (Fact.out : p.Prime).ne_zero, sub_zero] at this
    rw [this]; simp
  have h3 : ‖eval₂ ι0 z H‖ ≤ 1 := by
    rw [eval₂_eq_sum_range]
    obtain ⟨i, -, h4⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (Finset.nonempty_range_add_one (n := H.natDegree)) (fun i => ι0 (H.coeff i) * z ^ i)
    refine h4.trans ?_
    rw [norm_mul, norm_pow, hnz, one_pow, mul_one, hι, RingHom.comp_apply]
    have := PadicAlgCl.norm_extends p (PadicInt.Coe.ringHom (H.coeff i))
    exact (this.trans_le (PadicInt.norm_le_one _))
  have h5 : ‖eval (z ^ p) (f.map (algebraMap ℚ_[p] (PadicAlgClosureField p)))‖ < 1 := by
    rw [eval_map_algebraMap, hev, h2, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) h3).trans_lt norm_p_lt
  obtain ⟨r, hr, h6⟩ := exists_close _ (hm.map _) _ h5
  have hr0 := (mem_roots'.1 hr).2
  have hdvd : f ∣ X ^ e - 1 := minpoly.dvd _ _ (by simp [hz])
  have hre : r ^ e = 1 := by
    obtain ⟨c, hc⟩ := hdvd
    have := congrArg (fun q => eval r (q.map (algebraMap ℚ_[p] (PadicAlgClosureField p)))) hc
    simp only [Polynomial.map_mul, eval_mul, hr0.eq_zero, zero_mul] at this
    simpa [sub_eq_zero] using this
  have h7 : z ^ p = r := eq_of_close he0 he (by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]) hre h6
  rw [h7, ← eval_map_algebraMap]
  exact hr0.eq_zero

lemma frob {e : ℕ} (he0 : 0 < e) (he : ‖(e : PadicAlgClosureField p)‖ = 1) :
    ∃ g : PadicAlgClosureField p ≃+* PadicAlgClosureField p, (∀ z, ‖g z‖ = ‖z‖) ∧ ∀ z, z ^ e = 1 → g z = z ^ p := by
  have : NeZero e := ⟨he0.ne'⟩
  obtain ⟨z0, hz0⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgClosureField p) e
  have h : IsConjRoot ℚ_[p] z0 (z0 ^ p) :=
    isConjRoot_of_aeval_eq_zero (Algebra.IsIntegral.isIntegral z0) (conj_root he0 he hz0.pow_eq_one)
  obtain ⟨σ, hσ⟩ := isConjRoot_iff_exists_algEquiv.1 h.symm
  refine ⟨σ.toRingEquiv, fun z => (spectralNorm_eq_of_equiv σ z).symm, fun z hz => ?_⟩
  obtain ⟨i, -, rfl⟩ := hz0.eq_pow_of_pow_eq_one hz
  show σ (z0 ^ i) = _
  rw [map_pow, hσ, pow_right_comm]
end DiagonalCurves.JacobiSumHeckeCharacter
end
end
section
open NumberField IsDedekindDomain Complex
open scoped Classical
noncomputable section
namespace DiagonalCurves
def IsRes {K k : Type} [Field K] [Field k] [Fintype k] (ι : K →+* ℂ) (e : ℕ) (φ : 𝓞 K →+* k) (χ : MulChar k ℂ) : Prop :=
  ∀ (x : k) (ζ : 𝓞 K), ζ ^ e = 1 → φ ζ = x ^ ((Fintype.card k - 1) / e) → x ≠ 0 → χ x = ι ζ
def placeOrder₃ {K : Type} [Field K] [NumberField K] (w : RamanujanSelberg.Pl K) (x : 𝓞 K) : ℕ := multiplicity w.asIdeal (Ideal.span {x})
structure Sym (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) (e : ℕ) where
  ζ : 𝓞 K
  prim : IsPrimitiveRoot ζ e
  fld : ∀ w : RamanujanSelberg.Pl K, Field (𝓞 K ⧸ w.asIdeal)
  fin : ∀ w : RamanujanSelberg.Pl K, Fintype (𝓞 K ⧸ w.asIdeal)
  χ : ∀ w : RamanujanSelberg.Pl K, MulChar (𝓞 K ⧸ w.asIdeal) ℂ
  res : ∀ (w : RamanujanSelberg.Pl K) (x ξ : 𝓞 K), (e : 𝓞 K) ∉ w.asIdeal → x ∉ w.asIdeal → ξ ^ e = 1 →
    ξ - x ^ ((Ideal.absNorm w.asIdeal - 1) / e) ∈ w.asIdeal → χ w (Ideal.Quotient.mk _ x) = ι ξ
def Sym.J {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ} {e : ℕ} (D : Sym K ι e) (i j : ℕ) (w : RamanujanSelberg.Pl K) : ℂ :=
  letI := D.fin w; -jacobiSum (D.χ w ^ i) (D.χ w ^ j)
def ty (e i j t : ℕ) : ℕ := if (t * i) % e + (t * j) % e < e then 1 else 0
namespace T
def WeilDiagonalPointCount : Prop := ∀ (k : Type) [Field k] [Fintype k] (m n : ℕ) (a b : k), (m : k) ≠ 0 → (n : k) ≠ 0 → a ≠ 0 → b ≠ 0 →
  (projectiveDiagonalCurvePointCount m n a b : ℂ) = Fintype.card k + 1 + ∑ᶠ p ∈ {p : MulChar k ℂ × MulChar k ℂ | p.1 ^ m = 1 ∧ p.2 ^ n = 1 ∧
    p.1 ≠ 1 ∧ p.2 ≠ 1 ∧ p.1 * p.2 ≠ 1}, (p.1 a)⁻¹ * (p.2 b)⁻¹ * jacobiSum p.1 p.2
def HasseDavenportRelation : Prop := ∀ (k k' : Type) [Field k] [Fintype k] [Field k'] [Fintype k'] [Algebra k k'] (χ ψ : MulChar k ℂ)
  (χ' ψ' : MulChar k' ℂ), χ ≠ 1 → ψ ≠ 1 → χ * ψ ≠ 1 → (∀ x, χ' x = χ (Algebra.norm k x)) →
  (∀ x, ψ' x = ψ (Algebra.norm k x)) → -jacobiSum χ' ψ' = (-jacobiSum χ ψ) ^ Module.finrank k k'
def PowerResidueSymbolExists : Prop := ∀ (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) (e : ℕ) (ζ : 𝓞 K), 0 < e → IsPrimitiveRoot ζ e →
  (∃ D : Sym K ι e, D.ζ = ζ) ∧ ∀ (D : Sym K ι e) (w : RamanujanSelberg.Pl K) (k : Type) [Field k] [Fintype k] (φ : 𝓞 K →+* k) (r : ℕ),
    (e : 𝓞 K) ∉ w.asIdeal → RingHom.ker φ = w.asIdeal → Fintype.card k = Ideal.absNorm w.asIdeal ^ r →
    e ∣ Ideal.absNorm w.asIdeal - 1 ∧ ∃ χ : MulChar k ℂ, IsRes ι e φ χ ∧ orderOf χ = e ∧
      (∀ x : 𝓞 K, x ∉ w.asIdeal → χ (φ x) = D.χ w (Ideal.Quotient.mk _ x) ^ r) ∧
      ∀ i j, ¬ e ∣ i → ¬ e ∣ j → ¬ e ∣ i + j → -jacobiSum (χ ^ i) (χ ^ j) = D.J i j w ^ r
def StickelbergerTeichmuller : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Fintype k] (f : ℕ) (ω : MulChar k (PadicAlgCl p))
  (A B : ℕ), Fintype.card k = p ^ f → (∀ x y, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → ‖ω (x + y) - ω x - ω y‖ < 1) →
  ‖ω (-1) + 1‖ < 1 → orderOf ω = p ^ f - 1 → ¬ p ^ f - 1 ∣ A → ¬ p ^ f - 1 ∣ B → ¬ p ^ f - 1 ∣ A + B →
  ‖jacobiSum (ω ^ A) (ω ^ B)‖ = (p : ℝ)⁻¹ ^ ∑ s ∈ Finset.range f, ty (p ^ f - 1) A B (p ^ s)
def WeilJacobiSumHeckeChar : Prop := ∀ (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) (e : ℕ) (D : Sym K ι e) (i j : ℕ)
  (t : (K →+* ℂ) → ℕ) (x : 𝓞 K), 0 < e → ¬ e ∣ i → ¬ e ∣ j → ¬ e ∣ i + j → (∀ τ, ι D.ζ = τ D.ζ ^ t τ) → x ≠ 0 →
  (e : 𝓞 K) ^ 2 ∣ x - 1 → ∏ᶠ w, D.J i j w ^ placeOrder₃ w x = ∏ τ, τ x ^ ty e i j (t τ)
def PowerResidueIsRayClassChar : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (ι : K →+* ℂ) (e : ℕ) (D : Sym K ι e)
  (c : 𝓞 K), 0 < e → c ≠ 0 → ∃ s : ℕ, ∀ x : 𝓞 K, x ≠ 0 → (e * c) ^ s ∣ x - 1 →
    ∏ᶠ w, D.χ w (Ideal.Quotient.mk _ c) ^ placeOrder₃ w x = 1
def HeckeCharacterFromIdealValues : Prop := ∀ (K : Type) [Field K] [NumberField K] (M : 𝓞 K) (β : RamanujanSelberg.Pl K → ℂ) (ν : (K →+* ℂ) → ℕ), M ≠ 0 →
  (∀ τ, ν τ + ν (NumberField.ComplexEmbedding.conjugate τ) = 1) →
  (∀ x : 𝓞 K, x ≠ 0 → M ∣ x - 1 → ∏ᶠ w, β w ^ placeOrder₃ w x = ∏ τ, τ x ^ ν τ) →
  (∃ f : RamanujanSelberg.Form K, f.n = 1 ∧ (∀ w : RamanujanSelberg.Pl K, M ∉ w.asIdeal → RamanujanSelberg.Sat w f.φ {β w / √(RamanujanSelberg.q w)}) ∧
    ∀ τ, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ {1 / 2 - (ν τ : ℂ)}) ∧
  ∀ N : 𝓞 K, N ≠ 0 → (∀ w : RamanujanSelberg.Pl K, M ∈ w.asIdeal → N ∈ w.asIdeal) → ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
    ∀ s : ℂ, 3 / 2 < s.re →
      HasProd (fun w : {w : RamanujanSelberg.Pl K // N ∉ w.asIdeal} => (1 - β w.1 * (RamanujanSelberg.q w.1 : ℂ) ^ (-s))⁻¹) (L s)
end T
end DiagonalCurves
end
end
section
open Finset Polynomial
open scoped Classical
noncomputable section
namespace DiagonalCurves.JacobiSumOrbitFactors
theorem orbits {G X : Type} [Group G] [Fintype G] [MulAction G X] (T : Finset X)
    (hs : ∀ (g : G), ∀ p ∈ T, g • p ∈ T) (hf : ∀ (g : G), ∀ p ∈ T, g • p = p → g = 1) :
    ∃ R : Finset X, R ⊆ T ∧ ∀ F : X → ℂ, ∑ p ∈ T, F p = ∑ p ∈ R, ∑ g : G, F (g • p) := by
  let rep : X → X := fun p => (Quotient.mk (MulAction.orbitRel G X) p).out
  have h1 : ∀ p, ∃ g : G, g • rep p = p := fun p => Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel G X) p)).symm
  have h2 : ∀ (g : G) p, rep (g • p) = rep p := fun g p => congrArg Quotient.out (Quotient.sound ⟨g, rfl⟩)
  have h3 : ∀ p ∈ T, rep p ∈ T := fun p hp => by
    obtain ⟨g, hg⟩ := h1 p
    have := hs g⁻¹ p hp
    rwa [← hg, inv_smul_smul] at this
  refine ⟨T.image rep, image_subset_iff.2 h3, fun F => ?_⟩
  rw [← sum_fiberwise_of_maps_to (g := rep) (t := T.image rep) fun p hp => mem_image_of_mem _ hp]
  refine sum_congr rfl fun r hr => ?_
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hr
  symm
  refine sum_bij (fun g _ => g • rep p) (fun g _ => mem_filter.2 ⟨hs _ _ (h3 p hp), ?_⟩) (fun g _ g' _ h => ?_)
    (fun x hx => ?_) fun _ _ => rfl
  · obtain ⟨g, hg⟩ := h1 p
    rw [h2, ← h2 g, hg]
  · have := hf (g'⁻¹ * g) _ (h3 p hp) (by rw [mul_smul, h, inv_smul_smul])
    exact (inv_mul_eq_one.1 this).symm
  · obtain ⟨g, hg⟩ := h1 x
    exact ⟨g, mem_univ _, by rw [← (mem_filter.1 hx).2, hg]⟩
def Adm {C : Type} [CommMonoid C] (m n : ℕ) : Set (C × C) :=
  {p | p.1 ^ m = 1 ∧ p.2 ^ n = 1 ∧ p.1 ≠ 1 ∧ p.2 ≠ 1 ∧ p.1 * p.2 ≠ 1}
def TT (m n e : ℕ) [NeZero e] : Finset (ZMod e × ZMod e) :=
  univ.filter fun p => m • p.1 = 0 ∧ n • p.2 = 0 ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 ∧ ∀ k : ℕ, k • p = 0 → e ∣ k
theorem transfer {C : Type} [CommMonoid C] (m n e : ℕ) [NeZero e] (A : Finset (C × C)) (hA : ∀ p, p ∈ A ↔ p ∈ Adm m n)
    (g : C) (hg : orderOf g = e) (hc : ∀ x : C, x ^ e = 1 → ∃ i, g ^ i = x) (F : C × C → ℂ) :
    ∑ p ∈ A with orderOf p = e, F p = ∑ p ∈ TT m n e, F (g ^ p.1.val, g ^ p.2.val) := by
  have he : g ^ e = 1 := hg ▸ pow_orderOf_eq_one g
  let ψ := AddChar.zmodChar e he
  have h0 : ∀ a, g ^ a.val = ψ a := fun _ => rfl
  have hi : ∀ a b, ψ a = ψ b → a = b := fun a b h =>
    ZMod.val_injective e (pow_injOn_Iio_orderOf (x := g) (hg ▸ a.val_lt) (hg ▸ b.val_lt) h)
  have h1 : ∀ a, ψ a = 1 ↔ a = 0 := fun a => ⟨fun h => hi _ _ (h.trans ψ.map_zero_eq_one.symm), fun h => by simp [h]⟩
  have hs : ∀ x : C, x ^ e = 1 → ∃ a, ψ a = x := fun x hx =>
    let ⟨i, h⟩ := hc x hx; ⟨i, by rw [AddChar.zmodChar_apply', h]⟩
  have ho : ∀ (p : ZMod e × ZMod e) (k : ℕ), orderOf (ψ p.1, ψ p.2) ∣ k ↔ k • p = 0 := fun p k => by
    simp [orderOf_dvd_iff_pow_eq_one, Prod.ext_iff, ← AddChar.map_nsmul_eq_pow, h1, -nsmul_eq_mul]
  have key : ∀ p : ZMod e × ZMod e, (ψ p.1, ψ p.2) ∈ A.filter (orderOf · = e) ↔ p ∈ TT m n e := fun p => by
    simp only [mem_filter, hA, Adm, TT, Set.mem_setOf_eq, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul, h1, Ne,
      mem_univ, true_and, and_assoc, ← ho]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => ⟨fun h k hk => h ▸ hk, fun h => Nat.dvd_antisymm ((ho _ _).2 ?_) (h _ dvd_rfl)⟩
    ext <;> simp
  symm
  refine sum_bij (fun p _ => (ψ p.1, ψ p.2)) (fun p hp => (key p).2 hp) (fun p _ p' _ h => ?_) (fun x hx => ?_)
    fun _ _ => rfl
  · exact Prod.ext (hi _ _ (congrArg Prod.fst h)) (hi _ _ (congrArg Prod.snd h))
  · have : x ^ e = 1 := (mem_filter.1 hx).2 ▸ pow_orderOf_eq_one x
    obtain ⟨a, ha⟩ := hs x.1 (congrArg Prod.fst this)
    obtain ⟨b, hb⟩ := hs x.2 (congrArg Prod.snd this)
    exact ⟨(a, b), (key (a, b)).1 (by rw [ha, hb]; exact hx), by rw [ha, hb]⟩
theorem split {C : Type} [CommMonoid C] {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (A : Finset (C × C))
    (hA : ∀ p, p ∈ A ↔ p ∈ Adm m n) (F : C × C → ℂ) :
    ∑ p ∈ A, F p = ∑ e : (m * n).divisors, ∑ p ∈ A with orderOf p = e, F p := by
  rw [sum_coe_sort (m * n).divisors fun e => ∑ p ∈ A with orderOf p = e, F p, sum_fiberwise_of_maps_to]
  intro p hp
  obtain ⟨h1, h2, -⟩ := (hA p).1 hp
  refine Nat.mem_divisors.2 ⟨orderOf_dvd_of_pow_eq_one (Prod.ext ?_ ?_), by positivity⟩
  · simp [pow_mul, h1]
  · simp [pow_mul', h2]
theorem count {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : ∃ A : Finset (ℂ × ℂ), (∀ p, p ∈ A ↔ p ∈ Adm m n) ∧
    A.card + m.gcd n = (m - 1) * (n - 1) + 1 := by
  let U : ℕ → Finset ℂ := fun k => (nthRootsFinset k (1 : ℂ)).erase 1
  have hU : ∀ k, 0 < k → ∀ x, x ∈ U k ↔ x ≠ 1 ∧ x ^ k = 1 := fun k hk x => by simp [U, mem_nthRootsFinset hk]
  have hc : ∀ k, 0 < k → (U k).card = k - 1 := fun k hk => by
    rw [card_erase_of_mem (by simp [mem_nthRootsFinset hk]), (Complex.isPrimitiveRoot_exp k hk.ne').card_nthRootsFinset]
  have hd := Nat.gcd_pos_of_pos_left n hm
  refine ⟨(U m ×ˢ U n).filter fun p => ¬ p.1 * p.2 = 1, fun p => by simp [hU, hm, hn, Adm]; tauto, ?_⟩
  have := card_filter_add_card_filter_not (s := U m ×ˢ U n) fun p => p.1 * p.2 = 1
  rw [card_product, hc m hm, hc n hn, ← card_bij (s := U (m.gcd n)) (fun x _ => (x, x⁻¹)), hc _ hd] at this
  · omega
  · intro x hx
    obtain ⟨h1, h2⟩ := (hU _ hd x).1 hx
    have h0 : x ≠ 0 := by rintro rfl; simp [hd.ne'] at h2
    rw [pow_gcd_eq_one] at h2
    simp [hU, hm, hn, h1, h2, h0]
  · simp
  · rintro ⟨x, y⟩ h
    simp only [mem_filter, mem_product, hU, hm, hn] at h
    obtain rfl := eq_inv_of_mul_eq_one_right h.2
    exact ⟨x, (hU _ hd x).2 ⟨h.1.1.1, pow_gcd_eq_one.2 ⟨h.1.1.2, by simpa using h.1.2.2⟩⟩, rfl⟩
theorem roots_pow {f : ℕ} (hf : 0 < f) (c Y : ℂ) (r : ℕ) :
    ((nthRoots f c).map fun z => (Y * z) ^ r).sum = if f ∣ r then f * (Y ^ f * c) ^ (r / f) else 0 := by
  obtain ⟨α, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hf
  have hζ := Complex.isPrimitiveRoot_exp f hf.ne'
  generalize Complex.exp _ = ζ at hζ
  rw [hζ.nthRoots_eq rfl, Multiset.map_map]
  have : ∑ i ∈ range f, (Y * (ζ ^ i * α)) ^ r = (Y * α) ^ r * ∑ i ∈ range f, (ζ ^ r) ^ i := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  refine this.trans ?_
  split_ifs with h
  · obtain ⟨s, rfl⟩ := h
    simp [pow_mul, hζ.pow_eq_one, hf, mul_pow, mul_comm]
  · rw [geom_sum_eq (mt (hζ.pow_eq_one_iff_dvd r).1 h), pow_right_comm, hζ.pow_eq_one]; simp
theorem roots_prod {f : ℕ} (hf : 0 < f) (c Y : ℂ) :
    ((nthRoots f c).map fun z => (1 - z * Y)⁻¹).prod = (1 - c * Y ^ f)⁻¹ := by
  obtain ⟨α, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hf
  have hζ := Complex.isPrimitiveRoot_exp f hf.ne'
  have := hζ.pow_sub_pow_eq_prod_sub_mul 1 (α * Y) hf
  rw [one_pow, mul_pow, nthRootsFinset, ← Multiset.toFinset_eq hζ.nthRoots_one_nodup, prod_mk, hζ.nthRoots_eq (one_pow f)] at this
  rw [this, hζ.nthRoots_eq rfl, Multiset.prod_map_inv]
  simp [Multiset.map_map, mul_assoc]
end DiagonalCurves.JacobiSumOrbitFactors
end
end
section
open Finset Polynomial NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
set_option linter.unusedSectionVars false
namespace DiagonalCurves.JacobiSumOrbitFactors
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {e : ℕ} [NeZero e]
  {ζ : 𝓞 K} (hζ : IsPrimitiveRoot ζ e)
def PlacesAbove₇ (K : Type) [Field K] [NumberField K] [Algebra F K] (v : RamanujanSelberg.Pl F) : Finset (RamanujanSelberg.Pl K) :=
  (Set.Finite.preimage HeightOneSpectrum.asIdeal_injective.injOn (IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 K))).toFinset
theorem mem_placesOver_iff_liesOver {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K} : w ∈ PlacesAbove₇ K v ↔ w.asIdeal.LiesOver v.asIdeal := by
  simp [PlacesAbove₇, Ideal.primesOver, w.isPrime]
theorem mem_Ov' {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K} : w ∈ PlacesAbove₇ K v ↔ w.under (𝓞 F) = v := by
  rw [mem_placesOver_iff_liesOver, Ideal.liesOver_iff, HeightOneSpectrum.ext_iff, eq_comm]; rfl
theorem one_lt (v : RamanujanSelberg.Pl F) : 1 < Ideal.absNorm v.asIdeal := by
  have := mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot
  have := mt Ideal.absNorm_eq_one_iff.1 v.isPrime.ne_top
  omega
include hζ
omit [NumberField K] in
theorem prim {k : Type} [CommRing k] [IsDomain k] (φ : 𝓞 K →+* k) (h : φ e ≠ 0) : IsPrimitiveRoot (φ ζ) e := by
  have : NeZero (e : k) := ⟨by simpa using h⟩
  have := (hζ.isRoot_cyclotomic (NeZero.pos e)).map (f := φ)
  rwa [map_cyclotomic, isRoot_cyclotomic_iff] at this
def cy : Gal(K/F) →* (ZMod e)ˣ := (hζ.map_of_injective RingOfIntegers.coe_injective).autToPow F
omit [NumberField F] [NumberField K] in
theorem smul_eq_pow_cy_val (σ : Gal(K/F)) : σ • ζ = ζ ^ (cy hζ σ : ZMod e).val :=
  RingOfIntegers.coe_injective (by rw [map_pow]; exact (IsPrimitiveRoot.autToPow_spec ..).symm)
variable [IsCyclotomicExtension {e} F K]
theorem cy_injective : Function.Injective (cy (F := F) hζ) := IsPrimitiveRoot.autToPow_injective ..
theorem eq_one {k : Type} [CommRing k] [IsDomain k] (φ : 𝓞 K →+* k) (h : φ e ≠ 0) (σ : Gal(K/F))
    (hσ : φ (σ • ζ) = φ ζ) : σ = 1 := by
  have h1 := smul_eq_pow_cy_val hζ (1 : Gal(K/F))
  rw [one_smul] at h1
  exact cy_injective hζ (Units.ext (ZMod.val_injective e ((prim hζ φ h).pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    (by rw [← map_pow, ← map_pow, ← smul_eq_pow_cy_val, ← h1, hσ]))))
theorem cm [IsTotallyReal F] (he : 2 < e) : IsCMField K := by
  have := IsCyclotomicExtension.isGalois {e} F K
  have hζ' := hζ.map_of_injective RingOfIntegers.coe_injective
  have : IsTotallyComplex K := nrRealPlaces_eq_zero_iff.1 (InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt he hζ')
  have h : ∀ φ : K →+* ℂ, ∃ σ : Gal(K/F), ComplexEmbedding.IsConj φ σ := fun φ => InfinitePlace.exists_isConj_of_isRamified <|
    InfinitePlace.isRamified_iff.mpr ⟨IsTotallyComplex.isComplex _, IsTotallyReal.isReal _⟩
  have h2 : ∀ (φ : K →+* ℂ) (σ : Gal(K/F)), ComplexEmbedding.IsConj φ σ → σ ζ = (ζ : K)⁻¹ := fun φ σ h => φ.injective (by
    rw [h.eq, map_inv₀, Complex.inv_eq_conj ((hζ'.map_of_injective φ.injective).norm'_eq_one (NeZero.ne e))]; rfl)
  let φ : K →+* ℂ := Classical.choice inferInstance
  obtain ⟨σ, h0⟩ := h φ
  have hσ : ∀ ψ : K →+* ℂ, ComplexEmbedding.IsConj ψ σ := fun ψ => by
    obtain ⟨ν, hν⟩ := h ψ
    have : ν = σ := AlgEquiv.coe_toAlgHom_injective ((hζ'.powerBasis F).algHom_ext
      (by simpa using (h2 _ _ hν).trans (h2 _ _ h0).symm))
    exact this ▸ hν
  have hσ' : Nat.card (Subgroup.zpowers σ) = 2 := by
    rw [Nat.card_zpowers, ComplexEmbedding.orderOf_isConj_two_of_ne_one (hσ φ)]
    exact (ComplexEmbedding.isConj_ne_one_iff (hσ φ)).mpr <| IsTotallyComplex.complexEmbedding_not_isReal φ
  let L := (FixedPoints.intermediateField (Subgroup.zpowers σ) : IntermediateField F K)
  have : IsTotallyReal L := ⟨fun w ↦ by
    obtain ⟨W, rfl⟩ := w.comap_surjective (K := K)
    dsimp only
    rw [← InfinitePlace.mk_embedding W, InfinitePlace.comap_mk, InfinitePlace.isReal_mk_iff]
    exact ComplexEmbedding.IsConj.isReal_comp
     (σ := IsGaloisGroup.mulEquivAlgEquiv (Subgroup.zpowers σ) L K ⟨σ, Subgroup.mem_zpowers σ⟩) (hσ W.embedding)⟩
  have : Algebra.IsQuadraticExtension L K := ⟨by rw [IsGaloisGroup.finrank_fixedPoints_eq_card_subgroup, hσ']⟩
  exact IsCMField.ofCMExtension L K
theorem unram {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K} (hw : w ∈ PlacesAbove₇ K v) (he : (e : 𝓞 K) ∉ w.asIdeal) :
    w.asIdeal.ramificationIdx (𝓞 F) = 1 ∧
      Nat.card (MulAction.stabilizer Gal(K/F) w.asIdeal) = w.asIdeal.inertiaDeg (𝓞 F) := by
  have := IsCyclotomicExtension.isGalois {e} F K
  have := mem_placesOver_iff_liesOver.1 hw
  have h : Nat.card (w.asIdeal.inertia Gal(K/F)) = 1 := Subgroup.card_eq_one.2 (eq_bot_iff.2 fun σ hσ =>
    eq_one hζ (Ideal.Quotient.mk w.asIdeal) (mt Ideal.Quotient.eq_zero_iff_mem.1 he) σ (Ideal.Quotient.eq.2 (hσ ζ)))
  refine ⟨?_, by rw [Ideal.card_stabilizer_eq_card_inertia_mul_finrank v.asIdeal, h, one_mul]⟩
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal _ Gal(K/F),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(K/F)) v.asIdeal w.asIdeal, h]
theorem sum_inertiaDeg_mul_eq_sum_gal {v : RamanujanSelberg.Pl F} {w₀ : RamanujanSelberg.Pl K} (hw : w₀ ∈ PlacesAbove₇ K v) (he : (e : 𝓞 F) ∉ v.asIdeal) (u : Gal(K/F) → RamanujanSelberg.Pl K)
    (hu : ∀ σ, (u σ).asIdeal = σ • w₀.asIdeal) (Φ : RamanujanSelberg.Pl K → ℂ) :
    ∑ w ∈ PlacesAbove₇ K v, w.asIdeal.inertiaDeg (𝓞 F) * Φ w = ∑ σ, Φ (u σ) := by
  have := IsCyclotomicExtension.isGalois {e} F K
  have := mem_placesOver_iff_liesOver.1 hw
  rw [← sum_fiberwise_of_maps_to (g := u) (t := PlacesAbove₇ K v) fun σ _ => mem_placesOver_iff_liesOver.2 (by rw [hu]; infer_instance)]
  refine sum_congr rfl fun w h => ?_
  have := mem_placesOver_iff_liesOver.1 h
  rw [sum_congr rfl fun σ hσ => congrArg Φ (mem_filter.1 hσ).2, sum_const, nsmul_eq_mul,
    ← (unram hζ h (by rwa [Ideal.mem_of_liesOver w.asIdeal, map_natCast] at he)).2]
  obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal w₀.asIdeal w.asIdeal Gal(K/F)
  congr 2
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr ((Equiv.mulRight τ).subtypeEquiv fun σ => ?_)
  simp [HeightOneSpectrum.ext_iff, hu, mul_smul, hτ]
theorem dvd_of {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K} (hw : w ∈ PlacesAbove₇ K v) (he : (e : 𝓞 K) ∉ w.asIdeal) {r : ℕ}
    (hr : e ∣ Ideal.absNorm v.asIdeal ^ r - 1) : w.asIdeal.inertiaDeg (𝓞 F) ∣ r := by
  have := IsCyclotomicExtension.isGalois {e} F K
  have := mem_placesOver_iff_liesOver.1 hw
  let := Ideal.Quotient.field v.asIdeal
  let := Ideal.Quotient.field w.asIdeal
  let := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  have he' := mt (Ideal.Quotient.eq_zero_iff_mem (I := w.asIdeal)).1 he
  obtain ⟨σ, hσ⟩ := Ideal.Quotient.stabilizerHom_surjective Gal(K/F) v.asIdeal w.asIdeal
    (FiniteField.frobeniusAlgEquivOfAlgebraic _ _)
  have : σ ^ r = 1 := Subtype.ext (eq_one hζ _ he' _ (by
    rw [← Subgroup.smul_def, ← Ideal.Quotient.stabilizerHom_apply w.asIdeal v.asIdeal, map_pow, hσ, AlgEquiv.coe_pow,
      FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ← Nat.card_eq_fintype_card]
    have h1 := ((prim hζ _ he').pow_eq_one_iff_dvd _).2 hr
    have h2 : 1 ≤ Ideal.absNorm v.asIdeal ^ r := Nat.one_le_pow _ _ (one_lt v).le
    change _ ^ (Ideal.absNorm v.asIdeal ^ r) = _
    rw [← Nat.sub_add_cancel h2, pow_succ, h1, one_mul]))
  rw [Ideal.inertiaDeg_eq_of_isMaximal v.asIdeal, ← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, ← hσ,
    orderOf_dvd_iff_pow_eq_one, ← map_pow, this, map_one]
omit hζ [NeZero e] [IsCyclotomicExtension {e} F K] in
theorem extend {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K} (hw : w ∈ PlacesAbove₇ K v) {k : Type} [Field k] (φ : 𝓞 F →+* k) {r : ℕ}
    (hφ : RingHom.ker φ = v.asIdeal) (hk : Nat.card k = Ideal.absNorm v.asIdeal ^ r)
    (hr : w.asIdeal.inertiaDeg (𝓞 F) ∣ r) :
    ∃ ψ : 𝓞 K →+* k, RingHom.ker ψ = w.asIdeal ∧ ∀ x, ψ (algebraMap _ _ x) = φ x := by
  have := mem_placesOver_iff_liesOver.1 hw
  let := Ideal.Quotient.field v.asIdeal
  let := Ideal.Quotient.field w.asIdeal
  let := (Ideal.Quotient.lift v.asIdeal φ fun x hx => (hφ.ge hx)).toAlgebra
  have h1 : 1 < Ideal.absNorm v.asIdeal := one_lt v
  have : Finite k := Nat.finite_of_card_ne_zero (by rw [hk]; positivity)
  have h2 : Module.finrank (𝓞 F ⧸ v.asIdeal) k = r :=
    Nat.pow_right_injective h1 ((Module.natCard_eq_pow_finrank (K := 𝓞 F ⧸ v.asIdeal) (V := k)).symm.trans hk)
  rw [Ideal.inertiaDeg_eq_of_isMaximal v.asIdeal, ← h2] at hr
  obtain ⟨g⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hr
  refine ⟨g.toRingHom.comp (Ideal.Quotient.mk _), ?_, fun x => g.commutes (Ideal.Quotient.mk _ x)⟩
  rw [RingHom.ker_comp_of_injective _ g.injective, Ideal.mk_ker]
end DiagonalCurves.JacobiSumOrbitFactors
end
end
section
open Finset Polynomial NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace DiagonalCurves.JacobiSumOrbitFactors
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
def Aut (N : 𝓞 F) (d : ℕ) (α : RamanujanSelberg.Pl F → Multiset ℂ) : Prop := (∃ S : RamanujanSelberg.RealIsobaricSum F, S.rank = d ∧ S.Unitary ∧
  (∀ τ, ∃ Z, S.HasIsobaricInfinitesimalCharacter τ Z ∧ Z + Z = d • {1 / 2, -1 / 2}) ∧ ∀ v, N ∉ v.asIdeal → S.HasIsobaricSatakeParameters v (α v)) ∧
  ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → HasProd (fun v : {v : RamanujanSelberg.Pl F // N ∉ v.asIdeal} =>
    ((α v.1).map fun z : ℂ => (1 - √(RamanujanSelberg.q v.1) * z * (RamanujanSelberg.q v.1 : ℂ) ^ (-s))⁻¹).prod) (L s)
theorem multiset_map_finset_sum₂₂ {I : Type} (s : Finset I) (α : I → Multiset ℂ) (g : ℂ → ℂ) : (∑ i ∈ s, α i).map g = ∑ i ∈ s, (α i).map g :=
  map_sum (Multiset.mapAddMonoidHom g) α s
theorem Aut.sum {N : 𝓞 F} {I : Type} [Fintype I] {d : I → ℕ} {α : I → RamanujanSelberg.Pl F → Multiset ℂ}
    (h : ∀ i, Aut N (d i) (α i)) : Aut N (∑ i, d i) fun v => ∑ i, α i v := by
  choose S h1 h2 h3 h4 using fun i => (h i).1
  choose L h5 h6 using fun i => (h i).2
  choose Z h3 h7 using h3
  let u := (Fintype.equivFin (Σ i, Fin (S i).r)).symm
  have hs : ∀ {M : Type} [AddCommMonoid M] (g : (Σ i, Fin (S i).r) → M), ∑ k, g (u k) = ∑ i, ∑ j, g ⟨i, j⟩ :=
    fun g => (u.sum_comp g).trans (Fintype.sum_sigma g)
  refine ⟨⟨⟨_, fun k => (S (u k).1).f (u k).2, fun k => (S (u k).1).x (u k).2⟩, ?_, fun k => h2 _ _, fun τ => ?_,
    fun v hv => ?_⟩, fun s => ∏ i, L i s, by fun_prop, fun s hs => ?_⟩
  · exact (hs fun x => ((S x.1).f x.2).n).trans (sum_congr rfl fun i _ => h1 i)
  · choose b hb hZ using fun i => h3 i τ
    refine ⟨∑ i, Z i τ, ⟨fun k => b _ (u k).2, fun k => hb _ _, ?_⟩, by simp [← sum_add_distrib, h7, sum_smul]⟩
    exact (sum_congr rfl fun i _ => hZ i).trans (hs fun x => (b x.1 x.2).map fun z : ℂ => z + (S x.1).x x.2).symm
  · choose b hb hZ using fun i => h4 i v hv
    exact ⟨fun k => b _ (u k).2, fun k => hb _ _, (sum_congr rfl fun i _ => hZ i).trans
      (hs fun x => (b x.1 x.2).map fun z : ℂ => z * (RamanujanSelberg.q v ^ (-(S x.1).x x.2) : ℝ)).symm⟩
  · simpa only [multiset_map_finset_sum₂₂, Multiset.prod_sum] using hasProd_prod (s := univ) fun i _ => h6 i s hs
theorem inf_card [IsTotallyReal F] {S : RamanujanSelberg.RealIsobaricSum F} {τ Z} (h : S.HasIsobaricInfinitesimalCharacter τ Z) : Z.card = S.rank := by
  obtain ⟨b, hb, rfl⟩ := h
  rw [Multiset.card_sum]
  exact sum_congr rfl fun i _ => (Multiset.card_map ..).trans
    ((hb i).1 (InfinitePlace.Completion.ringEquivRealOfIsReal (IsTotallyReal.isReal _))).1
theorem regroup {A B : Type} (π : A → B) (O : B → Finset A) (hO : ∀ v w, w ∈ O v ↔ π w = v) (p : B → Prop) (g : A → ℂ)
    {L : ℂ} (h : HasProd (fun w : {w // p (π w)} => g w) L) : HasProd (fun v : {v // p v} => ∏ w ∈ O v, g w) L := by
  let f : (Σ v : {v // p v}, O v) → {w // p (π w)} := fun x => ⟨x.2, by rw [(hO _ _).1 x.2.2]; exact x.1.2⟩
  have hf : f.Bijective := ⟨?_, fun w => ⟨⟨⟨_, w.2⟩, w, (hO _ _).2 rfl⟩, rfl⟩⟩
  · exact ((Equiv.ofBijective f hf).hasProd_iff.2 h).sigma fun v => (O v).hasProd g
  · rintro ⟨⟨v, hv⟩, w, hw⟩ ⟨⟨v', hv'⟩, w', hw'⟩ h
    obtain rfl : w = w' := congrArg Subtype.val h
    obtain rfl : v = v' := ((hO _ _).1 hw).symm.trans ((hO _ _).1 hw')
    rfl
theorem q_pow {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K} (hw : w ∈ PlacesAbove₇ K v) : RamanujanSelberg.q w = RamanujanSelberg.q v ^ w.asIdeal.inertiaDeg (𝓞 F) := by
  have := mem_placesOver_iff_liesOver.1 hw
  rw [RamanujanSelberg.q, ← Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal, Nat.cast_pow, RamanujanSelberg.q]
theorem sq_mul {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K} (hw : w ∈ PlacesAbove₇ K v) (β : ℂ) :
    (√(RamanujanSelberg.q v) : ℂ) ^ w.asIdeal.inertiaDeg (𝓞 F) * (β / √(RamanujanSelberg.q w)) = β := by
  have : 0 < RamanujanSelberg.q v := Nat.cast_pos.2 (one_lt v).le
  have : (√(RamanujanSelberg.q v) : ℂ) ≠ 0 := by simpa [Real.sqrt_eq_zero']
  rw [q_pow hw, (Real.sqrt_eq_iff_mul_self_eq (x := RamanujanSelberg.q v ^ w.asIdeal.inertiaDeg (𝓞 F)) (y := √(RamanujanSelberg.q v) ^ w.asIdeal.inertiaDeg (𝓞 F))
    (by positivity) (by positivity)).2 (by rw [← mul_pow, Real.mul_self_sqrt (by positivity)])]
  push_cast; field_simp
def ind (β : RamanujanSelberg.Pl K → ℂ) (v : RamanujanSelberg.Pl F) : Multiset ℂ :=
  ∑ w ∈ PlacesAbove₇ K v, nthRoots (w.asIdeal.inertiaDeg (𝓞 F)) (β w / √(RamanujanSelberg.q w))
theorem ind_pow (β : RamanujanSelberg.Pl K → ℂ) (v : RamanujanSelberg.Pl F) (r : ℕ) : ((ind β v).map fun z : ℂ => (√(RamanujanSelberg.q v) * z) ^ r).sum =
    ∑ w ∈ PlacesAbove₇ K v, w.asIdeal.inertiaDeg (𝓞 F) *
      if w.asIdeal.inertiaDeg (𝓞 F) ∣ r then β w ^ (r / w.asIdeal.inertiaDeg (𝓞 F)) else 0 := by
  rw [ind, multiset_map_finset_sum₂₂, Multiset.sum_sum]
  exact sum_congr rfl fun w hw => by rw [roots_pow (Ideal.inertiaDeg_pos ..), sq_mul hw, mul_ite, mul_zero]
theorem induce [IsTotallyReal F] (hC : RamanujanSelberg.C1 F K) (h5 : T.HeckeCharacterFromIdealValues) (M : 𝓞 K) (β : RamanujanSelberg.Pl K → ℂ) (ν : (K →+* ℂ) → ℕ) (hM : M ≠ 0)
    (hν : ∀ τ, ν τ + ν (ComplexEmbedding.conjugate τ) = 1)
    (hβ : ∀ x : 𝓞 K, x ≠ 0 → M ∣ x - 1 → ∏ᶠ w, β w ^ placeOrder₃ w x = ∏ τ, τ x ^ ν τ) (N : 𝓞 F) (hN : N ≠ 0)
    (h : ∀ w : RamanujanSelberg.Pl K, algebraMap _ _ N ∉ w.asIdeal → M ∉ w.asIdeal ∧ w.asIdeal.ramificationIdx (𝓞 F) = 1) :
    Aut N (Module.finrank F K) (ind β) := by
  obtain ⟨⟨f, hf, hs, hi⟩, hL⟩ := h5 K M β ν hM hν hβ
  obtain ⟨L, hL, hP⟩ := hL (algebraMap _ _ N) (by simpa) fun w hw => by_contra fun hn => (h w hn).1 hw
  obtain ⟨S, h1, h2, h3, h4⟩ := hC f
  rw [hf, one_mul] at h1
  refine ⟨⟨S, h1, h2, fun τ => ⟨_, h4 τ _ fun τ' _ => hi τ', ?_⟩, fun v hv => ?_⟩, L, hL, fun s hs => ?_⟩
  · have hc := inf_card (h4 τ _ fun τ' _ => hi τ')
    have hr : ∀ τ' : K →+* ℂ, τ'.comp (algebraMap F K) = τ → (ComplexEmbedding.conjugate τ').comp (algebraMap F K) = τ :=
      fun τ' h => by rw [ComplexEmbedding.conjugate_comp, h]; exact IsTotallyReal.complexEmbedding_isReal τ
    rw [← h1, ← hc, Multiset.card_sum]
    nth_rw 2 [← sum_nbij' (s := univ.filter fun τ' : K →+* ℂ => τ'.comp (algebraMap F K) = τ)
      (f := fun τ' => {1 / 2 - (ν (ComplexEmbedding.conjugate τ') : ℂ)}) ComplexEmbedding.conjugate
      ComplexEmbedding.conjugate (by simpa using hr) (by simpa using hr) (by simp) (by simp) fun _ _ => rfl]
    rw [← sum_add_distrib, sum_smul]
    refine sum_congr rfl fun τ' _ => ?_
    rcases Nat.add_eq_one_iff.1 (hν τ') with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] <;> norm_num
    exact Multiset.cons_swap _ _ 0
  · have := h3 v (fun w => {β w / √(RamanujanSelberg.q w)}) fun w hw => by
      subst hw; exact ⟨(h w hv).2, hs w (h w hv).1⟩
    rw [show {w : RamanujanSelberg.Pl K | w.under (𝓞 F) = v} = PlacesAbove₇ K v by ext; simp [mem_Ov'], finsum_mem_coe_finset] at this
    simpa [ind] using this
  · convert regroup (fun w : RamanujanSelberg.Pl K => w.under (𝓞 F)) (PlacesAbove₇ K) (fun _ _ => mem_Ov') (N ∉ ·.asIdeal)
      (fun w => (1 - β w * (RamanujanSelberg.q w : ℂ) ^ (-s))⁻¹) (hP s hs) using 2 with v
    rw [ind, multiset_map_finset_sum₂₂, Multiset.prod_sum]
    refine prod_congr rfl fun w hw => ?_
    have := roots_prod (Ideal.inertiaDeg_pos w.asIdeal (𝓞 F)) (β w / √(RamanujanSelberg.q w)) (√(RamanujanSelberg.q v.1) * (RamanujanSelberg.q v.1 : ℂ) ^ (-s))
    rw [mul_pow, ← mul_assoc, mul_comm (_ / _), sq_mul hw] at this
    have h0 : (RamanujanSelberg.q w : ℂ) ^ (-s) = ((RamanujanSelberg.q v.1 : ℂ) ^ (-s)) ^ w.asIdeal.inertiaDeg (𝓞 F) := by
      rw [q_pow hw, RamanujanSelberg.q, Complex.ofReal_pow, Complex.ofReal_natCast, ← Complex.natCast_cpow_natCast_mul,
        Complex.cpow_nat_mul]
    rw [h0, ← this]
    simp only [mul_left_comm, mul_assoc]
end DiagonalCurves.JacobiSumOrbitFactors
end
end
section
open Finset Polynomial NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
set_option linter.unusedSectionVars false
namespace DiagonalCurves.JacobiSumOrbitFactors
theorem mod_add {e A B : ℕ} (h : e ∣ A + B) (hA : ¬ e ∣ A) (he : 0 < e) : A % e + B % e = e := by
  obtain ⟨c, hc⟩ : e ∣ A % e + B % e := by rwa [Nat.dvd_iff_mod_eq_zero, ← Nat.add_mod, ← Nat.dvd_iff_mod_eq_zero]
  have := Nat.mod_lt A he; have := Nat.mod_lt B he; rw [Nat.dvd_iff_mod_eq_zero] at hA
  rcases c with _ | _ | c
  · omega
  · omega
  · nlinarith
theorem ty_add_ty_eq_one_of_dvd_add {e i j t t' : ℕ} (he : 0 < e) (h : e ∣ t + t') (hi : ¬ e ∣ t * i) (hj : ¬ e ∣ t * j)
    (hij : ¬ e ∣ t * (i + j)) : ty e i j t + ty e i j t' = 1 := by
  have h1 := mod_add (add_mul t t' i ▸ h.mul_right i) hi he
  have h2 := mod_add (add_mul t t' j ▸ h.mul_right j) hj he
  have h3 : t * i % e + t * j % e ≠ e := fun h => hij (by
    rw [mul_add, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h, Nat.mod_self])
  unfold ty; split_ifs <;> omega
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {e : ℕ} [NeZero e] {ι : K →+* ℂ}
  (D : Sym K ι e)
theorem fin_ord (γ : RamanujanSelberg.Pl K → ℂ) {x : 𝓞 K} (hx : x ≠ 0) : (fun w => γ w ^ placeOrder₃ w x).HasFiniteMulSupport :=
  (Ideal.finite_factors (I := Ideal.span {x}) (by simpa)).subset fun w hw => by_contra fun h =>
    hw (by simp [placeOrder₃, multiplicity_eq_zero_of_not_dvd h])
theorem fp3 {A : Type} {f g h : A → ℂ} (h1 : f.HasFiniteMulSupport) (h2 : g.HasFiniteMulSupport)
    (h3 : h.HasFiniteMulSupport) (a b : ℕ) : ∏ᶠ w, f w ^ a * g w ^ b * h w = finprod f ^ a * finprod g ^ b * finprod h := by
  rw [finprod_pow h1, finprod_pow h2]
  exact (finprod_mul_distrib ((h1.pow a).mul (h2.pow b)) h3).trans
    (congrArg (· * _) (finprod_mul_distrib (h1.pow a) (h2.pow b)))
def jacobiHeckeValue (a b : 𝓞 K) (p : ZMod e × ZMod e) (w : RamanujanSelberg.Pl K) : ℂ := D.χ w (Ideal.Quotient.mk _ a) ^ (e - p.1.val) *
  D.χ w (Ideal.Quotient.mk _ b) ^ (e - p.2.val) * D.J p.1.val p.2.val w
theorem ndvd {m n : ℕ} {p : ZMod e × ZMod e} (hp : p ∈ TT m n e) :
    ¬ e ∣ p.1.val ∧ ¬ e ∣ p.2.val ∧ ¬ e ∣ p.1.val + p.2.val := by
  simp only [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.natCast_zmod_val]
  simp only [TT, mem_filter] at hp; tauto
theorem block [IsTotallyReal F] [IsCyclotomicExtension {e} F K] (hC : RamanujanSelberg.TotallyRealFunctorialityTheorem) (h3 : T.WeilJacobiSumHeckeChar) (h4 : T.PowerResidueIsRayClassChar) (h5 : T.HeckeCharacterFromIdealValues)
    {a b : 𝓞 K} (ha : a ≠ 0) (hb : b ≠ 0) {N : 𝓞 F} (hN : N ≠ 0) {m n : ℕ} {p : ZMod e × ZMod e} (hp : p ∈ TT m n e)
    (h : ∀ w : RamanujanSelberg.Pl K, algebraMap _ _ N ∉ w.asIdeal → (e : 𝓞 K) ∉ w.asIdeal ∧ a ∉ w.asIdeal ∧ b ∉ w.asIdeal) :
    Aut N (Module.finrank F K) (ind (jacobiHeckeValue D a b p)) := by
  obtain ⟨hi, hj, hij⟩ := ndvd hp
  have he := NeZero.pos e
  have he2 : 2 < e := by
    by_contra; generalize p.1.val = i at *; generalize p.2.val = j at *
    rcases (by omega : e = 1 ∨ e = 2) with rfl | rfl <;> omega
  have := cm (F := F) D.prim he2
  have hz : ∀ τ : K →+* ℂ, IsPrimitiveRoot (τ D.ζ) e := fun τ =>
    (D.prim.map_of_injective RingOfIntegers.coe_injective).map_of_injective τ.injective
  choose t _ ht using fun τ => (hz τ).eq_pow_of_pow_eq_one (hz ι).pow_eq_one
  obtain ⟨s, hs⟩ := h4 K ι e D a he ha
  obtain ⟨s', hs'⟩ := h4 K ι e D b he hb
  have he0 : (e : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.2 he.ne'
  have hd : ∀ τ i, ¬ e ∣ i → ¬ e ∣ t τ * i := fun τ i hi h =>
    hi (((hz ι).pow_eq_one_iff_dvd _).1 (by rw [← ht τ, ← pow_mul, ((hz τ).pow_eq_one_iff_dvd _).2 h]))
  refine induce ((hC F).2.2.2.2 K |>.2 (.inr this)).1 h5 (e ^ 2 * (e * a) ^ s * (e * b) ^ s') _
    (fun τ => ty e p.1.val p.2.val (t τ)) (by simp [*]) (fun τ => ty_add_ty_eq_one_of_dvd_add he ?_ (hd _ _ hi) (hd _ _ hj) (hd _ _ hij))
    (fun x hx hM => ?_) N hN fun w hw => ⟨fun hM => ?_, (unram D.prim (mem_Ov'.2 rfl) (h w hw).1).1⟩
  · have h1 : star (τ D.ζ ^ t (ComplexEmbedding.conjugate τ)) = ι D.ζ := by rw [star_pow]; exact ht _
    rw [← (hz τ).pow_eq_one_iff_dvd, pow_add, ht, ← star_star (_ ^ _), h1]
    exact (Complex.mul_conj' _).trans (by rw [(hz ι).norm'_eq_one he.ne']; simp)
  · simp only [jacobiHeckeValue, mul_pow]
    simp only [pow_right_comm _ _ (placeOrder₃ _ x)]
    rw [fp3 (fin_ord _ hx) (fin_ord _ hx) (fin_ord _ hx), hs x hx (.trans (by simp [dvd_mul_of_dvd_left]) hM),
      hs' x hx (.trans (by simp) hM), one_pow, one_pow, one_mul, one_mul]
    exact h3 K ι e D _ _ t x he hi hj hij (fun τ => (ht τ).symm) hx (.trans (by simp [mul_assoc]) hM)
  · obtain ⟨h1, h2, h3⟩ := h w hw
    have := w.isPrime
    simp only [this.mul_mem_iff_mem_or_mem] at hM
    rcases hM with (hM | hM) | hM <;> have := this.mem_of_pow_mem _ hM <;> simp_all [Ideal.IsPrime.mul_mem_iff_mem_or_mem]
variable {k : Type} [Field k] [Fintype k]
def trm (a b : k) (p : MulChar k ℂ × MulChar k ℂ) : ℂ := (p.1 a)⁻¹ * (p.2 b)⁻¹ * jacobiSum p.1 p.2
theorem term (h2 : T.PowerResidueSymbolExists) (w : RamanujanSelberg.Pl K) (φ : 𝓞 K →+* k) (r : ℕ) (he : (e : 𝓞 K) ∉ w.asIdeal)
    (hφ : RingHom.ker φ = w.asIdeal) (hk : Fintype.card k = Ideal.absNorm w.asIdeal ^ r) {a b : 𝓞 K} (ha : a ∉ w.asIdeal)
    (hb : b ∉ w.asIdeal) : e ∣ Fintype.card k - 1 ∧ ∃ χ : MulChar k ℂ, IsRes ι e φ χ ∧ orderOf χ = e ∧
      ∀ m n, ∀ p ∈ TT m n e, jacobiHeckeValue D a b p w ^ r = -trm (φ a) (φ b) (χ ^ p.1.val, χ ^ p.2.val) := by
  obtain ⟨h0, χ, h1, h3, h4, h5⟩ := (h2 K ι e D.ζ (NeZero.pos e) D.prim).2 D w k φ r he hφ hk
  refine ⟨h3 ▸ χ.orderOf_dvd_card_sub_one, χ, h1, h3, fun m n p hp => ?_⟩
  obtain ⟨hi, hj, hij⟩ := ndvd hp
  have h : ∀ x ∉ w.asIdeal, ∀ i : ZMod e, (D.χ w (Ideal.Quotient.mk _ x) ^ (e - i.val)) ^ r = ((χ ^ i.val) (φ x))⁻¹ :=
    fun x hx i => by
      obtain ⟨u, hu⟩ : IsUnit (φ x) := Ne.isUnit fun h => hx (hφ.le h)
      rw [pow_right_comm, ← h4 x hx, ← hu, MulChar.pow_apply_coe]
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← pow_add, Nat.sub_add_cancel i.val_lt.le, ← MulChar.pow_apply_coe, ← h3, pow_orderOf_eq_one,
        MulChar.one_apply_coe]
  rw [jacobiHeckeValue, mul_pow, mul_pow, h a ha, h b hb, ← h5 _ _ hi hj hij, trm, mul_neg]
theorem res_smul {ζ : 𝓞 K} (hζ : IsPrimitiveRoot ζ e) {φ ψ : 𝓞 K →+* k} (σ : Gal(K/F)) (h : ∀ x, ψ (σ • x) = φ x)
    {χ χ' : MulChar k ℂ} (h1 : IsRes ι e φ χ) (h2 : IsRes ι e ψ χ') (he : φ e ≠ 0) (hk : e ∣ Fintype.card k - 1) :
    χ' = χ ^ (cy hζ σ : ZMod e).val := by
  ext x
  obtain ⟨s, -, hs⟩ := (prim hζ φ he).eq_pow_of_pow_eq_one (ξ := (x : k) ^ ((Fintype.card k - 1) / e))
    (by rw [← pow_mul, Nat.div_mul_cancel hk, FiniteField.pow_card_sub_one_eq_one _ x.ne_zero])
  have h0 : (ζ ^ s) ^ e = 1 := by rw [pow_right_comm, hζ.pow_eq_one, one_pow]
  rw [MulChar.pow_apply_coe, h1 x (ζ ^ s) h0 (by rw [map_pow, hs]) x.ne_zero,
    h2 x (σ • ζ ^ s) (by rw [← smul_pow', h0, smul_one]) (by rw [h, map_pow, hs]) x.ne_zero, smul_pow', smul_eq_pow_cy_val hζ,
    pow_right_comm]
  simp
theorem cyc {χ : MulChar k ℂ} (h : orderOf χ = e) (ψ : MulChar k ℂ) (hψ : ψ ^ e = 1) : ∃ i, χ ^ i = ψ := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := kˣ)
  have h1 : ∀ (θ : MulChar k ℂ) (l : ℕ), θ ^ l = 1 ↔ θ g ^ l = 1 := fun θ l => by
    rw [MulChar.eq_iff hg, MulChar.pow_apply_coe, MulChar.one_apply_coe]
  obtain ⟨i, -, hi⟩ := (⟨(h1 _ _).1 (h ▸ pow_orderOf_eq_one χ), fun l hl => h ▸ orderOf_dvd_of_pow_eq_one ((h1 _ _).2 hl)⟩ :
    IsPrimitiveRoot (χ g) e).eq_pow_of_pow_eq_one ((h1 _ _).1 hψ)
  exact ⟨i, (MulChar.eq_iff hg ..).2 (by rw [MulChar.pow_apply_coe, hi])⟩
end DiagonalCurves.JacobiSumOrbitFactors
end
end
section
open Finset Polynomial NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
namespace DiagonalCurves
namespace JacobiSumOrbitFactors
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {e : ℕ} [NeZero e] {ι : K →+* ℂ}
  (D : Sym K ι e)
theorem TT_smul {m n : ℕ} (c : (ZMod e)ˣ) {p : ZMod e × ZMod e} (hp : p ∈ TT m n e) : c • p ∈ TT m n e := by
  simp only [TT, mem_filter, mem_univ, true_and, Prod.smul_fst, Prod.smul_snd, ← smul_add, smul_comm (_ : ℕ) c,
    smul_eq_zero_iff_eq, Ne] at hp ⊢
  exact hp
theorem TT_free {m n : ℕ} (c : (ZMod e)ˣ) {p : ZMod e × ZMod e} (hp : p ∈ TT m n e) (h : c • p = p) : c = 1 := by
  have := (mem_filter.1 hp).2.2.2.2.2.2 (c - 1 : ZMod e).val (by
    rw [← Nat.cast_smul_eq_nsmul (ZMod e), ZMod.natCast_zmod_val, sub_smul, one_smul, sub_eq_zero]; exact h)
  rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val, sub_eq_zero] at this
  exact Units.ext this
theorem pw [IsCyclotomicExtension {e} F K] (h2 : T.PowerResidueSymbolExists) {a b : 𝓞 F} {v : RamanujanSelberg.Pl F} (he : (e : 𝓞 F) ∉ v.asIdeal)
    (ha : a ∉ v.asIdeal) (hb : b ∉ v.asIdeal) {k : Type} [Field k] [Fintype k] (φ : 𝓞 F →+* k) {r : ℕ}
    (hφ : RingHom.ker φ = v.asIdeal) (hk : Nat.card k = Ideal.absNorm v.asIdeal ^ r) (m n : ℕ) (R : Finset (ZMod e × ZMod e))
    (hR : R ⊆ TT m n e) (hs : ∀ Φ : ZMod e × ZMod e → ℂ, ∑ p ∈ TT m n e, Φ p = ∑ p ∈ R, ∑ σ : Gal(K/F), Φ (cy D.prim σ • p))
    (A : Finset (MulChar k ℂ × MulChar k ℂ)) (hA : ∀ p, p ∈ A ↔ p ∈ Adm m n) :
    ∑ p ∈ R, ((ind (jacobiHeckeValue D (algebraMap _ _ a) (algebraMap _ _ b) p) v).map fun z : ℂ => (√(RamanujanSelberg.q v) * z) ^ r).sum =
      -∑ p ∈ A with orderOf p = e, trm (φ a) (φ b) p := by
  have hn : ∀ w ∈ PlacesAbove₇ K v, ∀ x ∉ v.asIdeal, algebraMap _ (𝓞 K) x ∉ w.asIdeal := fun w hw x hx => by
    have := mem_placesOver_iff_liesOver.1 hw; rwa [Ideal.mem_of_liesOver w.asIdeal] at hx
  have he' : ∀ w ∈ PlacesAbove₇ K v, (e : 𝓞 K) ∉ w.asIdeal := fun w hw => by simpa using hn w hw _ he
  have ht := fun w (hw : w ∈ PlacesAbove₇ K v) (hr : w.asIdeal.inertiaDeg (𝓞 F) ∣ r) ψ hψ =>
    term D h2 w ψ (r / w.asIdeal.inertiaDeg (𝓞 F)) (he' w hw) hψ (by
      have := mem_placesOver_iff_liesOver.1 hw
      rw [← Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal, ← pow_mul, Nat.mul_div_cancel' hr, ← hk,
        Nat.card_eq_fintype_card]) (hn w hw a ha) (hn w hw b hb)
  simp only [ind_pow]
  have := IsCyclotomicExtension.isGalois {e} F K
  by_cases h : e ∣ Fintype.card k - 1
  · have hd : ∀ w ∈ PlacesAbove₇ K v, w.asIdeal.inertiaDeg (𝓞 F) ∣ r := fun w hw =>
      dvd_of D.prim hw (he' w hw) (by rwa [← hk, Nat.card_eq_fintype_card])
    obtain ⟨P, hP, hP'⟩ := v.asIdeal.nonempty_primesOver (S := 𝓞 K)
    let w₀ : RamanujanSelberg.Pl K := ⟨P, hP, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
    have h0 : w₀ ∈ PlacesAbove₇ K v := mem_placesOver_iff_liesOver.2 hP'
    obtain ⟨ψ, h3, h4⟩ := extend h0 φ hφ hk (hd _ h0)
    obtain ⟨-, χ, h5, h6, -⟩ := ht _ h0 (hd _ h0) ψ h3
    let u : Gal(K/F) → RamanujanSelberg.Pl K := fun σ => ⟨σ • P, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot _⟩
    have hu : ∀ σ, u σ ∈ PlacesAbove₇ K v := fun σ => mem_placesOver_iff_liesOver.2 (inferInstanceAs ((σ • P).LiesOver _))
    rw [transfer m n e A hA χ h6 (cyc h6), hs, ← sum_neg_distrib]
    refine sum_congr rfl fun p hp => ?_
    rw [sum_inertiaDeg_mul_eq_sum_gal D.prim h0 he u fun _ => rfl, ← sum_neg_distrib]
    refine sum_congr rfl fun σ _ => ?_
    obtain ⟨-, χ', h7, -, h8⟩ := ht _ (hu σ) (hd _ (hu σ)) (ψ.comp (MulSemiringAction.toRingHom _ _ σ⁻¹)) (by
      ext x; exact (SetLike.ext_iff.1 h3 _).trans Ideal.mem_pointwise_smul_iff_inv_smul_mem.symm)
    have h9 : ∀ i : ZMod e, (χ ^ (cy D.prim σ : ZMod e).val) ^ i.val = χ ^ (cy D.prim σ • i).val := fun i => by
      rw [← pow_mul, Units.smul_def, smul_eq_mul, ZMod.val_mul, ← pow_eq_pow_mod _ (h6 ▸ pow_orderOf_eq_one χ)]
    rw [if_pos (hd _ (hu σ)), h8 m n p (hR hp), res_smul D.prim σ (by simp) h5 h7 (fun h => he' _ h0 (h3.le h)) h, h9, h9]
    simp [h4, smul_algebraMap]
  · rw [sum_eq_zero, sum_eq_zero, neg_zero]
    · refine fun p hp => absurd ((mem_filter.1 hp).2 ▸ orderOf_dvd_of_pow_eq_one (Prod.ext ?_ ?_)) h <;>
        exact orderOf_dvd_iff_pow_eq_one.1 (MulChar.orderOf_dvd_card_sub_one ..)
    · refine fun p _ => sum_eq_zero fun w hw => mul_eq_zero_of_right _ (if_neg fun hr => h ?_)
      obtain ⟨ψ, h3, -⟩ := extend hw φ hφ hk hr
      exact (ht _ hw hr ψ h3).1
theorem level [IsTotallyReal F] (hC : RamanujanSelberg.TotallyRealFunctorialityTheorem) (h2 : T.PowerResidueSymbolExists) (h3 : T.WeilJacobiSumHeckeChar) (h4 : T.PowerResidueIsRayClassChar) (h5 : T.HeckeCharacterFromIdealValues) (m n e : ℕ) [NeZero e]
    {a b N : 𝓞 F} (ha : a ≠ 0) (hb : b ≠ 0) (hN : N ≠ 0) (h : (e : 𝓞 F) ∣ N ∧ a ∣ N ∧ b ∣ N) :
    ∃ α, Aut N (TT m n e).card α ∧ ∀ v : RamanujanSelberg.Pl F, N ∉ v.asIdeal → ∀ (k : Type) [Field k] [Fintype k] (φ : 𝓞 F →+* k) (r : ℕ),
      RingHom.ker φ = v.asIdeal → Nat.card k = Ideal.absNorm v.asIdeal ^ r → ∀ A : Finset (MulChar k ℂ × MulChar k ℂ),
      (∀ p, p ∈ A ↔ p ∈ Adm m n) →
      ((α v).map fun z : ℂ => (√(RamanujanSelberg.q v) * z) ^ r).sum = -∑ p ∈ A with orderOf p = e, trm (φ a) (φ b) p := by
  let K := CyclotomicField e F
  have : IsCyclotomicExtension {e} F K := CyclotomicField.isCyclotomicExtension e F
  have : NumberField K := IsCyclotomicExtension.numberField {e} F K
  have := IsCyclotomicExtension.isGalois {e} F K
  let ι : K →+* ℂ := Classical.choice inferInstance
  obtain ⟨⟨D, -⟩, -⟩ := h2 K ι e _ (NeZero.pos e) (IsCyclotomicExtension.zeta_spec e F K).toInteger_isPrimitiveRoot
  let := MulAction.compHom (ZMod e × ZMod e) (cy (F := F) D.prim)
  obtain ⟨R, hR, hs⟩ := orbits (G := Gal(K/F)) (TT m n e) (fun σ p hp => TT_smul _ hp)
    fun σ p hp h => cy_injective D.prim ((TT_free _ hp h).trans (map_one _).symm)
  have hc : (TT m n e).card = ∑ _ : R, Module.finrank F K := by
    have := hs fun _ => 1
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank] at this
    simpa using mod_cast this
  refine ⟨_, hc ▸ Aut.sum fun p : R => block D hC h3 h4 h5 (a := algebraMap _ _ a) (b := algebraMap _ _ b) (by simpa)
    (by simpa) hN (hR p.2) fun w hw => ⟨mt (w.asIdeal.mem_of_dvd (by simpa using map_dvd (algebraMap _ (𝓞 K)) h.1)) hw,
      mt (w.asIdeal.mem_of_dvd (map_dvd _ h.2.1)) hw, mt (w.asIdeal.mem_of_dvd (map_dvd _ h.2.2)) hw⟩,
    fun v hv k _ _ φ r hφ hk A hA => ?_⟩
  rw [multiset_map_finset_sum₂₂, Multiset.sum_sum, ← pw D h2 (mt (v.asIdeal.mem_of_dvd h.1) hv) (mt (v.asIdeal.mem_of_dvd h.2.1) hv)
    (mt (v.asIdeal.mem_of_dvd h.2.2) hv) φ hφ hk m n R hR hs A hA]
  exact sum_coe_sort R fun p => ((ind (jacobiHeckeValue D _ _ p) v).map _).sum
end JacobiSumOrbitFactors
open JacobiSumOrbitFactors in
theorem main_of (hC : RamanujanSelberg.TotallyRealFunctorialityTheorem) (h1 : T.WeilDiagonalPointCount) (h2 : T.PowerResidueSymbolExists) (h3 : T.WeilJacobiSumHeckeChar) (h4 : T.PowerResidueIsRayClassChar) (h5 : T.HeckeCharacterFromIdealValues) : Main := by
  intro F _ _ _ m n g a b hm hn ha hb hg
  have : ∀ e : (m * n).divisors, NeZero (e : ℕ) := fun e => ⟨(Nat.pos_of_mem_divisors e.2).ne'⟩
  choose α h6 h7 using fun e : (m * n).divisors => level hC h2 h3 h4 h5 m n e ha hb (N := (m * n * a * b : 𝓞 F))
    (by simp [ha, hb, hm.ne', hn.ne']) ⟨((by simpa using Nat.cast_dvd_cast (α := 𝓞 F) (Nat.dvd_of_mem_divisors e.2) : _ ∣ (m * n : 𝓞 F)).mul_right _).mul_right _,
      (dvd_mul_left ..).mul_right _, dvd_mul_left ..⟩
  have hr : ∑ e : (m * n).divisors, (TT m n e).card = 2 * g := by
    obtain ⟨A, hA, hc⟩ := count hm hn
    have := split hm hn A hA fun _ => 1
    rw [sum_congr rfl fun (e : (m * n).divisors) _ => transfer m n e A hA _
      (Complex.isPrimitiveRoot_exp e (NeZero.ne _)).eq_orderOf.symm (fun x hx =>
        ((Complex.isPrimitiveRoot_exp e (NeZero.ne _)).eq_pow_of_pow_eq_one hx).imp fun _ h => h.2) _] at this
    simp only [sum_const, nsmul_eq_mul, mul_one] at this
    norm_cast at this; omega
  obtain ⟨⟨S, s1, s2, s3, s4⟩, hL⟩ := hr ▸ Aut.sum h6
  refine ⟨S, _, s1, s2, fun τ => ?_, fun v hv => ⟨s4 v hv, fun k _ φ r _ hφ hk => ?_⟩, hL⟩
  · obtain ⟨Z, hZ, h⟩ := s3 τ
    rw [mul_smul, two_smul] at h
    convert hZ
    ext x; have := congrArg (Multiset.count x) h
    simp only [Multiset.count_add] at this; omega
  · have : Finite k := Nat.finite_of_card_ne_zero (by have := one_lt v; rw [hk]; positivity)
    let := Fintype.ofFinite k
    have h0 : φ (m * n * a * b) ≠ 0 := fun h => hv (hφ.le h)
    simp only [map_mul, map_natCast, Ne, mul_eq_zero, not_or] at h0
    have hf : (Adm (C := MulChar k ℂ) m n).Finite := Set.toFinite _
    rw [h1 k m n _ _ h0.1.1.1 h0.1.1.2 h0.1.2 h0.2, multiset_map_finset_sum₂₂, Multiset.sum_sum,
      sum_congr rfl fun e _ => h7 e v hv k φ r hφ hk hf.toFinset fun _ => hf.mem_toFinset, sum_neg_distrib,
      ← split hm hn _ fun _ => hf.mem_toFinset, sub_neg_eq_add, ← Nat.card_eq_fintype_card, hk, RamanujanSelberg.q]
    push_cast
    exact congrArg _ (finsum_mem_eq_finite_toFinset_sum _ hf)
end DiagonalCurves
end
end
section
open Finset
open scoped Classical
noncomputable section
namespace DiagonalCurves.JacobiSumHasseDavenport
variable {k : Type} [Field k] [Fintype k]

theorem aff_eq (m n : ℕ) (a b : k) : Nat.card {p : k × k // a * p.1 ^ m + b * p.2 ^ n = 1} =
    ∑ u : k, (univ.filter fun x : k => a * x ^ m = u).card * (univ.filter fun y : k => b * y ^ n = 1 - u).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    card_eq_sum_card_fiberwise (f := fun p : k × k => a * p.1 ^ m) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun u _ => ?_
  rw [← card_product]
  congr 1
  ext ⟨x, y⟩
  simp only [mem_filter, mem_univ, true_and, mem_product]
  constructor
  · rintro ⟨h1, rfl⟩; exact ⟨rfl, by linear_combination h1⟩
  · rintro ⟨rfl, h2⟩; exact ⟨by linear_combination h2, rfl⟩

theorem aff_chars {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {a b : k} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.card {p : k × k // a * p.1 ^ m + b * p.2 ^ n = 1} : ℂ) =
      ∑ χ ∈ CharsOrderDividing k m, ∑ ψ ∈ CharsOrderDividing k n, (χ a)⁻¹ * (ψ b)⁻¹ * jacobiSum χ ψ +
        ∑ χ ∈ CharsOrderDividing k m, (χ a)⁻¹ + ∑ ψ ∈ CharsOrderDividing k n, (ψ b)⁻¹ := by
  rw [aff_eq]
  push_cast
  simp_rw [countA hm ha, countA hn hb]
  simp_rw [add_mul, mul_add, sum_add_distrib]
  have i1 : ∑ u : k, (∑ χ ∈ CharsOrderDividing k m, (χ a)⁻¹ * χ u) * ∑ ψ ∈ CharsOrderDividing k n, (ψ b)⁻¹ * ψ (1 - u) =
      ∑ χ ∈ CharsOrderDividing k m, ∑ ψ ∈ CharsOrderDividing k n, (χ a)⁻¹ * (ψ b)⁻¹ * jacobiSum χ ψ := by
    simp_rw [sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun χ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun ψ _ => ?_
    rw [jacobiSum, mul_sum]
    exact sum_congr rfl fun u _ => by ring
  have i2 : ∑ u : k, (∑ χ ∈ CharsOrderDividing k m, (χ a)⁻¹ * χ u) * (if 1 - u = 0 then (1 : ℂ) else 0) = ∑ χ ∈ CharsOrderDividing k m, (χ a)⁻¹ := by
    rw [sum_eq_single 1 (fun u _ hu => by rw [if_neg (sub_ne_zero.2 (Ne.symm hu)), mul_zero]) (by simp)]
    simp
  have i3 : ∑ u : k, (if u = 0 then (1 : ℂ) else 0) * ∑ ψ ∈ CharsOrderDividing k n, (ψ b)⁻¹ * ψ (1 - u) = ∑ ψ ∈ CharsOrderDividing k n, (ψ b)⁻¹ := by
    rw [sum_eq_single 0 (fun u _ hu => by rw [if_neg hu, zero_mul]) (by simp)]
    simp
  have i4 : ∑ u : k, (if u = 0 then (1 : ℂ) else 0) * (if 1 - u = 0 then (1 : ℂ) else 0) = 0 := by
    refine sum_eq_zero fun u _ => ?_
    by_cases h : u = 0 <;> simp [h]
  rw [i1, i2, i3, i4]
  ring

theorem row {n : ℕ} (hn : 0 < n) {a b : k} (ha : a ≠ 0) (hb : b ≠ 0) (χ : MulChar k ℂ) :
    ∑ ψ ∈ CharsOrderDividing k n, (χ a)⁻¹ * (ψ b)⁻¹ * jacobiSum χ ψ =
      ∑ ψ ∈ CharsOrderDividing k n, (if ψ ≠ 1 ∧ χ ≠ 1 ∧ χ * ψ ≠ 1 then (χ a)⁻¹ * (ψ b)⁻¹ * jacobiSum χ ψ else 0) - (χ a)⁻¹ -
        (if χ ^ n = 1 then χ (-b / a) else 0) +
        if χ = 1 then (Fintype.card k : ℂ) + 1 - ∑ ψ ∈ CharsOrderDividing k n, (ψ b)⁻¹ else 0 := by
  have h1n : (1 : MulChar k ℂ) ∈ CharsOrderDividing k n := mem_Cm.2 (one_pow n)
  have hone : ∀ {c : k}, c ≠ 0 → (1 : MulChar k ℂ) c = 1 := fun hc => MulChar.one_apply (IsUnit.mk0 _ hc)
  by_cases hχ : χ = 1
  · subst hχ
    have e : ∀ ψ ∈ CharsOrderDividing k n, (((1 : MulChar k ℂ) a)⁻¹ * (ψ b)⁻¹ * jacobiSum 1 ψ) =
        -(ψ b)⁻¹ + if ψ = 1 then (Fintype.card k : ℂ) - 1 else 0 := fun ψ _ => by
      rw [hone ha, inv_one, one_mul]
      by_cases hψ : ψ = 1
      · subst hψ
        rw [jacobiSum_one_one, if_pos rfl, hone hb]; ring
      · rw [jacobiSum_one_nontrivial hψ, if_neg hψ]; ring
    rw [sum_congr rfl e, sum_add_distrib, sum_ite_eq', if_pos h1n, sum_neg_distrib, hone ha,
      hone (div_ne_zero (neg_ne_zero.2 hb) ha)]
    simp
    ring
  · have hinv : χ⁻¹ ≠ 1 := fun h => hχ (inv_eq_one.1 h)
    have e : ∀ ψ ∈ CharsOrderDividing k n, ((χ a)⁻¹ * (ψ b)⁻¹ * jacobiSum χ ψ) =
        (if ψ ≠ 1 ∧ χ ≠ 1 ∧ χ * ψ ≠ 1 then (χ a)⁻¹ * (ψ b)⁻¹ * jacobiSum χ ψ else 0) +
        (if ψ = 1 then -(χ a)⁻¹ else 0) + (if ψ = χ⁻¹ then -χ (-b / a) else 0) := fun ψ _ => by
      by_cases h1 : ψ = 1
      · subst h1
        rw [if_neg (by simp), if_pos rfl, if_neg (Ne.symm hinv), jacobiSum_comm, jacobiSum_one_nontrivial hχ, hone hb]
        ring
      · by_cases h2 : ψ = χ⁻¹
        · subst h2
          rw [if_neg (by simp), if_neg h1, if_pos rfl, jacobiSum_nontrivial_inv hχ]
          have e1 : χ⁻¹ b = (χ b)⁻¹ := by rw [MulChar.inv_apply', inv_app χ hb]
          have e2 : χ (-b / a) = χ (-1) * χ b * (χ a)⁻¹ := by
            rw [div_eq_mul_inv, neg_eq_neg_one_mul b, map_mul, map_mul, inv_app χ ha]
          rw [e1, inv_inv, e2]; ring
        · have h3 : χ * ψ ≠ 1 := fun h => h2 (eq_inv_of_mul_eq_one_right h)
          rw [if_pos ⟨h1, hχ, h3⟩, if_neg h1, if_neg h2]; ring
    have hmem : χ⁻¹ ∈ CharsOrderDividing k n ↔ χ ^ n = 1 := by rw [mem_Cm, inv_pow, inv_eq_one]
    rw [sum_congr rfl e, sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq', if_pos h1n, if_neg hχ]
    by_cases h : χ ^ n = 1
    · rw [if_pos (hmem.2 h), if_pos h]; ring
    · rw [if_neg (fun e => h (hmem.1 e)), if_neg h]; ring

theorem cnt_aux (k : Type) [Field k] [Fintype k] (m n : ℕ) (a b : k) (hm : (m : k) ≠ 0) (hn : (n : k) ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) : (projectiveDiagonalCurvePointCount m n a b : ℂ) = Fintype.card k + 1 + ∑ᶠ p ∈ {p : MulChar k ℂ × MulChar k ℂ | p.1 ^ m = 1 ∧
      p.2 ^ n = 1 ∧ p.1 ≠ 1 ∧ p.2 ≠ 1 ∧ p.1 * p.2 ≠ 1}, (p.1 a)⁻¹ * (p.2 b)⁻¹ * jacobiSum p.1 p.2 := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => hm (by simp [h])
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => hn (by simp [h])
  have hd0 : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left _ hm0
  have ht : -b / a ≠ 0 := div_ne_zero (neg_ne_zero.2 hb) ha
  have hinf : (Nat.card {z : k // a * z ^ Nat.gcd m n + b = 0} : ℂ) = ∑ χ ∈ CharsOrderDividing k m, if χ ^ n = 1 then χ (-b / a) else 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← sum_filter]
    have e1 : (univ.filter fun z : k => a * z ^ Nat.gcd m n + b = 0) = univ.filter fun z : k => z ^ Nat.gcd m n = -b / a := by
      ext z; simp only [mem_filter, mem_univ, true_and]
      rw [eq_div_iff ha]
      constructor <;> intro h <;> linear_combination h
    have e2 : (CharsOrderDividing k m).filter (· ^ n = 1) = CharsOrderDividing k (Nat.gcd m n) := by
      ext χ; simp only [mem_filter, mem_Cm]
      exact pow_gcd_eq_one.symm
    rw [e1, count hd0 ht, e2]
  have h1m : (1 : MulChar k ℂ) ∈ CharsOrderDividing k m := mem_Cm.2 (one_pow m)
  have hS : {p : MulChar k ℂ × MulChar k ℂ | p.1 ^ m = 1 ∧ p.2 ^ n = 1 ∧ p.1 ≠ 1 ∧ p.2 ≠ 1 ∧ p.1 * p.2 ≠ 1} =
      ↑((CharsOrderDividing k m ×ˢ CharsOrderDividing k n).filter fun p => p.2 ≠ 1 ∧ p.1 ≠ 1 ∧ p.1 * p.2 ≠ 1) := by
    ext p; simp only [Set.mem_setOf_eq, coe_filter, mem_product, mem_Cm]; tauto
  rw [hS, finsum_mem_coe_finset, sum_filter, sum_product, projectiveDiagonalCurvePointCount]
  push_cast
  rw [aff_chars hm0 hn0 ha hb, hinf, sum_congr rfl fun χ _ => row hn0 ha hb χ]
  simp only [sum_add_distrib, sum_sub_distrib]
  rw [sum_ite_eq', if_pos h1m]
  ring
end DiagonalCurves.JacobiSumHasseDavenport
end
end
section
noncomputable section
namespace DiagonalCurves.JacobiSumHeckeCharacter

lemma infinityType_congr_of_modEq {e i j a b : ℕ} (h : a ≡ b [MOD e]) : ty e i j a = ty e i j b := by
  have h1 : (a * i) % e = (b * i) % e := h.mul_right i
  have h2 : (a * j) % e = (b * j) % e := h.mul_right j
  simp only [ty, h1, h2]

lemma ty_mul_left_eq {c e A B u : ℕ} (hc : 0 < c) : ty (c * e) (c * A) (c * B) u = ty e A B u := by
  have h1 : ∀ A, (u * (c * A)) % (c * e) = c * ((u * A) % e) := fun A => by
    rw [← Nat.mul_mod_mul_left]; congr 1; ring
  simp only [ty, h1, ← Nat.mul_add, Nat.mul_lt_mul_left hc]

lemma infinityType_mul_index {e i j t u : ℕ} : ty e (t * i) (t * j) u = ty e i j (t * u) := by
  have h1 : ∀ i, u * (t * i) = t * u * i := fun i => by ring
  simp only [ty, h1]

variable {p : ℕ} [Fact p.Prime]

lemma padicComplex_norm_natCast_le_one₄ (n : ℕ) : ‖(n : PadicAlgClosureField p)‖ ≤ 1 :=
  padicComplex_norm_le_one_of_isIntegral (by simpa using isIntegral_algebraMap (R := ℤ) (A := PadicAlgClosureField p) (x := (n : ℤ)))

lemma norm_pred {f : ℕ} (hf : f ≠ 0) : ‖((p ^ f - 1 : ℕ) : PadicAlgClosureField p)‖ = 1 := by
  have hp := (Fact.out : p.Prime).one_lt
  have h1 : 1 ≤ p ^ f := Nat.one_le_pow _ _ (by omega)
  have h2 : ‖(p : PadicAlgClosureField p) ^ f‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) norm_p_lt hf
  have h3 := norm_one_of_sub (a := -((p ^ f - 1 : ℕ) : PadicAlgClosureField p)) (b := (p : PadicAlgClosureField p) ^ f) (by rw [norm_neg]; exact padicComplex_norm_natCast_le_one₄ _) h2
    (by rw [Nat.cast_sub h1]; push_cast; ring)
  rwa [norm_neg] at h3

theorem stickelberger_norm_jacobiSum (hS : T.StickelbergerTeichmuller) (jj : ℂ ≃+* PadicAlgClosureField p) {R : Type} [CommRing R] {k : Type} [Field k] [Fintype k]
    (φ : R →+* k) (hφ : Function.Surjective φ) (θ : R →+* PadicAlgClosureField p) (hθ : ∀ y, ‖θ y‖ ≤ 1)
    (hk : ∀ y, φ y = 0 ↔ ‖θ y‖ < 1) {f : ℕ} (hc : Fintype.card k = p ^ f) (χ : MulChar k ℂ) {e : ℕ} (he0 : 0 < e)
    (hoe : orderOf χ = e) {t : ℕ} (ht : t.Coprime e)
    (hroot : ∀ y, φ y ≠ 0 → ∃ ξ : R, ξ ^ e = 1 ∧ φ (ξ - y ^ ((p ^ f - 1) / e)) = 0 ∧ jj (χ (φ y)) = θ ξ ^ t)
    {i j : ℕ} (hi : ¬ e ∣ i) (hj : ¬ e ∣ j) (hij : ¬ e ∣ i + j) :
    ‖jj (jacobiSum (χ ^ i) (χ ^ j))‖ = (p : ℝ)⁻¹ ^ ∑ s ∈ Finset.range f, ty e i j (t * p ^ s) := by
  classical
  obtain ⟨ω, key, hord, hadd, hneg⟩ := teich k hc φ hφ θ hθ hk
  have hq : 2 ≤ p ^ f := by rw [← hc]; exact Fintype.one_lt_card
  have hf : f ≠ 0 := fun h => by simp [h] at hq
  have hpow : ∀ u : kˣ, u ^ (p ^ f - 1) = 1 := fun u => by
    have := pow_card_eq_one (x := u)
    rwa [Fintype.card_units, hc] at this
  have hdvd : e ∣ p ^ f - 1 := hoe ▸ orderOf_dvd_of_pow_eq_one (by
    ext u
    rw [MulChar.pow_apply_coe, ← map_pow, ← Units.val_pow_eq_pow_val, hpow, Units.val_one, map_one, MulChar.one_apply_coe])
  obtain ⟨c, hce⟩ := hdvd
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h] at hce; omega
    · exact h
  have hcd : (p ^ f - 1) / e = c := by rw [hce]; exact Nat.mul_div_cancel_left c he0
  have hne : ‖(e : PadicAlgClosureField p)‖ = 1 := by
    have h1 := norm_pred (p := p) hf
    rw [hce, Nat.cast_mul, norm_mul] at h1
    refine le_antisymm (padicComplex_norm_natCast_le_one₄ e) (not_lt.1 fun h2 => ?_)
    have := (mul_le_of_le_one_right (norm_nonneg _) (padicComplex_norm_natCast_le_one₄ (p := p) c)).trans_lt h2
    exact absurd h1 this.ne
  have hch : χ.ringHomComp (jj : ℂ →+* PadicAlgClosureField p) = ω ^ (c * t) := by
    ext u
    obtain ⟨y, hy⟩ := hφ (u : k)
    have hy0 : φ y ≠ 0 := hy ▸ u.ne_zero
    obtain ⟨ξ, h1, h2, h3⟩ := hroot y hy0
    rw [hcd] at h2
    rw [MulChar.ringHomComp_apply, MulChar.pow_apply_coe, ← hy]
    show jj (χ (φ y)) = _
    rw [h3, pow_mul]
    congr 1
    have hω1 : ω ^ (p ^ f - 1) = 1 := hord ▸ pow_orderOf_eq_one ω
    have hωn : ω (φ y) ^ (p ^ f - 1) = 1 := by
      have := congrArg (fun χ : MulChar k (PadicAlgClosureField p) => χ u) hω1
      simpa [MulChar.pow_apply_coe, hy] using this
    have hnω : ‖ω (φ y)‖ = 1 := norm_root (by omega) hωn
    have h4 := pow_close hnω.le (hθ y) (key y hy0) c
    have h5 := (hk _).1 h2
    rw [map_sub, map_pow] at h5
    refine (eq_of_close he0 hne (a := ω (φ y) ^ c) (by rw [← pow_mul, mul_comm c e, ← hce, hωn])
      (b := θ ξ) (by rw [← map_pow, h1, map_one]) ?_).symm
    have : ω (φ y) ^ c - θ ξ = (ω (φ y) ^ c - θ y ^ c) - (θ ξ - θ y ^ c) := by ring
    rw [this]; exact padicComplex_norm_sub_lt h4 h5
  have e1 : jj (jacobiSum (χ ^ i) (χ ^ j)) = jacobiSum (ω ^ (c * t * i)) (ω ^ (c * t * j)) := by
    have := jacobiSum_ringHomComp (χ ^ i) (χ ^ j) (jj : ℂ →+* PadicAlgClosureField p)
    rw [← MulChar.ringHomComp_pow, ← MulChar.ringHomComp_pow, hch, ← pow_mul, ← pow_mul] at this
    exact this.symm
  have hnd : ∀ a, ¬ e ∣ a → ¬ p ^ f - 1 ∣ c * t * a := fun a ha h => by
    rw [hce, mul_comm e c, mul_assoc, Nat.mul_dvd_mul_iff_left hc0] at h
    exact ha (Nat.Coprime.dvd_of_dvd_mul_left ht.symm h)
  rw [e1, hS p k f ω _ _ hc hadd hneg hord (hnd i hi) (hnd j hj) (by rw [← Nat.mul_add]; exact hnd _ hij)]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hce, mul_comm e c, mul_assoc, mul_assoc, ty_mul_left_eq hc0, infinityType_mul_index]
end DiagonalCurves.JacobiSumHeckeCharacter
end
end
section
open NumberField IsDedekindDomain
noncomputable section
namespace DiagonalCurves.JacobiSumHeckeCharacter
variable {K : Type} [Field K] [NumberField K]

lemma ord_zero {w : RamanujanSelberg.Pl K} {x : 𝓞 K} (h : x ∉ w.asIdeal) : placeOrder₃ w x = 0 :=
  multiplicity_eq_zero_of_not_dvd (by rwa [Ideal.dvd_span_singleton])

open scoped Classical in
lemma ord_eq_count (w : RamanujanSelberg.Pl K) {x : 𝓞 K} (hx : x ≠ 0) :
    placeOrder₃ w x = (Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {x})).factors := by
  have hI : Associates.mk (Ideal.span {x}) ≠ 0 := by
    simpa [Associates.mk_ne_zero] using hx
  have key : ∀ n, w.asIdeal ^ n ∣ Ideal.span {x} ↔
      n ≤ (Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {x})).factors := fun n => by
    rw [← Associates.prime_pow_dvd_iff_le hI w.associates_irreducible, ← Associates.mk_pow, Associates.mk_le_mk_iff_dvd]
  exact multiplicity_eq_of_dvd_of_not_dvd ((key _).2 le_rfl) (fun h => by have := (key _).1 h; omega)

lemma finite_places_mem {x : 𝓞 K} (hx : x ≠ 0) : {w : RamanujanSelberg.Pl K | x ∈ w.asIdeal}.Finite := by
  have := Ideal.finite_factors (R := 𝓞 K) (I := Ideal.span {x}) (by simpa using hx)
  simpa [Ideal.dvd_span_singleton] using this

def WW {x : 𝓞 K} (hx : x ≠ 0) : Finset (RamanujanSelberg.Pl K) := (finite_places_mem hx).toFinset

lemma mem_placesDividing {x : 𝓞 K} (hx : x ≠ 0) {w : RamanujanSelberg.Pl K} : w ∈ WW hx ↔ x ∈ w.asIdeal := by simp [WW]

lemma span_fact {x : 𝓞 K} (hx : x ≠ 0) : Ideal.span {x} = ∏ w ∈ WW hx, w.asIdeal ^ placeOrder₃ w x := by
  classical
  have hI : Ideal.span {x} ≠ 0 := by simpa using hx
  have h1 := Ideal.finprod_heightOneSpectrum_factorization hI
  rw [← h1]
  rw [finprod_eq_prod_of_mulSupport_subset (s := WW hx)]
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [ord_eq_count w hx, HeightOneSpectrum.maxPowDividing]
  · intro w hw
    by_contra hc
    have hxw : x ∉ w.asIdeal := fun h => hc (by simpa [mem_placesDividing] using h)
    apply hw
    have h2 := ord_zero hxw
    rw [ord_eq_count w hx] at h2
    simp [HeightOneSpectrum.maxPowDividing, h2]

lemma exists_gen (w : RamanujanSelberg.Pl K) : ∃ π : 𝓞 K, Ideal.span {π} = w.asIdeal ^ Fintype.card (ClassGroup (𝓞 K)) := by
  set h := Fintype.card (ClassGroup (𝓞 K))
  have hw : w.asIdeal ∈ nonZeroDivisors (Ideal (𝓞 K)) := mem_nonZeroDivisors_of_ne_zero w.ne_bot
  have h1 : ClassGroup.mk0 (⟨w.asIdeal, hw⟩ ^ h) = 1 := by rw [map_pow]; exact pow_card_eq_one
  have h2 : (w.asIdeal ^ h) ∈ nonZeroDivisors (Ideal (𝓞 K)) := pow_mem hw h
  have h3 : (w.asIdeal ^ h).IsPrincipal := (ClassGroup.mk0_eq_one_iff h2).1 h1
  obtain ⟨π, hπ⟩ := h3.principal
  exact ⟨π, by rw [hπ]⟩

variable {p : ℕ} [Fact p.Prime]

def Iθ (θ : 𝓞 K →+* PadicAlgClosureField p) (hθ : ∀ y, ‖θ y‖ ≤ 1) : Ideal (𝓞 K) where
  carrier := {y | ‖θ y‖ < 1}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_setOf_eq, map_add] at *; exact padicComplex_norm_add_lt₂ ha hb
  zero_mem' := by simp
  smul_mem' := fun c y hy => by
    simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul, norm_mul] at *
    exact (mul_le_of_le_one_left (norm_nonneg _) (hθ c)).trans_lt hy

lemma Iθ_prime (θ : 𝓞 K →+* PadicAlgClosureField p) (hθ : ∀ y, ‖θ y‖ ≤ 1) : (Iθ θ hθ).IsPrime where
  ne_top' := fun h => by
    have : (1 : 𝓞 K) ∈ Iθ θ hθ := h ▸ Submodule.mem_top
    have h2 : ‖θ 1‖ < 1 := this
    simp at h2
  mem_or_mem' := fun {a b} hab => by
    by_contra hc
    push Not at hc
    have h1 : ¬ ‖θ a‖ < 1 := hc.1
    have h2 : ¬ ‖θ b‖ < 1 := hc.2
    have h3 : ‖θ (a * b)‖ < 1 := hab
    rw [map_mul, norm_mul, le_antisymm (hθ a) (not_lt.1 h1), le_antisymm (hθ b) (not_lt.1 h2)] at h3
    norm_num at h3

lemma induces {θ : 𝓞 K →+* PadicAlgClosureField p} (hθ : ∀ y, ‖θ y‖ ≤ 1) {w : RamanujanSelberg.Pl K} {π : 𝓞 K} {h : ℕ}
    (hπ : Ideal.span {π} = w.asIdeal ^ h) (h1 : ‖θ π‖ < 1) (y : 𝓞 K) : y ∈ w.asIdeal ↔ ‖θ y‖ < 1 := by
  have hP := Iθ_prime θ hθ
  have h2 : w.asIdeal ^ h ≤ Iθ θ hθ := by
    rw [← hπ, Ideal.span_singleton_le_iff_mem]; exact h1
  have hw0 : h ≠ 0 := fun h0 => by
    rw [h0, pow_zero, Ideal.one_eq_top] at h2
    exact hP.ne_top (top_le_iff.1 h2)
  have h3 : w.asIdeal ≤ Iθ θ hθ := hP.le_of_pow_le h2
  have h4 := (w.isPrime.isMaximal w.ne_bot).eq_of_le hP.ne_top h3
  rw [h4]; rfl
end DiagonalCurves.JacobiSumHeckeCharacter
end
end
section
open NumberField IsDedekindDomain
noncomputable section
namespace DiagonalCurves.JacobiSumHeckeCharacter
variable {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ} {e : ℕ} {p : ℕ} [Fact p.Prime]

def th (jj : ℂ ≃+* PadicAlgClosureField p) (τ : K →+* ℂ) : 𝓞 K →+* PadicAlgClosureField p := ((jj : ℂ →+* PadicAlgClosureField p).comp τ).comp (algebraMap (𝓞 K) K)

lemma th_le (jj : ℂ ≃+* PadicAlgClosureField p) (τ : K →+* ℂ) (y : 𝓞 K) : ‖th jj τ y‖ ≤ 1 :=
  padicComplex_norm_le_one_of_isIntegral (map_isIntegral_int (th jj τ) (Algebra.IsIntegral.isIntegral y))

lemma th_apply (jj : ℂ ≃+* PadicAlgClosureField p) (τ : K →+* ℂ) (y : 𝓞 K) : th jj τ y = jj (τ y) := rfl

lemma char_int {k : Type} [Field k] [Fintype k] (ψ : MulChar k ℂ) (y : k) : IsIntegral ℤ (ψ y) := by
  by_cases hy : y = 0
  · rw [hy, MulChar.map_zero]; exact isIntegral_zero
  · have h1 : ψ y ^ (Fintype.card k - 1) = 1 := by
      rw [← map_pow, FiniteField.pow_card_sub_one_eq_one y hy, map_one]
    have h2 : 0 < Fintype.card k - 1 := by have := Fintype.one_lt_card (α := k); omega
    exact IsIntegral.of_pow h2 (h1 ▸ isIntegral_one)

lemma jac_int {k : Type} [Field k] [Fintype k] (ψ φ : MulChar k ℂ) : IsIntegral ℤ (jacobiSum ψ φ) :=
  IsIntegral.sum _ fun _ _ => (char_int _ _).mul (char_int _ _)

lemma J_int (D : Sym K ι e) (i j : ℕ) (w : RamanujanSelberg.Pl K) : IsIntegral ℤ (D.J i j w) := by
  have hmax : w.asIdeal.IsMaximal := w.isPrime.isMaximal w.ne_bot
  letI := Ideal.Quotient.field w.asIdeal
  letI := D.fin w
  exact (jac_int (D.χ w ^ i) (D.χ w ^ j)).neg

theorem order_chi (hY : T.PowerResidueSymbolExists) (D : Sym K ι e) (he0 : 0 < e) (w : RamanujanSelberg.Pl K) (hew : (e : 𝓞 K) ∉ w.asIdeal) :
    orderOf (D.χ w) = e ∧ e ∣ Ideal.absNorm w.asIdeal - 1 := by
  have hmax : w.asIdeal.IsMaximal := w.isPrime.isMaximal w.ne_bot
  letI := Ideal.Quotient.field w.asIdeal
  letI := D.fin w
  have hcard : Fintype.card (𝓞 K ⧸ w.asIdeal) = Ideal.absNorm w.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  obtain ⟨hdv, χ, -, ho, hχ, -⟩ := (hY K ι e D.ζ he0 D.prim).2 D w (𝓞 K ⧸ w.asIdeal) (Ideal.Quotient.mk _) 1 hew
    Ideal.mk_ker (by rw [hcard, pow_one])
  have hχe : χ = D.χ w := by
    ext u
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (u : 𝓞 K ⧸ w.asIdeal)
    have hy0 : y ∉ w.asIdeal := fun h => u.ne_zero (by rw [← hy]; exact Ideal.Quotient.eq_zero_iff_mem.2 h)
    have := hχ y hy0
    rwa [hy, pow_one] at this
  exact ⟨hχe ▸ ho, hdv⟩

theorem jac_norm (hS : T.StickelbergerTeichmuller) (hY : T.PowerResidueSymbolExists) (D : Sym K ι e) (he0 : 0 < e) (jj : ℂ ≃+* PadicAlgClosureField p) (t : (K →+* ℂ) → ℕ)
    (ht : ∀ τ, ι D.ζ = τ D.ζ ^ t τ) (τ : K →+* ℂ) (w : RamanujanSelberg.Pl K) (hew : (e : 𝓞 K) ∉ w.asIdeal)
    (hp : ∀ y, y ∈ w.asIdeal ↔ ‖th jj τ y‖ < 1) {f : ℕ} (hc : Ideal.absNorm w.asIdeal = p ^ f) {i j : ℕ}
    (hi : ¬ e ∣ i) (hj : ¬ e ∣ j) (hij : ¬ e ∣ i + j) :
    ‖jj (D.J i j w)‖ = (p : ℝ)⁻¹ ^ ∑ s ∈ Finset.range f, ty e i j (t τ * p ^ s) := by
  have : NeZero e := ⟨he0.ne'⟩
  have hmax : w.asIdeal.IsMaximal := w.isPrime.isMaximal w.ne_bot
  letI := Ideal.Quotient.field w.asIdeal
  letI := D.fin w
  have hcard : Fintype.card (𝓞 K ⧸ w.asIdeal) = Ideal.absNorm w.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  obtain ⟨ho, hdv⟩ := order_chi hY D he0 w hew
  have hinj : Function.Injective (τ.comp (algebraMap (𝓞 K) K)) :=
    τ.injective.comp (RingOfIntegers.coe_injective)
  have hinj2 : Function.Injective (ι.comp (algebraMap (𝓞 K) K)) :=
    ι.injective.comp (RingOfIntegers.coe_injective)
  have htc : (t τ).Coprime e := by
    have h1 : IsPrimitiveRoot (τ D.ζ) e := D.prim.map_of_injective hinj
    have h2 : IsPrimitiveRoot (ι D.ζ) e := D.prim.map_of_injective hinj2
    rw [ht τ] at h2
    exact (h1.pow_iff_coprime he0 _).1 h2
  rw [hc] at hdv
  have hroot : ∀ y, Ideal.Quotient.mk w.asIdeal y ≠ 0 → ∃ ξ : 𝓞 K, ξ ^ e = 1 ∧
      Ideal.Quotient.mk w.asIdeal (ξ - y ^ ((p ^ f - 1) / e)) = 0 ∧
      jj (D.χ w (Ideal.Quotient.mk w.asIdeal y)) = th jj τ ξ ^ t τ := by
    intro y hy
    have hyw : y ∉ w.asIdeal := fun h => hy (Ideal.Quotient.eq_zero_iff_mem.2 h)
    obtain ⟨c, hc2⟩ := hdv
    have hcd : (p ^ f - 1) / e = c := by rw [hc2]; exact Nat.mul_div_cancel_left c he0
    have h1 : y ^ (p ^ f - 1) - 1 ∈ w.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_one, sub_eq_zero, ← hc, ← hcard]
      exact FiniteField.pow_card_sub_one_eq_one _ hy
    have h2 : ∏ ξ ∈ Polynomial.nthRootsFinset e (1 : 𝓞 K), (y ^ c - ξ) = (y ^ c) ^ e - 1 := by
      have := congrArg (Polynomial.eval (y ^ c)) (Polynomial.X_pow_sub_one_eq_prod he0 D.prim)
      simpa [Polynomial.eval_prod] using this.symm
    have h3 : ∏ ξ ∈ Polynomial.nthRootsFinset e (1 : 𝓞 K), (y ^ c - ξ) ∈ w.asIdeal := by
      rw [h2, ← pow_mul, mul_comm c e, ← hc2]; exact h1
    obtain ⟨ξ, hξ, h4⟩ := (Ideal.IsPrime.prod_mem_iff).1 h3
    have hξe : ξ ^ e = 1 := (Polynomial.mem_nthRootsFinset he0 1).1 hξ
    have h5 : ξ - y ^ c ∈ w.asIdeal := by rw [← neg_sub]; exact neg_mem h4
    refine ⟨ξ, hξe, ?_, ?_⟩
    · rw [hcd]; exact Ideal.Quotient.eq_zero_iff_mem.2 h5
    · have h6 := D.res w y ξ hew hyw hξe (by rw [hc, hcd]; exact h5)
      rw [h6]
      obtain ⟨u, -, rfl⟩ := D.prim.eq_pow_of_pow_eq_one hξe
      have h7 : ι ((D.ζ ^ u : 𝓞 K) : K) = τ ((D.ζ ^ u : 𝓞 K) : K) ^ t τ := by
        have hcoe : ((D.ζ ^ u : 𝓞 K) : K) = (D.ζ : K) ^ u := by simp
        rw [hcoe, map_pow, map_pow, ht τ, ← pow_mul, ← pow_mul, mul_comm]
      rw [h7, map_pow]; rfl
  have := stickelberger_norm_jacobiSum hS jj (Ideal.Quotient.mk w.asIdeal) Ideal.Quotient.mk_surjective (th jj τ) (th_le jj τ)
    (fun y => by rw [Ideal.Quotient.eq_zero_iff_mem, hp]) (by rw [hcard, hc]) (D.χ w) he0 ho htc hroot hi hj hij
  have hJ : D.J i j w = -jacobiSum (D.χ w ^ i) (D.χ w ^ j) := rfl
  rw [hJ, map_neg, norm_neg]
  exact this
end DiagonalCurves.JacobiSumHeckeCharacter
end
end
section
open NumberField IsDedekindDomain
noncomputable section
namespace DiagonalCurves.JacobiSumHeckeCharacter
variable {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ} {e : ℕ} {p : ℕ} [Fact p.Prime]

lemma prim_modEq {b : ℂ} {e a c : ℕ} (he : 0 < e) (hb : IsPrimitiveRoot b e) (h : b ^ a = b ^ c) : a ≡ c [MOD e] := by
  have hp : ∀ m, b ^ (m % e) = b ^ m := fun m => by
    conv_rhs => rw [← Nat.mod_add_div m e, pow_add, pow_mul, hb.pow_eq_one, one_pow, mul_one]
  exact hb.pow_inj (Nat.mod_lt _ he) (Nat.mod_lt _ he) (by rw [hp, hp, h])

lemma emb_prod (y : 𝓞 K) : ∏ τ : K →+* ℂ, τ y = ((Algebra.norm ℤ y : ℤ) : ℂ) := by
  have h1 := Algebra.norm_eq_prod_embeddings ℚ ℂ (y : K)
  have h2 : ∏ τ : K →+* ℂ, τ y = ∏ σ : K →ₐ[ℚ] ℂ, σ y :=
    Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) _ _ (fun _ => rfl)
  rw [h2, ← h1, ← Algebra.coe_norm_int]; simp

lemma norm_cast_p : ‖(p : PadicAlgClosureField p)‖ = (p : ℝ)⁻¹ := by
  have : ‖(p : PadicAlgClosureField p)‖ = ‖(p : ℚ_[p])‖ := by rw [← PadicAlgCl.norm_extends, map_natCast]
  rw [this, Padic.norm_p]

lemma norm_N (jj : ℂ ≃+* PadicAlgClosureField p) (y : 𝓞 K) {m : ℕ} (hn : Ideal.absNorm (Ideal.span {y}) = p ^ m) :
    ∏ τ : K →+* ℂ, ‖th jj τ y‖ = (p : ℝ)⁻¹ ^ m := by
  have h1 : ∏ τ : K →+* ℂ, ‖th jj τ y‖ = ‖jj (∏ τ : K →+* ℂ, τ y)‖ := by
    rw [map_prod, norm_prod]; rfl
  rw [h1, emb_prod, map_intCast]
  rw [Ideal.absNorm_span_singleton] at hn
  rcases Int.natAbs_eq (Algebra.norm ℤ y) with h | h <;> rw [h, hn] <;> simp [norm_cast_p]

lemma shift (D : Sym K ι e) (he0 : 0 < e) (hne : ‖(e : PadicAlgClosureField p)‖ = 1) (jj : ℂ ≃+* PadicAlgClosureField p) (t : (K →+* ℂ) → ℕ)
    (ht : ∀ τ, ι D.ζ = τ D.ζ ^ t τ) (i j : ℕ) (y : 𝓞 K) (s : ℕ) :
    ∏ τ : K →+* ℂ, ‖th jj τ y‖ ^ ty e i j (t τ * p ^ s) = ∏ τ : K →+* ℂ, ‖th jj τ y‖ ^ ty e i j (t τ) := by
  obtain ⟨g, hg1, hg2⟩ := frob he0 hne
  set ρ : ℂ ≃+* ℂ := (jj.trans g).trans jj.symm with hρ
  have hρ1 : ∀ z : ℂ, z ^ e = 1 → ρ z = z ^ p := fun z hz => by
    have : g (jj z) = (jj z) ^ p := hg2 _ (by rw [← map_pow, hz, map_one])
    show jj.symm (g (jj z)) = _
    rw [this, map_pow]; simp
  have hρ2 : ∀ z, ‖jj (ρ.symm z)‖ = ‖jj z‖ := fun z => by
    have h1 := hg1 (jj (ρ.symm z))
    have h2 : g (jj (ρ.symm z)) = jj z := by
      have : jj.symm (g (jj (ρ.symm z))) = z := ρ.apply_symm_apply z
      simpa using congrArg jj this
    rw [h2] at h1; exact h1.symm
  let E : (K →+* ℂ) ≃ (K →+* ℂ) :=
    { toFun := fun τ => (ρ.symm : ℂ →+* ℂ).comp τ
      invFun := fun τ => (ρ : ℂ →+* ℂ).comp τ
      left_inv := fun τ => by ext; simp
      right_inv := fun τ => by ext; simp }
  have hmod : ∀ τ, t (E τ) ≡ t τ * p [MOD e] := fun τ => by
    have hinj : Function.Injective ((E τ).comp (algebraMap (𝓞 K) K)) :=
      (E τ).injective.comp (RingOfIntegers.coe_injective)
    have hb : IsPrimitiveRoot (E τ D.ζ) e := D.prim.map_of_injective hinj
    have hτ : τ D.ζ = (E τ D.ζ) ^ p := by
      rw [← hρ1 _ hb.pow_eq_one]
      show τ D.ζ = ρ (ρ.symm (τ D.ζ))
      simp
    have h1 : (E τ D.ζ) ^ t (E τ) = (E τ D.ζ) ^ (t τ * p) := by
      rw [← ht (E τ), ht τ, hτ, ← pow_mul, mul_comm]
    exact prim_modEq he0 hb h1
  have step : ∀ s, ∏ τ : K →+* ℂ, ‖th jj τ y‖ ^ ty e i j (t τ * p ^ (s + 1)) =
      ∏ τ : K →+* ℂ, ‖th jj τ y‖ ^ ty e i j (t τ * p ^ s) := fun s => by
    rw [← Equiv.prod_comp E (fun τ => ‖th jj τ y‖ ^ ty e i j (t τ * p ^ s))]
    refine Finset.prod_congr rfl fun τ _ => ?_
    have h1 : ‖th jj (E τ) y‖ = ‖th jj τ y‖ := hρ2 _
    rw [h1, infinityType_congr_of_modEq ((hmod τ).mul_right (p ^ s)), pow_succ', mul_assoc]
  induction s with
  | zero => simp
  | succ s ih => rw [step, ih]

theorem loc_eq (hS : T.StickelbergerTeichmuller) (hY : T.PowerResidueSymbolExists) (D : Sym K ι e) (he0 : 0 < e) (jj : ℂ ≃+* PadicAlgClosureField p) (t : (K →+* ℂ) → ℕ)
    (ht : ∀ τ, ι D.ζ = τ D.ζ ^ t τ) (w : RamanujanSelberg.Pl K) (hew : (e : 𝓞 K) ∉ w.asIdeal) (hpw : (p : 𝓞 K) ∈ w.asIdeal)
    {π : 𝓞 K} {h : ℕ} (h0 : 0 < h) (hπ : Ideal.span {π} = w.asIdeal ^ h) {i j : ℕ}
    (hi : ¬ e ∣ i) (hj : ¬ e ∣ j) (hij : ¬ e ∣ i + j) :
    ‖jj (D.J i j w)‖ ^ h = ∏ τ : K →+* ℂ, ‖th jj τ π‖ ^ ty e i j (t τ) := by
  obtain ⟨f, hf0, hc⟩ : ∃ f, 0 < f ∧ Ideal.absNorm w.asIdeal = p ^ f := by
    have hmax : w.asIdeal.IsMaximal := w.isPrime.isMaximal w.ne_bot
    letI := Ideal.Quotient.field w.asIdeal
    letI := D.fin w
    have hcard : Fintype.card (𝓞 K ⧸ w.asIdeal) = Ideal.absNorm w.asIdeal := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
    have : CharP (𝓞 K ⧸ w.asIdeal) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
      rw [← map_natCast (Ideal.Quotient.mk w.asIdeal)]; exact Ideal.Quotient.eq_zero_iff_mem.2 hpw)
    obtain ⟨n, -, hn⟩ := FiniteField.card (𝓞 K ⧸ w.asIdeal) p
    exact ⟨n, n.pos, by rw [← hcard, hn]⟩
  have hN : Ideal.absNorm (Ideal.span {π}) = p ^ (f * h) := by rw [hπ, map_pow, hc, pow_mul]
  have hprod := norm_N jj π hN
  have hpp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpp
  obtain ⟨τ0, h0τ⟩ : ∃ τ : K →+* ℂ, ‖th jj τ π‖ < 1 := by
    by_contra hcn
    push Not at hcn
    have h1 : ∏ τ : K →+* ℂ, ‖th jj τ π‖ = 1 :=
      Finset.prod_eq_one fun τ _ => le_antisymm (th_le jj τ π) (hcn τ)
    rw [h1] at hprod
    have := pow_lt_one₀ hp0.le hp1 (Nat.mul_ne_zero hf0.ne' h0.ne')
    rw [← hprod] at this
    exact lt_irrefl _ this
  have hind := fun (τ : K →+* ℂ) (hτ : ‖th jj τ π‖ < 1) => induces (th_le jj τ) hπ hτ
  have hne : ‖(e : PadicAlgClosureField p)‖ = 1 := by
    have h1 := (not_congr (hind τ0 h0τ (e : 𝓞 K))).1 hew
    rw [map_natCast] at h1
    exact le_antisymm (padicComplex_norm_natCast_le_one₄ e) (not_lt.1 h1)
  have hJ := fun (τ : K →+* ℂ) (hτ : ‖th jj τ π‖ < 1) => jac_norm hS hY D he0 jj t ht τ w hew (hind τ hτ) hc hi hj hij
  have hL := hJ τ0 h0τ
  set v0 := ∑ s ∈ Finset.range f, ty e i j (t τ0 * p ^ s) with hv0
  have hpow : (∏ τ : K →+* ℂ, ‖th jj τ π‖ ^ ty e i j (t τ)) ^ f = ∏ τ : K →+* ℂ, ‖th jj τ π‖ ^ v0 := by
    calc _ = ∏ s ∈ Finset.range f, ∏ τ : K →+* ℂ, ‖th jj τ π‖ ^ ty e i j (t τ * p ^ s) := by
          rw [Finset.prod_congr rfl (fun s _ => shift D he0 hne jj t ht i j π s)]; simp
      _ = ∏ τ : K →+* ℂ, ∏ s ∈ Finset.range f, ‖th jj τ π‖ ^ ty e i j (t τ * p ^ s) := Finset.prod_comm
      _ = ∏ τ : K →+* ℂ, ‖th jj τ π‖ ^ ∑ s ∈ Finset.range f, ty e i j (t τ * p ^ s) :=
          Finset.prod_congr rfl fun τ _ => Finset.prod_pow_eq_pow_sum _ _ _
      _ = _ := Finset.prod_congr rfl fun τ _ => by
          by_cases hτ : ‖th jj τ π‖ < 1
          · have h1 := (hJ τ hτ).symm.trans hL
            rw [pow_right_injective₀ hp0 hp1.ne h1]
          · rw [le_antisymm (th_le jj τ π) (not_lt.1 hτ), one_pow, one_pow]
  rw [Finset.prod_pow, hprod] at hpow
  refine (pow_left_inj₀ (by positivity) (Finset.prod_nonneg fun _ _ => by positivity) hf0.ne').1 ?_
  rw [hpow, hL, ← pow_mul, ← pow_mul, ← pow_mul]
  congr 1; ring

theorem loc_le (hS : T.StickelbergerTeichmuller) (hY : T.PowerResidueSymbolExists) (D : Sym K ι e) (he0 : 0 < e) (jj : ℂ ≃+* PadicAlgClosureField p) (t : (K →+* ℂ) → ℕ)
    (ht : ∀ τ, ι D.ζ = τ D.ζ ^ t τ) (w : RamanujanSelberg.Pl K) (hew : (e : 𝓞 K) ∉ w.asIdeal)
    {π : 𝓞 K} {h : ℕ} (h0 : 0 < h) (hπ : Ideal.span {π} = w.asIdeal ^ h) {i j : ℕ}
    (hi : ¬ e ∣ i) (hj : ¬ e ∣ j) (hij : ¬ e ∣ i + j) :
    ‖jj (D.J i j w)‖ ^ h ≤ ∏ τ : K →+* ℂ, ‖th jj τ π‖ ^ ty e i j (t τ) := by
  by_cases hpw : (p : 𝓞 K) ∈ w.asIdeal
  · exact (loc_eq hS hY D he0 jj t ht w hew hpw h0 hπ hi hj hij).le
  · have h1 : ∀ τ : K →+* ℂ, ‖th jj τ π‖ = 1 := fun τ => le_antisymm (th_le jj τ π) (not_lt.1 fun h2 =>
      hpw ((induces (th_le jj τ) hπ h2 _).2 (by rw [map_natCast]; exact norm_p_lt)))
    simp only [h1, one_pow, Finset.prod_const_one]
    exact pow_le_one₀ (norm_nonneg _) (padicComplex_norm_le_one_of_isIntegral (map_isIntegral_int jj (J_int D i j w)))

def XX (jj : ℂ ≃+* PadicAlgClosureField p) (t : (K →+* ℂ) → ℕ) (e i j : ℕ) : 𝓞 K →* ℝ where
  toFun y := ∏ τ : K →+* ℂ, ‖th jj τ y‖ ^ ty e i j (t τ)
  map_one' := by simp
  map_mul' a b := by simp only [map_mul, norm_mul, mul_pow, Finset.prod_mul_distrib]

lemma XX_unit_eq_one (jj : ℂ ≃+* PadicAlgClosureField p) (t : (K →+* ℂ) → ℕ) (e i j : ℕ) (u : (𝓞 K)ˣ) : XX jj t e i j (u : 𝓞 K) = 1 := by
  refine Finset.prod_eq_one fun τ _ => ?_
  have h1 : ‖th jj τ (u : 𝓞 K)‖ * ‖th jj τ ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K)‖ = 1 := by
    rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
  have h2 := th_le jj τ (u : 𝓞 K)
  have h3 := th_le jj τ ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K)
  have h4 : ‖th jj τ (u : 𝓞 K)‖ = 1 := le_antisymm h2 (by
    calc 1 = _ := h1.symm
      _ ≤ ‖th jj τ (u : 𝓞 K)‖ * 1 := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
      _ = _ := mul_one _)
  rw [h4, one_pow]

theorem eps_le (hS : T.StickelbergerTeichmuller) (hY : T.PowerResidueSymbolExists) (D : Sym K ι e) (he0 : 0 < e) (jj : ℂ ≃+* PadicAlgClosureField p) (t : (K →+* ℂ) → ℕ)
    (ht : ∀ τ, ι D.ζ = τ D.ζ ^ t τ) {x : 𝓞 K} (hx : x ≠ 0) (hxe : ∀ w ∈ WW hx, (e : 𝓞 K) ∉ w.asIdeal) {i j : ℕ}
    (hi : ¬ e ∣ i) (hj : ¬ e ∣ j) (hij : ¬ e ∣ i + j) :
    ‖jj (∏ w ∈ WW hx, D.J i j w ^ placeOrder₃ w x)‖ ≤ ‖jj (∏ τ : K →+* ℂ, τ x ^ ty e i j (t τ))‖ := by
  classical
  set h := Fintype.card (ClassGroup (𝓞 K)) with hh
  have h0 : 0 < h := Fintype.card_pos
  choose π hπ using exists_gen (K := K)
  have hspan : Ideal.span {x ^ h} = Ideal.span {∏ w ∈ WW hx, π w ^ placeOrder₃ w x} := by
    rw [← Ideal.span_singleton_pow, span_fact hx, ← Finset.prod_pow, ← Ideal.prod_span_singleton]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [← Ideal.span_singleton_pow, hπ, ← pow_mul, ← pow_mul, mul_comm]
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.1 hspan
  set X := XX jj t e i j with hX
  have hXx : X x ^ h = ∏ w ∈ WW hx, X (π w) ^ placeOrder₃ w x := by
    have := congrArg X hu
    rw [map_mul, map_pow, XX_unit_eq_one, mul_one, map_prod] at this
    rw [this]; exact Finset.prod_congr rfl fun w _ => map_pow _ _ _
  have hR : ‖jj (∏ τ : K →+* ℂ, τ x ^ ty e i j (t τ))‖ = X x := by
    rw [map_prod, norm_prod]
    refine Finset.prod_congr rfl fun τ _ => ?_
    rw [map_pow, norm_pow]; rfl
  rw [hR]
  have hnn : 0 ≤ X x := Finset.prod_nonneg fun _ _ => by positivity
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) hnn h0.ne').1 ?_
  rw [hXx, map_prod, norm_prod, ← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun w hw => ?_
  rw [map_pow, norm_pow, pow_right_comm]
  exact pow_le_pow_left₀ (by positivity) (loc_le hS hY D he0 jj t ht w (hxe w hw) h0 (hπ w) hi hj hij) _
end DiagonalCurves.JacobiSumHeckeCharacter
end
end
section
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace DiagonalCurves.JacobiSumHasseDavenport
variable {K : Type} [Field K] [NumberField K]

section
variable {k : Type} [Field k] [Fintype k] {e : ℕ} {ζ : 𝓞 K} {φ : 𝓞 K →+* k}

theorem prim_map (he : 0 < e) (hζ : IsPrimitiveRoot ζ e) (φ : 𝓞 K →+* k) (hφ : φ (e : 𝓞 K) ≠ 0) :
    IsPrimitiveRoot (φ ζ) e := by
  have : NeZero ((e : ℕ) : k) := ⟨by simpa using hφ⟩
  have : NeZero e := ⟨he.ne'⟩
  rw [← Polynomial.isRoot_cyclotomic_iff]
  have h := (IsPrimitiveRoot.isRoot_cyclotomic he hζ).map (f := φ)
  rwa [Polynomial.map_cyclotomic] at h

theorem dvd_card {a : k} (h : IsPrimitiveRoot a e) (he : 0 < e) : e ∣ Fintype.card k - 1 :=
  h.dvd_of_pow_eq_one _ (FiniteField.pow_card_sub_one_eq_one a (h.ne_zero he.ne'))

theorem ex_root (hp : IsPrimitiveRoot (φ ζ) e) (hζ : IsPrimitiveRoot ζ e) (he : 0 < e) {x : k} (hx : x ≠ 0) :
    ∃ ξ : 𝓞 K, ξ ^ e = 1 ∧ φ ξ = x ^ ((Fintype.card k - 1) / e) := by
  have : NeZero e := ⟨he.ne'⟩
  have h1 : (x ^ ((Fintype.card k - 1) / e)) ^ e = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel (dvd_card hp he)]
    exact FiniteField.pow_card_sub_one_eq_one x hx
  obtain ⟨i, _, h⟩ := hp.eq_pow_of_pow_eq_one h1
  exact ⟨ζ ^ i, by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow], by rw [map_pow, h]⟩

theorem root_uniq (hp : IsPrimitiveRoot (φ ζ) e) (hζ : IsPrimitiveRoot ζ e) (he : 0 < e) {s t : 𝓞 K}
    (hs : s ^ e = 1) (ht : t ^ e = 1) (h : φ s = φ t) : s = t := by
  have : NeZero e := ⟨he.ne'⟩
  obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one hs
  obtain ⟨j, hj, rfl⟩ := hζ.eq_pow_of_pow_eq_one ht
  rw [map_pow, map_pow] at h
  rw [hp.pow_inj hi hj h]

theorem coe_pow_one {ξ : 𝓞 K} (h : ξ ^ e = 1) : (ξ : K) ^ e = 1 := by
  have := congrArg (fun t : 𝓞 K => (t : K)) h
  simpa using this

theorem exists_res (ι : K →+* ℂ) (he : 0 < e) (hζ : IsPrimitiveRoot ζ e) (φ : 𝓞 K →+* k) (hφ : φ (e : 𝓞 K) ≠ 0) :
    ∃ χ : MulChar k ℂ, IsRes ι e φ χ ∧ orderOf χ = e := by
  have : NeZero e := ⟨he.ne'⟩
  have hp := prim_map he hζ φ hφ
  have hd := dvd_card hp he
  have hex := fun x : kˣ => ex_root hp hζ he x.ne_zero
  choose ξ h1 h2 using hex
  have hne : ∀ x, ι (ξ x : K) ≠ 0 := fun x h => by
    have h3 := congrArg ι (coe_pow_one (h1 x))
    rw [map_pow, h, zero_pow he.ne', map_one] at h3
    exact zero_ne_one h3
  have hmul : ∀ x y, ξ (x * y) = ξ x * ξ y := fun x y => root_uniq hp hζ he (h1 _)
    (by rw [mul_pow, h1, h1, one_mul]) (by rw [h2, map_mul, h2, h2, Units.val_mul, mul_pow])
  let H : kˣ →* ℂˣ := MonoidHom.mk' (fun x => Units.mk0 (ι (ξ x : K)) (hne x)) fun x y => by
    ext; simp [hmul]
  let χ := MulChar.ofUnitHom H
  have hχ : ∀ u : kˣ, χ u = ι (ξ u : K) := fun u => by simp [χ, H]
  have hres : IsRes ι e φ χ := fun x s hs hφs hx => by
    lift x to kˣ using isUnit_iff_ne_zero.2 hx
    rw [hχ, root_uniq hp hζ he (h1 x) hs ((h2 x).trans hφs.symm)]
  refine ⟨χ, hres, ?_⟩
  have hpow : χ ^ e = 1 := MulChar.ext fun u => by
    rw [MulChar.pow_apply_coe, hχ, MulChar.one_apply u.isUnit, ← map_pow, coe_pow_one (h1 u), map_one]
  have hb : IsPrimitiveRoot (ι (ζ : K)) e := hζ.map_of_injective (f := ι.comp (algebraMap (𝓞 K) K))
    (ι.injective.comp (FaithfulSMul.algebraMap_injective _ _))
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := kˣ)
  have hgo : orderOf g = Fintype.card k - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  have hgp : IsPrimitiveRoot (g : k) (Fintype.card k - 1) :=
    IsPrimitiveRoot.coe_units_iff.2 (hgo ▸ IsPrimitiveRoot.orderOf g)
  have hq : 0 < Fintype.card k - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hf : IsPrimitiveRoot ((g : k) ^ ((Fintype.card k - 1) / e)) e := hgp.pow hq (Nat.div_mul_cancel hd).symm
  obtain ⟨i, _, hi⟩ := hf.eq_pow_of_pow_eq_one hp.pow_eq_one
  have hx0 : χ ((g ^ i : kˣ) : k) = ι (ζ : K) := hres _ ζ hζ.pow_eq_one
    (by rw [← hi, Units.val_pow_eq_pow_val, pow_right_comm]) (Units.ne_zero _)
  refine dvd_antisymm (orderOf_dvd_of_pow_eq_one hpow) (hb.dvd_of_pow_eq_one _ ?_)
  rw [← hx0, ← MulChar.pow_apply_coe, pow_orderOf_eq_one, MulChar.one_apply (Units.isUnit _)]

theorem res_ext {ι : K →+* ℂ} (hp : IsPrimitiveRoot (φ ζ) e) (hζ : IsPrimitiveRoot ζ e) (he : 0 < e)
    {χ₁ χ₂ : MulChar k ℂ} (h1 : IsRes ι e φ χ₁) (h2 : IsRes ι e φ χ₂) : χ₁ = χ₂ :=
  MulChar.ext fun u => by
    obtain ⟨ξ, a, b⟩ := ex_root hp hζ he u.ne_zero
    rw [h1 _ ξ a b u.ne_zero, h2 _ ξ a b u.ne_zero]
end

theorem sym_core {Q k : Type} [Field Q] [Fintype Q] [Field k] [Fintype k] (ι : K →+* ℂ) {e : ℕ} {ζ : 𝓞 K}
    (he : 0 < e) (hζ : IsPrimitiveRoot ζ e) (φ0 : 𝓞 K →+* Q) (hs : Function.Surjective φ0) (φ : 𝓞 K →+* k)
    (hker : RingHom.ker φ = RingHom.ker φ0) (r : ℕ) (hcard : Fintype.card k = Fintype.card Q ^ r)
    (h0 : φ0 (e : 𝓞 K) ≠ 0) (χw : MulChar Q ℂ) (hres : IsRes ι e φ0 χw) :
    e ∣ Fintype.card Q - 1 ∧ ∃ χ : MulChar k ℂ, IsRes ι e φ χ ∧ orderOf χ = e ∧
      (∀ x, φ0 x ≠ 0 → χ (φ x) = χw (φ0 x) ^ r) ∧
      ∀ i j, ¬ e ∣ i → ¬ e ∣ j → ¬ e ∣ i + j → -jacobiSum (χ ^ i) (χ ^ j) = (-jacobiSum (χw ^ i) (χw ^ j)) ^ r := by
  have hp0 := prim_map he hζ φ0 h0
  have h1 : φ (e : 𝓞 K) ≠ 0 := fun h => h0 (RingHom.mem_ker.1 (hker ▸ RingHom.mem_ker.2 h))
  have hd := dvd_card hp0 he
  obtain ⟨χ, hχ, ho⟩ := exists_res ι he hζ φ h1
  obtain ⟨χ0, hχ0, ho0⟩ := exists_res ι he hζ φ0 h0
  have how : orderOf χw = e := by rw [res_ext hp0 hζ he hres hχ0, ho0]
  let φ' : Q →+* k := φ0.liftOfRightInverse (Function.surjInv hs) (Function.rightInverse_surjInv hs) ⟨φ, hker.ge⟩
  have hφ' : ∀ x, φ' (φ0 x) = φ x := fun x =>
    φ0.liftOfRightInverse_comp_apply (Function.surjInv hs) (Function.rightInverse_surjInv hs) ⟨φ, hker.ge⟩ x
  let _ : Algebra Q k := φ'.toAlgebra
  have halg : ∀ y, algebraMap Q k y = φ' y := fun _ => rfl
  have hr : Module.finrank Q k = r := by
    have h2 := Module.card_eq_pow_finrank (K := Q) (V := k)
    rw [hcard] at h2
    exact (Nat.pow_right_injective Fintype.one_lt_card h2).symm
  have key : ∀ x : k, χ x = χw (Algebra.norm Q x) := fun x => by
    by_cases hx : x = 0
    · subst hx
      simp [MulChar.map_zero]
    · have e1 := FiniteField.algebraMap_norm_eq_pow (K := Q) (K' := k) (x := x)
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at e1
      have hy : Algebra.norm Q x ≠ 0 := fun h => by
        rw [h, map_zero] at e1; exact pow_ne_zero _ hx e1.symm
      obtain ⟨ξ, a, b⟩ := ex_root hp0 hζ he hy
      rw [hres _ ξ a b hy]
      refine hχ x ξ a ?_ hx
      rw [← hφ', b, map_pow, ← halg, e1, ← pow_mul]
      congr 1
      obtain ⟨M, hM⟩ : Fintype.card Q - 1 ∣ Fintype.card k - 1 := by
        rw [hcard]; simpa using Nat.sub_dvd_pow_sub_pow (Fintype.card Q) 1 r
      obtain ⟨f, hf⟩ := hd
      have hf0 : 0 < f := Nat.pos_of_ne_zero fun h => by
        have := Fintype.one_lt_card (α := Q)
        simp [h] at hf; omega
      rw [hM, hf, Nat.mul_div_cancel_left _ (Nat.mul_pos he hf0), Nat.mul_div_cancel_left _ he, mul_assoc,
        Nat.mul_div_cancel_left _ he, mul_comm]
  refine ⟨hd, χ, hχ, ho, fun x hx => ?_, fun i j hi hj hij => ?_⟩
  · rw [← hφ', ← halg, key, Algebra.norm_algebraMap, hr, map_pow]
  · have hi0 : i ≠ 0 := by rintro rfl; exact hi (dvd_zero e)
    have hj0 : j ≠ 0 := by rintro rfl; exact hj (dvd_zero e)
    rw [← hr]
    refine hasseDavenport_jacobiSum _ _ _ _ ?_ (fun x => ?_) (fun x => ?_)
    · rw [← pow_add]; intro h; exact hij (how ▸ orderOf_dvd_of_pow_eq_one h)
    · rw [MulChar.pow_apply' _ hi0, MulChar.pow_apply' _ hi0, key]
    · rw [MulChar.pow_apply' _ hj0, MulChar.pow_apply' _ hj0, key]
end DiagonalCurves.JacobiSumHasseDavenport
end
end
section
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace DiagonalCurves
namespace JacobiSumHasseDavenport
variable {K : Type} [Field K] [NumberField K]

abbrev residueFieldOfPlace (w : RamanujanSelberg.Pl K) : Field (𝓞 K ⧸ w.asIdeal) := @Ideal.Quotient.field _ _ w.asIdeal w.isMaximal

abbrev residueFintypeOfPlace (w : RamanujanSelberg.Pl K) : Fintype (𝓞 K ⧸ w.asIdeal) :=
  have := Ideal.finiteQuotientOfFreeOfNeBot w.asIdeal w.ne_bot
  Fintype.ofFinite _

theorem card_Q (w : RamanujanSelberg.Pl K) (i : Fintype (𝓞 K ⧸ w.asIdeal)) : Fintype.card (𝓞 K ⧸ w.asIdeal) = Ideal.absNorm w.asIdeal := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]

theorem mk_ne (w : RamanujanSelberg.Pl K) {x : 𝓞 K} (h : x ∉ w.asIdeal) : Ideal.Quotient.mk w.asIdeal x ≠ 0 :=
  fun e => h (Ideal.Quotient.eq_zero_iff_mem.1 e)

def resχ (ι : K →+* ℂ) (e : ℕ) (ζ : 𝓞 K) (w : RamanujanSelberg.Pl K) : MulChar (𝓞 K ⧸ w.asIdeal) ℂ :=
  letI := residueFieldOfPlace w
  letI := residueFintypeOfPlace w
  if h : 0 < e ∧ IsPrimitiveRoot ζ e ∧ (e : 𝓞 K) ∉ w.asIdeal then
    (exists_res ι h.1 h.2.1 (Ideal.Quotient.mk w.asIdeal) (mk_ne w h.2.2)).choose else 1

theorem resχ_spec (ι : K →+* ℂ) {e : ℕ} {ζ : 𝓞 K} (he : 0 < e) (hζ : IsPrimitiveRoot ζ e) (w : RamanujanSelberg.Pl K)
    (hw : (e : 𝓞 K) ∉ w.asIdeal) :
    letI := residueFieldOfPlace w
    letI := residueFintypeOfPlace w
    IsRes ι e (Ideal.Quotient.mk w.asIdeal) (resχ ι e ζ w) := by
  let _ := residueFieldOfPlace w
  let _ := residueFintypeOfPlace w
  have h : 0 < e ∧ IsPrimitiveRoot ζ e ∧ (e : 𝓞 K) ∉ w.asIdeal := ⟨he, hζ, hw⟩
  have e1 : resχ ι e ζ w = (exists_res ι h.1 h.2.1 (Ideal.Quotient.mk w.asIdeal) (mk_ne w h.2.2)).choose := dif_pos h
  rw [e1]
  exact (exists_res ι h.1 h.2.1 (Ideal.Quotient.mk w.asIdeal) (mk_ne w h.2.2)).choose_spec.1

theorem sym_aux : T.PowerResidueSymbolExists := by
  intro K _ _ ι e ζ he hζ
  refine ⟨⟨⟨ζ, hζ, residueFieldOfPlace, residueFintypeOfPlace, resχ ι e ζ, fun w x ξ hw hx hξ hm => ?_⟩, rfl⟩, ?_⟩
  · let _ := residueFieldOfPlace w
    let _ := residueFintypeOfPlace w
    refine resχ_spec ι he hζ w hw _ ξ hξ ?_ (mk_ne w hx)
    rw [card_Q]
    exact (Ideal.Quotient.eq.2 hm).trans (map_pow (Ideal.Quotient.mk w.asIdeal) x _)
  · intro D w k _ _ φ r hw hker hcard
    let _ := residueFieldOfPlace w
    let _ := D.fin w
    have hres : IsRes ι e (Ideal.Quotient.mk w.asIdeal) (D.χ w) := fun x ξ hξ hx hx0 => by
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
      refine D.res w t ξ hw (fun h => hx0 (Ideal.Quotient.eq_zero_iff_mem.2 h)) hξ (Ideal.Quotient.eq.1 ?_)
      rw [hx, card_Q, map_pow]
    obtain ⟨a, χ, b, c, d, f⟩ := sym_core ι he hζ (Ideal.Quotient.mk w.asIdeal) Ideal.Quotient.mk_surjective φ
      (by rw [hker, Ideal.mk_ker]) r (by rw [hcard, card_Q]) (mk_ne w hw) (D.χ w) hres
    exact ⟨card_Q w _ ▸ a, χ, b, c, fun x hx => d x (mk_ne w hx), fun i j h1 h2 h3 => f i j h1 h2 h3⟩

end JacobiSumHasseDavenport

theorem hd : T.HasseDavenportRelation := fun _ _ _ _ _ _ _ χ ψ χ' ψ' _ _ h h1 h2 => JacobiSumHasseDavenport.hasseDavenport_jacobiSum χ ψ χ' ψ' h h1 h2

theorem cnt : T.WeilDiagonalPointCount := fun k _ _ m n a b hm hn ha hb => JacobiSumHasseDavenport.cnt_aux k m n a b hm hn ha hb

theorem sym (hH : T.HasseDavenportRelation) : T.PowerResidueSymbolExists := by
  have _ := hH
  exact JacobiSumHasseDavenport.sym_aux

end DiagonalCurves
end
end
section
open Finset
namespace DiagonalCurves
namespace StickelbergerGaussSum

variable {p : ℕ} [hpf : Fact p.Prime] {k : Type} [Field k] [Fintype k]

theorem inv_ne {ω : MulChar k (PadicAlgCl p)} {n : ℕ} (hn : ¬ orderOf ω ∣ n) : ω⁻¹ ^ n ≠ 1 := fun h =>
  hn (by rw [← orderOf_inv]; exact orderOf_dvd_of_pow_eq_one h)

variable [Algebra (ZMod p) k]

theorem core {ω : MulChar k (PadicAlgCl p)} (h : ∀ x y, ‖ω (x + y) - ω x - ω y‖ < 1) {f : ℕ} (hf : 0 < f)
    (hc : Fintype.card k = p ^ f) (hfr : Module.finrank (ZMod p) k = f) (ho : orderOf ω = p ^ f - 1)
    (hm : 1 < p ^ f - 1) {ζ : PadicAlgCl p} (hζ : IsPrimitiveRoot ζ p) (n : ℕ) (hn : ¬ (p ^ f - 1) ∣ n) :
    ‖gaussSum (ω⁻¹ ^ n) (psi hζ.pow_eq_one)‖ ^ (p ^ f - 1) = ((p : ℝ)⁻¹) ^ T p f n := by
  have hp := hpf.out
  have hP : 0 < (p : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hp.pos)
  set v : ℕ → ℝ := fun n => ‖gaussSum (ω⁻¹ ^ n) (psi hζ.pow_eq_one)‖ ^ (p ^ f - 1) with hv
  have hlow : ∀ n, 0 < n → n < p ^ f - 1 → ((p : ℝ)⁻¹) ^ T p f n ≤ v n := by
    refine pow_T_le_of_pow_T_one_le hp hP (fun n => by positivity) ?_ ?_ ?_
    · intro a b _ _ hab
      simp only [hv]
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [pow_add]
      refine G_sub _ _ ?_ _
      rw [← pow_add]
      exact inv_ne (by rwa [ho])
    · intro n
      simp only [hv]
      rw [mul_comm, pow_mul, G_frob]
    · have e1 := T_one hp hm
      have e2 := pi_pow hζ
      simp only [hv, pow_one]
      rw [← e2, ← pow_mul, mul_comm (p - 1), e1]
      exact pow_le_pow_left₀ (norm_nonneg _) (G_one h hf hc hfr ho hm hζ) _
  have heq := veq hp hf hP hlow (fun n h0 hn => by
    simp only [hv]
    have e : ω⁻¹ ^ n * ω⁻¹ ^ (p ^ f - 1 - n) = 1 := by
      rw [← pow_add, Nat.add_sub_cancel' hn.le, ← ho, inv_pow, pow_orderOf_eq_one, inv_one]
    have hne : ω⁻¹ ^ n ≠ 1 := inv_ne (by
      rw [ho]; exact fun hd => by have := Nat.le_of_dvd h0 hd; omega)
    rw [← mul_pow, G_prod _ _ hne e (psi_prim hζ) hc, pow_mul])
  have hpos : 0 < p ^ f - 1 := by omega
  have e0 : ω⁻¹ ^ (n % (p ^ f - 1)) = ω⁻¹ ^ n := by
    rw [← ho, ← orderOf_inv, pow_mod_orderOf]
  have := heq (n % (p ^ f - 1)) (Nat.pos_of_ne_zero fun h0 => hn (Nat.dvd_of_mod_eq_zero h0))
    (Nat.mod_lt _ hpos)
  simp only [hv] at this
  rwa [e0, T_mod] at this

end StickelbergerGaussSum

theorem stk : T.StickelbergerTeichmuller := by
  intro p _ k _ _ f ω A B hc hadd hneg ho hA hB hAB
  have hp : p.Prime := Fact.out
  have hf : 0 < f := Nat.pos_of_ne_zero (by
    rintro rfl
    have := Fintype.one_lt_card (α := k)
    simp [hc] at this)
  haveI : CharP k p := charP_of_card_eq_prime_pow hc
  letI : Algebra (ZMod p) k := ZMod.algebra k p
  have hfr : Module.finrank (ZMod p) k = f := by
    have := Module.card_eq_pow_finrank (K := ZMod p) (V := k)
    rw [ZMod.card, hc] at this
    exact (Nat.pow_right_injective hp.two_le this).symm
  haveI : NeZero (p : PadicAlgCl p) := ⟨by exact_mod_cast hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) p
  have hq : 2 ≤ p ^ f := hp.two_le.trans (Nat.le_self_pow hf.ne' p)
  have hm : 1 < p ^ f - 1 := by
    by_contra H
    exact hA (by rw [show p ^ f - 1 = 1 by omega]; exact one_dvd _)
  have hall := StickelbergerGaussSum.add_all hadd hneg
  have C := StickelbergerGaussSum.core hall hf hc hfr ho hm hζ
  have hw : ω⁻¹ ^ (p ^ f - 2) = ω := by
    have e : ω⁻¹ ^ (p ^ f - 2) * ω⁻¹ = 1 := by
      rw [← pow_succ, show p ^ f - 2 + 1 = orderOf ω by omega, inv_pow, pow_orderOf_eq_one, inv_one]
    exact (mul_eq_one_iff_eq_inv.1 e).trans (inv_inv ω)
  have hE : ∀ n, ω⁻¹ ^ ((p ^ f - 2) * n) = ω ^ n := fun n => by rw [pow_mul, hw]
  have nd : ∀ n, ¬ (p ^ f - 1) ∣ n → ¬ (p ^ f - 1) ∣ (p ^ f - 2) * n := fun n hn hd => by
    rw [← ho] at hd hn
    exact hn (orderOf_dvd_of_pow_eq_one (by
      rw [← hE, ← orderOf_inv] at *
      exact orderOf_dvd_iff_pow_eq_one.1 hd))
  have hAB' : ¬ (p ^ f - 1) ∣ (p ^ f - 2) * A + (p ^ f - 2) * B := by
    rw [← Nat.mul_add]; exact nd _ hAB
  have cA := C _ (nd A hA)
  have cB := C _ (nd B hB)
  have cAB := C _ hAB'
  rw [hE] at cA cB
  rw [pow_add, hE, hE] at cAB
  have hne : ω ^ A * ω ^ B ≠ 1 := by
    rw [← pow_add]
    exact fun h1 => hAB (by rw [← ho]; exact orderOf_dvd_of_pow_eq_one h1)
  have J := jacobiSum_mul_nontrivial hne (StickelbergerGaussSum.psi hζ.pow_eq_one)
  have hT := StickelbergerGaussSum.T_final hp hf hA hB hAB
  have hN := congrArg (fun z => ‖z‖ ^ (p ^ f - 1)) J
  simp only [norm_mul, mul_pow] at hN
  rw [cAB, cA, cB, ← pow_add, hT, pow_add, pow_mul] at hN
  have hP : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hp.pos)
  have hN' := mul_left_cancel₀ (pow_ne_zero _ hP.ne') hN
  rw [← pow_mul, mul_comm, pow_mul] at hN'
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) (by omega)).1 hN'

end DiagonalCurves
end
