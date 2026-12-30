import Mathlib
open Finset
namespace PolarisedDeformation.hg
variable {Y : Type*} [CommGroup Y]

lemma one_of_pow {p c : ℕ} (hc : p.Coprime c) {w : Y} (hp : w ^ p = 1) (h : w ^ c = 1) : w = 1 := by
  have := pow_gcd_eq_one.2 ⟨hp, h⟩
  rwa [Nat.Coprime.gcd_eq_one hc, pow_one] at this

lemma bez {P d : ℕ} (cp : P.Coprime d) {t e : Y} (h : t ^ d = e ^ P) : ∃ c, t = c ^ P := by
  have bz := Nat.gcd_eq_gcd_ab P d
  rw [Nat.Coprime.gcd_eq_one cp] at bz
  refine ⟨t ^ Nat.gcdA P d * e ^ Nat.gcdB P d, ?_⟩
  have h3 : t = t ^ ((P : ℤ) * Nat.gcdA P d + (d : ℤ) * Nat.gcdB P d) := by rw [← bz]; simp
  rw [mul_pow]
  conv_lhs => rw [h3]
  rw [zpow_add, mul_comm (P : ℤ), zpow_mul, zpow_natCast, zpow_mul, zpow_natCast, h]
  congr 1
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

theorem reg {ι : Type*} [DecidableEq ι] (W : Subgroup Y) {p c : ℕ} (hc : p.Coprime c)
    (hp : ∀ w ∈ W, w ^ p = 1) (τ : ι → Y →* Y) (st : ∀ i, ∀ w ∈ W, τ i w ∈ W)
    (cm : ∀ i j, ∀ w ∈ W, τ i (τ j w) = τ j (τ i w)) (pc : ∀ i, ∀ w ∈ W, (τ i)^[c] w = w)
    (nt : ∀ i, ∃ w ∈ W, τ i w ≠ w) (S : Finset ι) : ∃ w ∈ W, ∀ i ∈ S, τ i w ≠ w := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, W.one_mem, by simp⟩
  | insert i₀ S _ ih =>
    obtain ⟨v, hv, h⟩ := ih
    by_cases e : τ i₀ v = v
    swap
    · exact ⟨v, hv, fun i hi => (mem_insert.1 hi).elim (fun q => q ▸ e) (h i)⟩
    obtain ⟨w, hw, ne⟩ := nt i₀
    let t := τ i₀
    let N : Y → Y := fun u => ∏ k ∈ range c, t^[k] u
    have iw : ∀ (k : ℕ) (u : Y), u ∈ W → t^[k] u ∈ W := by
      intro k u hu
      induction k with
      | zero => exact hu
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact st _ _ ih
    have Nm : ∀ u ∈ W, N u ∈ W := fun u hu => W.prod_mem fun k _ => iw k u hu
    have n1 : ∀ u ∈ W, t (N u) = N u := fun u hu => by
      have a := prod_range_succ (fun k => t^[k] u) c
      have b := prod_range_succ' (fun k => t^[k] u) c
      rw [a, pc i₀ u hu] at b
      have : t (N u) = ∏ k ∈ range c, t^[k + 1] u := by
        simp only [N, map_prod, Function.iterate_succ_apply']
      rw [this]
      simpa using (mul_right_cancel b).symm
    have n2 : ∀ a b, N (a * b) = N a * N b := fun a b => by
      simp only [N, iterate_map_mul, prod_mul_distrib]
    have n2' : ∀ a, N a⁻¹ = (N a)⁻¹ := fun a => by
      simp only [N, iterate_map_inv, prod_inv_distrib]
    have n3 : ∀ u, t u = u → N u = u ^ c := fun u hu => by
      simp [N, Function.iterate_fixed hu]
    have n4 : ∀ j, ∀ u ∈ W, N (τ j u) = τ j (N u) := fun j u hu => by
      have : ∀ k : ℕ, t^[k] (τ j u) = τ j (t^[k] u) := fun k => by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
          exact cm _ _ _ (iw k u hu)
      simp only [N, this, map_prod]
    have wc : w ^ c * (N w)⁻¹ ∈ W := W.mul_mem (W.pow_mem hw c) (W.inv_mem (Nm w hw))
    have Nw : N (w ^ c * (N w)⁻¹) = 1 := by
      have e1 : ∀ j : ℕ, N (w ^ j) = (N w) ^ j := fun j => by
        induction j with
        | zero => simp [N]
        | succ j ih => rw [pow_succ, n2, ih, pow_succ]
      rw [n2, n2', n3 _ (n1 w hw), e1, mul_inv_cancel]
    refine ⟨v * (w ^ c * (N w)⁻¹), W.mul_mem hv wc, fun i hi => ?_⟩
    rcases mem_insert.1 hi with rfl | hi
    · intro q
      refine ne ?_
      have : (t w * w⁻¹) ^ c = 1 := by
        change t _ = _ at q
        rw [map_mul, e, map_mul, map_inv, n1 w hw, map_pow] at q
        have := mul_left_cancel q
        rw [mul_pow, inv_pow, mul_inv_eq_one]
        exact mul_right_cancel this
      have := one_of_pow hc (hp _ (W.mul_mem (st _ _ hw) (W.inv_mem hw))) this
      exact mul_inv_eq_one.1 this
    · intro q
      refine h i hi ?_
      have h1 := congrArg N q
      rw [n4 _ _ (W.mul_mem hv wc), n2, Nw, mul_one, n3 v e, map_pow] at h1
      have : (τ i v * v⁻¹) ^ c = 1 := by
        rw [mul_pow, inv_pow, mul_inv_eq_one]; exact h1
      exact mul_inv_eq_one.1 (one_of_pow hc (hp _ (W.mul_mem (st _ _ hv) (W.inv_mem hv))) this)

theorem aut_apply_eq_self_of_trivial_mod_pow {A : Type*} [CommGroup A] (τ : A →* A) {p d N : ℕ} (hc : p.Coprime d)
    (hd : ∀ a, τ^[d] a = a) (hN : ∀ a : A, a ^ p ^ N = 1) (hT : ∀ a, ∃ c, τ a = a * c ^ p) (a : A) :
    τ a = a := by
  let T : A →* A := τ / MonoidHom.id A
  have tt : ∀ b, T b = τ b * b⁻¹ := fun b => by simp [T, div_eq_mul_inv]
  have e0 : ∀ b, τ b = b * T b := fun b => by rw [tt]; simp
  have hT' : ∀ b, ∃ c, T b = c ^ p := fun b => by
    obtain ⟨c, hc⟩ := hT b
    exact ⟨c, by rw [tt, hc]; simp⟩
  have step : ∀ i b, ∃ y, τ^[i] b = b * (T b) ^ i * T (T y) := fun i b => by
    induction i with
    | zero => exact ⟨1, by simp⟩
    | succ i ih =>
      obtain ⟨y, hy⟩ := ih
      refine ⟨b ^ i * y * T y, ?_⟩
      rw [Function.iterate_succ_apply', hy]
      simp only [map_mul, map_pow, e0 b, e0 (T b), e0 (T (T y)), mul_pow, pow_succ]
      simp only [mul_assoc, mul_comm, mul_left_comm]
  have S : ∀ k b, ∃ c, T b = c ^ p ^ k := fun k => by
    induction k with
    | zero => exact fun b => ⟨T b, by simp⟩
    | succ k ih =>
      intro b
      obtain ⟨y, hy⟩ := step d b
      obtain ⟨c, hc'⟩ := ih y
      obtain ⟨e, he⟩ := hT' c
      have h1 : T (T y) = e ^ p ^ (k + 1) := by
        rw [hc', map_pow, he, ← pow_mul, pow_succ, mul_comm]
      rw [hd, h1, mul_assoc] at hy
      have h2 : (T b) ^ d = (e⁻¹) ^ p ^ (k + 1) := by
        have := mul_eq_left.1 hy.symm
        rw [inv_pow]; exact eq_inv_of_mul_eq_one_left this
      exact bez (Nat.Coprime.pow_left _ hc) h2
  obtain ⟨c, hc'⟩ := S N a
  have := hc'.trans (hN c)
  rw [e0, this, mul_one]

end PolarisedDeformation.hg
