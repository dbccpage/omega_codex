import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.AdicLimitsAndRoots
open IsLocalRing (maximalIdeal)
variable {R : Type} [CommRing R] [IsLocalRing R]

theorem mem_of_forall_sup [IsNoetherianRing R] (J : Ideal R) {x : R} (h : ∀ k, x ∈ J ⊔ maximalIdeal R ^ k) : x ∈ J := by
  have hb := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := R ⧸ J) (maximalIdeal R) (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  have hx : Submodule.Quotient.mk (p := J) x ∈ (⨅ k, maximalIdeal R ^ k • (⊤ : Submodule R (R ⧸ J))) := by
    refine (Submodule.mem_iInf _).2 fun k => ?_
    obtain ⟨j, hj, m, hm, rfl⟩ := Submodule.mem_sup.1 (h k)
    rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero J).2 hj, zero_add]
    rw [show (Submodule.Quotient.mk (p := J) m) = m • Submodule.Quotient.mk (p := J) (1 : R) by
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]]
    exact Submodule.smul_mem_smul hm trivial
  rw [hb, Submodule.mem_bot] at hx
  exact (Submodule.Quotient.mk_eq_zero J).1 hx

theorem exists_lim [IsAdicComplete (maximalIdeal R) R] (a : ℕ → R) (h : ∀ k, a (k + 1) - a k ∈ maximalIdeal R ^ k) :
    ∃ L, ∀ k, L - a k ∈ maximalIdeal R ^ k := by
  have hd : ∀ m d, a (m + d) - a m ∈ maximalIdeal R ^ m := fun m d => by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show a (m + (d + 1)) - a m = (a (m + d + 1) - a (m + d)) + (a (m + d) - a m) by rw [← add_assoc]; ring]
      exact add_mem (Ideal.pow_le_pow_right (Nat.le_add_right m d) (h _)) ih
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := maximalIdeal R) (M := R) inferInstance (f := a) fun {m n} hmn => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← neg_sub]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    exact neg_mem (hd m d)
  refine ⟨L, fun k => ?_⟩
  have := hL k
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this
  rw [← neg_sub]; exact neg_mem this

theorem exists_section [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] (I₀ : Ideal R) :
    ∃ s : R → R, s 0 = 0 ∧ (∀ x, s x - x ∈ I₀) ∧ ∀ n x y, x - y ∈ I₀ ⊔ maximalIdeal R ^ n → s x - s y ∈ maximalIdeal R ^ n := by
  classical
  let J : ℕ → Ideal R := fun n => I₀ ⊔ maximalIdeal R ^ n
  let rep : ℕ → R → R := fun n x => (Ideal.Quotient.mk (J n) x).out
  have hrep : ∀ n x, rep n x - x ∈ J n := fun n x => Ideal.Quotient.eq.1 (Ideal.Quotient.mk_out _)
  have hrep' : ∀ n x y, x - y ∈ J n → rep n x = rep n y := fun n x y h =>
    congrArg Quotient.out (Ideal.Quotient.eq.2 h)
  have hch : ∀ n (r : R), ∃ m, r ∈ J n → m ∈ maximalIdeal R ^ n ∧ r - m ∈ I₀ := fun n r => by
    by_cases hr : r ∈ J n
    · obtain ⟨i, hi, m, hm, rfl⟩ := Submodule.mem_sup.1 hr
      exact ⟨m, fun _ => ⟨hm, by simpa using hi⟩⟩
    · exact ⟨0, fun h => absurd h hr⟩
  choose g hg using hch
  let σ : ℕ → R → R := fun n => Nat.rec (fun _ => 0) (fun n f x => f x + g n (rep (n + 1) x - f x)) n
  have hσ : ∀ n x, σ (n + 1) x = σ n x + g n (rep (n + 1) x - σ n x) := fun _ _ => rfl
  have Jle : ∀ n, J (n + 1) ≤ J n := fun n => sup_le_sup_left (Ideal.pow_le_pow_right n.le_succ) _
  have inv : ∀ n x, σ n x - x ∈ J n ∧ rep (n + 1) x - σ n x ∈ J n := fun n x => by
    induction n with
    | zero => simp [J]
    | succ n ih =>
      have h1 : rep (n + 1) x - σ (n + 1) x ∈ I₀ := by
        rw [hσ, show rep (n + 1) x - (σ n x + g n (rep (n + 1) x - σ n x)) = rep (n + 1) x - σ n x - g n (rep (n + 1) x - σ n x) by ring]
        exact (hg n _ ih.2).2
      have h2 : σ (n + 1) x - x ∈ J (n + 1) := by
        rw [show σ (n + 1) x - x = (rep (n + 1) x - x) - (rep (n + 1) x - σ (n + 1) x) by ring]
        exact sub_mem (hrep _ _) (Ideal.mem_sup_left h1)
      refine ⟨h2, ?_⟩
      rw [show rep (n + 1 + 1) x - σ (n + 1) x = (rep (n + 1 + 1) x - x) - (σ (n + 1) x - x) by ring]
      exact sub_mem (Jle _ (hrep _ _)) h2
  have cauchy : ∀ x n, σ (n + 1) x - σ n x ∈ maximalIdeal R ^ n := fun x n => by
    rw [hσ, add_sub_cancel_left]; exact (hg n _ (inv n x).2).1
  have same : ∀ n x y, x - y ∈ J n → σ n x = σ n y := fun n => by
    induction n with
    | zero => exact fun _ _ _ => rfl
    | succ n ih => intro x y h; rw [hσ, hσ, ih x y (Jle n h), hrep' _ x y h]
  choose S hS using fun x => exists_lim (fun n => σ n x) (cauchy x)
  have hSI : ∀ x, S x - x ∈ I₀ := fun x => mem_of_forall_sup I₀ fun k => by
    rw [show S x - x = (S x - σ k x) + (σ k x - x) by ring]
    exact add_mem (Ideal.mem_sup_right (hS x k)) (inv k x).1
  refine ⟨fun x => S x - S 0, sub_self _, fun x => ?_, fun n x y h => ?_⟩
  · rw [show S x - S 0 - x = (S x - x) - (S 0 - 0) by ring]
    exact sub_mem (hSI x) (hSI 0)
  · rw [show S x - S 0 - (S y - S 0) = (S x - σ n x) - (S y - σ n y) by rw [same n x y h]; ring]
    exact sub_mem (hS x n) (hS y n)

theorem exists_limit [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] (I₀ : Ideal R) :
    ∃ lim : (ℕ → R) → R, lim (fun _ => 0) = 0 ∧
      (∀ a : ℕ → R, (∀ k, a (k + 1) - a k ∈ I₀ ⊔ maximalIdeal R ^ k) → ∀ k, lim a - a k ∈ I₀ ⊔ maximalIdeal R ^ k) ∧
      ∀ a b : ℕ → R, (∀ k, a (k + 1) - a k ∈ I₀ ⊔ maximalIdeal R ^ k) → (∀ k, b (k + 1) - b k ∈ I₀ ⊔ maximalIdeal R ^ k) →
        ∀ n, a n - b n ∈ I₀ ⊔ maximalIdeal R ^ n → lim a - lim b ∈ maximalIdeal R ^ n := by
  classical
  obtain ⟨s, s0, sI, sc⟩ := exists_section I₀
  have ex : ∀ a : ℕ → R, ∃ L, (∀ k, a (k + 1) - a k ∈ I₀ ⊔ maximalIdeal R ^ k) → ∀ k, L - s (a k) ∈ maximalIdeal R ^ k := fun a => by
    by_cases h : ∀ k, a (k + 1) - a k ∈ I₀ ⊔ maximalIdeal R ^ k
    · obtain ⟨L, hL⟩ := exists_lim (fun k => s (a k)) fun k => sc k _ _ (h k)
      exact ⟨L, fun _ => hL⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose L hL using ex
  refine ⟨fun a => if ∀ k, a k = 0 then 0 else L a, by simp, ?_⟩
  have key : ∀ a : ℕ → R, (∀ k, a (k + 1) - a k ∈ I₀ ⊔ maximalIdeal R ^ k) →
      ∀ k, (if ∀ k, a k = 0 then 0 else L a) - s (a k) ∈ maximalIdeal R ^ k := fun a h k => by
    split_ifs with hz
    · simp [hz, s0]
    · exact hL a h k
  refine ⟨fun a h k => ?_, fun a b ha hb n h => ?_⟩
  · have := add_mem (Ideal.mem_sup_right (key a h k) : _ ∈ I₀ ⊔ maximalIdeal R ^ k) (Ideal.mem_sup_left (sI (a k)))
    rwa [sub_add_sub_cancel] at this
  · have := add_mem (sub_mem (key a ha n) (key b hb n)) (sc n _ _ h)
    convert this using 1
    ring

open Polynomial in
theorem exists_root [IsAdicComplete (maximalIdeal R) R] {N : ℕ} (hN : IsUnit (N : R)) :
    ∃ rt : R → R, (∀ t, t - 1 ∈ maximalIdeal R → rt t ^ N = t ∧ rt t - 1 ∈ maximalIdeal R) ∧ rt 1 = 1 ∧
      ∀ t t', t - 1 ∈ maximalIdeal R → t' - 1 ∈ maximalIdeal R → ∀ I : Ideal R, t - t' ∈ I → rt t - rt t' ∈ I := by
  classical
  have N0 : N ≠ 0 := by rintro rfl; simp at hN
  have ex : ∀ t, t - 1 ∈ maximalIdeal R → ∃ c, c ^ N = t ∧ c - 1 ∈ maximalIdeal R := fun t ht => by
    obtain ⟨c, hc, hc1⟩ := HenselianRing.is_henselian (R := R) (I := maximalIdeal R) (X ^ N - C t) (monic_X_pow_sub_C t N0) 1
      (by rw [eval_sub, eval_pow, eval_X, eval_C, one_pow, ← neg_sub]; exact neg_mem ht)
      (by rw [derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
          exact hN.map _)
    refine ⟨c, ?_, hc1⟩
    simpa [IsRoot, sub_eq_zero] using hc
  refine ⟨fun t => if t = 1 then 1 else if h : t - 1 ∈ maximalIdeal R then (ex t h).choose else 1, ?_⟩
  have sp : ∀ t, t - 1 ∈ maximalIdeal R → (if t = 1 then 1 else if h : t - 1 ∈ maximalIdeal R then (ex t h).choose else 1) ^ N = t ∧
      (if t = 1 then 1 else if h : t - 1 ∈ maximalIdeal R then (ex t h).choose else 1) - 1 ∈ maximalIdeal R := fun t ht => by
    split_ifs with h1
    · simp [h1]
    · exact (ex t ht).choose_spec
  refine ⟨sp, if_pos rfl, fun t t' ht ht' I hI => ?_⟩
  obtain ⟨ha, ha1⟩ := sp t ht
  obtain ⟨hb, hb1⟩ := sp t' ht'
  dsimp only
  revert ha ha1 hb hb1
  generalize (if t = 1 then (1 : R) else if h : t - 1 ∈ maximalIdeal R then (ex t h).choose else 1) = a
  generalize (if t' = 1 then (1 : R) else if h : t' - 1 ∈ maximalIdeal R then (ex t' h).choose else 1) = b
  intro ha ha1 hb hb1
  have hu : IsUnit (∑ i ∈ Finset.range N, a ^ i * b ^ (N - 1 - i)) := by
    refine IsLocalRing.notMem_maximalIdeal.1 fun hm => IsLocalRing.notMem_maximalIdeal.2 hN ?_
    rw [← Ideal.Quotient.eq_zero_iff_mem] at hm ⊢
    simpa [map_sum, (Ideal.Quotient.eq.2 ha1).trans (map_one _), (Ideal.Quotient.eq.2 hb1).trans (map_one _)] using hm
  refine (Ideal.unit_mul_mem_iff_mem _ hu).1 ?_
  rw [geom_sum₂_mul, ha, hb]
  exact hI

end ArtinAllFieldsProofs.AdicLimitsAndRoots
