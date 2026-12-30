import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquetRankinSelberg.TruncatedTestFunctions

open Matrix MeasureTheory Filter
open scoped Classical Topology

noncomputable section
namespace WeightedShifting.TestFunctionReduction
open IndependentRowsCuts
variable {F : Type} [NormedField F] {n : ℕ}

theorem relation {i : Fin n} {y : Mx n F} (h : Independent (i.val + 1) y) (h' : ¬ Independent i.val y) (x₀ : F) :
    ∃ c : Fin n → F, (∀ k, k < i → c k = 0) ∧ c i = x₀ ∧ ∑ k, c k • y k = 0 := by
  obtain ⟨g, hg, k₀, hk⟩ := Fintype.not_linearIndependent_iff.1 h'
  let c : Fin n → F := fun k => if hk : i.val ≤ k.val then g ⟨k, hk⟩ else 0
  have hc (k : Fin n) (hk : k < i) : c k = 0 := dif_neg (not_le.2 hk)
  have sub (m : ℕ) (hm : ∀ k : Fin n, k.val < m → c k = 0) : ∑ k, c k • y k = ∑ k : {k : Fin n // m ≤ k.val}, c k • y k := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun k : Fin n => m ≤ k.val) (by simp) fun k => c k • y k]
    exact (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => by rw [hm k (by simpa using hk), zero_smul]).symm
  have hs : ∑ k, c k • y k = 0 := by
    rw [sub i hc, ← hg]
    exact Finset.sum_congr rfl fun k _ => by simp only [c, dif_pos k.2]
  have hi : c i ≠ 0 := fun h0 => by
    have hm (k : Fin n) (hk : k.val < i.val + 1) : c k = 0 := by
      rcases (show k ≤ i from Nat.le_of_lt_succ hk).eq_or_lt with rfl | hk
      exacts [h0, hc k hk]
    have := Fintype.linearIndependent_iff.1 h (fun k => c k) (by rw [← sub _ hm, hs])
    refine hk ((show g k₀ = c k₀ by simp only [c, dif_pos k₀.2]).trans ?_)
    by_cases hk : k₀.val.val < i.val + 1
    exacts [hm _ hk, this ⟨k₀, not_lt.1 hk⟩]
  refine ⟨fun k => x₀ / c i * c k, fun k hk => by simp [hc k hk], div_mul_cancel₀ _ hi, ?_⟩
  simp only [mul_smul, ← Finset.smul_sum, hs, smul_zero]

variable [MeasurableSpace F] [ProperSpace F] [BorelSpace F] {μ : Measure F} {ψ : AddChar F ℂ} {δ : Fˣ}

def good (μ : Measure F) (ψ : AddChar F ℂ) (n : ℕ) (t : ℝ) : Submodule ℂ (Mx n F → ℂ) where
  carrier := {Φ | IsTest Φ ∧ Reduces μ ψ t Φ}
  zero_mem' := ⟨(matrixTestFunctions n F).zero_mem, 0, 0, by simp [Special], by simp [zeta]⟩
  add_mem' := by
    rintro Φ Φ' ⟨h, ν, L, s, e⟩ ⟨h', ν', L', s', e'⟩
    refine ⟨(matrixTestFunctions n F).add_mem h h', ν + ν', max L L', fun k hk => (Finset.mem_union.1 (Finsupp.support_add hk)).elim (s k) (s' k), fun W hW => ?_⟩
    rw [Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => _root_.add_mul _ _ _,
      ← e W (hW.mono (le_max_left _ _) le_rfl), ← e' W (hW.mono (le_max_right _ _) le_rfl)]
    simp only [zeta, Pi.add_apply, _root_.add_mul]
    exact integral_add (h.integrable_mul hW.int) (h'.integrable_mul hW.int)
  smul_mem' := by
    rintro a Φ ⟨h, ν, L, s, e⟩
    refine ⟨(matrixTestFunctions n F).smul_mem a h, a • ν, L, fun k hk => s k (Finsupp.support_smul hk), fun W hW => ?_⟩
    rw [Finsupp.sum_smul_index (fun _ => zero_mul _)]
    simp only [_root_.mul_assoc, ← Finsupp.mul_sum, ← e W hW, zeta, Pi.smul_apply, smul_eq_mul, integral_const_mul]

omit [BorelSpace F] in
theorem nearby (H : IsSelfDual μ ψ δ) {i : ℕ} {y : Mx n F} (h : Independent i y) :
    ∃ ε > 0, ∀ x : Mx n F, (∀ k : Fin n, i ≤ k.val → ‖x k - y k‖ ≤ ε) → Independent i x := by
  letI : NontriviallyNormedField F := { ‹NormedField F› with non_trivial := (H.exists_large 1).elim fun a ha => ⟨a, ha⟩ }
  obtain ⟨ε, h0, hε⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((isOpen_setOf_linearIndependent (𝕜 := F)).mem_nhds h)
  exact ⟨ε, h0, fun x hx => hε ((dist_pi_le_iff h0.le).2 fun k => by rw [dist_eq_norm]; exact hx k k.2)⟩

theorem vanish (H : IsSelfDual μ ψ δ) (B : Basic n μ ψ δ) (T : Tests n μ ψ δ) {Φ : Mx n F → ℂ} (hΦ : IsTest Φ) (t : ℝ) {i : Fin n} (hi : 1 ≤ i.val) {y : Mx n F}
    (h : Independent (i.val + 1) y) (h' : ¬ Independent i.val y) : ∃ ε > 0, Reduces μ ψ t (near i.val y ε Φ) := by
  obtain ⟨x₀, hx⟩ := H.exists_ne
  obtain ⟨c, c0, ci, cs⟩ := relation h h' x₀
  obtain ⟨s, ⟨hs, -⟩, s0⟩ := ((T.uniform Φ hΦ).and self_mem_nhdsWithin).exists
  have s0 : 0 < s := s0
  let v : Mx n F := fun a b => if a.val + 1 = i.val then c b else 0
  have hu : Unipotent (one + v) := fun a b hb => by
    have : v a b = 0 := by
      simp only [v]; split_ifs with e
      exacts [c0 b (by have : b.val ≤ a.val := hb; show b.val < i.val; omega), rfl]
    simp [this, one_apply]
  have ab : above (one + v) = x₀ := by
    unfold above
    rw [Finset.sum_eq_single (⟨i.val - 1, by omega⟩ : Fin n), Finset.sum_eq_single i]
    · have : i.val - 1 + 1 = i.val := by omega
      have e : ¬ (⟨i.val - 1, by omega⟩ : Fin n) = i := fun e => by have := congrArg Fin.val e; simp at this; omega
      simp [v, this, one_apply, e, ci]
    · intro b _ hb; exact if_neg fun e => hb (Fin.ext (by simp at e; omega))
    · simp
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      split_ifs with e
      · have e1 : ¬ a = b := fun e' => by subst e'; omega
        have e2 : ¬ a.val + 1 = i.val := fun e' => ha (Fin.ext (by simp; omega))
        simp [v, one_apply, e1, e2]
      · rfl
    · simp
  refine ⟨s / (‖v‖ + 1), by positivity, 0, ‖one + v‖, by simp [Special], fun W hW => ?_⟩
  have fix (x : Mx n F) : near i.val y (s / (‖v‖ + 1)) Φ (mul (one + v) x) = near i.val y (s / (‖v‖ + 1)) Φ x := by
    have r (k : Fin n) (hk : i.val ≤ k.val) : mul (one + v) x k = x k := by
      have : ¬ k.val + 1 = i.val := by omega
      rw [add_mul, one_mul]; ext l; simp [mul_apply, v, this]
    refine if_ctx_congr (forall₂_congr fun k hk => by rw [r k hk]) (fun hx => hs _ _ ?_) fun _ => rfl
    have e : mul v x = mul v fun k => if i.val ≤ k.val then x k - y k else 0 := by
      ext a b
      simp only [mul_apply, v]
      split_ifs with e
      · have := congrFun cs b
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
        rw [← sub_zero (∑ l, c l * x l b), ← this, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        split_ifs with e'
        · simp [_root_.mul_sub]
        · simp [c0 l (not_le.1 e')]
      · simp
    rw [add_mul, one_mul, add_sub_cancel_left, e]
    refine (B.norm _ _).trans (le_trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) (?_ : _ ≤ s / (‖v‖ + 1)) (norm_nonneg _) (by positivity)) (le_of_eq (by field_simp)))
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    split_ifs with e'
    exacts [hx k e', by rw [norm_zero]; positivity]
  have e := B.integral_twoSided (g := one + v) (h := one) (by simp [hu.det, -of_add_of]) fun x => near i.val y (s / (‖v‖ + 1)) Φ x * W x
  simp only [mul_one, fix, hW.left _ _ hu le_rfl, ab, mul_left_comm _ (ψ x₀), integral_const_mul] at e
  rw [Finsupp.sum_zero_index]
  exact (mul_left_eq_self₀.1 e).resolve_left hx

end TestFunctionReduction
open IndependentRowsCuts TestFunctionReduction

theorem s_rows (h1 : St_basic) (h2 : TestFunctionProperties) (h7 : St_open) : St_rows := by
  intro F _ _ _ _ _ μ ψ δ n H hn hn2 t ht
  have B := h1 F μ ψ δ n H hn
  have T := h2 F μ ψ δ n H hn
  have key (i : ℕ) (hi : 1 ≤ i) : i ≤ n → ∀ Φ : Mx n F → ℂ, IsTest Φ → (∀ y, Φ y ≠ 0 → Independent i y) → Reduces μ ψ t Φ := by
    induction i, hi using Nat.le_induction with
    | base =>
      refine fun _ Φ hΦ h => (T.cover Φ 1 (good μ ψ n t) hΦ fun y hy => ?_).2
      obtain ⟨ε, h0, hε⟩ := h7 F μ ψ δ n H hn hn2 t ht Φ y hΦ (h y hy)
      exact ⟨ε, h0, near_test hΦ _ _ h0, hε⟩
    | succ i hi ih =>
      refine fun hin Φ hΦ h => (T.cover Φ i (good μ ψ n t) hΦ fun y hy => ?_).2
      by_cases h' : Independent i y
      · obtain ⟨ε, h0, hε⟩ := nearby H h'
        exact ⟨ε, h0, near_test hΦ _ _ h0, ih (by omega) _ (near_test hΦ _ _ h0) fun x hx => hε x (near_ne hx).2⟩
      · obtain ⟨ε, h0, hε⟩ := vanish H B T hΦ t (i := ⟨i, hin⟩) hi (h y hy) h'
        exact ⟨ε, h0, near_test hΦ _ _ h0, hε⟩
  refine fun Φ hΦ => key n hn le_rfl Φ hΦ fun y _ => ?_
  have : IsEmpty {k : Fin n // n ≤ k.val} := ⟨fun k => k.1.2.not_ge k.2⟩
  exact linearIndependent_empty_type

end WeightedShifting
