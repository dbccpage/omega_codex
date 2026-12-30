import Mathlib
noncomputable section
open Classical Filter Topology
set_option linter.unusedSectionVars false
namespace PadicSections.G.LocalCurveModels
section O6SbD
variable {S : Type} [NormedField S] [IsUltrametricDist S] [CompleteSpace S]

theorem fin_tend {ι : Type} {g : ι → S} (h : ∀ ε > (0 : ℝ), {i | ε ≤ ‖g i‖}.Finite) :
    Tendsto g cofinite (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_cofinite]
  refine (h ε hε).subset (fun i hi => ?_)
  simp only [Set.mem_setOf_eq, Real.dist_eq, sub_zero, abs_norm, not_lt] at hi ⊢
  exact hi

theorem exists_forall_zpow_le_of_lt_one {c δ : ℝ} (hc : 0 < c) (hc1 : c < 1) (hδ : 0 < δ) : ∃ N : ℤ, ∀ k : ℤ, N ≤ k → c ^ k ≤ δ := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ hc1
  refine ⟨N, fun k hk => ?_⟩
  calc c ^ k ≤ c ^ (N : ℤ) := zpow_le_zpow_right_of_le_one₀ hc hc1.le hk
    _ = c ^ N := zpow_natCast c N
    _ ≤ δ := hN.le

theorem exists_forall_norm_lt_of_tendsto_atBot {a : ℤ → S} (ha : Tendsto a atBot (𝓝 0)) {ε : ℝ} (hε : 0 < ε) : ∃ N : ℤ, ∀ n ≤ N, ‖a n‖ < ε := by
  have h := (tendsto_order.1 (tendsto_norm_zero.comp ha)).2 ε (by simpa using hε)
  obtain ⟨N, hN⟩ := eventually_atBot.1 h
  exact ⟨N, fun n hn => hN n hn⟩

theorem tendsto_mul_cofinite_of_geometric_bound {c : ℝ} (hc : 0 < c) (hc1 : c < 1) {a P : ℤ → S} {A : ℝ} (m : ℤ) (hA : ∀ n, ‖a n‖ ≤ A)
    (ha : Tendsto a atBot (𝓝 0)) (hP1 : ∀ n, ‖P n‖ ≤ 1) (hPc : ∀ n, ‖P n‖ ≤ c ^ (n - m)) :
    Tendsto (fun n => a n * P n) cofinite (𝓝 0) := by
  apply fin_tend
  intro ε hε
  have hA0 : 0 ≤ A := le_trans (norm_nonneg _) (hA 0)
  obtain ⟨N1, hN1⟩ := exists_forall_norm_lt_of_tendsto_atBot ha hε
  obtain ⟨N, hN⟩ := exists_forall_zpow_le_of_lt_one hc hc1 (show 0 < ε / (A + 1) by positivity)
  refine (Set.finite_Icc N1 (m + N)).subset (fun n hn => ?_)
  simp only [Set.mem_setOf_eq, norm_mul] at hn
  simp only [Set.mem_Icc]
  constructor
  · by_contra h
    push_neg at h
    have := hN1 n h.le
    nlinarith [hP1 n, norm_nonneg (a n), norm_nonneg (P n)]
  · by_contra h
    push_neg at h
    have h2 := (hPc n).trans (hN (n - m) (by omega))
    have h3 : ‖a n‖ * ‖P n‖ ≤ A * (ε / (A + 1)) := mul_le_mul (hA n) h2 (norm_nonneg _) hA0
    have h4 : A * (ε / (A + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    linarith

theorem summable_mul_of_geometric_bound {c : ℝ} (hc : 0 < c) (hc1 : c < 1) {a P : ℤ → S} {A : ℝ} (m : ℤ) (hA : ∀ n, ‖a n‖ ≤ A)
    (ha : Tendsto a atBot (𝓝 0)) (hP1 : ∀ n, ‖P n‖ ≤ 1) (hPc : ∀ n, ‖P n‖ ≤ c ^ (n - m)) :
    Summable (fun n => a n * P n) :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (tendsto_mul_cofinite_of_geometric_bound hc hc1 m hA ha hP1 hPc)

theorem exists_uniform_norm_mul_le {c : ℝ} (hc : 0 < c) (hc1 : c < 1) {A ε : ℝ} (hA0 : 0 ≤ A) (hε : 0 < ε) (N1 : ℤ) :
    ∃ M : ℤ, ∀ (a P : ℤ → S) (m : ℤ), m ≤ M → (∀ n, ‖a n‖ ≤ A) → (∀ n ≤ N1, ‖a n‖ ≤ ε) → (∀ n, ‖P n‖ ≤ 1) →
      (∀ n, ‖P n‖ ≤ c ^ (n - m)) → ∀ n, ‖a n * P n‖ ≤ ε := by
  obtain ⟨N, hN⟩ := exists_forall_zpow_le_of_lt_one hc hc1 (show 0 < ε / (A + 1) by positivity)
  refine ⟨N1 - N, fun a P m hm hA hN1 hP1 hPc n => ?_⟩
  rw [norm_mul]
  by_cases hn : n ≤ N1
  · nlinarith [hN1 n hn, hP1 n, norm_nonneg (a n), norm_nonneg (P n)]
  · push_neg at hn
    have h2 := (hPc n).trans (hN (n - m) (by omega))
    have h3 : ‖a n‖ * ‖P n‖ ≤ A * (ε / (A + 1)) := mul_le_mul (hA n) h2 (norm_nonneg _) hA0
    have h4 : A * (ε / (A + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    linarith

end O6SbD

section O6SbD5
variable {S : Type} [NormedField S] [IsUltrametricDist S] [CompleteSpace S]

theorem summable_comp_of_tendsto_cofinite {α : Type} {G : ℤ × ℤ × ℤ → S} (hG : Tendsto G cofinite (𝓝 0)) {e : α → ℤ × ℤ × ℤ}
    (he : Function.Injective e) : Summable (G ∘ e) :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (hG.comp he.tendsto_cofinite)

theorem exists_hasSum_convolution_substitution {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (P : ℤ → ℤ → S) (hP1 : ∀ n i, ‖P n i‖ ≤ 1)
    (hPc : ∀ n i, ‖P n i‖ ≤ c ^ (n - i)) (hPP : ∀ n n' m, HasSum (fun i => P n i * P n' (m - i)) (P (n + n') m))
    {a b ab : ℤ → S} {A B : ℝ} (hA : ∀ n, ‖a n‖ ≤ A) (hB : ∀ n, ‖b n‖ ≤ B) (ha : Tendsto a atBot (𝓝 0))
    (hb : Tendsto b atBot (𝓝 0)) (hab : ∀ p, HasSum (fun n => a n * b (p - n)) (ab p)) (m : ℤ) :
    ∃ s, HasSum (fun i => (∑' n, a n * P n i) * (∑' n, b n * P n (m - i))) s ∧ HasSum (fun p => ab p * P p m) s := by
  have hA0 : 0 ≤ A := le_trans (norm_nonneg _) (hA 0)
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0)
  let G : ℤ × ℤ × ℤ → S := fun q => a q.1 * b q.2.1 * (P q.1 q.2.2 * P q.2.1 (m - q.2.2))
  have hGn : ∀ q, ‖G q‖ = ‖a q.1‖ * ‖b q.2.1‖ * (‖P q.1 q.2.2‖ * ‖P q.2.1 (m - q.2.2)‖) := fun q => by
    simp only [G, norm_mul]
  have hG : Tendsto G cofinite (𝓝 0) := by
    apply fin_tend
    intro ε hε
    obtain ⟨N1, hN1⟩ := exists_forall_norm_lt_of_tendsto_atBot ha (show 0 < ε / (B + 1) by positivity)
    obtain ⟨N2, hN2⟩ := exists_forall_norm_lt_of_tendsto_atBot hb (show 0 < ε / (A + 1) by positivity)
    obtain ⟨N, hN⟩ := exists_forall_zpow_le_of_lt_one hc hc1 (show 0 < ε / (A * B + 1) by positivity)
    have hAB : A * B * (ε / (A * B + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [mul_nonneg hA0 hB0]
    refine (((Set.finite_Icc N1 (2 * N + m - N2)).prod ((Set.finite_Icc N2 (2 * N + m - N1)).prod
      (Set.finite_Icc (N1 - N) (N + m - N2))))).subset (fun q hq => ?_)
    obtain ⟨n, n', i⟩ := q
    simp only [Set.mem_setOf_eq] at hq
    rw [hGn] at hq
    simp only at hq
    have p1 := hP1 n i
    have p2 := hP1 n' (m - i)
    have q1 := norm_nonneg (P n i)
    have q2 := norm_nonneg (P n' (m - i))
    have r1 := norm_nonneg (a n)
    have r2 := norm_nonneg (b n')
    have hPP1 : ‖P n i‖ * ‖P n' (m - i)‖ ≤ 1 := mul_le_one₀ p1 q2 p2
    have i1 : N1 < n := by
      by_contra h; push_neg at h
      have := hN1 n h
      have e1 : ‖a n‖ * (B + 1) < ε := by rwa [lt_div_iff₀ (by positivity)] at this
      nlinarith [hB n', mul_nonneg r1 r2, mul_nonneg q1 q2]
    have i2 : N2 < n' := by
      by_contra h; push_neg at h
      have := hN2 n' h
      have e1 : ‖b n'‖ * (A + 1) < ε := by rwa [lt_div_iff₀ (by positivity)] at this
      nlinarith [hA n, mul_nonneg r1 r2, mul_nonneg q1 q2]
    have hab0 : ‖a n‖ * ‖b n'‖ ≤ A * B := mul_le_mul (hA n) (hB n') r2 hA0
    have i3 : n - i < N := by
      by_contra h; push_neg at h
      have h1 := (hPc n i).trans (hN (n - i) h)
      have : ‖a n‖ * ‖b n'‖ * (‖P n i‖ * ‖P n' (m - i)‖) ≤ A * B * (ε / (A * B + 1)) := by
        apply mul_le_mul hab0 _ (mul_nonneg q1 q2) (mul_nonneg hA0 hB0)
        calc ‖P n i‖ * ‖P n' (m - i)‖ ≤ (ε / (A * B + 1)) * 1 := mul_le_mul h1 p2 q2 (by positivity)
          _ = _ := mul_one _
      linarith
    have i4 : n' - (m - i) < N := by
      by_contra h; push_neg at h
      have h1 := (hPc n' (m - i)).trans (hN _ h)
      have : ‖a n‖ * ‖b n'‖ * (‖P n i‖ * ‖P n' (m - i)‖) ≤ A * B * (ε / (A * B + 1)) := by
        apply mul_le_mul hab0 _ (mul_nonneg q1 q2) (mul_nonneg hA0 hB0)
        calc ‖P n i‖ * ‖P n' (m - i)‖ ≤ 1 * (ε / (A * B + 1)) := mul_le_mul p1 h1 q2 zero_le_one
          _ = _ := one_mul _
      linarith
    simp only [Set.mem_prod, Set.mem_Icc]
    omega
  have hGs : Summable G := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero hG
  have hF : ∀ i, HasSum (fun n => a n * P n i) (∑' n, a n * P n i) := fun i =>
    (summable_mul_of_geometric_bound hc hc1 i hA ha (fun n => hP1 n i) (fun n => hPc n i)).hasSum
  have hF' : ∀ i, HasSum (fun n => b n * P n (m - i)) (∑' n, b n * P n (m - i)) := fun i =>
    (summable_mul_of_geometric_bound hc hc1 (m - i) hB hb (fun n => hP1 n (m - i)) (fun n => hPc n (m - i))).hasSum
  refine ⟨∑' q, G q, ?_, ?_⟩
  ·
    let σ1 : ℤ × (ℤ × ℤ) ≃ ℤ × ℤ × ℤ :=
      { toFun := fun x => (x.2.1, x.2.2, x.1), invFun := fun q => (q.2.2, q.1, q.2.1),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have h1 : HasSum (G ∘ σ1) (∑' q, G q) := (Equiv.hasSum_iff σ1).2 hGs.hasSum
    refine h1.prod_fiberwise (fun i => ?_)
    have e : (fun nn : ℤ × ℤ => (G ∘ σ1) (i, nn)) = fun nn => (a nn.1 * P nn.1 i) * (b nn.2 * P nn.2 (m - i)) := by
      funext nn; simp only [Function.comp, σ1, G, Equiv.coe_fn_mk]; ring
    rw [e]
    have hs := summable_comp_of_tendsto_cofinite hG (e := fun nn : ℤ × ℤ => σ1 (i, nn)) (fun x y h => by
      have := σ1.injective h; simp only [Prod.mk.injEq, true_and] at this; exact this)
    have hs2 : Summable (fun x : ℤ × ℤ => (a x.1 * P x.1 i) * (b x.2 * P x.2 (m - i))) := by
      refine hs.congr (fun nn => ?_)
      simp only [Function.comp, σ1, G, Equiv.coe_fn_mk]; ring
    exact HasSum.mul (f := fun n => a n * P n i) (g := fun n => b n * P n (m - i)) (hF i) (hF' i) hs2
  ·
    have h2 : HasSum (G ∘ (Equiv.prodAssoc ℤ ℤ ℤ)) (∑' q, G q) := (Equiv.hasSum_iff _).2 hGs.hasSum
    have h3 : HasSum (fun nn : ℤ × ℤ => a nn.1 * b nn.2 * P (nn.1 + nn.2) m) (∑' q, G q) := by
      refine h2.prod_fiberwise (fun nn => ?_)
      have := (hPP nn.1 nn.2 m).mul_left (a nn.1 * b nn.2)
      refine this.congr_fun (fun i => ?_)
      simp only [Function.comp, G, Equiv.prodAssoc_apply]
    let σ3 : ℤ × ℤ ≃ ℤ × ℤ :=
      { toFun := fun x => (x.2, x.1 - x.2), invFun := fun q => (q.1 + q.2, q.1),
        left_inv := fun x => by simp, right_inv := fun q => by simp }
    have h4 := (Equiv.hasSum_iff σ3).2 h3
    refine h4.prod_fiberwise (fun p => ?_)
    have := (hab p).mul_right (P p m)
    refine this.congr_fun (fun n => ?_)
    simp only [Function.comp, σ3, Equiv.coe_fn_mk, add_sub_cancel]
end O6SbD5
end PadicSections.G.LocalCurveModels
