import Gln.GaussianModel.AllRanks.Limit.ToricClasses.ToricSignPerturbationCost
import Gln.GaussianModel.AllRanks.Limit.ToricClasses.ToricLimits

noncomputable section

namespace Grand.Limit.Build.Model

open Filter Topology
open Chow (of)

variable {E P : Type} [AddCommGroup E] [Divisors P] {n : ℕ} (m : Model E n P) {H w : P → ℝ}

theorem exists_pair (d : Dominates H w) : ∃ Δ D, m.Approx H Δ ∧ m.Approx w D ∧ (∀ j, Toric.Dominates (Δ j) (D j)) ∧ (0 ≤ w → 0 ≤ D) := by
  obtain ⟨Δ, a, p⟩ := m.approx_convex (d.2.div_const zero_le_two)
  obtain ⟨Δ', a', p', l⟩ : ∃ Δ', m.Approx (fun p => (H p + w p) / 2) Δ' ∧ (∀ j, IsPolytope (Δ' j)) ∧ (0 ≤ w → Δ ≤ Δ') := by
    obtain ⟨Δ', a', p'⟩ := m.approx_convex (d.1.div_const zero_le_two)
    by_cases h : 0 ≤ w
    · refine ⟨Δ' ⊔ Δ, ?_, fun j => (p' j).sup (p j), fun _ => le_sup_right⟩
      convert a'.sup a using 1
      exact left_eq_sup.2 fun p => by linarith [show 0 ≤ w p from h p]
    · exact ⟨Δ', a', p', h.elim⟩
  refine ⟨Δ' + Δ, Δ' - Δ, ?_, ?_, fun j => ⟨by simpa using (p' j).add (p' j), by simpa using (p j).add (p j)⟩, fun h => sub_nonneg.2 (l h)⟩
  · convert a'.add a using 1; ext; simp only [Pi.add_apply]; ring
  · convert a'.sub a using 1; ext; simp only [Pi.sub_apply]; ring

variable [Module ℚ E]

theorem exists_shares {S : Type} [Fintype S] {w : S → P → ℝ} (c : IsConvex H) (d : ∀ s, Dominates H (w s)) :
    ∃ (Δ : ℕ → Val E → ℝ) (D : S → ℕ → Val E → ℝ), m.Approx ((Fintype.card S + 1 : ℝ) • H) Δ ∧ (∀ j, IsPolytope (Δ j)) ∧ (∀ s, m.Approx (w s) (D s)) ∧
      (∀ s j, Toric.Dominates (Δ j) (D s j)) ∧ ∀ s, 0 ≤ w s → 0 ≤ D s := by
  choose Δ D a b e l using fun s => m.exists_pair (d s)
  obtain ⟨Δ₀, a₀, p⟩ := m.approx_convex c
  refine ⟨∑ s, Δ s + Δ₀, D, by simpa [add_smul, Nat.cast_smul_eq_nsmul] using (Approx.sum (s := .univ) a).add a₀, fun j => ?_, b, fun s j => ?_, l⟩
  · simpa only [Pi.add_apply, Finset.sum_apply] using (IsPolytope.sum fun s _ => (e s j).isPolytope).add (p j)
  · classical
    rw [Pi.add_apply, Finset.sum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
    exact ((e s j).add_right (.sum fun s _ => (e s j).isPolytope)).add_right (p j)

theorem limit_sign : ∃ c ≥ 0, ∀ {A B : Type} [Fintype A] [Fintype B] {H : P → ℝ} {α : A → ℝ} {D : A → P → ℝ} {u : A → Fin n → P → ℝ}
    {β : B → ℝ} {v : B → Fin n → P → ℝ} {K M L δ : ℝ}, K = Fintype.card (A ⊕ A × Fin n ⊕ B × Fin n) + 1 → K * M + 1 ≤ L → ∑ a, |K * α a| ≤ L → ∑ b, |β b| ≤ L →
    0 < δ → δ ≤ 1 → IsConvex H → SizeLE H M → (∀ a, 0 ≤ D a) → (∀ a, Dominates H (D a)) → (∀ a i, Dominates H (u a i)) → (∀ b i, Dominates H (v b i)) →
    ‖(K : ℂ) • (m.lim H * (∑ b, (β b : ℂ) • ∏ i, m.lim (v b i)) - ∑ a, (α a : ℂ) • (m.lim (D a) * ∏ i, m.lim (u a i)))‖ < δ ^ 2 →
    -(c * (∑ a, |K * α a| * √(K ^ (2 * n - 1) * (m.num (m.lim (D a) * m.lim H ^ (2 * n - 1))).re) + δ * L ^ (n + 1)) ^ 2) ≤
      (-1) ^ n * (m.num ((∑ b, (β b : ℂ) • ∏ i, m.lim (v b i)) ^ 2)).re := by
  obtain ⟨c, c0, sign⟩ := m.toric_sign
  refine ⟨c, c0, fun {A B _ _ H α D u β v K M L δ} hK hL hα hβ δ0 δ1 cH s pos dD du dv small => ?_⟩
  obtain ⟨Δ, F, a, p, b, d, l⟩ := m.exists_shares (w := Sum.elim D (Sum.elim u.uncurry v.uncurry)) cH (by simp [dD, du, dv])
  rw [← hK] at a
  have K0 : 0 ≤ K := by rw [hK]; positivity
  have tH := m.lim_smul K cH.tame ▸ a.tendsto
  have tξ : Tendsto (fun j => m.gauge.inc (∑ b, β b • ∏ i, of (F (.inr (.inr (b, i))) j))) atTop (𝓝 (∑ b, (β b : ℂ) • ∏ i, m.lim (v b i))) := by
    simp only [map_sum, Gauge.inc_smul]
    exact tendsto_finsetSum _ fun k _ => (tendsto_prod fun i => b (.inr (.inr (k, i)))).const_smul _
  have tη : Tendsto (fun j => m.gauge.inc (∑ a, (K * α a) • (of (F (.inl a) j) * ∏ i, of (F (.inr (.inl (a, i))) j)))) atTop
      (𝓝 ((K : ℂ) • ∑ a, (α a : ℂ) • (m.lim (D a) * ∏ i, m.lim (u a i)))) := by
    simp only [map_sum, mul_smul, Gauge.inc_smul, map_mul, Finset.smul_sum]
    exact tendsto_finsetSum _ fun k _ => (((b (.inl k)).tendsto.mul (tendsto_prod fun i => b (.inr (.inl (k, i))))).const_smul _).const_smul _
  have td (k : A) : Tendsto (fun j => m.deg (Δ j) (F (.inl k) j)) atTop (𝓝 (K ^ (2 * n - 1) * (m.num (m.lim (D k) * m.lim H ^ (2 * n - 1))).re)) := by
    have := (b (.inl k)).tendsto.mul (tH.pow (2 * n - 1))
    simp only [← map_pow, ← map_mul] at this
    simpa only [smul_pow, mul_smul_comm, map_smul, smul_eq_mul, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Sum.elim_inl, deg] using tendsto_num this
  have t2 := tξ.pow 2
  have te := (tH.mul tξ).sub tη
  simp only [← map_pow, ← map_mul, ← map_sub, smul_mul_assoc, ← smul_sub] at t2 te
  refine le_of_tendsto_of_tendsto ((((tendsto_finsetSum _ fun k _ => (td k).sqrt.const_mul _).add_const _).pow 2).const_mul c).neg
    ((tendsto_num t2).const_mul _) ?_
  filter_upwards [te.norm.eventually_lt_const small, a.eventually one_pos] with j e near
  refine sign (by linarith [mul_nonneg K0 s.nonneg]) hα hβ δ0 δ1 (p j) (.mono (fun q => ?_) hL) (fun k => l (.inl k) (pos k) j) (fun _ => d _ j)
    (fun _ _ => d _ j) (fun _ _ => d _ j) e
  have x : |K * H q - Δ j (m.val q)| ≤ _ := near q
  linarith [m.weaken (s.const_mul K0) q, abs_sub_abs_le_abs_sub (Δ j (m.val q)) (K * H q), abs_sub_comm (K * H q) (Δ j (m.val q))]

abbrev classes : Classes n P where
  Class := m.gauge.Ring
  root := m.gauge.e
  root_pos := m.gauge.e_pos
  norm_smul_le := m.gauge.norm_smul_le
  of := m.lim
  of_add := m.lim_add
  of_smul := m.lim_smul
  of_unit := m.lim_unit
  star_of t := let ⟨_, a⟩ := m.approx_tame t; tendsto_nhds_unique (by simpa using a.tendsto.star) a.tendsto
  norm_of := let ⟨C, h⟩ := m.norm_lim 1; ⟨_, C, fun u _ => h u⟩
  apart := m.lim_apart
  dense := by
    let S := Algebra.adjoin ℂ (m.lim '' {u | IsConvex u})
    refine m.gauge.induction isClosed_closure (fun c x => subset_closure (S.smul_mem ?_ c)) fun _ _ => S.toSubmodule.topologicalClosure.add_mem
    refine Chow.induction x (fun _ _ a b => by simpa using add_mem a b) fun c k Δ h => ?_
    rw [Gauge.inc_smul, map_prod]
    exact S.smul_mem (prod_mem fun i _ => Algebra.subset_adjoin ⟨_, m.convex (h i), m.lim_polytope (h i)⟩) _
  num := m.num
  num_star := m.num_star
  graded := m.graded
  nonneg := m.nonneg
  nonneg_convex := m.nonneg_convex
  sign := by
    obtain ⟨c, c0, sign⟩ := m.limit_sign
    obtain ⟨k, hk⟩ : ∃ k : ℝ → ℝ, ∀ x, k x = x + (x * n + x * n) + 1 := ⟨_, fun _ => rfl⟩
    have bk : Bounded (fun x => x) k := (by bounded : Bounded _ fun x : ℝ => x + (x * n + x * n) + 1).congr fun x => (hk x).symm
    obtain ⟨C, hC⟩ := Bounded.exists_le (R := fun x : ℝ => x)
      (b := fun x => max (c * (x * (k x * √(k x ^ (2 * n - 1))) + 1) ^ 2) (k x * (x * (k x * x * x + 1) ^ (n + 1)) ^ 2 + 1)) (by bounded)
    refine ⟨C, fun A B _ _ H α D u β v ξ N M γ hN cA cB hM hγ cH s hα hβ pos dD du dv cost e small => ?_⟩
    have M2 := hN.trans hM
    have γ0 : 0 < γ := lt_of_lt_of_le (by positivity) hγ
    obtain ⟨K, hK⟩ : ∃ K : ℝ, K = Fintype.card (A ⊕ A × Fin n ⊕ B × Fin n) + 1 := ⟨_, rfl⟩
    have K1 : 1 ≤ K := hK ▸ le_add_of_nonneg_left (by positivity)
    have KN {x} (h : N ≤ x) : K ≤ k x := by
      simp only [hK, hk, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul]; gcongr <;> linarith
    have kM := KN hM
    have kN := KN le_rfl
    have k1 := K1.trans kM
    have k2 := K1.trans kN
    have CN := (le_max_left ..).trans (hC N)
    have CM := (le_max_right ..).trans (hC M)
    rw [big_eq ‹_›] at CN CM
    have sum {T : Type} [Fintype T] {f : T → ℝ} {x y : ℝ} (c : Fintype.card T ≤ x) (y0 : 0 ≤ y) (h : ∀ t, f t ≤ y) : ∑ t, f t ≤ x * y :=
      (Finset.sum_le_sum fun t _ => h t).trans (by simpa using mul_le_mul_of_nonneg_right c y0)
    generalize hL : k M * M * M + 1 = L at CM
    have L1 : 1 ≤ L := hL ▸ le_add_of_nonneg_left (by positivity)
    have l1 : M * (K * M) + 1 ≤ L := by rw [← hL, mul_comm M]; gcongr
    have l2 : M ≤ K * M := le_mul_of_one_le_left (by positivity) K1
    subst e
    refine le_trans (neg_le_neg ?_) (sign (α := α) (L := L) (δ := (M * L ^ (n + 1))⁻¹) hK (by nlinarith) ?_ ?_ (by positivity)
      (inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ L1))) cH s pos dD du dv ?_)
    · calc _ ≤ c * (N * (k N * √(k N ^ (2 * n - 1)) * √γ) + √γ) ^ 2 := by
            gcongr
            · refine sum cA (by positivity) fun a => ?_
              have x := Real.sqrt_le_sqrt (cost a)
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs] at x
              rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ K), Real.sqrt_mul (by positivity), mul_mul_mul_comm]; gcongr
            · rw [mul_inv, inv_mul_cancel_right₀ (by positivity)]
              exact Real.le_sqrt_of_sq_le ((pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) two_ne_zero).trans hγ)
        _ = c * (N * (k N * √(k N ^ (2 * n - 1))) + 1) ^ 2 * √γ ^ 2 := by ring
        _ ≤ _ := by rw [Real.sq_sqrt γ0.le]; gcongr
    · exact (sum (y := K * M) (cA.trans hM) (by positivity) fun a => by rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ K)]; gcongr; exact hα a).trans (by linarith)
    · exact (sum (cB.trans hM) (by positivity) fun b => (hβ b).trans l2).trans (by linarith)
    · have r : ‖(K : ℂ)‖ ^ m.gauge.σ ≤ k M := by
        rw [Complex.norm_of_nonneg (by positivity)]; exact (Real.rpow_le_self_of_one_le K1 (Nat.cast_inv_le_one _)).trans kM
      refine ((m.gauge.norm_smul_le ..).trans (mul_le_mul r small (norm_nonneg _) (by positivity))).trans_lt ?_
      rw [inv_pow, mul_inv_lt_iff₀ (by positivity), lt_inv_mul_iff₀ (by positivity)]; linarith

end Grand.Limit.Build.Model
