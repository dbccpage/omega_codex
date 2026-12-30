import Gln.GaussianModel.AllRanks.Chart.Explicit
import Gln.GaussianModel.AllRanks.Limit.BanachClasses

noncomputable section
namespace Grand.Zero
open Limit Tube Filter Topology
variable {n d : ℕ} [HasField n] {P ι κ V : Type} [Setting n P] [NormedAddCommGroup V] [NormedSpace ℂ V] {R ν : ι → ℝ} {S : κ → ℝ}

variable (P) in
structure Space where
  carrier : Type
  [group : NormedAddCommGroup carrier]
  [space : NormedSpace ℂ carrier]
  [complete : CompleteSpace carrier]
  incl : carrier →L[ℂ] Class P
  injective : Function.Injective incl

instance : CoeSort (Space P) Type := ⟨Space.carrier⟩
instance (B : Space P) : NormedAddCommGroup B := B.group
instance (B : Space P) : NormedSpace ℂ B := B.space
instance (B : Space P) : CompleteSpace B := B.complete

theorem exists_smul_small (w : V) {r : ℝ} (h : ‖w‖ < r) : ∃ v : V, ‖v‖ < 1 ∧ (r : ℂ) • v = w :=
  have p := (norm_nonneg w).trans_lt h
  ⟨(r : ℂ)⁻¹ • w, by simpa [norm_smul, abs_of_pos p, inv_mul_lt_one₀ p], smul_inv_smul₀ (mod_cast p.ne') w⟩

theorem norm_le_of_ball (Λ : V →ₗ[ℂ] Class P) {a : ℝ} (h : ∀ w, ‖w‖ ≤ 1 → ‖Λ w‖ ≤ a) (w) : ‖Λ w‖ ≤ a * ‖w‖ ^ (root P : ℝ)⁻¹ := by
  have : (‖w‖ : ℂ) • (‖w‖ : ℂ)⁻¹ • w = w := by by_cases z : w = 0; exacts [by simp [z], smul_inv_smul₀ (by simpa) w]
  conv_lhs => rw [← this, map_smul, norm_smul_class, Complex.norm_real, norm_norm, mul_comm]
  gcongr
  exact h _ (by simpa [norm_smul] using inv_mul_le_one)

variable [CompleteSpace V]

theorem Space.exists_quotient (e : V →L[ℂ] Class P) : ∃ (B : Space P) (q : V →L[ℂ] B), (∀ b, ‖q b‖ ≤ ‖b‖ ∧ B.incl (q b) = e b) ∧ ∀ y, ‖y‖ < 1 → ∃ b, q b = y ∧ ‖b‖ < 1 :=
  have : IsClosed (e.ker : Set V) := e.isClosed_ker
  ⟨⟨V ⧸ e.ker, ⟨e.ker.liftQ e le_rfl, continuous_quot_lift _ e.continuous⟩, LinearMap.ker_eq_bot.1 (e.ker.ker_liftQ_eq_bot' _ rfl)⟩,
    ⟨e.ker.mkQ, continuous_quot_mk⟩, fun b => ⟨Submodule.Quotient.norm_mk_le _ b, rfl⟩, fun _ => QuotientAddGroup.norm_lt_iff.1⟩

theorem Space.exists_hull (Λ : ι → V →L[ℂ] Class P) (s : Summable ν) (h : ∀ i w, ‖w‖ ≤ 1 → ‖Λ i w‖ ≤ ν i) : ∃ (B : Space P) (L : ι → V →L[ℂ] B),
    (∀ i, ‖L i‖ ≤ 1 ∧ ∀ w, B.incl (L i w) = Λ i w) ∧ ∀ y : B, ‖y‖ < 1 → ∃ w : ι → V, (∀ i, ‖w i‖ ≤ 1) ∧ HasSum (fun i => Λ i (w i)) (B.incl y) := by
  classical
  have a (w : lp (fun _ : ι => V) 1) (i) : ‖Λ i (w i)‖ ≤ ν i * ‖w‖ ^ (root P : ℝ)⁻¹ := (norm_le_of_ball (Λ i).toLinearMap (h i) _).trans <| by
    gcongr; exacts [(norm_nonneg _).trans (h i 0 (by simp)), lp.norm_apply_le_norm one_ne_zero w i]
  have b (w) := (s.mul_right _).of_norm_bounded (a w)
  let e : lp (fun _ : ι => V) 1 →ₗ[ℂ] Class P := ⟨⟨fun w => ∑' i, Λ i (w i), fun v w => (b v).tsum_add (b w) ▸ tsum_congr fun i => map_add (Λ i) (v i) (w i)⟩,
    fun c w => (b w).tsum_const_smul c ▸ tsum_congr fun i => map_smul (Λ i) c (w i)⟩
  obtain ⟨B, q, l, o⟩ := exists_quotient ⟨e, continuous_of_root_bound e.toAddMonoidHom _ fun w => tsum_of_norm_bounded (s.hasSum.mul_right _) (a w)⟩
  refine ⟨B, fun i => q ∘L lp.singleContinuousLinearMap ℂ (fun _ => V) 1 i, fun i => ⟨ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => (l _).1.trans (by simp),
    fun w => (l _).2.trans ((tsum_eq_single i fun j z => by simp [z]).trans (by simp))⟩, fun y z => ?_⟩
  obtain ⟨w, rfl, o⟩ := o y z
  exact ⟨w, fun i => (lp.norm_apply_le_norm one_ne_zero w i).trans o.le, (l w).2 ▸ (b w).hasSum⟩

theorem Space.exists_weighted (hR : Counted R) (Λ : ι → V →L[ℂ] Class P) (b : Bounded R ν) (h : ∀ i w, ‖w‖ ≤ 1 → ‖Λ i w‖ ≤ ν i) (K : ℕ) : ∃ B : Space P,
    (∃ (L : ι → V →L[ℂ] B) (C : ℕ), ∃ θ > (0 : ℝ), ∀ i, ‖L i‖ ≤ big (R i) ^ C * ν i ^ θ ∧ ∀ w, B.incl (L i w) = Λ i w) ∧
    ∃ A, ∀ (m : ℕ) (y : B), ‖y‖ < 1 → ∃ (c : ι → ℂ) (w : ι → V), (∀ i, ‖c i‖ ≤ big m ^ root P) ∧ (∀ i, ‖w i‖ ≤ 1) ∧
      big m ^ K * ‖B.incl y - ∑ i ∈ (hR.finite (big m)).toFinset, c i • Λ i (w i)‖ ≤ A := by
  classical
  have p (i) : 0 ≤ ν i := (norm_nonneg _).trans (h i 0 (by simp))
  let ε (i) := ν i ^ ((K + 1 : ℕ) : ℝ)⁻¹
  have e0 (i) : 0 ≤ ε i := Real.rpow_nonneg (p i) _
  have e (i) : ε i ^ (K + 1) = ν i := Real.rpow_inv_natCast_pow (p i) K.succ_ne_zero
  obtain ⟨C, c⟩ := (Bounded.self.big.mul (show Bounded R ε from b.rpow (by positivity))).exists_le
  obtain ⟨D, s⟩ := id hR
  let a (i) : ℂ := ((big (R i) ^ (D + C * K) * ε i) ^ root P : ℝ)
  have na (i) : ‖a i‖ = (big (R i) ^ (D + C * K) * ε i) ^ root P := Complex.norm_of_nonneg (by have := big_pos (R i); have := e0 i; positivity)
  have small (i w) (l : ‖w‖ ≤ 1) {m : ℝ} (o : 0 ≤ m) (u : m * ε i ≤ big (R i) ^ C) : m ^ K * ‖(a i)⁻¹ • Λ i w‖ ≤ (big (R i) ^ D)⁻¹ := by
    have := big_pos (R i); have := e0 i
    grw [norm_smul_class, norm_inv, na, ← inv_pow, Real.pow_rpow_inv_natCast (by positivity) (root_pos P).ne', h i w l, ← e]
    calc _ = (m * ε i) ^ K * (ε i / ε i) / big (R i) ^ (D + C * K) := by ring
      _ ≤ (big (R i) ^ C) ^ K * 1 / big (R i) ^ (D + C * K) := by gcongr; exact div_self_le_one _
      _ = _ := by rw [pow_add, pow_mul]; field_simp
  have low (i) {m} (l : m ≤ big (R i)) : m * ε i ≤ big (R i) ^ C := (mul_le_mul_of_nonneg_right l (e0 i)).trans (c i)
  obtain ⟨B, L, l, o⟩ := exists_hull (fun i => (a i)⁻¹ • Λ i) s fun i w l => by simpa using small i w l zero_le_one (low i (one_le_big _))
  refine ⟨B, ⟨fun i => a i • L i, (D + C * K) * root P, ((K + 1 : ℕ) : ℝ)⁻¹ * root P, by have := root_pos P; positivity, fun i => ⟨?_, fun w => ?_⟩⟩, ∑' i, (big (R i) ^ D)⁻¹, fun m y z => ?_⟩
  · grw [norm_smul, (l i).1, mul_one, na, mul_pow, pow_mul, Real.rpow_mul_natCast (p i)]
  · simp only [_root_.smul_apply, map_smul, (l i).2]
    rcases (e0 i).eq_or_lt with z | z
    · simp [show Λ i w = 0 by simpa [← e, ← z] using norm_le_of_ball (Λ i).toLinearMap (h i) w]
    · exact smul_inv_smul₀ (norm_pos_iff.1 (by have := big_pos (R i); rw [na]; positivity)) _
  obtain ⟨w, u, t⟩ := o y z
  have m0 := big_pos m
  refine ⟨fun i => if 1 ≤ big m * ε i then (a i)⁻¹ else 0, w, fun i => ?_, u, ?_⟩
  · dsimp only
    split_ifs with q
    · have := big_pos (R i); have := pos_of_mul_pos_right (one_pos.trans_le q) m0.le
      rw [norm_inv, na, ← inv_pow]
      exact pow_le_pow_left₀ (by positivity) ((inv_le_iff_one_le_mul₀ (by positivity)).2 (q.trans (by gcongr; exact le_mul_of_one_le_left (e0 i) (one_le_pow₀ (one_le_big _))))) _
    · rw [norm_zero]; positivity
  rw [← le_div_iff₀' (by positivity)]
  refine (t.sub (hasSum_subtype_iff_indicator.1 (Finset.hasSum ..))).norm_le_of_bounded (s.hasSum.div_const _) fun i => (le_div_iff₀' (by positivity)).2 ?_
  simp only [Set.indicator_apply, Set.Finite.coe_toFinset]
  split_ifs with q q'
  · simpa using (inv_big_pow_pos (R i) D).le
  · simpa using small i _ (u i) m0.le ((not_le.1 q').le.trans (one_le_pow₀ (one_le_big _)))
  · simpa using small i _ (u i) m0.le (low i (not_le.1 q).le)

variable (d) in
def AllOrders (Q : Space P → Prop) : Prop := ∃ (ι : Type) (R : ι → ℕ) (X : ι → Class P), IsPoly d (fun i => R i) X ∧
  ∀ K : ℕ, ∃ B, Q B ∧ ∃ A, ∀ (m : ℕ) (y : B), ‖y‖ < 1 → ∃ i, R i = m ∧ big m ^ K * ‖B.incl y - X i‖ ≤ A

structure Space.Holds (B : Space P) (R : ι → ℝ) (X : ι → Class P) (S : κ → ℝ) (Λ : κ → V →L[ℂ] Class P) : Prop where
  classes : ∃ (y : ι → B) (C : ℕ), ∃ θ > (0 : ℝ), ∀ i, B.incl (y i) = X i ∧ ‖y i‖ ≤ big (R i) ^ C * ‖X i‖ ^ θ
  maps : ∃ L : κ → V →L[ℂ] B, Bounded S L ∧ ∀ a w, B.incl (L a w) = Λ a w

variable {X : ι → Class P} {Λ : κ → V →L[ℂ] Class P}

def merge (X : ι → Class P) (Λ : κ → V →L[ℂ] Class P) : ι ⊕ κ → ℂ × V →L[ℂ] Class P := Sum.elim (fun i => (ContinuousLinearMap.fst ℂ ℂ V).smulRight (X i)) (Λ · ∘L .snd ℂ ℂ V)

theorem Space.exists_order (c : Counted (Sum.elim R S)) (a : Bounded R X) (b : Bounded (S ·.1) fun p : κ × {w : V // ‖w‖ ≤ 1} => Λ p.1 p.2) (K : ℕ) :
    ∃ B : Space P, B.Holds R X S Λ ∧ ∃ A, ∀ (m : ℕ) (y : B), ‖y‖ < 1 → ∃ (t : _ → ℂ) (w : _ → ℂ × V), (∀ i, ‖t i‖ ≤ big m ^ root P) ∧ (∀ i, ‖w i‖ ≤ 1) ∧
      big m ^ K * ‖B.incl y - ∑ i ∈ (c.finite (big m)).toFinset, t i • merge X Λ i (w i)‖ ≤ A := by
  obtain ⟨D, b⟩ := b
  obtain ⟨E, a⟩ := a
  refine (exists_weighted (ν := Sum.elim (‖X ·‖) fun a => big (S a) ^ D) c (merge X Λ) ⟨E + D, ?_⟩ ?_ K).imp fun B ⟨⟨L, C, θ, p, l⟩, h⟩ => ⟨⟨?_, ?_⟩, h⟩
  · rintro (i | i)
    · exact (norm_norm _).trans_le ((a i).trans (big_pow_le _ (by omega)))
    · exact (Real.norm_of_nonneg (pow_pos (big_pos _) D).le).trans_le (big_pow_le _ (by omega))
  · rintro (i | i) w l
    · exact (norm_smul_class w.1 (X i)).trans_le (mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one (norm_nonneg _) ((norm_fst_le w).trans l) (by positivity)))
    · exact b (i, ⟨w.2, (norm_snd_le w).trans l⟩)
  · exact ⟨fun i => L (.inl i) (1, 0), C, θ, p, fun i => ⟨((l _).2 _).trans (one_smul ℂ _), (ContinuousLinearMap.unit_le_opNorm _ _ (by simp)).trans (l _).1⟩⟩
  · exact ⟨fun i => L (.inr i) ∘L .inr ℂ ℂ V, ((Bounded.self.big.pow C).mul ((Bounded.self.big.pow D).rpow p.le)).of_le fun i =>
      ((ContinuousLinearMap.opNorm_comp_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ..))).trans (l _).1, fun _ _ => (l _).2 _⟩

theorem counted_sum (hR : Counted R) (hS : Counted S) : Counted (Sum.elim R S) :=
  let ⟨C, c⟩ := hR
  let ⟨D, d⟩ := hS
  have l {E} (h : E ≤ C + D) (r) := inv_anti₀ (pow_pos (big_pos r) E) (big_pow_le r h)
  ⟨C + D, .sum _ (c.of_nonneg_of_le (fun _ => (inv_big_pow_pos ..).le) fun _ => l (by omega) _) (d.of_nonneg_of_le (fun _ => (inv_big_pow_pos ..).le) fun _ => l (by omega) _)⟩

theorem Space.exists_holds (hR : Counted R) (hS : Counted S) (a : Bounded R X) (b : Bounded (S ·.1) fun p : κ × {w : V // ‖w‖ ≤ 1} => Λ p.1 p.2) :
    ∃ B : Space P, B.Holds R X S Λ := (exists_order (counted_sum hR hS) a b 0).imp fun _ => And.left

theorem allOrders_holds (hR : Counted R) (hS : Counted S) (a : IsPoly d R X) (b : IsPoly d (S ·.1) fun p : κ × {w : V // ‖w‖ ≤ 1} => Λ p.1 p.2) :
    AllOrders d (Space.Holds · R X S Λ) := by
  have c := counted_sum hR hS
  let T := Σ m : ℕ, {t : ι ⊕ κ → ℂ // ∀ i, ‖t i‖ ≤ big m ^ root P} × {w : ι ⊕ κ → ℂ × V // ∀ i, ‖w i‖ ≤ 1}
  refine ⟨T, (·.1), fun p => ∑ i ∈ (c.finite (big p.1)).toFinset, p.2.1.1 i • merge X Λ i (p.2.2.1 i), ?_, fun K =>
    (Space.exists_order c a.bounded b.bounded K).imp fun B h => ⟨h.1, h.2.imp fun A h m y l => let ⟨t, w, a, b, h⟩ := h m y l; ⟨⟨m, ⟨t, a⟩, w, b⟩, rfl, h⟩⟩⟩
  simp only [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight]
  have l : Bounded (fun q : Σ p : T, (c.finite (big p.1)).toFinset.toLeft => q.1.1) (R ·.2) := ⟨1, fun q => (abs_le_big _).trans (by simpa using Finset.mem_toLeft.1 q.2.2)⟩
  have r : Bounded (fun q : Σ p : T, (c.finite (big p.1)).toFinset.toRight => q.1.1) (S ·.2) := ⟨1, fun q => (abs_le_big _).trans (by simpa using Finset.mem_toRight.1 q.2.2)⟩
  refine .add (.sum_finset (hR.bounded_card l) (.smul ?_ ⟨_, fun q => q.1.2.1.2 _⟩)) (.sum_finset (hS.bounded_card r) (.smul ?_ ⟨_, fun q => q.1.2.1.2 _⟩))
  · exact (a.reindex _ l).smul (c := fun q => (q.1.2.2.1 (.inl q.2)).1) (.of_le_const 1 fun q => (norm_fst_le _).trans (q.1.2.2.2 _))
  · exact b.reindex (fun q : Σ p : T, (c.finite (big p.1)).toFinset.toRight => (q.2.1, ⟨_, (norm_snd_le _).trans (q.1.2.2.2 (.inr q.2))⟩)) r

namespace AllOrders
variable {Q Q' : Space P → Prop}

theorem mono (h : AllOrders d Q) (l : ∀ B, Q B → Q' B) : AllOrders d Q' :=
  let ⟨ι, R, X, p, h⟩ := h
  ⟨ι, R, X, p, fun K => (h K).imp fun B => .imp_left (l B)⟩

protected theorem «exists» (h : AllOrders d Q) : ∃ B, Q B := let ⟨_, _, _, _, h⟩ := h; (h 0).imp fun _ => And.left

theorem explicit {ξ : Class P} (h : AllOrders d fun B => ξ ∈ Set.range B.incl) : Explicit d ξ := by
  obtain ⟨ι, R, X, p, h⟩ := h
  obtain ⟨ε, e, -, q⟩ := exists_negligible (R := fun m : ℕ => m) (Q := fun m ε => ∃ i, ∃ c : ℂ, R i = m ∧ ‖c‖ ≤ big m ∧ ‖ξ - c • X i‖ ≤ ε)
    (fun _ _ _ l ⟨i, c, a, b, h⟩ => ⟨i, c, a, b, h.trans l⟩) fun K => by
    obtain ⟨B, ⟨y, e⟩, A, h⟩ := h K
    obtain ⟨r, o⟩ := exists_gt ‖y‖
    obtain ⟨y, l, rfl⟩ := exists_smul_small y o
    refine ⟨max (‖(r : ℂ)‖ ^ (root P : ℝ)⁻¹ * A) (‖(r : ℂ)‖ ^ K * ‖ξ‖), fun m => (h m y l).imp fun i h => ?_⟩
    have := big_pos m
    simp only [le_div_iff₀' (pow_pos this K)]
    rcases le_total ‖(r : ℂ)‖ (big m) with q | q
    · exact ⟨r, h.1, q, le_max_of_le_left (by grw [← e, map_smul, ← smul_sub, norm_smul_class, mul_left_comm, h.2])⟩
    · exact ⟨0, h.1, by simpa using this.le, le_max_of_le_right (by grw [zero_smul, sub_zero, q])⟩
  choose i c a b l using q
  exact ⟨_, (p.reindex i (Bounded.self.congr (by simp [a]))).smul (Bounded.self.big.of_le b), e.of_le l⟩

theorem multiplier (h : AllOrders d Q) (N : Window) {u : ℝ → P → ℝ} {v : P → ℝ} (t : BoundedTame id u) (e : ∀ R p, chain p ∈ Omega N R → u R p = v p) :
    ∃ B, Q B ∧ ∃ (τ : ℕ → ℝ) (T : B →L[ℂ] Class P), (∀ m : ℕ, big m ≤ τ m) ∧ ∀ y, Tendsto (fun m => cls (u (τ m)) * B.incl y) atTop (𝓝 (T y)) := by
  obtain ⟨ι, R, X, p, h⟩ := h
  obtain ⟨C, c⟩ := p.exists_mul_eq_zero N
  let τ (m : ℕ) := max (big m ^ C) (big m)
  have b : Bounded (fun m : ℕ => m) τ := (Bounded.self.big.pow C).max Bounded.self.big
  obtain ⟨D, b⟩ := ((t.comp _).trans ((b.comp (· + 1)).trans (by simpa using Bounded.self.add (.const 1)))).cls.sub ((t.comp τ).trans b).cls
  obtain ⟨E, s⟩ := counted_nat
  obtain ⟨B, q, A, h⟩ := h (E + D)
  let f (m) : B →L[ℂ] Class P := (cls (u (τ m))) • B.incl
  have key (m) (y) (l : y ∈ Metric.ball (0 : B) 1) : ‖f (m + 1) y - f m y‖ ≤ (big m ^ E)⁻¹ * A := by
    obtain ⟨i, rfl, h⟩ := h m y (mem_ball_zero_iff.1 l)
    have := c i (fun p => (u (τ (R i + 1)) p - u (τ (R i)) p : ℝ)) fun p m => by
      rw [e _ p (Omega_mono ?_ m), e _ p (Omega_mono (by simp [τ]) m), sub_self, Complex.ofReal_zero]
      exact le_max_of_le_left (pow_le_pow_left₀ (big_pos _).le (max_le_max le_rfl (by simp only [Nat.abs_cast]; simp)) C)
    rw [cls_ofReal, cls_sub (t.tame _) (t.tame _)] at this
    rw [show f (R i + 1) y - f (R i) y = (cls (u (τ (R i + 1))) - cls (u (τ (R i)))) * (B.incl y - X i) by rw [mul_sub, this, sub_zero, sub_mul]; rfl,
      le_inv_mul_iff₀ (pow_pos (big_pos _) _)]
    rw [pow_add, mul_assoc] at h
    exact (mul_le_mul_of_nonneg_left (norm_mul_le_of_le (b _) le_rfl) (pow_pos (big_pos _) _).le).trans h
  have lim (y) (l : y ∈ Metric.ball (0 : B) 1) : Tendsto (f · y) atTop (𝓝 ((∑' m, (f (m + 1) y - f m y)) + f 0 y)) := by
    simpa only [Finset.sum_range_sub (f · y), sub_add_cancel] using ((s.mul_right A).of_norm_bounded (key · y l)).hasSum.tendsto_sum_nat.add_const (f 0 y)
  have (y : B) : ∃ x, Tendsto (f · y) atTop (𝓝 x) := by
    obtain ⟨w, l, e⟩ := exists_smul_small y (lt_add_one _)
    exact ⟨_, ((lim w (mem_ball_zero_iff.2 l)).const_smul _).congr fun m => (map_smul ..).symm.trans (congrArg (f m) e)⟩
  choose T t using this
  refine ⟨B, q, τ, ⟨linearMapOfTendsto T (f · |>.toLinearMap) (tendsto_pi_nhds.2 t), continuous_of_continuousAt_zero (linearMapOfTendsto T _ _) ?_⟩,
    fun _ => le_max_right .., t⟩
  exact (((continuousOn_tsum (fun m => by fun_prop) (s.mul_right A) key).add (f 0).continuous.continuousOn).congr
    fun y l => tendsto_nhds_unique (t y) (lim y l)).continuousAt (Metric.ball_mem_nhds 0 one_pos)

end Grand.Zero.AllOrders
