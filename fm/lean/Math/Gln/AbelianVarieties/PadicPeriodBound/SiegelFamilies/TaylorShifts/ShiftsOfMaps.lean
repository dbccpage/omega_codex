import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.TaylorShifts.TermBoundsKey

open Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
namespace N
open Amb
variable {q n n' g r : ℕ} [Fact q.Prime] {κ : Type} [Fintype κ] {Y : Amb q n g κ} {Y' : Amb q n' g κ}
  {F F' F'' : Hm Y Y'} {t t' : Fin (g + g) → Y'.A}
omit [Fintype κ] in
theorem isSmallShift_add (a : Sml t) (b : Sml t') : Sml (t + t') :=
  ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun s => nonarchimedean_norm_add_le₂ ((norm_le_pi_norm t s).trans a.1) ((norm_le_pi_norm t' s).trans b.1),
    fun k => (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (a.2 k) (b.2 k))⟩
omit [Fintype κ] in
theorem isSmallShift_neg (a : Sml t) : Sml (-t) := ⟨by simpa using a.1, fun k => by simpa using a.2 k⟩
omit [Fintype κ] in
theorem sh_eq (a : Sh F F' t) (b : Sh F F'' t) : F' = F'' := RingHom.ext fun x => (a.2 x).unique (b.2 x)
theorem sum_eq_sum_firstHalf_add_secondHalf {M : Type} [AddCommMonoid M] (f : Fin (g + g) → M) : ∑ s, f s = ∑ k, f (zi k) + ∑ k, f (wi k) := Fin.sum_univ_add f
variable (h : Y.Ok) (h' : Y'.Ok) (hF : ∀ x, ‖F x‖ ≤ ‖x‖)
include h in
theorem sh_zero : Sh F F 0 := ⟨⟨by simp, by simp⟩, fun x => hs_const F 0 h.rules.1.com.1 (by simp)⟩
include h in
theorem sh_L (a : Sh F F' t) {x} (hx : x ∈ Y.X.L) : F x = F' x :=
  (hs_const F t h.rules.1.com.1 fun s => .inl (h.rules.1.base.1 s x hx)).unique (a.2 x)
include h' hF
theorem norm_taylorTerm_le (ht : Sml t) (x a) : ‖tm Y.X.d F t x a‖ ≤ ‖E0 x a‖ := nE0 x a ▸ nmul (norm_dividedPower_le h' ht a) (hF _)
include h
theorem sh_ex (ht : Sml t) : ∃ F', Sh F F' t :=
  (ex_hom F t h.rules.1.com.1 fun x => NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (squeeze_zero_norm (norm_taylorTerm_le h' hF ht x) (tendsto_zero_iff_norm_tendsto_zero.1 (E0_sum h x).tendsto_cofinite_zero))).imp fun _ e => ⟨ht, e⟩
theorem sh_le (a : Sh F F' t) (x) : ‖F' x‖ ≤ ‖x‖ := norm_le_of_hasSum_of_forall_norm_le₂ (a.2 x) (norm_nonneg _) fun c => (norm_taylorTerm_le h' hF a.1 x c).trans (E0_le h x c)
theorem sh_add (a : Sh F F' t) (b : Sh F' F'' t') : Sh F F'' (t + t') := by
  refine ⟨isSmallShift_add a.1 b.1, fun x => hs_add h.rules.1.com.1 a.2 (b.2 x) ?_⟩
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => ?_)
  have h1 := NormedAddGroup.tendsto_nhds_zero.1 (E0_sum h x).tendsto_cofinite_zero ε hε
  have h2 : ∀ u v : Fin (g + g) → ℕ, nw q u * (nw q v * ‖mon (fun s => Y.X.d s) (v + u) x‖) ≤ ‖E0 x u‖ := fun u v => by
    rw [mon_add h.rules.1.com.1, ← nE0, nE0 x]
    exact mul_le_mul_of_nonneg_left (E0_le h _ _) (norm_nonneg _)
  refine (Set.Finite.prod h1 h1).subset fun p hp => ?_
  have h3 := nmul (norm_dividedPower_le h' b.1 p.1) (norm_taylorTerm_le h' hF a.1 (mon (fun s => Y.X.d s) p.1 x) p.2)
  rw [nE0, ← mon_add h.rules.1.com.1] at h3
  refine ⟨fun z => hp ((h3.trans (h2 _ _)).trans_lt z), fun z => hp ((h3.trans ?_).trans_lt z)⟩
  rw [mul_left_comm, add_comm p.2]; exact h2 _ _
theorem sh_neg (a : Sh F F' t) : Sh F' F (-t) := by
  obtain ⟨G, hG⟩ := sh_ex h h' (sh_le h h' hF a) (isSmallShift_neg a.1)
  have := sh_add h h' hF a hG
  rw [add_neg_cancel] at this
  rwa [sh_eq this (sh_zero h)] at hG
theorem first (a : Sh F F' t) {ρ} (h0 : 0 ≤ ρ) (hρ : ρ ≤ qi q) (ht : ∀ k, ‖t (zi k)‖ ≤ ρ) {x} (hx : K2 x) :
    ‖F' x - F x - ∑ s, t s * F (Y.X.d s x)‖ ≤ ρ * qi q := by
  refine norm_le_of_hasSum_of_forall_norm_le₂ (((a.2 x).sub (hasSum_ite_eq 0 (F x))).sub (hasSum_sum fun s _ => hasSum_ite_eq (Pi.single s 1) (t s * F (Y.X.d s x))))
    (mul_nonneg h0 qi0.le) fun c => ?_
  by_cases h2 : 2 ≤ ∑ s, c s
  · rw [if_neg (by rintro rfl; simp at h2), Finset.sum_eq_zero fun s _ => if_neg (by rintro rfl; simp at h2), sub_zero, sub_zero]
    simpa using k2_le h h' hF h0 hρ ht hx h2 (j := 1) (m := 1) (by omega)
  · refine le_of_eq_of_le (norm_eq_zero.2 ?_) (mul_nonneg h0 qi0.le)
    rcases low h2 with rfl | ⟨s, rfl⟩
    · rw [if_pos rfl, Finset.sum_eq_zero fun s _ => if_neg fun e => by simpa using congrFun e s, sub_zero]
      exact sub_eq_zero.2 (taylorTerm_zero _ _ _ x)
    · rw [if_neg fun e => by simpa using congrFun e s, Finset.sum_eq_single s (fun u _ z => if_neg fun e => by simpa [z] using congrFun e u) (by simp),
        if_pos rfl, sub_zero]
      exact sub_eq_zero.2 (taylorTerm_single _ _ h.rules.1.com.1 x s)
theorem norm_shift_first_order_le (a : Sh F F' t) {ρ} (h0 : 0 ≤ ρ) (hρ : ρ ≤ qi q) (ht : ∀ k, ‖t (zi k)‖ ≤ ρ) {s x} (hx : x ∈ Y.X.B s) :
    ‖F' x - F x - ∑ k, t (zi k) * F (Y.X.d (zi k) x)‖ ≤ ρ * qi q := by
  simpa only [sum_eq_sum_firstHalf_add_secondHalf, dwB h hx, map_zero, mul_zero, Finset.sum_const_zero, add_zero] using first h h' hF a h0 hρ ht (k2B h hx)
theorem norm_shift_sub_le (a : Sh F F' t) {ρ} (h0 : 0 ≤ ρ) (hρ : ρ ≤ qi q) (ht : ∀ k, ‖t (zi k)‖ ≤ ρ) {s x} (hx : x ∈ Y.X.B s) : ‖F' x - F x‖ ≤ ρ := by
  have := nonarchimedean_norm_add_le₂ ((norm_shift_first_order_le h h' hF a h0 hρ ht hx).trans (mul_le_of_le_one_right h0 qi1.le))
    (nonarchimedean_norm_sum_le₂ (s := Finset.univ) h0 fun k _ => norm_mul_le_of_le_one_right (ht k) ((hF _).trans (nB h (dB h hx (zi k)))))
  rwa [sub_add_cancel] at this
theorem sh_w (a : Sh F F' t) (ht : ∀ k, t (zi k) = 0) (i l) : F' (Y.X.ph i l) = F (Y.X.ph i l) - t (wi l) := by
  have := first h h' hF a le_rfl qi0.le (fun k => by simp [ht]) (k2p h i l)
  rw [zero_mul, norm_le_zero_iff, sum_eq_sum_firstHalf_add_secondHalf] at this
  simp only [ht, fun i k l => (h.rules.1.dph i k l).1, apply_ite F, mul_ite, map_zero, mul_zero, zero_mul, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, map_neg, map_one] at this
  linear_combination this
theorem sh_cg (a : Sh F F' t) : Cg F F' :=
  ⟨fun _ hx => sh_L h a hx, fun i j => by
    rw [norm_sub_rev]
    exact (norm_shift_sub_le h h' hF a qi0.le le_rfl (fun k => h'.odd.2.2 _ (a.1.2 k)) (uB h (Set.mem_univ i) j)).trans_lt qi1⟩
omit h h' hF in
theorem dual {i} {b : Fin g → κ → Y.X.B {i}} (hb : ∀ k l, ∑ j, b l j * Y.X.d (zi k) (Y.X.u i j) = if k = l then 1 else 0) (F : Hm Y Y') (c : Fin g → Y'.A) (l) :
    ∑ j, F (b l j) * ∑ k, c k * F (Y.X.d (zi k) (Y.X.u i j)) = c l := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm _ (c _), ← Finset.mul_sum, ← map_mul, ← map_sum, hb, apply_ite F]
  simp
theorem sh_self (a : Sh F F t) : t = 0 := by
  obtain ⟨i⟩ := h.rules.1.coc.1
  obtain ⟨b, hb, -⟩ := h.rules.2.1 i
  have h1 : ∀ m k, ‖t (zi k)‖ ≤ qi q ^ (m + 1) := fun m => by
    induction m with
    | zero => exact fun k => by simpa using h'.odd.2.2 _ (a.1.2 k)
    | succ m ih =>
      intro l
      rw [← dual hb F (fun k => t (zi k)) l]
      refine nonarchimedean_norm_sum_le₂ (qp0 _) fun j _ => nml ((hF _).trans (nB h (b l j).2)) ?_
      have := norm_shift_first_order_le h h' hF a (qp0 _) ((inv_natCast_pow_le_pow (by omega)).trans_eq (pow_one _)) ih (uB h (Set.mem_univ i) j)
      rwa [sub_self, zero_sub, norm_neg, ← pow_succ] at this
  have h2 : ∀ k, t (zi k) = 0 := fun k => zero_of (q := q) fun m => (h1 m k).trans (inv_natCast_pow_le_pow m.le_succ)
  exact funext (fcases _ h2 fun l => sub_eq_self.1 (sh_w h h' hF a h2 i l).symm)
omit hF in
theorem sh_jac (a : Sh F F' t) {M} (hM : Jac F M) : Jac F' (M + dM t) := fun x τ => by
  have h1 := hs_der h.rules.1.com.1 a.2 (Y'.X.d τ) (fun x => (h'.bd x).1 τ) x
  have h2 := hasSum_sum fun s (_ : s ∈ Finset.univ) => (a.2 (Y.X.d s x)).mul_right (M s τ)
  have h3 := h1.unique ((congrArg (HasSum · _) (funext fun c => by
    rw [hM, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_assoc, mon_map (d' := fun s => Y.X.d s) (Y.X.d s) (fun u x => h.rules.1.com.1 s u x)])).mp h2)
  simp only [Matrix.add_apply, dM, Matrix.of_apply, mul_add, Finset.sum_add_distrib]
  exact sub_eq_iff_eq_add.1 h3
theorem sh_mem (a : Sh F F' t) {V : Subring Y'.A} (hV : Y'.Sat V) (ht : ∀ s, t s ∈ V) {s} (hs : s.Nonempty) (hG : ∀ x ∈ Y.X.G s, F x ∈ V)
    {x} (hx : x ∈ Y.X.G s) : F' x ∈ V := by
  refine hs_mem hV.1 (a.2 x) fun c => sat_nat hV (Nat.prod_factorial_pos Finset.univ c).ne'
    ((norm_taylorTerm_le h' hF a.1 x c).trans ((E0_le h x c).trans ((h.sat.2 s hs).2.1.2.1 x hx))) ?_
  rw [← map_natCast (algebraMap ℚ_[q] Y'.A), ← Algebra.smul_def, dp, smul_mul_assoc,
    smul_inv_smul₀ (Nat.cast_ne_zero.2 (Nat.prod_factorial_pos Finset.univ c).ne')]
  exact mul_mem (prod_mem fun s _ => pow_mem (ht s) _) (hG _ (mon_mem (· ∈ Y.X.G s) (fun u y hy => dG h hy u) c hx))
omit hF in
theorem sh_mp (hF : Mp F) (a : Sh F F' t) : Mp F' := ⟨sh_le h h' hF.1 a, fun x hx => sh_L h a hx ▸ hF.2 x hx⟩
end N
open N

theorem expRow_of : ExpRow := fun _ _ _ _ _ _ _ _ _ h h' _ hF _ ht =>
  (sh_ex h h' hF.1 ht).imp fun _ a => ⟨sh_mp h h' hF a, sh_cg h h' hF.1 a, a⟩
theorem addRow_of : AddRow := fun _ _ _ _ _ _ _ _ _ h h' _ _ _ hF a =>
  ⟨fun _ _ b => sh_add h h' hF.1 a b, fun _ b => add_neg_eq_zero.1 (sh_self h h' hF.1 (sh_add h h' hF.1 b (sh_neg h h' hF.1 a))),
    fun _ => sh_jac h h' a⟩

end MumfordTateTateForms.LG.LevelRing
