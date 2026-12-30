import Gln.AbelianVarieties.PadicPeriodBound.GradedLattices.GradedLattices
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.Barycentres

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundGradedLattices
open AbcFoundations HCone HeightLimitLattices
universe u v
open Gr ValLat MeasureTheory
namespace Gd
variable {L : Type} [RkLat L] {c : ℕ → L} {n : ℕ}
theorem cmp_dist (G : Grd c n) (hc : Chn c n) (x : Fil L) {z : Fil L} (hz : ∀ a b, z.step a ≤ c b ∨ c b ≤ z.step a) :
    dist (G.e.fil x) (G.e.fil z) = dist x z :=
  le_antisymm (by simpa using G.e.lip.dist_le_mul x z) (joinProperty_holds _ _ _ _ (mass_eq G.e).symm (fun _ => (G.e.hv _).symm)
    (fun _ => (G.e.hv _).symm) fun a b => ((G.joint _ _).trans (gradedJoinVal_of_comparable hc _ (hz b))).ge)
theorem cmp_box (G : Grd c n) (hc : Chn c n) (x : Fil L) {z : Fil L} (hz : ∀ a b, z.step a ≤ c b ∨ c b ≤ z.step a) :
    G.e.fil (x ⊞₂ z) = G.e.fil x ⊞₂ G.e.fil z := map_box G.e.lip G.e.smul (cmp_dist G hc x hz)

theorem near (T x y : Fil L) (n : ℕ) (h : 0 < n) : dG (chn T n) (2 * n) x y ≤
    dist (x ⊞₂ T) (y ⊞₂ T) + 2 * (dist T (T.clip n) + √(mass L)) := by
  have hc := isChain_filtrationChain T n h
  haveI := Fact.mk hc
  let z := (T.clip n).round 1 0 one_pos ⊓ Fil.const (n - 1)
  have zs' : ∀ a, z.step a = (T.clip n).step ⌈a⌉ ⊓ if a ≤ n - 1 then ⊤ else ⊥ := fun a => by
    simp only [z, Fil.inf_step, Fil.round_step, Fil.const_step, sub_zero, div_one, one_mul, zero_add]
  have zs : ∀ a, z.step a = chn T n (⌈a⌉ + n).toNat := fun a => by
    have e₁ : a ≤ n - 1 ↔ ⌈a⌉ ≤ n - 1 := by rw [Int.ceil_le]; push_cast; rfl
    have e₂ : ((⌈a⌉ : ℤ) : ℝ) ≤ -((n : ℝ≥0) : ℝ) ↔ ⌈a⌉ ≤ -n := by rw [← Int.cast_le (R := ℝ)]; push_cast; rfl
    have e₃ : ((⌈a⌉ : ℤ) : ℝ) ≤ ((n : ℝ≥0) : ℝ) ↔ ⌈a⌉ ≤ n := by rw [← Int.cast_le (R := ℝ)]; push_cast; rfl
    rw [zs', Fil.step_clip_eq_ite, chn]
    simp only [e₁, e₂, e₃]
    split_ifs <;> try first | omega | exact inf_bot_eq _ | exact inf_top_eq _
    rw [inf_top_eq]
    congr 1
    have : (((⌈a⌉ + n).toNat : ℤ) : ℝ) = ((⌈a⌉ + n : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg (by omega)]
    push_cast at this
    linarith
  have hz : ∀ a b, z.step a ≤ chn T n b ∨ chn T n b ≤ z.step a := fun a b => by
    rw [zs]; exact (le_total _ _).imp (hc.1 ·) (hc.1 ·)
  have d₁ : dist (T.clip n) z ≤ 1 * √(mass L) := by
    refine Fil.dist_le_of_le zero_le_one (fun a => ?_) fun a => ?_
    · rw [Fil.addConst_step, zs']
      refine le_inf ((T.clip n).anti (by linarith [Int.ceil_lt_add_one (a - 1)])) ?_
      split_ifs with l
      · exact le_top
      · have : (0 : ℝ) ≤ n := n.cast_nonneg
        rw [Fil.step_clip_eq_ite, if_neg (by push_cast; linarith), if_neg (by push_cast; linarith)]
    · rw [Fil.addConst_step, zs']
      exact inf_le_left.trans ((T.clip n).anti (by linarith [Int.le_ceil a]))
  let G := grd (chn T n) (2 * n)
  have eu : ∀ u, G.e.fil u = FamD.toFil _ fun b => Fil.res _ _ u := fun _ => rfl
  have ez : ∀ b : Fin (2 * n), Fil.res (chn T n (b + 1)) (chn T n b) z = Fil.const ((b : ℕ) - n) := fun b =>
    Fil.ext (funext fun a => Subtype.ext (by
      have e₁ : a ≤ (b : ℕ) - n ↔ ⌈a⌉ ≤ (b : ℕ) - n := by rw [Int.ceil_le]; push_cast; rfl
      rw [Fil.res_step, zs, Fil.const_step]
      simp only [e₁]
      split_ifs with l
      · rw [inf_eq_right.2 (hc.1 (by omega)), sup_eq_left.2 (hc.1 (Nat.le_succ _))]; rfl
      · rw [sup_eq_right.2 (inf_le_left.trans (hc.1 (by omega)))]; rfl))
  have k : dist (G.e.fil x) (G.e.fil y) = dist (G.e.fil (x ⊞₂ z)) (G.e.fil (y ⊞₂ z)) := by
    rw [cmp_box G hc x hz, cmp_box G hc y hz, eu, eu, eu]
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ((FamD.dist_toFil _ _).trans (Eq.trans ?_ (congrArg₂ (fun a b => dist a b ^ 2)
      (FamD.box_toFil _ _) (FamD.box_toFil _ _))))
    refine Eq.trans ?_ (FamD.dist_toFil _ _).symm
    simp only [ez, Fil.box_const, dist_shift, sub_self]
    simp
  rw [gradedDist_eq_dist G, k, ← gradedDist_eq_dist G]
  have a := dist_box x z x T
  have b := dist_box y T y z
  rw [dist_self, dist_comm z] at a
  rw [dist_self] at b
  linarith [gradedDist_le_dist (chn T n) (2 * n) (x ⊞₂ z) (y ⊞₂ z), dist_triangle4 (x ⊞₂ z) (x ⊞₂ T) (y ⊞₂ T) (y ⊞₂ z),
    dist_triangle T (T.clip n) z]

theorem lev_of {φ : ℝ → ℝ} (h : Monotone φ) (a g : ℝ) (k : ∀ s, |φ s - a * s| ≤ g) : Fil.Lev φ :=
  ⟨h, |a| + |g|, fun s => by
    have := abs_add_le (φ s - a * s) (a * s)
    rw [sub_add_cancel, abs_mul] at this
    nlinarith [k s, le_abs_self g, abs_nonneg a, mul_nonneg (abs_nonneg g) (abs_nonneg s)]⟩

theorem flat_aux (G : Grd c n) (hc : Chn c n) (T : Fil L) (M : Finset ℝ) (hM : ∀ b, c b = ⊤ ∨ c b = ⊥ ∨ ∃ t ∈ M, c b = T.step t)
    (A : ℝ≥0) (x y : Fil L) {D : ℝ} (hD : ∀ a : ℝ≥0, D ≤ dist (x.clip A ⊞₂ a • T) (y.clip A ⊞₂ a • T)) :
    D ≤ dist (G.e.fil (x.clip A)) (G.e.fil (y.clip A)) := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = 2 * A := ⟨_, rfl⟩
  have A0 : (0 : ℝ) ≤ A := A.2
  have g0 : 0 ≤ g := by linarith
  let j : ℝ → ℝ → ℝ := fun t s => if t ≤ s then g else 0
  let r : ℕ → ℝ → ℝ → ℝ := fun a t s => max 0 (min g (a * (s - t) + g))
  have jb : ∀ t s, 0 ≤ j t s ∧ j t s ≤ g := fun t s => by simp only [j]; split_ifs <;> simp [g0]
  have rb : ∀ a t s, 0 ≤ r a t s ∧ r a t s ≤ g := fun a t s => ⟨le_max_left _ _, max_le g0 (min_le_left _ _)⟩
  have jm : ∀ t, Monotone (j t) := fun t s s' l => by simp only [j]; split_ifs <;> linarith
  have rm : ∀ a t, Monotone fun s => (a : ℕ) * s - r a t s := fun a t s s' l => by
    have := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) a)
    simp only [r, max_def, min_def, mul_sub]
    split_ifs <;> linarith
  have sb : ∀ f : ℝ → ℝ, (∀ t, |f t| ≤ g) → |∑ t ∈ M, f t| ≤ M.card * g := fun f h =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun t _ => h t).trans (nsmul_eq_mul _ _).le)
  let κ : ℝ → ℝ := fun s => ∑ t ∈ M, j t s
  let ψ : ℕ → ℝ → ℝ := fun a s => ∑ t ∈ M, (a * s - r a t s)
  have κm : Monotone κ := fun s s' l => Finset.sum_le_sum fun t _ => jm t l
  have ψm : ∀ a, Monotone (ψ a) := fun a s s' l => Finset.sum_le_sum fun t _ => rm a t l
  have e : ∀ a s, (ψ a + κ) s - (M.card * a) * s = ∑ t ∈ M, (j t s - r a t s) := fun a s => by
    simp only [ψ, κ, Pi.add_apply, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  have eb : ∀ a s, |∑ t ∈ M, (j t s - r a t s)| ≤ M.card * g := fun a s =>
    sb _ fun t => abs_le.2 ⟨by linarith [jb t s, rb a t s], by linarith [jb t s, rb a t s]⟩
  have lκ : Fil.Lev κ := lev_of κm 0 (M.card * g) fun s => by
    rw [zero_mul, sub_zero]; exact sb _ fun t => by rw [abs_of_nonneg (jb t s).1]; exact (jb t s).2
  have lψ : ∀ a, Fil.Lev (ψ a) := fun a => lev_of (ψm a) (M.card * a) (M.card * g) fun s => by
    have : ψ a s - M.card * a * s = -∑ t ∈ M, r a t s := by
      simp only [ψ, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    rw [this, abs_neg]; exact sb _ fun t => by rw [abs_of_nonneg (rb a t s).1]; exact (rb a t s).2
  have ls : ∀ a, Fil.Lev (ψ a + κ) := fun a => lev_of ((ψm a).add κm) _ _ fun s => (congrArg _ (e a s)).trans_le (eb a s)
  let z := T.comp κ lκ
  have cmp : ∀ u : L, ∀ a, z.step (a + A) ≤ u → u ≤ z.step (a - A) → ∀ b, u ≤ c b ∨ c b ≤ u := fun u a l l' b => by
    rcases hM b with k | k | ⟨t, m, k⟩ <;> rw [k]
    · exact .inl le_top
    · exact .inr bot_le
    by_cases q : a + A ≤ κ t
    · exact .inr (le_trans (le_iSup₂_of_le (f := fun b (_ : b ∈ {b | a + A ≤ κ b}) => T.step b) t q le_rfl) l)
    refine .inl (l'.trans (iSup₂_le fun s hs => T.anti (not_lt.1 fun o => q ?_)))
    have h₁ := Finset.add_sum_erase M (j · s) m
    have h₂ := Finset.add_sum_erase M (j · t) m
    have h₃ : ∑ t' ∈ M.erase t, j t' s ≤ ∑ t' ∈ M.erase t, j t' t := Finset.sum_le_sum fun t' _ => jm t' o.le
    have h₄ : j t s = 0 := if_neg o.not_ge
    have h₅ : j t t = g := if_pos le_rfl
    have h₆ : a - A ≤ ∑ t' ∈ M, j t' s := hs
    change _ ≤ ∑ t' ∈ M, j t' t
    linarith
  have cz : ∀ a b, z.step a ≤ c b ∨ c b ≤ z.step a := fun a => cmp _ a (z.anti (by linarith)) (z.anti (by linarith))
  have cy : ∀ a b, (y.clip A ⊞₂ z).step a ≤ c b ∨ c b ≤ (y.clip A ⊞₂ z).step a := fun a => by
    have u : y.clip A ≤ Fil.const A := fun s => by
      rw [Fil.step_clip_eq_ite, Fil.const_step]; split_ifs <;> first | exact le_top | exact le_rfl | linarith
    have w : Fil.const (-A) ≤ y.clip A := fun s => by
      rw [Fil.step_clip_eq_ite, Fil.const_step]; split_ifs <;> first | exact bot_le | exact le_rfl
    have u' := Fil.box_mono (le_refl z) u a
    have w' := Fil.box_mono (le_refl z) w a
    rw [Fil.box_const, box_comm, Fil.addConst_step] at u' w'
    exact cmp _ a (by rwa [sub_neg_eq_add] at w') u'
  have k : dist (z ⊞₂ x.clip A) (z ⊞₂ y.clip A) ≤ dist (G.e.fil (x.clip A)) (G.e.fil (y.clip A)) := by
    rw [box_comm z, box_comm z, ← cmp_dist G hc _ cy, cmp_box G hc _ cz, cmp_box G hc _ cz]
    exact (dist_box _ _ _ _).trans_eq (by rw [dist_self, add_zero])
  have lim : Tendsto (fun a : ℕ => dist (T.comp _ (ls a)) (((M.card * a : ℕ) : ℝ≥0) • T)) atTop (𝓝 0) := by
    haveI : IsFiniteMeasure (Fil.law2 T T) := (Fil.exists_law T T).choose_spec.1
    haveI : IsFiniteMeasure T.law := by unfold Fil.law; infer_instance
    have t := tendsto_integral_of_dominated_convergence (μ := T.law) (F := fun a s => ((ψ a + κ) s - (M.card * a) * s) ^ 2)
      (f := fun _ => 0) (fun _ => (M.card * g) ^ 2)
      (fun a => (((ls a).mono.measurable.sub (measurable_id.const_mul _)).pow_const 2).aestronglyMeasurable)
      (integrable_const _) (fun a => .of_forall fun s => by
        rw [e, norm_pow, Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (eb a s) 2) (.of_forall fun s => by
        refine tendsto_const_nhds.congr' ?_
        have : ∀ t ∈ M, ∀ᶠ a : ℕ in atTop, j t s - r a t s = 0 := fun t _ => by
          by_cases o : t ≤ s
          · refine .of_forall fun a => ?_
            have := mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (sub_nonneg.2 o)
            simp only [j, r, if_pos o]
            rw [min_eq_left (by linarith), max_eq_right g0, sub_self]
          · filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 (not_le.1 o))).eventually_ge_atTop g] with a l
            simp only [j, r, if_neg o]
            rw [max_eq_left ((min_le_right _ _).trans (by linarith)), sub_self]
        filter_upwards [(eventually_all_finset M).2 this] with a l
        rw [e, Finset.sum_eq_zero l]; simp)
    have t' := t.sqrt
    rw [integral_zero, Real.sqrt_zero] at t'
    refine t'.congr fun a => ?_
    rw [Fil.smul_eq_comp _ (lev_of (fun _ _ l => mul_le_mul_of_nonneg_left l (NNReal.coe_nonneg _)) _ 0 fun s => by
      rw [sub_self, abs_zero]), ← Real.sqrt_sq dist_nonneg, Fil.dist_comp_sq]
    push_cast; rfl
  have lim' := (lim.const_mul 2).const_add (dist (G.e.fil (x.clip A)) (G.e.fil (y.clip A)))
  rw [mul_zero, add_zero] at lim'
  refine ge_of_tendsto' lim' fun a => (hD ((M.card * a : ℕ) : ℝ≥0)).trans ?_
  generalize (((M.card * a : ℕ) : ℝ≥0) • T) = V
  have h₁ := dist_box (T.comp _ (lψ a)) (z ⊞₂ x.clip A) (T.comp _ (lψ a)) (z ⊞₂ y.clip A)
  rw [Fil.comp_box_assoc _ _ _ _ (ls a), Fil.comp_box_assoc _ _ _ _ (ls a), dist_self] at h₁
  have h₂ := dist_box V (x.clip A) (T.comp _ (ls a)) (x.clip A)
  have h₃ := dist_box (T.comp _ (ls a)) (y.clip A) V (y.clip A)
  rw [dist_self] at h₂ h₃
  rw [dist_comm V] at h₂
  rw [box_comm _ V, box_comm _ V]
  linarith [dist_triangle4 (V ⊞₂ x.clip A) (T.comp _ (ls a) ⊞₂ x.clip A) (T.comp _ (ls a) ⊞₂ y.clip A) (V ⊞₂ y.clip A)]

theorem flat (T x y : Fil L) (n : ℕ) (h : 0 < n) (e : ∀ a : ℝ≥0, dist (x ⊞₂ a • T) (y ⊞₂ a • T) = dist x y) :
    dG (chn T n) (2 * n) x y = dist x y := by
  classical
  have hc := isChain_filtrationChain T n h
  obtain ⟨G⟩ := ex _ _ hc
  refine le_antisymm (gradedDist_le_dist _ _ _ _) ?_
  rw [gradedDist_eq_dist G]
  have tx := Fil.tendsto_clip x
  have ty := Fil.tendsto_clip y
  have l := (((tendsto_const_nhds (x := x)).dist tx).add (ty.dist (tendsto_const_nhds (x := y)))).const_sub (dist x y)
  rw [dist_self, dist_self, add_zero, sub_zero] at l
  refine le_of_tendsto_of_tendsto' l (((G.e.lip.continuous.tendsto _).comp tx).dist ((G.e.lip.continuous.tendsto _).comp ty))
    fun A => flat_aux G hc T ((Finset.range (2 * n)).image fun b : ℕ => (b : ℝ) - n) (fun b => ?_) A x y fun a => ?_
  · unfold chn
    split_ifs with p q
    exacts [.inl rfl, .inr (.inr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.2 q), rfl⟩), .inr (.inl rfl)]
  · have h₁ := dist_box x (a • T) (x.clip A) (a • T)
    have h₂ := dist_box (y.clip A) (a • T) y (a • T)
    rw [dist_self] at h₁ h₂
    linarith [e a, dist_triangle4 (x ⊞₂ a • T) (x.clip A ⊞₂ a • T) (y.clip A ⊞₂ a • T) (y ⊞₂ a • T)]
end Gd

theorem grdLaws : GrdLaws := ⟨Gd.ex, Gd.isChain_filtrationChain, Gd.near, fun T x y n h _ => Gd.flat T x y n h⟩

end PeriodBoundGradedLattices
