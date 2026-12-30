import Gln.GaussianModel.Arakelov.Places.SmallHeightOperators

noncomputable section
namespace Arakelov.Places
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Filter Topology GaussianVarieties.Pascal Function RankTwoForms.Planes
open Maass (Scale AllFields)
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Sheaf (box mem_box)
open scoped Kronecker
variable {τ : Scale} {L : Lin} {α ι : Type} [Fintype ι] {ε h δ t a e : ℝ} {M M' : Width τ} [M.Linear] [M'.Linear]

def total : Mat ι Unit := .of fun x _ => ∑ i, x i

@[simp] theorem total_app (x : ι → L.M) : total.app x = fun _ => ∑ i, x i := by simp [total]

def code (S : ι → L.Sub Unit) (Q J A : L.Sub Unit) : L.Sub ι := (box S ⊓ A.comap total ⊔ J.pow ι) ⊓ Q.pow ι

theorem mem_code {S : ι → L.Sub Unit} {Q J A g} : g ∈ code S Q J A ↔ (∃ f ∈ box S, total.app f ∈ A ∧ f - g ∈ J.pow ι) ∧ g ∈ Q.pow ι :=
  and_congr_left' <| Lin.Sub.mem_sup.trans ⟨fun ⟨f, m, j, n, e⟩ => ⟨f, m.1, m.2, by rw [← e, sub_add_cancel_left]; exact neg_mem n⟩,
    fun ⟨f, m, a, n⟩ => ⟨f, ⟨m, a⟩, _, neg_mem n, by abel⟩⟩

def coded (X : Option Qbar → ℕ → L.Sub Unit) (m w : ℕ) : L.Sub Unit → L.Sub (Fin m) :=
  code (fun l => X none ((l + 1) * w) ⊓ X (some 0) (l * w)) (X none w) (X (some 1) w)

section
variable [Ranked L] (𝒜 : Acts M Adm L)

theorem step_zero (b : Qbar) : step 𝒜 (some b, 0) = ⊤ := (RankTwoForms.Integers.Pascal.Matching.kernel_zero 𝒜 (.adm b)).trans (𝒜.polys_eq_top (by simp))
theorem step_one : step 𝒜 (none, 1) = ⊤ := 𝒜.polys_eq_top (by simp)

theorem rk_tripod (m : t ∈ Set.Icc 0 1) (p : 0 ≤ a) (q : 0 ≤ e) : rk (step 𝒜 (none, t) ⊓ step 𝒜 (some 0, a) ⊓ step 𝒜 (some 1, e)) = max (t - a - e) 0 := by
  simpa [RankTwoForms.Integers.Pascal.Matching.kernel_zero 𝒜 (.adm 0), GaussianVarieties.Pascal.step] using RankTwoForms.Integers.Pascal.Matching.rk_steps (κ := Unit) 𝒜 (by simpa using m) p q
end

variable [World L] {W : AllFields τ L} (F : Frame W M) (G : Frame W M')

theorem exists_code {S : ι → L.Sub Unit} {Q J : L.Sub Unit} (full : (box S).map total = ⊤) (size : ∑ l, rk (S l) = 1) (i : IsCompl Q J) (z : ∀ l, S l ⊓ J = ⊥)
    (s : ∀ l, Neutral (S l)) (q : Neutral Q) (j : IsNearBoundedHeight 0 h J) :
    ∃ k : L.Map Unit ι, Injective k ∧ IsNearBoundedHeight 0 (Nat.card ι * h) k.graph ∧ ∀ A, k.image A = code S Q J A := by
  have inj : box S ⊓ ker total = ⊥ := rk_eq_zero.1 (by simpa [full, show rk (box S) = 1 by simpa [box_eq]] using rk_exact total (box S))
  let u : L.Map Unit ι := .ofGraph ((relOfMat total).relSymm ⊓ (box S).comap .snd) (by rw [← full]; ext; rw [mem_map_fst]; simp [and_comm])
    (by rw [← inj]; ext; rw [Maass.mem_comap_inr]; simp [and_comm])
  have spec {x f} : u x = f ↔ total.app f = x ∧ f ∈ box S := by rw [← Lin.Map.rel_graph]; simp only [u, Lin.Map.graph_ofGraph]; simp
  have proj {f g : ι → L.M} : diag (fun _ => Maass.projAlong i) f = g ↔ g ∈ Q.pow ι ∧ f - g ∈ J.pow ι := by
    simp only [mem_pow, ← forall_and, funext_iff, GaussianVarieties.Pascal.diag_apply]
    exact forall_congr' fun l => .trans (by simp [funext_iff, Unique.forall_iff]) (Maass.projAlong_eq_iff i (x := fun _ => f l) (y := fun _ => g l))
  refine ⟨(diag fun _ => Maass.projAlong i).comp u, (injective_iff_map_eq_zero _).2 fun x k => ?_, ?_, fun A => ?_⟩
  · obtain ⟨e, m⟩ := spec.1 (rfl : u x = _)
    have (l : ι) : u x l = 0 := congrFun (Lin.Sub.mem_bot.1 ((z l).le ⟨mem_box.1 m l, by simpa using mem_pow.1 (proj.1 k).2 l⟩)) ()
    rw [← e]; ext; simp [this]
  · rw [Lin.Map.graph_comp]
    have p : IsNearBoundedHeight (0 + 0) (0 + h) (Maass.projAlong i).graph := by
      rw [Maass.projAlong, Lin.Map.graph_ofGraph]; exact ((IsNearBoundedHeight.neutral q).comap _).inf (j.comap _)
    simpa using (p.diag ι).relComp (.neutral (X := u.graph) (by
      simp only [u, Lin.Map.graph_ofGraph]; exact Class.inf _ (Class.relSymm _ (Class.relOfMat _)) (Class.comap _ (box_mem s))))
  ext g; simp only [Lin.Map.mem_image, mem_code, Lin.Map.comp_apply, proj]
  exact ⟨fun ⟨x, a, b, c⟩ => ⟨⟨_, (spec.1 rfl).2, (spec.1 (rfl : u x = _)).1.symm ▸ a, c⟩, b⟩, fun ⟨⟨f, m, a, c⟩, b⟩ => ⟨_, a, b, by rwa [spec.2 ⟨rfl, m⟩]⟩⟩

theorem smallHeight_step_of_taylor_bound {o n} (r : M.Ratio n t) (z : 0 ≤ h) (s : Entries (W.Size (h • W.infty)) fun i => test (M i) o (n i)) :
    IsNearBoundedHeight 0 (h * (1 - rk (step F.toActs (o, t)))) (step F.toActs (o, t)) := by
  rw [(step_eq_ker F o r).2]
  have m := F.mor_act s
  refine smallHeight_zero_iff.2 ⟨m.bundle_preimage₂ Bdl.bot, ?_⟩
  have a := m.ht_ker_add_image Bdl.top; have b := (F.act fun i => test (M i) o (n i)).rk_ker_add_range
  simp at a b; nlinarith [ht_nonneg (m.bundle_image Bdl.top)]

theorem neutral_step {o : Option Qbar} (z : o.getD 0 = 0) (t) : Neutral (step F.toActs (o, t)) := by
  rw [← step_clamp_eq_step, neutral_iff_le, ← smallHeight_zero_iff]
  refine (smallHeight_step_of_taylor_bound F (M.ratio_len (clamp_mem t).1) le_rfl ?_).mono le_rfl (by simp)
  rw [zero_smul]
  refine .of_fun (fun _ (b : Bool) => if b then 1 else 0) (fun _ _ => True) (.of_forall fun i u v => ?_) fun _ _ =>
    SumClosed.ite (P := W.Size 0) (fun _ => .const 1) fun _ => .const 0
  simp [RankTwoForms.Integers.Pascal.Intrinsic.outside, z]; grind

theorem exists_coded {m w : ℕ} (m0 : 0 < m) (w0 : 0 < w) (j : IsNearBoundedHeight 0 h (step F.toActs (some 1, (m : ℝ)⁻¹))) :
    ∃ k : L.Map Unit (Fin m), Injective k ∧ IsNearBoundedHeight 0 (m * h) k.graph ∧ ∀ A, k.image A = coded (grid (step F.toActs) (m * w)) m w A := by
  have e (l : ℕ) : ((l * w : ℕ) / (m * w : ℕ) : ℝ) = l / m := by push_cast; field_simp
  have e' : (w / (m * w : ℕ) : ℝ) = (1 : ℕ) / m := by simpa using e 1
  simp only [coded, grid, e, e']
  let X o (k : ℕ) := step F.toActs (o, k / m)
  have r {t : ℕ} (l : t ≤ m) (a e : ℕ) : rk (X none t ⊓ X (some 0) a ⊓ X (some 1) e) = max (t - a - e : ℝ) 0 / m :=
    (rk_tripod F.toActs ⟨by positivity, div_le_one_of_le₀ (mod_cast l) (by simp)⟩ (by positivity) (by positivity)).trans
      (by rw [← max_div_div_right (by simp), sub_div, sub_div, zero_div])
  have z b : X (some b) 0 = ⊤ := by simp [X, step_zero]
  have one : X none m = ⊤ := by simp [X, m0.ne', step_one]
  have r₂ {t : ℕ} (l : t ≤ m) (a : ℕ) : rk (X none t ⊓ X (some 0) a) = max (t - a : ℝ) 0 / m := by simpa [z] using r l a 0
  have r₁ {t : ℕ} (l : t ≤ m) : rk (X none t) = t / m := by simpa [z] using r₂ l 0
  have dis : X none 1 ⊓ X (some 1) 1 = ⊥ := by simpa [z] using r m0 0 1
  simpa only [Nat.card_fin] using exists_code (S := fun l : Fin m => X none (l + 1) ⊓ X (some 0) l) (Q := X none 1) (J := X (some 1) 1) (h := h) (by
    suffices ∀ l ≤ m, X none l ≤ _ from top_unique (one ▸ this m le_rfl)
    intro l; induction l with
    | zero => exact fun l => by simp [show X none 0 = ⊥ by simpa using r₁ l]
    | succ l ih =>
      intro lt
      have mono : X none l ≤ X none (l + 1) := step_mono F (by gcongr; simp)
      rw [← eq_of_le_of_rk_le (sup_le mono (inf_le_left (b := X (some 0) l))) (by
        have := rk_sup_add_inf (X none l) (X none (l + 1) ⊓ X (some 0) l)
        rw [← inf_assoc, inf_eq_left.2 mono, r₂ lt, r₂ (by omega), r₁ (by omega)] at this
        simp at this; simp [this, r₁ lt, add_div])]
      refine sup_le (ih (by omega)) fun x k => ⟨Pi.single ⟨l, lt⟩ (x ()), mem_box.2 fun i => ?_, by simp⟩
      rw [Pi.single_apply]; split; exacts [by subst i; exact k, fun_zero_mem _])
    (by simp [fun l : Fin m => r₂ l.2, m0.ne']) (.of_eq dis (rk_eq_card.1 (by
      have a := rk_sup_add_inf (X none 1) (X (some 1) 1); have b := r le_rfl 0 1
      simp [one, z, show 1 ≤ m from m0] at b; simp [dis, r₁ m0, b] at a; simp [a]; field_simp; ring)))
    (fun l => by simpa using r l.2 l 1) (fun _ => Class.inf _ (neutral_step F rfl _) (neutral_step F rfl _)) (neutral_step F rfl _) (by simpa [X] using j)

variable (W) in
theorem eventually_thin (pos : 0 < ε) : ∀ᶠ δ in 𝓝[>] 0, ∀ {M : Width τ} [M.Linear] (F : Frame W M), IsNearBoundedHeight 0 (ε * M.scale * δ) (step F.toActs (some 1, δ)) := by
  obtain ⟨x, x0, x1, l⟩ := ((eventually_le_nhds one_pos).and (eventually_lt_nhds pos)).exists_gt
  have : ∀ᶠ δ in 𝓝 (0 : ℝ), x - δ * Real.log x < ε := ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)
  filter_upwards [nhdsWithin_le_nhds this, Ioc_mem_nhdsGT one_pos] with δ small ⟨d0, d1⟩ M _ F
  have r := M.ratio_len d0.le; have s0 := Width.ratio_nonneg _ M.ratio_scale
  refine (smallHeight_step_of_taylor_bound (h := ε * M.scale) F r (by positivity) ?_).mono le_rfl (by simp [rk_step, clamp, d0.le, d1])
  refine .of_fun (fun _ (k : ℕ × ℕ) => ((k.1.choose k.2 : ℤ) : Qbar)) (fun i k => k.1.choose k.2 = 0 ∨ k.1 ≤ M i ∧ k.2 ≤ M.len δ i) (.of_forall fun i u v => ?_) fun k h => .of_int fun c l => ?_
  · by_cases h : M.len δ i ≤ u
    exacts [⟨(0, 1), by simp [RankTwoForms.Integers.Pascal.Intrinsic.outside, h]⟩,
      ⟨(v, u), .inr ⟨v.2.le, by omega⟩, by simp [RankTwoForms.Integers.Pascal.Intrinsic.outside, h, Polynomial.coeff_X_add_one_pow]⟩]
  filter_upwards [h, ((Tendsto.const_mul x M.ratio_scale).sub (Tendsto.const_mul (Real.log x) (M.ratio_N r))).eventually_lt_const (u := c) (by nlinarith)] with i h l
  by_cases z : (k i).1.choose (k i).2 = 0
  · simp [z, Real.exp_nonneg]
  obtain ⟨a, b⟩ := h.resolve_left z
  have : x ^ (k i).2 * (k i).1.choose (k i).2 ≤ (x + 1) ^ (k i).1 := by
    rw [add_pow]; simp only [one_pow, mul_one]
    exact Finset.single_le_sum (f := fun j => x ^ j * (k i).1.choose j) (fun _ _ => by positivity) (by rw [Nat.choose_eq_zero_iff] at z; grind)
  grw [← pow_le_pow_of_le_one x0.le x1 b, Real.add_one_le_exp, ← Real.exp_nat_mul, a] at this
  rw [← le_div_iff₀' (by positivity), ← Real.exp_log (pow_pos x0 _), ← Real.exp_sub, Real.log_pow] at this
  rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, div_lt_iff₀ (Width.cast_pos _ _)] at l
  simpa using this.trans (Real.exp_le_exp.2 (l.le.trans_eq' (by ring)))

theorem conj_head (dis : Disjoint F.sites G.sites) (m : δ ∈ Set.Ioc 0 1) (p : 0 < M.scale) (scale : M'.scale = δ * M.scale) (k : α → Mark) (z : ∀ a, 0 ≤ (k a).2) :
    Conj 0 0 (fun a => step F.toActs ((k a).1, (k a).2 * δ) ⊓ step F.toActs (none, δ)) fun a => step G.toActs (k a) ⊓ step F.toActs (none, δ) := by
  obtain ⟨J⟩ := nonempty_joint F G dis
  have s : Entries Adm fun i => Matrix.submatrix 1 (RankTwoForms.Integers.Pascal.Intrinsic.exchange (N := M i) (N' := M' i)) id := Entries.one.submatrix _ _
  have inv := (J.mul s s).2.symm.trans (.trans (by simp only [RankTwoForms.Integers.Pascal.Intrinsic.exchange_mul, Matrix.one_kronecker_one]) (J.kronecker .one .one))
  rw [F.act_one, G.act_one] at inv
  have bij := Involutive.bijective (DFunLike.congr_fun inv)
  have n : Neutral _ := (J.perm fun _ => RankTwoForms.Integers.Pascal.Intrinsic.exchange).1
  refine ⟨_, bij, n.1, n.2.le, fun a => ?_⟩
  specialize z a; beta_reduce; generalize k a = k at z; obtain ⟨o, t⟩ := k
  have r {t} (z : 0 ≤ t) : M.Ratio (M'.len t) (t * δ) := (show t * M'.scale / M.scale = t * δ by rw [scale]; field_simp) ▸
    (Tendsto.div (M'.ratio_N (M'.ratio_len z)) M.ratio_scale p.ne').congr fun i => div_div_div_cancel_right₀ (mod_cast ((Width.N τ).pos i).ne') ..
  have cont {M : Width τ} [M.Linear] (F : Frame W M) : Continuous fun t => step F.toActs (none, t) := (LipschitzWith.mk_one fun _ _ => dist_step F _).continuous
  refine dist_le_zero.2 (eq_of_le_of_rk_le (Lin.Map.image_le_iff.2 ?_) ?_)
  · refine le_of_tendsto (x := 𝓝[<] (1 : ℝ)) (f := fun v => step F.toActs (o, t * δ) ⊓ (step F.toActs (none, v * δ) ⊓ step G.toActs (none, v)))
      (((continuous_const.inf (((cont F).comp (continuous_mul_const δ)).inf (cont G))).tendsto' 1 _ (by simp [step_one])).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with v ⟨v0, v1⟩ x mem
    have q := r v0.le; have q' := M'.ratio_len v0.le
    obtain ⟨e, y⟩ := act_below F q mem.2.1; obtain ⟨e', y'⟩ := act_below G q' mem.2.2
    obtain ⟨a, h⟩ := step_eq_ker F o (r z); obtain ⟨a', h'⟩ := step_eq_ker G o (M'.ratio_len z); obtain ⟨b, k⟩ := step_eq_ker F none q
    have z := e.kronecker e' fun _ _ => Adm.mul
    refine Lin.Map.mem_preimage.2 (mem_inf.2 ⟨?_, step_mono F (mul_le_of_le_one_left m.1.le v1.le) ?_⟩)
    · have p := J.mul (Entries.one.kronecker a' fun _ _ => Adm.mul) s; have p' := J.mul s (a.kronecker .one fun _ _ => Adm.mul)
      have key := (J.mul p.1 z).2.symm.trans <| .trans (J.congr (J.mul p.1 z).1 <| by
        filter_upwards [M.le_len q (show v * δ < 1 by nlinarith [m.2]), M'.le_len q' v1] with i l l'
        exact RankTwoForms.Integers.Pascal.Intrinsic.exchange_outside (by simpa [Width.len] using l) (by simp [Width.len] at l' ⊢; exact l') _ _) (J.mul p'.1 z).2
      rw [p.2, p'.2, J.kronecker e e', J.kronecker .one a', J.kronecker a .one, F.act_one, G.act_one] at key
      simpa [y, y', mem_bot.1 (Lin.Map.mem_preimage.1 (h.le mem.1)), h'] using DFunLike.congr_fun key x
    have p := J.mul (b.kronecker .one fun _ _ => Adm.mul) s
    have key := (J.mul p.1 z).2.symm.trans <| .trans (J.congr (J.mul p.1 z).1 <| .of_forall fun i => by
      have (N n : ℕ) : test N none n = .diagonal fun u => if u.1 < n then 0 else 1 := by
        ext u w : 1; simp [RankTwoForms.Integers.Pascal.Intrinsic.outside, Matrix.diagonal_apply, Fin.ext_iff]; grind
      rw [this, ← Matrix.diagonal_one (n := Fin _)]
      ext u w : 1
      simp only [RankTwoForms.Integers.Pascal.Intrinsic.below, Matrix.diagonal_kronecker_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp [Matrix.one_apply]; grind [RankTwoForms.Integers.Pascal.Intrinsic.exchange]) (J.kronecker (a := fun _ => 0) .zero .one)
    rw [p.2, J.kronecker e e', J.kronecker b .one, G.act_one] at key
    simpa [y, y', k] using DFunLike.congr_fun key x
  rw [(On.indep (on_step G _) (on_step F _) dis.symm).rk_inf, Lin.Map.rk_image_eq _ _ bij.1]; clear r cont
  obtain ⟨d0, d1⟩ := m
  cases o with
  | none =>
    rw [← Monotone.map_inf (f := fun t => step F.toActs (none, t)) fun _ _ => step_mono F]
    simp only [rk_step, Option.elim, clamp, min_eq_left d1, max_eq_right d0.le, max_mul_of_nonneg _ _ d0.le, min_mul_of_nonneg _ _ d0.le]; grind
  | some b =>
    have a := rk_sup_add_inf (step F.toActs (b, t * δ)) (step F.toActs (none, δ))
    have c := rk_le_one (step F.toActs (b, t * δ) ⊔ step F.toActs (none, δ)); have d := rk_nonneg (step F.toActs (b, t * δ) ⊓ step F.toActs (none, δ))
    simp only [rk_step, Option.elim, clamp, min_eq_left d1, max_eq_right d0.le, sub_mul, max_mul_of_nonneg _ _ d0.le, min_mul_of_nonneg _ _ d0.le] at a ⊢; grind

theorem conj_frames (p : 0 < M.scale) (scale : M'.scale = M.scale) : Conj 0 0 (step F.toActs) (step G.toActs) := by
  obtain ⟨H, d⟩ := Frame.exists_fresh M W (F.finite.union G.finite).countable
  have key {M' : Width τ} [M'.Linear] (G : Frame W M') (e : M'.scale = M.scale) (d : Disjoint G.sites H.sites) : Conj 0 0 (step G.toActs) (step H.toActs) := by
    simpa [step_one, step_clamp_eq_step] using conj_head (δ := 1) G H d (by simp) (e ▸ p) (by simp [e]) (fun m : Mark => (m.1, clamp m.2)) fun _ => (clamp_mem _).1
  rw [Set.disjoint_union_left] at d
  simpa using (key F rfl d.1).trans (key G scale d.2).symm

end Arakelov.Places
