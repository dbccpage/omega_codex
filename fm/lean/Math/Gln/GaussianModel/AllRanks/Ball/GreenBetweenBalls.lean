import Gln.GaussianModel.AllRanks.Ball.WeilFunctions

noncomputable section
namespace Grand.Ball
open Filter Topology Set CompactlySupportedFunctions
open Space (A L)

variable {X : Type*} [Space X] {σ τ : Meas X} {φ : CompactlySupportedFunctions (Space.n X)} {K : Set (V X)} {e f : Idem X} {g h : C(X, ℝ)} {x : X}

def HasFiniteEnergy (σ : Meas X) : Prop := ∃ C ≥ 0, ∀ h ∈ D X, σ h ≤ C * en h

theorem energyNorm_neg (h : C(X, ℝ)) : en (-h) = en h := by simp [en]

theorem HasFiniteEnergy.approx (k : HasFiniteEnergy σ) {ε} (e : 0 < ε) : ∃ g ∈ D X, ∀ h ∈ D X, |Δ g h - σ h| ≤ ε * en h := by
  obtain ⟨C, -, l⟩ := k
  let J (g : D X) := Δ g.1 g - 2 * σ g
  have bd : BddBelow (range J) := ⟨-C ^ 2, forall_mem_range.2 fun g => by simp only [J]; nlinarith [l g g.2, energyNorm_sq g.2, sq_nonneg (en g.1 - C)]⟩
  obtain ⟨g, lt⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ g, J g) (pow_pos e 2))
  refine ⟨g, g.2, fun h d => abs_le_of_sq_le_sq ?_ (mul_nonneg e.le (energyNorm_nonneg h))⟩
  have := discrim_le_zero (a := Δ h h) (b := 2 * (Δ g.1 h - σ h)) (c := ε ^ 2) fun t => by
    have := ciInf_le bd (g + t • ⟨h, d⟩)
    generalize ⨅ g, J g = m at this lt
    simp [J, Δ_symm d g.2] at this lt; linarith
  rw [mul_pow, energyNorm_sq d]; unfold discrim at this; linarith

theorem HasFiniteEnergy.mul_mem (a : HasFiniteEnergy τ) (b : HasFiniteEnergy σ) : τ ⊚ σ ∈ Ran X := by
  obtain ⟨C, c, l⟩ := a
  have bd {h} (d : h ∈ D X) : ‖conv (rev τ) h‖ ≤ C * en h := norm_le fun x => by
    have le {h} (d : h ∈ D X) : conv (rev τ) h x ≤ C * en h := conv_apply (rev τ) h x ▸
      (l _ (dil_mem (-1) (T_mem x d))).trans (mul_le_mul_of_nonneg_left (le_of_eq_of_le (by simp [en, Δ_dil _ (T_mem x d), dil_dil]) (energyNorm_T_le x d)) c)
    exact abs_le'.2 ⟨le d, by simpa [energyNorm_neg] using le (neg_mem d)⟩
  obtain ⟨ε, -, pos, t⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose g d near using fun i => b.approx (pos i)
  obtain ⟨F, k⟩ := exists_tendsto (l := atTop) (G := fun i => conv (rev τ) (g i)) (b := fun i => C * ε i) (by simpa using t.const_mul C) <| .of_forall fun (i, j) => by
    have m := sub_mem (d i) (d j)
    rw [← map_sub, ← mul_add]; refine (bd m).trans (mul_le_mul_of_nonneg_left ?_ c)
    have := energyNorm_sq m
    rw [map_sub Δ, sub_apply] at this
    nlinarith [(abs_le.1 (near i _ m)).2, (abs_le.1 (near j _ m)).1, add_pos (pos i) (pos j)]
  have : IsPot F (σ ⊚ τ) := fun h m => tendsto_nhds_unique (((L.Δ h).continuous.tendsto _).comp k) <| tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ => dist_nonneg) (fun i => by simpa [isPot_conv _ (d i) h m, Real.dist_eq] using near i _ (conv_mem τ (isPot_laplacian_of_mem_domain m).mem))
      (zero_mul (en (conv τ h)) ▸ t.mul_const (en (conv τ h)))
  exact ⟨F, this.mem, this.eq.trans (mul_swap ..)⟩

def Mid (e f : Idem X) : Submodule ℝ C(X, ℝ) where
  carrier := {h | ∀ x, h (e + x) = h x ∧ h (f + x) = 0}
  zero_mem' := by simp
  add_mem' a b x := by simp [a x, b x]
  smul_mem' c h a x := by simp [a x]

theorem Mid.inv (m : h ∈ Mid e f) : T e.1 h = h := ContinuousMap.ext fun x => (m x).1
theorem Mid.sup (m : h ∈ Mid e f) : h ⊔ 0 ∈ Mid e f := fun x => by simp [m x]

theorem Mid.diff (l : e ≤ f) (h) : T e.1 h - T f.1 h ∈ Mid e f := fun x => by
  simp [← add_assoc, e.2.eq, f.2.eq, add_comm f.1 e, Idem.le_def.1 l]

theorem exists_far (n : f ≠ ⊤) (c : IsCompact K) : ∃ b, ∀ u ∈ K, ∀ v ∈ K, f.1 + tor v ≠ f + (tor u + pt b) := by
  have : ((f.1 + tor ·) '' K)ᶜ ∈ 𝓝 far := (c.image (by fun_prop)).isClosed.compl_mem_nhds fun ⟨u, _, k⟩ => Idem.add_pt_ne n _ k
  obtain ⟨b, k⟩ := exists_cell c ((continuous_const_add f.1).tendsto' far far (add_far _) this)
  exact ⟨b, fun u i v j e => k u i ⟨v, j, e⟩⟩

theorem exists_capacity (a : e ≠ ⊥) (l : e ≤ f) (n : f ≠ ⊤) (c : IsCompact K) (m : K ∈ 𝓝 0) :
    ∃ C ≥ 0, ∀ h ∈ D X, h ∈ Mid e f → (∀ x, 0 ≤ h x) → ∀ s, (∀ u ∈ K, s ≤ h (tor u)) → s ≤ C * en h := by
  obtain ⟨b, sep⟩ := exists_far n c
  obtain ⟨χ, dχ, i, z, o⟩ := exists_bump (c.image (f := fun u => f.1 + (tor u + pt b)) (by fun_prop)).isClosed (c.image (f := (f.1 + tor ·)) (by fun_prop)).isClosed
    (disjoint_image_image fun u a v b => (sep u a v b).symm)
  obtain ⟨W, W', p, p', k⟩ := exists_poles b m one_half_pos
  obtain ⟨w, dw, u⟩ := p.ball a
  obtain ⟨w', dw', u'⟩ := p'.ball a
  have nn := energyNorm_nonneg (w - w')
  refine ⟨2 * en (w - w'), by positivity, fun h d mid pos s big => (le_total s 0).elim (·.trans (mul_nonneg (by positivity) (energyNorm_nonneg h))) fun hs => ?_⟩
  have dq := T_mem f.1 ((D X).smul_mem s dχ)
  have nq (x) : 0 ≤ s * χ x := mul_nonneg hs (i x).1
  have le : en (h ⊓ T f.1 (s • χ)) ≤ en h := Real.sqrt_le_sqrt (Δ_inf_le d dq (f.2.orth dq (f.2.T_T _) fun x => by simp [mid x, nq]))
  have dg := inf_mem d dq
  have v (x) : (h ⊓ T f.1 (s • χ)) x = min (h x) (s * χ (f + x)) := rfl
  generalize h ⊓ T f.1 (s • χ) = g at le dg v
  obtain ⟨j, k, u, u'⟩ := ((k g dg s 0 (fun u i => by simp [v, big u i, o _ ⟨u, i, rfl⟩]) fun u i => by
    simp [v, z.self_of_nhdsSet _ ⟨u, i, rfl⟩]).and (u.and u')).exists
  rw [← e.2.Δ_eq dg (by ext x; simp [v, mid x, ← add_assoc, add_comm f.1 e, Idem.le_def.1 l]), map_sub (T _), u, u'] at k
  have : ‖g‖ ≤ s := norm_le fun x => by rw [v, abs_of_nonneg (le_min (pos x) (nq _))]; exact min_le_of_right_le (mul_le_of_le_one_right hs (i _).2)
  nlinarith [le_of_abs_le (abs_Δ_le dg (sub_mem dw dw'))]

theorem hasFiniteEnergy_ball (a : e ≠ ⊥) (l : e ≤ f) (n : f ≠ ⊤) (φ) : HasFiniteEnergy (avg φ ⊚ (dirac e.1 - dirac f.1)) := by
  obtain ⟨K, c, m⟩ := exists_compact_mem_nhds (0 : V X)
  obtain ⟨C, nn, cap⟩ := exists_capacity a l n c m
  have key (φ) : ∃ C ≥ 0, ∀ h ∈ D X, h ∈ Mid e f → avg φ (h ⊔ 0) ≤ C * en h := by
    obtain ⟨Φ, p, o, -⟩ := exists_one (IsCompact.add φ.2 c.neg) isOpen_univ (subset_univ _)
    obtain ⟨M, pos, b⟩ := exists_bound φ
    have p : (M • Φ).Nonneg := fun u => mul_nonneg pos.le (p u)
    refine ⟨C * ‖avg (M • Φ)‖, by positivity, fun h d mid => ?_⟩
    have d' := sup_mem d (zero_mem _)
    have q (x) : 0 ≤ (h ⊔ 0) x := le_max_right ..
    refine (cap _ (conv_mem (avg (M • Φ)) d') (fun x => by simp [conv_apply, avg_apply, add_assoc, mid _]) (p.avg.conv q) _ fun u i => ?_).trans ?_
    · refine (avg_mono (ψ := tr u (M • Φ)) (fun v => ?_) q).trans_eq congr($(avg_tr _ u) _)
      by_cases z : φ v = 0
      · exact z.trans_le (p _)
      · simpa [o (v - u) ⟨v, subset_tsupport _ z, -u, by simpa, (sub_eq_add_neg ..).symm⟩] using le_of_abs_le (b v)
    · rw [mul_assoc]; gcongr
      exact (energyNorm_conv_le _ d').trans (by gcongr; exact Real.sqrt_le_sqrt (Δ_sup_le d))
  obtain ⟨B, p, k⟩ := key φ
  obtain ⟨B', p', k'⟩ := key (-φ)
  refine ⟨(B + B') * ‖dirac e.1 - dirac f.1‖, by positivity, fun h d => ?_⟩
  rw [mul_assoc]; refine le_trans ?_ (mul_le_mul_of_nonneg_left (energyNorm_conv_le _ d) (by positivity))
  have mid : conv (dirac e.1 - dirac f.1) h ∈ Mid e f := by simpa using Mid.diff l h
  have d := conv_mem (dirac e.1 - dirac f.1) d
  rw [mul_apply]; generalize conv _ h = g at mid d
  have := add_le_add (k g d mid) (k' _ (neg_mem d) (neg_mem mid))
  rwa [energyNorm_neg, ← add_mul, map_neg, neg_apply, ← sub_eq_add_neg, ← map_sub, show g ⊔ 0 - -g ⊔ 0 = g by ext; simp] at this

theorem good_ball (a : e ≠ ⊥) (l : e ≤ f) (n : f ≠ ⊤) : Good (dirac e.1 - dirac f.1) := by
  have l' := (add_comm f.1 e).trans l
  have kill : dirac f.1 ⊚ (dirac e.1 - dirac f.1) = 0 := by simp [mul_diff, l', f.2.eq]
  have idem : (dirac e.1 - dirac f.1) ⊚ (dirac e.1 - dirac f.1) = dirac e.1 - dirac f.1 := by rw [diff_mul, kill]; simp [mul_diff, Idem.le_def.1 l, e.2.eq]
  have even : rev (dirac e.1 - dirac f.1) = dirac e.1 - dirac f.1 := by simp [e.2.neg, f.2.neg]
  have fin := hasFiniteEnergy_ball a l n
  generalize s : dirac e.1 - dirac f.1 = σ at kill idem even fin
  have pos {φ} (r : avg φ ⊚ σ ∈ Ran X) (p : Nonneg φ) (x) : 0 ≤ P σ φ x := by
    have z (x) : P σ φ (f + x) = 0 := by
      have := (potential_mul_eq_conv_rev (dirac f.1) r).2.symm
      rw [← P_def, mul_swap (avg φ), ← mul_mul, kill, mul_swap] at this
      simpa [f.2.neg] using congr($this x)
    have d : -P σ φ ∈ D X := neg_mem (potential_mem_domain r)
    simpa [add_far f.1 ▸ z far] using eq_far (sup_mem d (zero_mem _)) (by
      rw [Δ_sup d, map_neg, show Δ (P σ φ) = _ from laplacian_potential r, neg_apply, neg_nonpos]
      generalize P σ φ = F at z
      exact p.avg fun x => by simp [← s, z]) x
  have two (ψ φ) : avg (cv ψ φ) ⊚ σ ∈ Ran X := by
    convert (fin ψ).mul_mem (fin φ) using 1; conv_lhs => rw [← idem, avg_compactConvolution]
    ac_rfl
  have all : σ ∈ Linked X := fun φ => by
    obtain ⟨Φ, k⟩ := exists_approx φ
    obtain ⟨Ψ, -, dom⟩ := exists_dominate (root_nonneg _) (root_ne _) Φ
    have r := two Ψ (root _)
    generalize cv Ψ (root _) = Ψ at r dom
    obtain ⟨ε, -, p, t⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
    choose ψ near using fun i => k _ (p i)
    replace near (i u) := (near i u).trans (mul_le_mul_of_nonneg_left (le_of_abs_le (dom u)) (p i).le)
    have le (i j x) : P σ (cv (ψ i) φ) x - P σ (cv (ψ j) φ) x ≤ (ε i + ε j) * ‖P σ Ψ‖ := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_of_abs_le (abs_le_norm _ x)) (add_pos (p i) (p j)).le)
      refine sub_nonneg.1 ((pos (φ := (ε i + ε j) • Ψ - (cv (ψ i) φ - cv (ψ j) φ)) ?_ (fun u => ?_) x).trans_eq (by simp))
      · simp only [map_sub, map_smul, diff_mul, scalar_mul]; exact sub_mem (Submodule.smul_mem _ _ r) (sub_mem (two ..) (two ..))
      · simp; linarith [(abs_le.1 (near i u)).2, (abs_le.1 (near j u)).1]
    refine (tendsto_potential_of_cauchy (l := atTop) (S := fun i => avg (cv (ψ i) φ) ⊚ σ) (.of_forall fun _ => two ..) (fun h => ?_) (b := fun i => ε i * ‖P σ Ψ‖)
      (by simpa using t.mul_const _) (.of_forall fun (i, j) => ?_)).1
    · refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (g := fun i => ε i * (∫ u, Ψ u) * ‖conv σ h‖) (fun i => ?_)
        (by simpa using (t.mul_const _).mul_const _))
      simpa [MeasureTheory.integral_const_mul] using ContinuousLinearMap.le_of_opNorm_le _ ((norm_avg_le (cv (ψ i) φ - φ)).trans
        (MeasureTheory.integral_mono (cv (ψ i) φ - φ).integrable.abs (Ψ.integrable.const_mul (ε i)) (near i))) (conv σ h)
    · rw [map_sub, ← add_mul]; exact norm_le fun x => abs_sub_le_iff.2 ⟨le i j x, add_comm (ε j) _ ▸ le j i x⟩
  exact ⟨all, pos (all _), even, fun d => by simpa only [Δ_conv σ d, even, mul_apply, ← conv_mul, idem] using Δ_nonneg (conv_mem σ d)⟩

def Under (σ : Meas X) (f : Idem X) : Prop := ∀ ⦃h : C(X, ℝ)⦄, (∀ x, f.1 + x = f → h x = 0) → σ h = 0

theorem under_dirac (f : Idem X) : Under (dirac f.1) f := fun _ k => k _ f.2
theorem Under.sub (a : Under σ f) (b : Under τ f) : Under (σ - τ) f := fun _ k => by simp [a k, b k]

theorem Under.mono (a : Under σ e) (l : e ≤ f) : Under σ f := fun _ k => a fun x z => k x (by rw [← Idem.le_def.1 l, add_right_comm, z])

theorem Under.conv (u : Under σ f) (h) : conv σ (T f.1 h) = σ 1 • T f.1 h := by
  ext x
  simpa [conv_apply, sub_eq_zero, mul_comm] using u (h := T x (T f.1 h) - h (f + x) • 1) fun y k => by simp [add_comm x, ← add_assoc, k]

theorem Under.P_eq_zero (u : Under σ f) (k : σ ∈ Linked X) (o : σ 1 = 0) (n : ∀ v ∈ tsupport φ, f.1 + tor v ≠ f + x) : P σ φ x = 0 := by
  have key {φ : CompactlySupportedFunctions _} (n : ∀ v ∈ tsupport φ, f.1 + tor v ≠ f + x) : P σ φ x ≤ 0 := by
    have d : P σ φ ∈ D X := potential_mem_domain (k φ)
    have e : Δ (P σ φ) = _ := laplacian_potential (k φ)
    have zero (x) : P σ φ (f + x) = 0 := by
      simpa [P_def, potential_far (k φ)] using eq_far (T_mem f.1 d) (by simp [Δ_T _ d, e, f.2.neg, u.conv, o]) x
    generalize P σ φ = F at d e zero
    obtain ⟨χ, dχ, i, z, one⟩ := exists_bump (isClosed_singleton (x := f.1 + x)) (IsCompact.image φ.2 (f := (f.1 + tor ·)) (by fun_prop)).isClosed
      (disjoint_singleton_left.2 fun ⟨v, a, b⟩ => n v a b)
    have dq := T_mem f.1 ((D X).smul_mem ‖F‖ dχ)
    have v (x) : ((F - T f.1 (‖F‖ • χ)) ⊔ 0) (f + x) = 0 := by simp [zero, mul_nonneg (norm_nonneg F) (i _).1]
    have := eq_far (sup_mem (sub_mem d dq) (zero_mem _)) (by
      rw [Δ_sup (sub_mem d dq), map_sub, sub_apply, f.2.orth dq (f.2.T_T _) v, sub_zero, e]
      refine (avg_eq_zero fun w m => (conv_apply ..).trans (u fun y k => ?_)).le
      simp [add_comm (tor w), ← add_assoc, k, one _ ⟨w, subset_tsupport _ m, rfl⟩, le_of_abs_le (abs_le_norm F _)]) x
    rw [← add_far f.1, v] at this
    simpa [z.self_of_nhdsSet _ rfl] using this
  exact (key n).antisymm (by simpa using key (φ := -φ) (by simpa using n))

end Grand.Ball
