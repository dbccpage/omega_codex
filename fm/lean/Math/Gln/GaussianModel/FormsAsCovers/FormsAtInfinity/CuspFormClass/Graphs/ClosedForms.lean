import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.Taylor

namespace FormsAsCovers.Infinity.True.Single

open Newton Thom Finset Filter Topology
open FormsAsCovers.Infinity.Norm (Size by₁ Jet jet)
open Capelli (extend Mat leafForms Weights toForm HasCharacter NonResonant)

noncomputable section

variable {n : ℕ}

structure IsShift (N : Set (FormOperator n)) (ht : Mat n → ℝ) (f : Weights n) (b : ℂ) (ω : Point n → Jet n) (U : ℕ → Forms n) : Prop where
  leaf (j) : U j ∈ leafForms n (2 * (n - 1))
  fixed (j γ) : Fixes γ f → right γ (U j) = U j
  bdd : ∀ B ∈ N, B ∈ under (fun _ => ht) U
  zero (j x) : detAt x = b → U j x = 0
  round (j) : U j ∈ round n
  closed : ∀ x ∈ dom n, Tendsto (fun j => (∑ i ∈ range (j + 1), jetOf x ((scale i : ℂ) • U i)).2) atTop (𝓝 (-(ω x).2))

def steps (D : ℕ → Forms n) : ℕ → Forms n
  | 0 => D 0
  | j + 1 => (scale (j + 1) : ℂ)⁻¹ • (D (j + 1) - D j)

theorem sum_steps (D : ℕ → Forms n) (j) : ∑ i ∈ range (j + 1), (scale i : ℂ) • steps D i = D j := by
  induction j with
  | zero => simp [steps, scale]
  | succ j ih => rw [sum_range_succ, ih, steps, smul_inv_smul₀ (mod_cast (scale_pos _).ne'), add_sub_cancel]

theorem steps_mem {D : ℕ → Forms n} {M : Submodule ℂ (Forms n)} (h : ∀ j, D j ∈ M) : ∀ j, steps D j ∈ M
  | 0 => h 0
  | _ + 1 => Submodule.smul_mem _ _ (sub_mem (h _) (h _))

theorem Solves.isShift [NeZero n] {N S ht μ O f b} {ω : Point n → Jet n} (h : Solves S ht μ O) (i : IsInput ht μ (2 * (n - 1)) (W f)) (p : ∀ g, 0 < ht g) (ne : b ≠ 0) (sub : N ⊆ S)
    (v : ∀ B ∈ N, B ∈ under (fun _ => ht) (fun j => diag (O j) (W f)) ∧ ∀ k, B ∈ under (fun j g => scale j * ht g) fun j => diag (errors O k j) (W f))
    (even : ∀ j, ∀ b ≠ 0, O j (extend b (W f)) ∈ round n) (geo : ∀ k, ∀ {ht : Mat n → ℝ} {U : ℕ → Forms n}, (∀ g, 0 ≤ ht g) →
      (∀ B ∈ S, B ∈ under (fun j g => scale j * ht g) U) → ∀ x ∈ dom n, ∃ C, ∀ j, ‖partOp k (U j) x‖ ≤ C * 2⁻¹ ^ j)
    (lim : ∀ x, Tendsto (fun j => (jetOf x (diag (O j) (W f))).2) atTop (𝓝 (ω x).2)) : IsShift N ht f b ω (steps fun j => O j (extend b (W f)) - diag (O j) (W f)) := by
  have small k B o := under_comp (h.small k _ i {b} isCompact_singleton (by simpa) B o) fun j : ℕ => (j, ⟨b, rfl⟩)
  refine ⟨steps_mem fun j => sub_mem (h.leaf j i ne) (h.diag_leaf i j),
    fun j γ z => by cases j <;> simp only [steps, map_smul, map_sub, h.fixed _ _ _ _ (z.right W_nice), h.diag_fixed (z.right W_nice)], fun B o M => ?_,
    fun j x e => by cases j <;> simp [steps, diag_apply (h.fam _), e], steps_mem fun j => sub_mem (even j b ne) fun g => ?_, fun x hx => ?_⟩
  · obtain ⟨C, l⟩ := under_sub (under_comp (h.bdd _ i {b} isCompact_singleton (by simpa) B (sub o)) fun j : ℕ => (j, ⟨b, rfl⟩)) (v B o).1 M
    obtain ⟨D, g⟩ := under_sub (small none B (sub o)) ((v B o).2 none) M
    simp only [h.diag_step] at g; simp only [errors, Option.elim, LinearMap.sub_apply] at g
    refine ⟨max C (2 * D), fun j x hx s => ?_⟩
    have := p x.1
    obtain _ | j := j
    · exact (l 0 x hx s).trans (mul_le_mul_of_nonneg_right (le_max_left ..) this.le)
    have := scale_pos (j + 1)
    rw [steps, map_smul, Forms.smul_apply, Pi.smul_apply, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg this.le, sub_sub_sub_comm]
    grw [g j x hx s, ← le_max_right]; simp only [← scale_succ j]; exact le_of_eq (by field_simp)
  · by_cases z : (Matrix.of g).det = 0
    · exact ⟨0, by rintro x m rfl; cases m.2 z⟩
    exact (even j _ z g).imp fun c k x m e => by rw [← k x m e, dil_apply, dil_apply, diag_apply (h.fam j), ← e]; rfl
  have zero (k e) : Tendsto (fun j => partOp k ((cond e d₁ d₂ : FormOperator n) (O j (extend b (W f)))) x) atTop (𝓝 0) :=
    (geo k (p · |>.le) (small (some e)) x hx).elim fun C l => squeeze_zero_norm l (hasSum_scale.summable.mul_left C).tendsto_atTop_zero
  have : Tendsto (fun j => (jetOf x (O j (extend b (W f)))).2) atTop (𝓝 0) := (zero 0 true).prodMk_nhds ((zero 0 false).prodMk_nhds (zero 1 false))
  simpa only [← map_sum, sum_steps, map_sub, Prod.snd_sub, zero_sub] using this.sub (lim x)

set_option maxHeartbeats 400000 in
theorem exists_family (two : 2 ≤ n) (N κ : ℕ) {P : Set (FormOperator n) → Prop} (more : ∀ᶠ S in enough n, P S) : ∃ S k, P S ∧ ∀ {ht : Mat n → ℝ} {μ f},
    IsModerate N ht → (∀ g, 0 < ht g) → HasCharacter μ f → BoundedBy ht f → (∀ e, NonResonant (μ e) k) →
      ∃ T ≥ 1, ∃ (ω : _) (U : ℂ → _), IsDiagonal ht κ f T ω ∧ (∀ b ≠ 0, IsShift S ht f b ω (U b)) ∧ ∃ C ≥ 0, ∀ {T x Q}, Plain T x Q → size x ≤ 9 →
        ‖detAt x‖ ∈ Set.Icc 3⁻¹ 3 → ∀ {Δ : ℂ → _}, (∀ h, HasSum (fun i => ((scale i : ℂ) • U (detAt x * Complex.exp h) i) x) (Δ h)) →
          HasTaylor T x (ω x) Δ (C * (Q ^ (2 * (n - 1))) ^ 2 * (ht x.1 / bulk x ^ κ)) := by
  obtain ⟨S, more, fin, sub⟩ := enough_finite more
  have : NeZero n := ⟨by omega⟩
  have D := isDifferentialOfDegree_partOp (n := n)
  let J : Fin 3 → FormOperator n := ![iY true * d₁, iY false * d₂, iY false * (iY true * (d₁ * d₂))]
  have j (i) : J i ∈ ops n := by
    fin_cases i; exacts [mul_mem (iY_mem_ops _) d₁_mem, mul_mem (iY_mem_ops _) d₂_mem, mul_mem (iY_mem_ops _) (mul_mem (iY_mem_ops _) IsDifferentialOfDegree.both.mem)]
  have shift (k) : Tendsto (fun N => {B | B * partOp k ∈ N}) (enough n) (enough n) :=
    tendsto_iInf.2 fun B => tendsto_principal.2 (enough_mem (mul_mem B.2 (D k).mem))
  obtain ⟨O, k, ⟨⟨diagonal, taylor⟩, faint, geo, co⟩, o, h⟩ := exists_closures two N <|
    ((fin.eventually_all.2 fun B b => (enough_mem (sub b)).and (enough_solves (sub b))).and (enough_taylor n κ)).and
    ((eventually_all.2 fun k => (shift k).eventually (enough_faint (d := 2 * (n - 1) + partDeg k) n κ (by omega))).and
      ((eventually_all.2 fun k => enough_geometric (D k).mem).and (eventually_all.2 fun i => enough_coeffs (j i) κ)))
  refine ⟨S, k, more, fun {ht μ f} m p ch b res => ?_⟩
  obtain ⟨E, C, sol, closed, even, v⟩ := h m ch b res
  generalize eV : (fun j => diag (E j) (W f) - C j) = V at v
  obtain ⟨T, T0, ex⟩ := excess_faint (κ := κ) two m b
  have lim (k x) : ∃ u, Tendsto (fun j => partOp k (V j) x) atTop (𝓝 u) := by
    by_cases hx : x ∈ dom n
    · obtain ⟨C, l⟩ := geo k m.nonneg v.step x hx
      exact cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric 2⁻¹ C (by norm_num) fun j => by simpa [dist_eq_norm'] using l j)
    · exact ⟨0, by simp [Forms.apply_of_notMem _ hx]⟩
  choose u lim using lim
  let w (U : Forms n) := stable (T + 1) (excess T U (toForm f))
  let ω (x) : Jet n := (u 0 x + stable (T + 1) (normal T 0 (toForm f)) x, u 1 x, u 2 x, u 3 x)
  have e₁ {x} (hx : x ∈ dom n) (z : 0 < Thom.rho x) (k U) : part k ((ω - tubeJet (2 * T + 5) f) x) = u k x - partOp k U x + part k (jet (w U) x) := by
    obtain ⟨M, l⟩ := exists_scale (T + 1) z
    have a : part k (ω x) = u k x + partOp k (normal T 0 (toForm f) M) x := by
      fin_cases k
      · exact congrArg (u 0 x + ·) (Stable.near (fun _ _ g _ => normal_stable T0 _ _ g) hx l).eq_of_nhds
      all_goals simp [part, ω, partOp, normal, d₂_d₁_apply]
    rw [Pi.sub_apply, part_sub, a, part_jet hx ((excess_stable T0 U f).near hx l), tubeJet,
      part_jet (U := mul (cut (2 * T + 5)) (thomAt M (toForm f))) hx (eventually_of_mem ((isOpen_far (scale M)).mem_nhds
        ⟨hx, show scale M < Thom.rho x by nlinarith [scale_pos M]⟩) fun y m => by simp [Theta_eq m.1 m.2, thomAt_toForm, mul_smul])]
    simp [excess, normal]; abel
  have key {ι : Type} {c : ι → ℝ} {U : ι → Forms n} (k) (q : ∀ i, 0 < c i) (h : ∀ B ∈ O, B ∈ under (fun i g => c i * ht g) U)
      (l : ∀ i, U i ∈ leafForms n (2 * (n - 1))) (z : ∀ i, ∀ b ≠ 0, U i ∈ ideal n b 0) : Faint ht κ (2 * (n - 1) + partDeg k) c fun i => partOp k (U i) :=
    fun M => (faint k (U := fun i => partOp k (U i)) (fun i g => (mul_pos (q i) (p g)).le) (fun B b => h _ b) (fun i => (D k).hor (l i)) M).imp
      fun C a i S x Q δ s g => a.2 i S x Q δ s g (.inl (value_of_mem ((D k).keeps (P := fun U => U i ∈ ideal n (detAt x) 0)
        (fun _ h => ⟨d₁_ideal h, d₂_ideal h⟩) (z i _ s.mem.2)) (yAt_drop s.mem)))
  have first (k) := key (c := 1) (U := fun j => V j - W f) k (by simp) (fun B z => by
    simpa [sub_eq_add_neg] using under_add (v.bdd B z) (neg_mem (W_nice.tame m b)) (o z)) (fun j => sub_mem (v.leaf j) (W_nice.leaf f)) v.graph
  let A (x) := ![contractionYAt true x (u 1 x), contractionYAt false x (u 2 x), contractionYAt false x (contractionYAt true x (u 3 x))]
  have fac {x} (hx : x ∈ dom n) :
      (ω x).2 = (by₁ (dyCovector true x) (A x 0), by₁ (dyCovector false x) (A x 1), by₁ (dyCovector true x) (by₁ (dyCovector false x) (A x 2))) := by
    have z (e k k') (t : ℂ) (h : ∀ U : Forms n, dyWedgeOperator e (partOp k U) = t • partOp k' (dyWedgeOperator e ((cond e d₁ d₂ : FormOperator n) U))) : by₁ (dyCovector e x) (u k x) = 0 := by
      obtain ⟨C, l⟩ := geo k' m.nonneg (v.closed e) x hx
      have a := (squeeze_zero_norm l (mul_zero C ▸ (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul C)).const_smul t
      simp only [← Forms.smul_apply, ← h] at a
      simpa [hx.2] using tendsto_nhds_unique ((((by₁ (dyCovector e x)).continuous_of_finiteDimensional.tendsto _).comp (lim k x)).const_smul
        (tw e (detAt x))) (a.congr (by simp [dyWedgeOperator_eq, dY_eq_dyCovector]))
    have a (e e' w) := eq_sub_of_add_eq (dyCovector_contractionYAt_anticomm hx e e' w)
    simp [ω, A, a, z true 1 0 1 (by simp [partOp]), z false 2 0 1 (by simp [partOp]),
      z false 3 1 (-1) (by simp [partOp, d₁, del_dyWedgeOperator, theta_dyWedgeOperator]),
      z true 3 2 1 fun U => by rw [show partOp 3 U = -d₂ (d₁ U) by simp [partOp, d₂_d₁_apply]]; simp [partOp, d₂, del_dyWedgeOperator, theta_dyWedgeOperator]; abel]
  have h (i j) : IsHorizontalForm (2 * (n - 1)) (J i (V j)) := by
    fin_cases i; exacts [(IsDifferentialOfDegree.one.hor (v.leaf j)).iY _, (IsDifferentialOfDegree.two.hor (v.leaf j)).iY _, ((IsDifferentialOfDegree.both.hor (v.leaf j)).iY _).iY _]
  have tend (i x) : Tendsto (fun j => J i (V j) x) atTop (𝓝 (A x i)) := by
    have t (e w) := (contractionYAt e x).continuous.tendsto w
    fin_cases i <;> simp [J, A, iY_apply_eq_iYAt]
    exacts [(t ..).comp (lim 1 x), (t ..).comp (lim 2 x), (t ..).comp ((t ..).comp (lim 3 x))]
  have last x : Tendsto (fun j => (jetOf x (diag (E j) (W f))).2) atTop (𝓝 (ω x).2) := ((lim 1 x).prodMk_nhds ((lim 2 x).prodMk_nhds (lim 3 x))).congr fun j =>
    show (jetOf x (V j)).2 = _ by rw [← eV, map_sub, Prod.snd_sub, closed, sub_zero]
  have input := isInput_W m ch b
  refine ⟨2 * T + 5, by linarith, ω, fun b => steps fun j => E j (extend b (W f)) - diag (E j) (W f), ⟨fun M => ?_, fun M => ?_, fun k M => ?_, (w <| V ·), fun j => excess_regular T0 (v.leaf j) (v.fixed j), fun k M => ?_, fun k M => ?_⟩,
    fun b z => sol.isShift input p z (diagonal · · |>.1) (fun B o => (diagonal B o).2 sol input) even geo last, (taylor sol input m.nonneg).imp fun _ =>
      .imp_right fun k _ x _ plain small det _ sum => k plain small det (last x) fun h => ((sum h).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun j =>
        (Forms.sum_apply ..).symm.trans (congrArg (· x) (sum_steps _ j))⟩
  · obtain ⟨C, c⟩ := (eventually_all.2 fun i => co i (fun _ => m.nonneg) v.bdd M).exists
    refine ⟨C + 1, fun S x Q δ s g => ⟨A x, fac s.mem, fun i => ?_⟩⟩
    refine s.limit (h i) (tend i x) (fun j => (h i j).size s.mem s.toFits zero_le_one (s.α.trans (by gcongr; exacts [zero_le_one.trans s.one, min_le_left ..]))
      (by convert (c i j x s.mem g).1 using 1; ext; simp [stretch_apply]) le_rfl) ?_
    have := mul_pos (s.loss_pos (2 * (n - 1))) (div_pos (p x.1) (pow_pos (one_pos.trans_le (one_le_bulk x)) κ))
    rw [mul_div_assoc]; linarith
  · obtain ⟨C, c⟩ := (eventually_all.2 fun i => co i (fun _ => m.nonneg) v.bdd M).exists
    exact ⟨Fintype.card (Finset (Idx n)) * C, fun S x Q s g => ⟨A x, fac s.mem, fun i =>
      (s.limit (h i) (tend i x) (by omega) fun j => (c i j x s.mem g).1).of_le (le_of_eq (by ring))⟩⟩
  · have a := Faint.limit (c := 1) (U := fun a : Unit × ℕ => partOp k (V a.2 - W f)) (w := fun _ x => u k x - partOp k (W f) x)
      (fun M => (first k M).imp fun _ l a => l a.2) (fun _ => (D k).hor (sub_mem (v.leaf _) (W_nice.leaf f))) p (by simp)
      fun _ x _ => by simpa using (lim k x).sub_const _
    exact (a.add (ex k) M).imp fun C l i S x Q δ s g => by simpa only [e₁ s.mem s.pos k (W f)] using l i S x Q δ s g
  · refine ((first k).add (w := fun _ x => part k (jet (w (W f)) x)) (fun M => (ex k M).imp fun _ l _ => l ()) M).imp fun C l j S x Q δ s g => ?_
    convert l j S x Q δ s g using 1
    simp only [map_sub, Forms.sub_apply]
    linear_combination (norm := abel) e₁ s.mem s.pos k (W f) - e₁ s.mem s.pos k (V j)
  · have a := key (c := fun a : ℕ × ℕ => scale a.1) k (fun _ => scale_pos _) (fun B z => under_cauchy m.nonneg (v.step B z)) (fun _ => sub_mem (v.leaf _) (v.leaf _))
      fun a b z => by simpa using sub_mem (v.graph (a.2 + a.1) b z) (v.graph a.1 b z)
    refine (a.limit (w := fun j x => u k x - partOp k (V j) x) (fun _ => (D k).hor (sub_mem (v.leaf _) (v.leaf _))) p scale_pos
      (fun j x _ => by simpa using ((lim k x).comp (tendsto_add_atTop_nat j)).sub_const _) M).imp fun C l j S x Q δ s g => ?_
    simpa only [Pi.sub_apply (ω - _), part_sub, e₁ s.mem s.pos k (V j), add_sub_cancel_right] using l j S x Q δ s g

end

end FormsAsCovers.Infinity.True.Single
