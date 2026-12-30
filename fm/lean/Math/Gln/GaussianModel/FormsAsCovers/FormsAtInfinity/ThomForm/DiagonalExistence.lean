import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.Diagonal

noncomputable section

namespace FormsAsCovers.Infinity.Thom

open Newton Finset Filter Topology
open Norm (Size by₁ Jet jet)
open Capelli (Mat leafForms Weights toForm HasCharacter NonResonant)

variable {n : ℕ} {x : Point n} {B : FormOperator n} {ht : Mat n → ℝ} {V : ℕ → Forms n}

theorem enough_geometric (b : B ∈ ops n) : ∀ᶠ N in enough n, ∀ {ht : Mat n → ℝ} {U : ℕ → Forms n}, (∀ g, 0 ≤ ht g) →
    (∀ B ∈ N, B ∈ under (fun j g => scale j * ht g) U) → ∀ x ∈ dom n, ∃ C, ∀ j, ‖B (U j) x‖ ≤ C * 2⁻¹ ^ j := by
  filter_upwards [enough_coeffs b 0] with N k ht U p u x hx
  obtain ⟨C, k⟩ := (k (fun j g => mul_nonneg (scale_pos j).le (p g)) u (size x)).exists
  obtain ⟨Q, o, q⟩ := ((eventually_ge_atTop 1).and (eventually_all.2 fun a => eventually_ge_atTop (∑ b, ‖coframe b a x‖))).exists
  refine ⟨Q ^ (4 * n) * C * ht x.1, fun j => ?_⟩
  replace k := (k j x hx le_rfl).1
  have := k.nonneg
  refine le_trans (b := Q ^ (4 * n) * _) ((pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) this)).2 fun s => ?_) (le_of_eq (by simp [scale]; ring))
  have l : #s ≤ 4 * n := s.card_le_univ.trans (by simp; omega)
  grw [coeff_le hx q s (k ⟨_, Nat.lt_succ_of_le l⟩)]; gcongr

theorem under_cauchy (p : ∀ g, 0 ≤ ht g) (h : B ∈ under (fun j g => scale j * ht g) fun j => V (j + 1) - V j) :
    B ∈ under (fun (a : ℕ × ℕ) g => scale a.1 * ht g) fun a => V (a.2 + a.1) - V a.1 := fun M => by
  obtain ⟨C, q, l⟩ := ((eventually_ge_atTop 0).and (under_eventually (fun j g => mul_nonneg (scale_pos j).le (p g)) h M)).exists
  refine ⟨2 * C, fun ⟨i, j⟩ x hx s => le_trans (b := 2 * C * ((scale i - scale (j + i)) * ht x.1)) ?_ (by dsimp only; gcongr; exacts [p _, sub_le_self _ (scale_pos _).le])⟩
  induction j with
  | zero => simp
  | succ j k =>
    have := norm_add_le_of_le (l (j + i) x hx s) k
    simp only [map_sub, Forms.sub_apply, Pi.sub_apply, sub_add_sub_cancel, Nat.add_right_comm j 1, ← scale_succ (j + i)] at this ⊢
    linarith

def contractionYAt (e : Bool) (x : Point n) : ExteriorFockSpace (Idx n) →L[ℂ] ExteriorFockSpace (Idx n) :=
  ∑ a, tw e (Sum.elim (0 : Fin n → Coef n) (timesG dualP) a x) • contract (idx e a)

theorem iY_apply_eq_iYAt (e) (U : Forms n) : iY e U x = contractionYAt e x (U x) := by simp [iY, contractionYAt, contractOp_apply]

theorem dyCovector_contractionYAt_anticomm (hx : x ∈ dom n) (e e' w) : by₁ (dyCovector e x) (contractionYAt e' x w) + contractionYAt e' x (by₁ (dyCovector e x) w) = if e' = e then w else 0 := by
  have s : Smooth fun _ : Point n => w := fun _ _ => contDiffAt_const
  have := congrArg (· (Forms.of _ s) x) (ac_dY_iY (n := n) e e')
  split_ifs at this ⊢ <;> simpa [ac, dY_eq_dyCovector, iY_apply_eq_iYAt, Forms.of_apply hx] using this

theorem Plain.limit {S Q w c} {d : ℕ} (f : Plain S x Q) (h : ∀ j, IsHorizontalForm d (V j)) (t : Tendsto (V · x) atTop (𝓝 w)) (g : d ≤ 4 * n)
    (l : ∀ j, Coeffs x (V j x) c) : Size S d w (Fintype.card (Finset (Idx n)) * (Q ^ d * c * Q ^ d)) := by
  obtain ⟨i, ne, size⟩ := f.frame
  have r (s : Finset (Idx n)) : Size S #s (Norm.subst (Norm.lower x i) (Pi.single s 1)) (Q ^ #s) := by
    induction s using Finset.induction_on with
    | empty => simpa [Norm.single_empty] using Size.prod (S := S) 1 [] rfl nofun
    | insert a s m ih =>
      rw [card_insert_of_notMem m, Norm.single_insert m, map_smul, Norm.subst_wedge]
      refine ((ih.mul (size a)).smul _).of_le ?_
      rcases mul_self_eq_one_iff.1 (ExteriorFockSpace.sortSign_sq a (insert a s)) with e | e <;> simp [e, pow_succ']
  have := f.one; have := (l 0).nonneg
  rw [← Norm.subst_lower (w := w) ne fun e => tendsto_nhds_unique (((Norm.radial x e).continuous_of_finiteDimensional.tendsto w).comp t)
    (by simp [Function.comp_def, (h _).radial]), pi_eq_sum_univ' w, map_sum]
  refine .sum fun s => ?_
  rw [map_smul]
  rcases eq_or_ne #s d with rfl | e
  · exact ((r s).smul _).of_le (by grw [le_of_tendsto' (t.apply_nhds s).norm fun j => coeff_le f.mem f.inv s (l j ⟨_, Nat.lt_succ_of_le g⟩)])
  · rw [show w s = 0 from tendsto_nhds_unique (t.apply_nhds s) (by simp [(h _).1 x s e]), zero_smul]; exact Size.zero.of_le (by positivity)

theorem exists_diagonal (two : 2 ≤ n) (N κ : ℕ) : ∃ k, ∀ {ht : Mat n → ℝ} {μ f}, IsModerate N ht → (∀ g, 0 < ht g) → HasCharacter μ f →
    BoundedBy ht f → (∀ e, NonResonant (μ e) k) → ∃ T ≥ 1, ∃ ω, IsDiagonal ht κ f T ω := by
  have : NeZero n := ⟨by omega⟩
  have D := isDifferentialOfDegree_partOp (n := n)
  let J : Fin 3 → FormOperator n := ![iY true * d₁, iY false * d₂, iY false * (iY true * (d₁ * d₂))]
  have j (i) : J i ∈ ops n := by
    fin_cases i; exacts [mul_mem (iY_mem_ops _) d₁_mem, mul_mem (iY_mem_ops _) d₂_mem, mul_mem (iY_mem_ops _) (mul_mem (iY_mem_ops _) IsDifferentialOfDegree.both.mem)]
  have shift (k) : Tendsto (fun N => {B | B * partOp k ∈ N}) (enough n) (enough n) :=
    tendsto_iInf.2 fun B => tendsto_principal.2 (enough_mem (mul_mem B.2 (D k).mem))
  obtain ⟨O, k, ⟨faint, geo, co⟩, o, h⟩ := exists_fibrewise two N
    ((eventually_all.2 fun k => (shift k).eventually (enough_faint (d := 2 * (n - 1) + partDeg k) n κ (by omega))).and
      ((eventually_all.2 fun k => enough_geometric (D k).mem).and (eventually_all.2 fun i => enough_coeffs (j i) κ)))
  refine ⟨k, fun {ht μ f} m p ch b res => ?_⟩
  obtain ⟨V, v⟩ := h m ch b res
  obtain ⟨T, T0, ex⟩ := excess_faint (κ := κ) two m b
  have lim (k x) : ∃ u, Tendsto (fun j => partOp k (V j) x) atTop (𝓝 u) := by
    by_cases hx : x ∈ dom n
    · obtain ⟨C, l⟩ := geo k m.nonneg v.step x hx
      exact cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric 2⁻¹ C (by norm_num) fun j => by simpa [dist_eq_norm'] using l j)
    · exact ⟨0, by simp [Forms.apply_of_notMem _ hx]⟩
  choose u lim using lim
  let w (U : Forms n) := stable (T + 1) (excess T U (toForm f))
  let ω (x) : Jet n := (u 0 x + stable (T + 1) (normal T 0 (toForm f)) x, u 1 x, u 2 x, u 3 x)
  have e₁ {x} (hx : x ∈ dom n) (z : 0 < rho x) (k U) : part k ((ω - tubeJet (2 * T + 5) f) x) = u k x - partOp k U x + part k (jet (w U) x) := by
    obtain ⟨M, l⟩ := exists_scale (T + 1) z
    have a : part k (ω x) = u k x + partOp k (normal T 0 (toForm f) M) x := by
      fin_cases k
      · exact congrArg (u 0 x + ·) (Stable.near (fun _ _ g _ => normal_stable T0 _ _ g) hx l).eq_of_nhds
      all_goals simp [part, ω, partOp, normal, d₂_d₁_apply]
    rw [Pi.sub_apply, part_sub, a, part_jet hx ((excess_stable T0 U f).near hx l), tubeJet,
      part_jet (U := mul (cut (2 * T + 5)) (thomAt M (toForm f))) hx (eventually_of_mem ((isOpen_far (scale M)).mem_nhds
        ⟨hx, show scale M < rho x by nlinarith [scale_pos M]⟩) fun y m => by simp [Theta_eq m.1 m.2, thomAt_toForm, mul_smul])]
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
  refine ⟨2 * T + 5, by linarith, ω, fun M => ?_, fun M => ?_, fun k M => ?_, (w <| V ·), fun j => excess_regular T0 (v.leaf j) (v.fixed j), fun k M => ?_, fun k M => ?_⟩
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

end FormsAsCovers.Infinity.Thom
