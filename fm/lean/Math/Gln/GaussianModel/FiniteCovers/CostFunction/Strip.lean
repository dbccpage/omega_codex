import Gln.GaussianModel.FiniteCovers.CostFunction.Statement
import Gln.GaussianModel.FiniteCovers.CostFunction.FlagApproximation
import Gln.GaussianModel.FiniteCovers.CostFunction.BaseFibreExchange.Defs
import Gln.GaussianModel.FiniteCovers.Cells.Energy

noncomputable section
namespace FiniteCoverTheory.Cost.Target
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives MeasureTheory Set FiniteCoverTheory.Probes

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} [Linear Z] {P : Plane L Z} (T : Target P) {ℓ η R : ℝ}

theorem four_le_width : (4 : ℝ) ≤ T.w := by exact_mod_cast T.le_w

theorem unit_profile (ℓ : ℝ) : IsOpenProfile (strip 1 0 ℓ : Z → ℝ) := Cells.isOpenProfile_strip zero_le_one _ _

theorem unit_mass (l : ℓ ∈ Ioc 0 (1 / 2)) : mass (strip 1 0 ℓ : Z → ℝ) = ℓ := by rw [Cells.mass_strip (by linarith [l.1])]; ring

theorem ht_unit : ∃ C ≥ 0, ∀ ℓ ∈ Ioc (0 : ℝ) (1 / 2), Bdl (P.K T.w (strip 1 0 ℓ)) ∧ ht (P.K T.w (strip 1 0 ℓ)) ≤ C := by
  obtain ⟨C, p, h⟩ := T.noDiffusion.strip_le
  have n ℓ := comass_nonneg (unit_profile (Z := Z) ℓ).profile
  refine ⟨comass (strip 1 0 1 : Z → ℝ) + 2 * C, by linarith [n 1], fun ℓ l => ?_⟩
  have e := h 1 1 0 ℓ 1 one_pos ⟨l.1, by linarith [l.2]⟩ le_rfl (by simp) (by simp)
  simp only [one_mul, one_pow, mul_one, Real.exp_zero] at e
  have := l.1
  obtain ⟨f, e⟩ := P.fin_of_energy_le (x := 2 * C) (by positivity) <| e.trans <| ENNReal.ofReal_le_ofReal <| by
    grw [Real.log_le_self (by positivity)]; exact le_of_eq (by field_simp)
  have w := T.four_le_width
  have k := P.ht_K (w := T.w) (by have := T.le_w; omega) f (by rw [unit_mass l]; linarith [l.2])
  have c := comass_mono (unit_profile (Z := Z) ℓ).profile (unit_profile 1).profile
    (indicator_le_indicator_of_subset (preimage_mono (Ioo_subset_Ioo_right (by linarith [l.2]))) fun _ => zero_le_one)
  rw [unit_mass l] at k
  exact ⟨P.isBundle_K _ f, le_of_mul_le_mul_left (k.trans_le (by nlinarith [n ℓ])) (by linarith)⟩

def OnCoset (c η ℓ : ℝ) (y : Z → L.SubspaceFlag) (u : Z) : Prop := ∃ Y F y', CellIn P.IsSubspaceOfW F ∧ CellIn (fun X => P.Rat X ∧ P.IsSubspaceOfW X) y' ∧
  (∀ z t, P.c.tr u (y' z t) = y (z * u) t) ∧ T.FunctionalBoundedBy c Y ∧ ‖Y‖ ≤ c ∧ d2 Y (T.B.cells F) ≤ η ∧ ∀ z ∈ T.H, Z.pos z ∈ Ioo 0 ℓ → d2 (F z) (y' z) ≤ η

theorem exists_half : ∃ C > 0, ∀ ⦃c η ℓ : ℝ⦄ ⦃y u⦄, 1 ≤ c → η ∈ Ioc 0 1 → ℓ ∈ Ioc 0 (1 / 2) → CellIn P.IsSubspaceOfW y → Z.pos u = 0 → T.OnCoset c η ℓ y u →
    ∃ e, ∃ v ≤ 3 * η, Integrates e v ∧ ∀ t, ∃ X, Bdl X ∧ ht X ≤ C * (c / η) ^ 2 ∧
      dist (cellwise (P.K T.w) ({z | z * u⁻¹ ∈ T.H}.indicator (strip 1 0 ℓ)) (y · t)) X ≤ e t := by
  obtain ⟨C, p, h⟩ := T.exists_near_flag_height_le
  obtain ⟨D, q, k⟩ := T.ht_unit
  refine ⟨2 * C + D, by positivity, fun c η ℓ y u one n l cy pu ⟨Y, F, y', cF, cy', tr, ch, norm, near, le⟩ => ?_⟩
  obtain ⟨Y', d, g⟩ := h c c Y ch norm one η n
  let V := (T.H : Set Z) ∩ Z.pos ⁻¹' Ioo 0 ℓ
  have o : IsOpen V := T.H.isOpen.inter (isOpen_Ioo.preimage Z.continuous_pos)
  have f := T.B.fibred.restrict o
  have eq : V.indicator T.B.ψ = V.indicator 1 := indicator_congr fun z m => targetProfileOn_eq_one m.1 ⟨m.2.1.le, m.2.2.le.trans l.2⟩
  have ker : T.B.cell V = T.B.K ⊔ P.K T.w (strip 1 0 ℓ) := by
    rw [Plane.Band.cell, Plane.Band.K, B_w, show T.B.ψ = targetProfileOn T.H from rfl, ← P.K_inf (w := T.w) (by have := T.le_w; omega) (isOpenProfile_targetProfileOn _).profile (unit_profile ℓ).profile]
    · refine congrArg (P.K T.w) (funext fun z => ?_)
      by_cases m : Z.pos z ∈ Ioo 0 ℓ
      · have : strip 1 0 ℓ z = 1 := indicator_of_mem (by simpa using m) _
        rw [Pi.inf_apply, this, inf_of_le_left (targetProfileOn_le_one ..)]
        exact indicator_apply_eq_self.2 fun n => indicator_of_notMem (fun a => n ⟨a, m⟩) _
      · have : strip 1 0 ℓ z = 0 := indicator_of_notMem (by simpa using m) _
        rw [Pi.inf_apply, this, inf_of_le_right (targetProfileOn_nonneg ..)]; exact indicator_of_notMem (fun a => m a.2) _
    · refine (mass_mono ((isOpenProfile_targetProfileOn _).sup (unit_profile ℓ)).profile (Cells.isOpenProfile_strip zero_le_one _ _).profile
        (sup_le (targetProfileOn_le_slab _) ?_)).trans (by rw [Cells.mass_strip (by norm_num)]; linarith [T.four_le_width])
      exact indicator_le_indicator_of_subset (preimage_mono (Ioo_subset_Ioo (by norm_num) (by linarith [l.2]))) fun _ => zero_le_one
  have val {K : L.Sub Unit} (X X' : Jets K) : dist X.1 X'.1 ≤ dist X X' := by
    rw [← Jets.corank_mul_dist]; exact mul_le_of_le_one_left dist_nonneg (by simp [cork])
  have cw := cy'.mono fun _ => And.right
  refine ⟨_, _, ?_, (integrates_dist (cellFlag (P.K T.B.w) (V.indicator T.B.ψ) F) (cellFlag _ _ y')).add (integrates_dist (T.B.cells F) Y'), fun t => ?_⟩
  · have a := (dist_le_d2 _ _).trans <| (mul_le_of_le_one_left (d2_nonneg ..) (Real.sqrt_le_one.2 (Jets.rk_le_one _))).trans <|
      f.d2_cellFlag_le cF cw n.1.le (.of_forall fun z ne => have m := mem_of_indicator_ne_zero ne; le z m.1 m.2)
    have b := dist_le_d2 Y (T.B.cells F)
    rw [T.B.rk_top, Real.sqrt_one] at b
    linarith [dist_triangle_left (T.B.cells F) Y' Y]
  have r := P.Rat.sup (g t).1 (P.rat_K T.w (strip 1 0 ℓ))
  obtain ⟨b, e⟩ := P.c.bundle_translate_and_height r (Bdl.sup (g t).2.1 (k ℓ l).1) u
  refine ⟨_, b, ?_, ?_⟩
  · rw [e, Flow.exp, pu, Real.exp_zero, one_mul, add_mul]
    refine (ht_sup_le (g t).2.1 (k ℓ l).1).trans (add_le_add ((g t).2.2.trans ?_) ((k ℓ l).2.trans ?_))
    · grw [abs_of_nonneg (by positivity), show c + c ^ 2 ≤ 2 * c ^ 2 by nlinarith]; exact le_of_eq (by ring)
    · exact le_mul_of_one_le_right q (one_le_pow₀ ((one_le_div n.1).2 (n.2.trans one)))
  obtain ⟨r', e⟩ := tr_cellwise P (w := T.w) f.profile ((mass_mono f.profile.profile T.B.profile.profile (indicator_le_self' fun z _ => T.B.profile.nonneg z)).trans_lt
    T.B.lt) u (cy'.stepwise.comp (· t)) (fun z => (cy'.isIn z t).1) (cw.isIn · t) (cy.isIn · t) (tr · t)
  have : {z | z * u⁻¹ ∈ T.H}.indicator (strip 1 0 ℓ) = Z.shift u (V.indicator T.B.ψ) := by
    classical rw [eq]; ext z; simp [Flow.shift, constIndicatorProfile, indicator_apply, V, pu, ite_and]
  rw [this, ← e, (P.c.tr u).dist_eq r' r]
  refine (dist_triangle_left _ _ (cellFlag (P.K T.B.w) (V.indicator T.B.ψ) F t).1).trans (add_le_add ((val ..).trans' ?_) ((val ..).trans' ?_))
  · rw [f.val_cellFlag cw]; rfl
  · rw [f.val_cellFlag cF, T.B.fibred.val_cellFlag cF, T.B.fibred.cellwise_restrict (cF.stepwise.comp (· t)) (cF.isIn · t) o]
    rw [show (Y' t).1 ⊔ P.K T.w (strip 1 0 ℓ) = (Y' t).1 ⊔ T.B.cell V by rw [ker, ← sup_assoc, sup_of_le_left (Y' t).ge]]
    exact (dist_sup_sup _ (T.B.cell V) (Y' t).1 (T.B.cell V)).trans_eq (by rw [dist_self (T.B.cell V), add_zero])

theorem near_unit : ∃ C : ℕ, ∀ ε ∈ Ioc (0 : ℝ) (1 / 2), ∀ ℓ ∈ Icc ε (1 / 2), ∀ c ≥ 1, ∀ y, CellIn P.IsSubspaceOfW y → (∀ z, ‖y z‖ ≤ ε⁻¹) →
    (∀ u, Z.pos u = 0 → T.OnCoset c (ε ^ C) ℓ y u) → NearBoundedHeightFlag (c ^ 2 * ε⁻¹ ^ (3 * C)) ε (P.onStrip T.w 1 0 ℓ y) := by
  classical
  obtain ⟨C, p, half⟩ := T.exists_half
  obtain ⟨D, q, hK⟩ := T.ht_unit
  obtain ⟨k, big⟩ := pow_unbounded_of_one_lt (4 * C + D + 48 * T.w) one_lt_two
  refine ⟨k + 26, fun ε ⟨e₀, e₁⟩ ℓ l c one y cy norm h => ?_⟩
  obtain ⟨Q, rfl⟩ := inv_surjective ε
  rw [inv_pos] at e₀; rw [one_div, inv_le_inv₀ e₀ two_pos] at e₁; rw [inv_inv] at norm ⊢
  have Q₁ : 1 ≤ Q := by linarith
  replace big := big.le.trans (pow_le_pow_left₀ zero_le_two e₁ k)
  have w := T.four_le_width
  have l' : ℓ ∈ Ioc 0 (1 / 2) := ⟨(inv_pos.2 e₀).trans_le l.1, l.2⟩
  have f := P.fibred (w := T.w) (unit_profile ℓ) (by rw [unit_mass l']; linarith [l.2])
  obtain ⟨u, pu, xor⟩ : ∃ u, Z.pos u = 0 ∧ ∀ z, z * u⁻¹ ∈ T.H ↔ z ∉ T.H := by
    obtain ⟨a, h⟩ := Subgroup.index_eq_two_iff.1 T.index
    have m : Z.real (-Z.pos a) ∈ T.H := by_contra fun n => by simpa using (T.real _).symm.trans (T.zero n)
    refine ⟨(a * Z.real (-Z.pos a))⁻¹, by simp, fun z => ?_⟩
    rw [inv_inv, ← mul_assoc, mul_mem_cancel_right m]; exact xor_iff_iff_not.1 (h z)
  have H u pu := half one ⟨by positivity, pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ Q₁)⟩ l' cy pu (h u pu)
  obtain ⟨e, v, lv, i, H₁⟩ := H 1 (by simp)
  obtain ⟨e', v', lv', i', H₂⟩ := H u pu
  choose X b hX dX using H₁
  choose X' b' hX' dX' using H₂
  have part : IsPartition (strip 1 0 ℓ) Finset.univ fun b : Bool => {z | z * (bif b then 1 else u)⁻¹ ∈ T.H} :=
    ⟨fun _ => T.H.isOpen.preimage (by fun_prop), by rintro (_ | _) - (_ | _) - <;> simp [Function.onFun, disjoint_left, xor],
      .of_forall fun z _ => by simp [xor, em']⟩
  obtain ⟨N, N₁, N₂⟩ : ∃ N : ℕ, 3 * Q ^ 4 ≤ N ∧ (N : ℝ) ≤ Q ^ 6 := ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans <| by
    have : 4 ≤ Q ^ 2 := by nlinarith
    nlinarith [one_le_pow₀ (n := 4) Q₁]⟩
  have N₀ : (0 : ℝ) < N := N₁.trans_lt' (by positivity)
  have n t : 0 ≤ e t + e' t := add_nonneg (dist_nonneg.trans (dX t)) (dist_nonneg.trans (dX' t))
  obtain ⟨z, d, s, card, -, eq⟩ := exists_near_steps (f.rk_jets_top (by rw [unit_mass l']; exact l'.1)) (P.onStrip T.w 1 0 ℓ y) (fun t => jet _ (X t ⊓ X' t))
    (Nat.cast_pos.1 N₀) (ε := 6 * Q⁻¹ ^ (k + 26) * N) (η := 6 * Q⁻¹ ^ (k + 26) * N / (Q⁻¹ / T.w)) n (i.add i').1.integrableOn
    ((setIntegral_le_integral (i.add i').1 (.of_forall n)).trans (by rw [(i.add i').2, mul_div_cancel_right₀ _ N₀.ne']; linarith)) fun t _ le => by
      rw [Jets.dist_def, f.jetCorank_eq_mass_div₂, unit_mass l', f.cellFlag_apply cy, val_jet, val_jet]
      refine div_le_div₀ (by positivity) ((dist_sup_sup ..).trans ?_) (by positivity) (by gcongr; exact l.1)
      rw [dist_self, add_zero, f.cellwise_eq_inf (cy.stepwise.comp (· t)) (cy.isIn · t) part, Fintype.univ_bool, Finset.inf_insert, Finset.inf_singleton]
      exact (dist_inf_inf ..).trans ((add_le_add (dX t) (dX' t)).trans le)
  refine ⟨z, d.trans ((add_le_add ?_ ?_).trans_eq (add_halves _)), fun t => ?_⟩
  · have := f.d2_cellFlag_le cy (.const (f.lat.zero)) e₀.le (.of_forall fun z _ => by simpa using norm z)
    rw [f.cellFlag_const, GaussianFoundations.Flag.map_zero, d2_zero] at this
    grw [Plane.onStrip, pow_le_pow_left₀ (by rw [← d2_zero]; exact d2_nonneg ..) this 2, ← N₁]; field_simp; nlinarith
  · calc _ = 48 * T.w * N ^ 4 * Q / Q ^ (k + 26) / 2 := by rw [inv_pow]; field_simp; norm_num
      _ ≤ Q ^ k * (Q ^ 6) ^ 4 * Q / Q ^ (k + 26) / 2 := by gcongr; linarith
      _ = _ := by field_simp; ring
  rw [eq]; split_ifs
  · exact ⟨Bdl.top, by rw [Jets.val_top, Degrees.ht_top]; positivity⟩
  have (s : Finset ℝ) : let Y := (s.sup fun t => jet (P.K T.w (strip 1 0 ℓ)) (X t ⊓ X' t)).1
      Bdl Y ∧ ht Y ≤ s.card * (2 * (C * (c / Q⁻¹ ^ (k + 26)) ^ 2)) + D := by
    induction s using Finset.induction with
    | empty => simpa using hK ℓ l'
    | insert t s m ih =>
      simp only [Finset.sup_insert, Jets.val_sup, val_jet, sup_assoc, sup_of_le_right (Jets.ge _), Finset.card_insert_of_notMem m]
      have B := Bdl.inf (b t) (b' t)
      exact ⟨Bdl.sup B ih.1, (ht_sup_le B ih.1).trans
        (by push_cast; linarith [ht_inf_le (b t) (b' t), hX t, hX' t, ih.2])⟩
  refine ⟨(this _).1, (this _).2.trans ?_⟩
  grw [Finset.card_filter_le, card]; push_cast
  have m : 1 ≤ c ^ 2 * Q ^ (2 * (k + 26) + 12) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one) (one_le_pow₀ Q₁)
  calc _ ≤ 2 * (Q ^ 6) ^ 2 * (2 * (C * (c / Q⁻¹ ^ (k + 26)) ^ 2)) + D * (c ^ 2 * Q ^ (2 * (k + 26) + 12)) := by gcongr; exact le_mul_of_one_le_right q m
    _ = c ^ 2 * ((4 * C + D) * Q ^ (2 * (k + 26) + 12)) := by rw [inv_pow, div_inv_eq_mul]; ring
    _ ≤ _ := by grw [show 4 * C + D ≤ Q ^ k by linarith, ← pow_add]; gcongr; omega

end FiniteCoverTheory.Cost.Target
