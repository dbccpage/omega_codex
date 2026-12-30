import Gln.GaussianModel.Arakelov.Places.QuadraticField
import Gln.GaussianModel.Arakelov.Places.Classification

noncomputable section
namespace Arakelov.Places
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Places Lin.Sub Filter Topology MeasureTheory GaussianVarieties Setting Ground
open Maass.Reduction.ValuationRanks.Valuations (pol pol_eq SameValues)
variable [Ground] {ι κ : Type} [Finite ι] [Finite κ] {v v' : L.Place} {X : L.Sub ι} {z : Z}

theorem Agree.same (h : Agree v v' (act z)) : SameValues v v' (act z) := fun _ _ _ _ x y => by
  obtain ⟨C, c, p, q⟩ := h x; obtain ⟨D, d, p', q'⟩ := h y
  rw [p, q, p', q']; simp only [← onConstants_apply]; exact ((onConstants v').exc_apply_apply c d).trans ((onConstants v).exc_apply_apply c d).symm

theorem ae_swap {P : L.Place → ℝ → Prop} (m : Measurable fun p : _ × _ => P p.1 p.2) (h : ∀ t, ∀ᵐ v, P v t) : ∀ᵐ v, ∀ᵐ t, P v t := by
  by_contra bad
  obtain ⟨S, sub, meas, ne, fin⟩ := semifinite (measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) (measurableSet_setOfPred.2 m.not) (measurableSet_singleton 0)).compl bad
  have := Fact.mk fin.lt_top
  exact ne (measure_eq_zero_iff_ae_notMem.2 (((ae_restrict_iff' meas).1 ((Measure.ae_ae_comm (μ := volume.restrict S) (ν := volume) (measurableSet_setOfPred.2 m)).2
    (.of_forall fun t => ae_restrict_of_ae (h t)))).mono fun v h k => sub k (h k)))

theorem continuous_act (x : Kbar X) : Continuous fun z => act z X :=
  (continuous_prod_of_continuous_lipschitzWith (fun p : Kbar.lin.Sub ι × ℝ => (flow p.2).toSitedFieldEmbedding p.1) 1 (fun Y => by exact (flow_spec (Kbar.incl_mem Y)).2.1)
    fun t => (flow t).toSitedFieldEmbedding.isometry.lipschitzWith).comp₂ (Kbar.toLin.continuous (fun z : Z => galExt.mem z.2⁻¹ x) ((galExt.continuous x).comp continuous_snd.inv))
      (continuous_toAdd.comp continuous_fst) |>.congr fun z => by simp [galExt.mem _ x, act_apply]

theorem ae_orbit (x : Kbar X) {P : L.Place → L.Sub ι → Prop} (h : ∀ z, ∀ᵐ v, P v (act z X)) : ∀ᵐ v, ∀ z, act z X ∈ closure {Y | P v Y} := by
  have : SigmaCompactSpace (Multiplicative ℝ) := inferInstanceAs (SigmaCompactSpace ℝ)
  obtain ⟨K, c, e⟩ := isSigmaCompact_range (continuous_act x)
  obtain ⟨S, sub, c, dense⟩ := (e ▸ TopologicalSpace.IsSeparable.iUnion fun n => (c n).isSeparable).exists_countable_dense_subset
  exact ((ae_ball_iff c).2 fun Y m => let ⟨z, e⟩ := sub m; e ▸ h z).mono fun v (k : ∀ Y ∈ S, P v Y) z => closure_mono k (dense ⟨z, rfl⟩)

theorem continuous_pol {y : L.Map Unit Unit} (m : Kbar.HasMap y) (g) (w : L.Map Unit Unit) :
    Continuous fun p : L.Place × ℝ => pol (val p.1) ((act (.ofAdd p.2, g)).onMap y * w) := by
  simp only [pol_eq, Lin.Map.mul_eq_comp, Lin.Map.graph_comp, PHom.graph_onMap _ m]
  exact continuous_const.sub <| (continuous_prod_of_continuous_lipschitzWith (fun p : L.Sub (Unit ⊕ Unit) × L.Place => rk ((val p.2 p.1).map .fst)) 1
    (fun _ => by dsimp only; fun_prop) fun v => .mk_one fun X Y => (abs_rk_sub_le ..).trans ((dist_map_le ..).trans ((val v).dist_le X Y))).comp₂
      (continuous_relComp ((continuous_act m).comp ((continuous_ofAdd.comp continuous_snd).prodMk continuous_const)) continuous_const) continuous_fst

theorem ae_separate (s) : ∀ᵐ v, Over s v → ∀ᵐ v', order (spot s) v' = 0 → order (spot none) v' = 0 → ∀ z, ¬Agree v v' (act z) := by
  obtain ⟨name, inj, -⟩ := Site.exists_new ℕ Set.countable_empty
  obtain ⟨ρ, E, big, l⟩ := exists_large s 14; obtain ⟨m⟩ := nonempty_markers s l.ne (Set.countable_range name)
  have θ := div_pos m.pos (show (0 : ℝ) < 9 by simp)
  have deep := ae_swap (P := fun v t => Over s v → 0 ≤ t → ∃ k, ∀ n ≥ k, ∀ g, m.δ - m.δ / 9 ≤
      pol (val v) ((act (.ofAdd t, g)).onMap (m.y n) * Maass.Adic.Scalars.val ((numbers s).toFun (-4))⁻¹))
    (.imp (measurableSet_setOfPred.1 ((isOpen_over s).preimage continuous_fst).measurableSet) <| .imp (by fun_prop) <| .exists fun _ => .forall fun n => .imp measurable_const <|
      measurableSet_setOfPred.1 (by simpa only [Set.ofPred_forall] using (isClosed_iInter fun g => isClosed_le continuous_const (continuous_pol (m.mem n) g _)).measurableSet)) fun t => by
      obtain ⟨M, _, scale⟩ := exists_width (Real.exp_pos t)
      filter_upwards [m.late M (scale ▸ Real.exp_pos t)] with v h o t0
      refine eventually_atTop.1 ((h o _ θ).mono fun n h g => sub_le_iff_le_add.2 (((h (.ofAdd t, g) scale.symm (by simp)).large l).2.trans (add_le_add ?_ le_rfl)))
      rw [← mul_one (Maass.Adic.Scalars.val _), ← scalar_smul, mul_smul_comm, mul_one]
      exact (powers o).r_mono (t := -4) _ (by rw [scale]; nlinarith [Real.one_le_exp t0])
  filter_upwards [deep, ae_measures s] with v deep h o
  obtain ⟨u, mem, lies, on'⟩ : ∃ u : (L.Map Unit Unit)ˣ, Kbar.HasMap u.1 ∧ (powers o).LiesIn u 1 2 ∧ On (.range name) u.1.graph := by
    obtain ⟨u, mem, lies⟩ := (h o).hasScale one_lt_two
    obtain ⟨S, c, on'⟩ := exists_on u.1.graph; obtain ⟨f, i⟩ := Set.countable_iff_exists_injOn.1 c; obtain ⟨g, e⟩ := Site.exists_extend c (inj.comp_injOn i)
    have eq := (perm g).map_graph (f := u.1)
    refine ⟨_, ?_, lies.copy g, ?_⟩
    exacts [eq.subst (motive := (Kbar ·)) (Kbar.perm_mem g mem),
      eq.subst (motive := (On _ ·)) (On.mono (On.image on' g) (Set.image_subset_iff.2 fun s m => ⟨_, (e s m).symm⟩))]
  let Flat (v : L.Place) (w : L.Map Unit Unit) (t : ℝ) := order (spot s) v = 0 → order (spot none) v = 0 → ∃ k, ∀ n ≥ k, ∀ g,
    pol (val v) ((act (.ofAdd t, g)).onMap (m.y n) * (w * w)) ≤ m.δ / 9 + 2 * (pol (val v) w + rk ((val v w.graph).map .snd))
  have flat {w : L.Map Unit Unit} (lies : On (.range name) w.graph) : ∀ᵐ v, ∀ᵐ t, Flat v w t := by
    have zero s : Measurable fun p : L.Place × ℝ => order (spot s) p.1 = 0 := measurableSet_setOfPred.1 ((measurable_order _).comp measurable_fst (measurableSet_singleton 0))
    have c : Continuous fun v => m.δ / 9 + 2 * (pol (val v) w + rk ((val v w.graph).map .snd)) := by simp only [pol_eq]; fun_prop
    refine ae_swap (.imp (zero _) <| .imp (zero _) <| .exists fun _ => .forall fun n => .imp measurable_const <| measurableSet_setOfPred.1
      (by simpa only [Set.ofPred_forall] using (isClosed_iInter fun g => isClosed_le (continuous_pol (m.mem n) g _) c.fst').measurableSet)) fun t => ?_
    filter_upwards [m.away t lies, ae_avoids] with v h avoid a b
    exact eventually_atTop.1 ((h (by simpa using avoid _ b 1) ((avoid s a E).mono l.le) _ θ).mono fun n h g => h _ rfl (by simp))
  filter_upwards [ae_orbit mem (P := fun v Y => ∃ w : L.Map Unit Unit, w.graph = Y ∧ ∀ᵐ t, Flat v w t) fun z =>
    (flat (((act z).graph_onMap mem).symm ▸ (act z).on mem on')).mono fun _ h => ⟨_, (act z).graph_onMap mem, h⟩] with v' flat a b z agree
  obtain ⟨_, ⟨w, rfl, flat⟩, near⟩ := Metric.mem_closure_iff.1 (flat z) _ θ
  obtain ⟨t, t0, deep, flat⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (s := .Ici (0 : ℝ)) (by simp)
    (ae_restrict_of_ae (deep.and ((measurePreserving_add_left volume z.1.toAdd).quasiMeasurePreserving.ae flat)))
  obtain ⟨n, deep, flat⟩ := ((eventually_atTop.2 (deep o t0)).and (eventually_atTop.2 (flat a b))).exists
  have hy := hasMap_act (time t) (m.mem n)
  replace deep := deep 1; replace flat := flat (z.2 * 1)
  rw [← mul_one (Maass.Adic.Scalars.val _), ← scalar_smul, mul_smul_comm, mul_one] at deep
  rw [show (.ofAdd (z.1.toAdd + t), z.2 * 1) = z * time t from rfl, ← onMap_act _ _ (m.mem n)] at flat
  generalize (act (time t)).onMap (m.y n) = y at hy deep flat
  have h₁ := r_mul o ((powers o).r_at_zero (y * (u * u).1)).le (lies.mul lies).2 (show -4 ≤ _ by norm_num)
  rw [Units.mul_inv_cancel_right] at h₁; replace h₁ := deep.trans h₁
  have h₂ : pol (val v') ((act z).onMap y * ((act z).onMap u.1 * (act z).onMap u.1)) = pol (val v) (y * (u * u).1) := by
    simpa only [PHom.onMap_comp _ hy (mem.comp mem), PHom.onMap_comp _ mem mem] using! agree.same.pol_eq (hy.comp (mem.comp mem))
  have zero := (powers o).hasValue_zero lies.1 one_pos
  have h₃ := (abs_le.1 ((abs_rk_sub_le ..).trans ((dist_map_le .snd ..).trans (((val v').dist_le ..).trans near.le)))).1
  rw [agree.same.rk_map _ mem, show val v u.1.graph = _ from zero, ← relImage_top, ← Lin.Map.image, Lin.Map.image_zero, rk_bot] at h₃
  rw [← PHom.graph_onMap _ mem] at near
  have h₄ := pol_le_dist v' w ((act z).onMap u.1)
  rw [agree.same.pol_eq mem, zero.pol_eq, dist_comm] at h₄
  linarith [(pol_le_dist v' ..).trans (add_le_add flat ((dist_mul_le ..).trans (add_le_add (dist_self _).le ((dist_mul_le ..).trans (add_le_add near.le near.le)))))]

theorem ae_periodic (s) : ∀ᵐ v, Over s v → periods v ≠ ⊥ := (ae_loses s).mono fun v h o free => by
  obtain ⟨y, m, δ, pos, h⟩ := h o
  have := frequently_iff_neBot.1 h
  obtain ⟨𝒰, le⟩ := Ultrafilter.exists_le (atBot ⊓ 𝓟 {t | δ ≤ pol (val v) ((act (time t)).onMap y)})
  obtain ⟨σ, lim⟩ := exists_generic free (le.trans inf_le_left)
  have := hasLim_flow (v := v) m
  have := (Maass.tendsto_rk_ultralimit 𝒰 fun t => (val v (flow t y.graph)).comap .inr).eventually_lt_const (u := δ) (by rw [Maass.ultralimit_comap, ← lim m, ← σ.map_comap _ m]; simpa)
  obtain ⟨t, a, b⟩ := (this.and (le_principal_iff.1 (le.trans inf_le_right))).exists
  exact a.not_ge (by simpa [pol, Maass.Reduction.ValuationRanks.Valuations.poles, PHom.graph_onMap _ m, act_apply, galExt.one_apply m] using b)

theorem likely_over {P : Nat.Primes → L.Place → Prop} (h : ∀ᵐ v, ∀ p : Nat.Primes, Over p v → P p v) : ∀ᶠ x in likely Θ.primes, P x.1 x.2 :=
  likely_of_ae (.of_forall fun p => (ae_withDensity_iff (measurable_order _).ennreal_ofReal).2 ((h.and ae_over).mono fun v h k =>
    h.1 p ((h.2 _).2 (by simpa [primes_eq] using! k))))

open QuaternionForms.Cone (Spot) in
theorem ae_periods : ∀ᵐ v, (∀ s : Spot, Over s v → periods v = s.periods) ∧ ((∀ s, order (spot s) v = 0) → periods v = ⊥) := by
  let Occupies (s s' : Spot) := ∃ᵐ v, Over s v ∧ periods v = s'.periods
  have self : ∀ᵐ v, ∀ s s' : Spot, Over s v → periods v = s'.periods → Occupies s s' := ae_all_iff.2 fun s => ae_all_iff.2 fun s' =>
    (em (Occupies s s')).elim (fun h => .of_forall fun _ _ _ => h) fun h => (not_frequently.1 h).mono fun _ h a b => (h ⟨a, b⟩).elim
  have alone {s s'} (h : Occupies s s') : ∀ᵐ v, order (spot s) v = 0 → order (spot none) v = 0 → periods v ≠ s'.periods := by
    obtain ⟨v, ⟨o, e⟩, h⟩ := (h.and_eventually (ae_separate s)).exists
    exact (h o).mono fun v' h a b k => (exists_agree (e.trans_ne (periods_ne _)) (k.trans e.symm)).elim (h a b)
  have unique {a b s} (h : Occupies a s) (k : Occupies b s) : a = b := by
    by_contra ne
    wlog fin : b ≠ none generalizing a b
    · exact this k h (Ne.symm ne) (by simp_all)
    have off {a} (ne : a ≠ b) : ∀ᵐ v, Over b v → order (spot a) v = 0 := by
      filter_upwards [order_inf (spot_nonneg a) (spot_nonneg b), order_smul (spot_nonneg a) le_rfl, ae_over] with v e z h o
      rw [spot_inf ne, ← zero_smul ℝ (spot a), z, zero_mul] at e; replace o := (h b).1 o; clear * - e o; grind
    exact k (by filter_upwards [alone h, off ne, off fin.symm] with v h a b ⟨o, e⟩ using h (a o) (b o) e)
  choose f occupies using fun s => show ∃ s', Occupies s s' by
    have : ∃ᵐ v, Over s v := fun h => (integral_nonpos_of_ae ((h.and ae_over).mono fun v h => not_lt.1 ((h.2 s).not.1 h.1))).not_gt
      (by rw [integral_order (spot_nonneg s)]; cases s <;> simp [spot, -Maass.AllFields.splitting_div, PrimeDivisors.divisorDegree_div])
    obtain ⟨v, o, h, ne⟩ := (this.and_eventually (self.and (ae_periodic s))).exists
    exact (exists_spot (ne o)).imp (h s · o)
  obtain ⟨g, inj, at'⟩ : ∃ g : Spot → Spot, g.Injective ∧ (∀ s, Occupies s (g s)) ∧ ∀ᶠ p : Nat.Primes in cofinite, g p = p := by
    classical
    have h s : Occupies s (if Occupies s s then s else f s) := by split; exacts [‹_›, occupies s]
    refine ⟨_, fun a b e => unique (h a) (Eq.subst (motive := Occupies b) e.symm (h b)), h, ?_⟩
    filter_upwards [exists_of_likely (GaussianVarieties.Pascal.eventually_period.and (likely_over (self.mono fun _ h p o => (h p · o)))),
      (Set.Subsingleton.finite (s := {p : Nat.Primes | Occupies p none}) fun _ a _ b => Option.some.inj (unique a b)).eventually_cofinite_notMem] with p ⟨v, m, h⟩ n
    replace m : Real.log p ∈ periods v := m
    obtain ⟨_ | q, e⟩ := exists_spot (v := v) fun e => (QuaternionForms.Cone.log_prime_pos p).ne' (e.le m)
    · exact (n (h _ e)).elim
    obtain rfl : q = p := by
      obtain ⟨k, e⟩ := AddSubgroup.mem_zmultiples_iff.1 (e.le m)
      rw [zsmul_eq_mul] at e
      lift k to ℕ using Int.cast_nonneg_iff.1 (nonneg_of_mul_nonneg_left ((QuaternionForms.Cone.log_prime_pos p).le.trans e.ge) (QuaternionForms.Cone.log_prime_pos q))
      rw [Int.cast_natCast, ← Real.log_pow] at e
      exact Subtype.ext (p.2.pow_eq_iff.1 (mod_cast Real.log_injOn_pos (by simp [q.2.pos]) (by simp [p.2.pos]) e)).1
    exact ite_eq_left (h _ e)
  have onto : g.Surjective := fun s => by
    have fin : {s | g s ≠ s}.Finite := Set.finite_option.2 at'.2
    by_cases h : g s = s; exact ⟨s, h⟩
    exact (((fin.injOn_iff_bijOn_of_mapsTo fun _ => inj.ne).1 inj.injOn).surjOn h).imp fun _ => And.right
  have main : ∀ᵐ v, ∀ s, Over s v → periods v = (g s).periods := by
    filter_upwards [self, ae_all_iff.2 ae_periodic] with v h ne s o
    obtain ⟨a, e⟩ := onto.exists.1 (exists_spot (ne s o))
    rwa [unique (h _ _ o e) (at'.1 a)]
  have fix {s} {p : Nat.Primes} (e : g s = p) : s = p := by_contra fun ne => by
    obtain ⟨v, ⟨o, k⟩, h⟩ := ((at'.1 s).and_eventually (ae_not_frobenius ne)).exists
    rw [e] at k
    obtain ⟨z, mod, fix⟩ := exists_fixes (k.ge (AddSubgroup.mem_zmultiples _))
    rw [Real.exp_log (mod_cast p.2.pos)] at mod
    exact h o z fix mod (isFrobenius (((likely_over (main.mono fun _ h p => h p)).and (tendsto_fst_likely.eventually at'.2)).mono fun x h => h.1.trans (by rw [h.2]; rfl)) k fix mod)
  have id : ∀ s, g s = s
    | none => Option.eq_none_iff_forall_ne_some.2 fun _ e => nomatch fix e
    | some p => let ⟨_, e⟩ := onto p; (congrArg g (fix e)).symm.trans e
  filter_upwards [main, ae_all_iff.2 fun s => alone (at'.1 s)] with v a b
  simp only [id] at a b
  exact ⟨a, fun z => by_contra fun ne => (exists_spot ne).elim fun s => b s (z _) (z _)⟩

end Arakelov.Places
