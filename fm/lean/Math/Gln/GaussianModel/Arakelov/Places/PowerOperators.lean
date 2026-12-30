import Gln.GaussianModel.Arakelov.Places.ApproximatePowers

noncomputable section
namespace Arakelov.Places
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Sheaf Lin.Sub Filter Topology MeasureTheory GaussianVarieties Setting Ground RankTwoForms.Planes
open GaussianVarieties.Pascal (num height_map field_le galOf act_eq)
open Maass.Reduction.ValuationRanks.Valuations (pol pol_eq pol_comp pol_add pol_le_rk ord graph_inv)
open Maass.Remote (rkAt rkAt_eq ae_rkAt_zero)
open Maass.Adic (Scalars)
variable [Ground] {s : Option Nat.Primes} {v : L.Place} {u w : L.Map Unit Unit} {h a ε δ : ℝ} {ρ : Qbar} {ω : L.Place → ℝ} {T : Set Site}

theorem continuousWithinAt_rkAt {ι κ : Type} [Finite ι] [Finite κ] (v a) (f : Mat ι κ) (X : L.Sub ι) : ContinuousWithinAt (rkAt v · f X) (.Ici a) a :=
  continuousWithinAt_const.sub (continuousWithinAt_tailOf f X v a)

theorem pol_le_dist (v) (u w : L.Map Unit Unit) : pol (val v) u ≤ pol (val v) w + dist u.graph w.graph := by
  rw [pol_eq, pol_eq]; linarith [(abs_le.1 ((abs_rk_sub_le ..).trans ((dist_map_le .fst ..).trans ((val v).dist_le u.graph w.graph)))).1]

theorem dist_mul_le (u w u' w' : L.Map Unit Unit) : dist (u * w).graph (u' * w').graph ≤ dist u.graph u'.graph + dist w.graph w'.graph := by
  simp only [Lin.Map.mul_eq_comp, Lin.Map.graph_comp, relComp, relSymm]
  grw [dist_map_le, dist_inf_inf, dist_comap_le, dist_comap_le, dist_comap_le, add_comm]

def Poles (ω : L.Place → ℝ) (u : L.Map Unit Unit) : Prop :=
  ∀ w : L.Map Unit Unit, Indep u.graph w.graph → ∀ a > 0, ∀ᵐ v, pol (val v) (u * w) ≤ pol (val v) w + rkAt v a .snd w.graph + ω v / a

theorem exists_poles (c : IsNearBoundedHeight 0 h u.graph) : ∃ ω ≥ 0, Integrable ω ∧ ∫ v, ω v ≤ h ∧ Poles ω u := by
  obtain ⟨b, height⟩ := smallHeight_zero_iff.1 c
  let I := (sheaf u.graph).map .fst
  have full : sheafCorank I = 0 := by simp [sheafCorank, I, b]
  refine ⟨locLen I, locLen_nonneg I, integrable_locLen I, ?_, fun w ind a pos => ?_⟩
  · rw [integral_locLen, height_map _ (by rw [sat_sheaf b]; exact GaussianVarieties.Pascal.eq_zero_of_graph), height_sheaf b]; linarith [hiddenDegree_nonneg I]
  have key {R : L.Sub (Unit ⊕ Unit)} (r : Bdl R) (i : Indep u.graph R) :
      ∀ᵐ v, rk ((val v R).map .fst) ≤ rk ((val v (u.graph.relComp R)).map .fst) + rkAt v a .snd R + tail I v a := by
    obtain ⟨S, p, q⟩ := i
    filter_upwards [tail_inf_comap .snd (I := I) r ⟨S, Class.map _ (lies_sheaf p), lies_sheaf q⟩, ae_tail_zero (sheaf R ⊓ I.comap .snd)] with v law zero
    have le : (sheaf R ⊓ I.comap .snd).map .fst ≤ (sheaf (u.graph.relComp R)).map .fst := fun x m => by
      obtain ⟨y, m⟩ := mem_map_fst.1 m; obtain ⟨z, n⟩ := mem_map_fst.1 (rel_comap_snd.1 (rel_inf.1 m).2)
      refine mem_map_fst.2 ⟨z, rel_le_iff.1 (le_trans ?_ (GaussianVarieties.Integral.map_sheaf_le .fst (Class.relComp _ b r) fun _ m => ⟨_, m, rfl⟩)) _ _ (rel_relComp.2 ⟨y, (rel_inf.1 m).1, n⟩)⟩
      rw [sheaf_inf (Bdl.comap r) (Bdl.comap (Class.relSymm _ b)), sheaf_comap _ r, sheaf_comap _ (Class.relSymm _ b), relSymm, sheaf_comap _ b]; rfl
    replace le := (image v).mono le
    rw [image_map, image_map] at le
    have h₁ := rk_mono (le.trans (Lin.Sub.map_mono _ (image_le_val ..)))
    rw [sat_sheaf (Class.relComp _ b r)] at h₁
    have h₂ := (rk_le_rk_add_excess ..).trans (add_le_add h₁ (excess_map_le₃ .fst (val v R) _))
    rw [excess_of_ge₂ (((image v).mono inf_le_left).trans ((image_le_val ..).trans_eq (by rw [sat_sheaf r]))), Spec.rk_eq] at h₂
    have : ((Places.law ((sheaf R).map .snd) v).prod (Places.law I v)).real {e | e.1 < e.2} ≤ rkAt v a .snd R + tail I v a := by
      refine (measureReal_mono (s₂ := (Set.Ioi (.ofReal a))ᶜ ×ˢ .univ ∪ .univ ×ˢ .Ioi (.ofReal a)) (by clear * -; grind)).trans ((measureReal_union_le ..).trans_eq ?_)
      rw [measureReal_prod_prod, measureReal_prod_prod, measureReal_compl measurableSet_Ioi, rkAt_eq _ _ _ r]; simp [tail]
    simp only [share] at zero; linarith
  obtain ⟨R, bdl, lim⟩ := mem_closure_iff_seq_limit.1 (Degrees.dense w.graph)
  obtain ⟨S, S', c, -, d, p, q⟩ := ind.exists_countable
  obtain ⟨g, fix, off⟩ := Maass.exists_perm_off_family (α := Unit) (X := fun _ => w.graph) c (fun _ => On.compl q d) R
  replace lim := ((perm g).isometry.continuous.tendsto' _ _ (fix ())).comp lim
  filter_upwards [ae_all_iff.2 fun n => key ((subbundle_perm_iff g).2 (bdl n)) (On.indep_compl p (off n)), ae_integrableOn_tail I] with v le int
  have markov : tail I v a ≤ locLen I v / a := by
    simp only [full, sub_zero, locLen] at int ⊢
    exact (le_div_iff₀ pos).2 (((setIntegral_ge_of_const_le_real (s := .Ioc 0 a) measurableSet_Ioc (by simp) (fun _ m => antitone_tail I v m.2) (int.mono_set Set.Ioc_subset_Ioi_self)).trans
      (setIntegral_mono_set int (.of_forall (tail_nonneg _ _)) Set.Ioc_subset_Ioi_self.eventuallyLE)).trans_eq' (by simp [pos.le]))
  have := (isClosed_le (f := fun R : L.Sub (Unit ⊕ Unit) => rk ((val v R).map .fst)) (g := fun R => rk ((val v (u.graph.relComp R)).map .fst) + rkAt v a .snd R + tail I v a)
    (by fun_prop) (by unfold rkAt; fun_prop)).mem_of_tendsto lim (.of_forall le)
  rw [pol_eq, pol_eq, Lin.Map.mul_eq_comp, Lin.Map.graph_comp]; linarith [Set.mem_ofPred.1 this]

theorem Poles.mono {ω'} (p : Poles ω u) (l : ω ≤ ω') : Poles ω' u := fun w i a pos => (p w i a pos).mono fun v h => by grw [h, l v]

theorem Poles.r_le (p : Poles ω u) (pos : 0 < a) : ∀ᵐ v, ∀ o : Over s v, (powers o).r (-(2 * a)) u ≤ ω v / a / ord (spot s) v := by
  filter_upwards [ae_all_iff.2 fun q : ℚ => eventually_imp_distrib_left.2 (p (Scalars.val ((numbers s).toFun (2 * a)))
    (.symm ⟨∅, ((numbers s).toFun _).2, let ⟨_, _, o⟩ := exists_on u.graph; On.mono o (by simp)⟩) q)] with v h o
  obtain ⟨q, lo, hi⟩ := exists_rat_btwn (mul_lt_mul_of_pos_right (lt_two_mul_self pos) o)
  have q0 := (mul_pos pos o).trans lo
  have zero := (numbers s).order (s := 2 * a) o (div_pos q0 o).le
  rw [mul_div_cancel₀ _ o.ne', ite_eq_left ((div_lt_iff₀ o).2 hi)] at zero
  rw [← zero_sub, ← (powers o).r_smul, (powers o).r_at_zero, ← mul_one u, ← mul_smul_comm, scalar_smul, mul_one]
  refine (h q q0).trans ?_
  grw [zero, show pol (val v) (Scalars.val ((numbers s).toFun (2 * a))) = 0 from ((powers o).zero (by positivity)).pol_eq]
  have : 0 ≤ ω v / q := by
    linarith [h q q0, Maass.Reduction.ValuationRanks.Valuations.pol_nonneg (val v) (u * Scalars.val ((numbers s).toFun (2 * a))),
      show pol (val v) (Scalars.val ((numbers s).toFun (2 * a))) = 0 from ((powers o).zero (by positivity)).pol_eq]
  simpa [div_div] using div_le_div_of_nonneg_left (by simpa using (le_div_iff₀ q0).1 this) (mul_pos pos o) lo.le

theorem exists_marker (ρ) (m : δ ∈ Set.Icc 0 1) (pos : 0 < ε) (small : T.Countable) : ∃ y : L.Map Unit Unit, Kbar.HasMap y ∧ ∀ (M : Width τ) [M.Linear], 0 < M.scale →
    ∃ ω : L.Place → ℝ, (0 ≤ ω ∧ Integrable ω ∧ ∫ v, ω v ≤ ε) ∧ ∃ (𝔉 : Frame matrices M) (u : (L.Map Unit Unit)ˣ), 𝔉.sites ⊆ Tᶜ ∧ On Tᶜ u.1.graph ∧
      Poles (ω · * M.scale) u ∧ Poles (ω · * M.scale) u⁻¹.1 ∧ ∀ z, modulus z = M.scale → dist (u * reference 𝔉 (gal z ρ) δ * u⁻¹.1).graph ((act z).onMap y).graph ≤ ε := by
  obtain ⟨y, mem, h⟩ := exists_maps (cond · (ρ, δ) (0, 1 - δ)) one_pos (half_pos pos) (uncountable_compl small)
  have k a : Kbar.HasMap (y a) := field_le (mem a).1.field
  refine ⟨y true * (1 - y false), (k _).comp (.sub .one (k _)), fun M _ p => ?_⟩
  obtain ⟨𝔉, d⟩ := Frame.exists_fresh M matrices small
  obtain ⟨u, lies, cheap, near⟩ := h (Real.log M.scale) 𝔉 (by simp [Real.exp_log p]) d.subset_compl_left
  rw [Real.exp_log p] at cheap
  obtain ⟨ω, z, i, l, a⟩ := exists_poles cheap; obtain ⟨ω', z', i', l', a'⟩ := exists_poles (u := u⁻¹.1) (by rw [graph_inv]; exact cheap.comap _)
  refine ⟨fun v => (ω v + ω' v) / M.scale, ⟨fun v => div_nonneg (add_nonneg (z v) (z' v)) p.le, (i.add i').div_const _, by
    rw [integral_div, integral_add i i', div_le_iff₀ p]; linarith⟩, 𝔉, u, d.subset_compl_left, lies, a.mono fun v => by simpa [p.ne'] using z' v,
      a'.mono fun v => by simpa [p.ne'] using z v, fun z e => ?_⟩
  have moved a : GaussianVarieties.Pascal.translate matrices (Real.log M.scale) (galOf z) (y a).graph = ((act z).onMap (y a)).graph := by
    rw [PHom.graph_onMap _ (k a), ← e, modulus_apply, Real.log_exp]; exact (act_eq z (mem a).1.field).symm
  have a := near (galOf z) true _ (M.ratio_len m.1)
  have b := near (galOf z) false (fun i => M i - M.len δ i) <| (Tendsto.const_sub 1 (M.ratio_len m.1)).congr fun i => by
    rw [Nat.cast_sub ((M.len_mono m.2 i).trans (by simp [Width.len])), sub_div, div_self (M.cast_pos i).ne']
  simp only [moved, cond, _root_.map_zero] at a b
  have sub (x y : L.Map Unit Unit) : dist (1 - x).graph (1 - y).graph = dist x.graph y.graph := by rw [dist_comm, Lin.Map.dist_graph, Lin.Map.dist_graph, sub_sub_sub_cancel_left]
  convert (dist_mul_le ..).trans (add_le_add a ((sub ..).trans_le b)) using 3
  · simp [reference, gal_eq, mul_sub, sub_mul, mul_assoc]
  · simp [Lin.Map.mul_eq_comp, k, Class.HasMap.sub]
  ring

variable (s ρ T) in
structure Markers where
  δ : ℝ
  pos : 0 < δ
  y : ℕ → L.Map Unit Unit
  mem (n) : Kbar.HasMap (y n)
  late (M : Width τ) [M.Linear] : 0 < M.scale → ∀ᵐ v, ∀ o : Over s v, ∀ θ > 0, ∀ᶠ n in atTop,
    ∀ z, modulus z = M.scale → gal z ρ = ρ ∨ gal z ρ = ρ⁻¹ → Resembles o δ θ 10 M (gal z ρ) ((act z).onMap (y n))
  often (M : ℕ → Width τ) [∀ k, (M k).Linear] : (∀ k, 0 < (M k).scale) → ∀ᵐ v, ∀ o : Over s v, ∀ θ > 0, ∃ n, ∃ᶠ k in atTop,
    ∀ z, modulus z = (M k).scale → gal z ρ = ρ ∨ gal z ρ = ρ⁻¹ → Resembles o δ θ 10 (M k) (gal z ρ) ((act z).onMap (y n))
  away {w : L.Map Unit Unit} (t) : On T w.graph → ∀ᵐ v, Avoids v (spot none) → Avoids v (matrices.size ρ ⊔ 0) → ∀ θ > 0, ∀ᶠ n in atTop,
    ∀ z, modulus z = Real.exp t → gal z ρ = ρ → pol (val v) ((act z).onMap (y n) * (w * w)) ≤ θ + 2 * (pol (val v) w + rk ((val v w.graph).map .snd))

theorem ae_tendsto_zero {f : ℕ → L.Place → ENNReal} (m : ∀ n, AEMeasurable (f n)) (l : ∀ n, ∫⁻ v, f n v ≤ .ofReal (2⁻¹ ^ n)) : ∀ᵐ v, Tendsto (f · v) atTop (𝓝 0) :=
  (ae_lt_top' (.tsum m) (by
    rw [lintegral_tsum m]; exact ne_top_of_le_ne_top (summable_geometric_of_lt_one (by simp) two_inv_lt_one).tsum_ofReal_ne_top (ENNReal.tsum_le_tsum l))).mono
      fun _ h => ENNReal.tendsto_atTop_zero_of_tsum_ne_top h.ne

theorem nonempty_markers (s) (ne : ρ ≠ 0) (small : T.Countable) : Nonempty (Markers s ρ T) := by
  obtain ⟨δ, p, q, m⟩ := ((resembles_reference s ne).and ((resembles_reference s (inv_ne_zero ne)).and (Ioc_mem_nhdsGT (show (0 : ℝ) < 2⁻¹ by simp)))).exists
  choose y mem ω size 𝔉 u fresh lies poles poles' near using fun n : ℕ => exists_marker (ε := 2⁻¹ ^ n) ρ ⟨m.1.le, m.2.trans two_inv_lt_one.le⟩ (by positivity) small
  have half := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by simp) two_inv_lt_one
  have meas n (M : Width τ) [M.Linear] p := (size n M p).2.1.aemeasurable.ennreal_ofReal
  have mean n (M : Width τ) [M.Linear] p : ∫⁻ v, .ofReal (ω n M p v) ≤ .ofReal (2⁻¹ ^ n) := by
    obtain ⟨z, i, l⟩ := size n M p; grw [← ofReal_integral_eq_lintegral_ofReal i (.of_forall z), l]
  have lim (M : Width τ) [M.Linear] p : ∀ᵐ v, Tendsto (ω · M p v) atTop (𝓝 0) := (ae_tendsto_zero (meas · M p) (mean · M p)).mono fun v h =>
    ((ENNReal.tendsto_toReal (by simp)).comp h).congr fun n => ENNReal.toReal_ofReal ((size n M p).1 v)
  have key n (M : Width τ) [M.Linear] pos : ∀ᵐ v, ∀ (o : Over s v) θ, 2⁻¹ ^ n ≤ θ / 3 → ω n M pos v ≤ θ / 3 * ord (spot s) v →
      ∀ z, modulus z = M.scale → gal z ρ = ρ ∨ gal z ρ = ρ⁻¹ → Resembles o δ θ 10 M (gal z ρ) ((act z).onMap (y n)) := by
    filter_upwards [(poles n M pos).r_le (s := s) pos, (poles' n M pos).r_le (s := s) pos] with v a b o θ l l' z e k
    rw [← div_le_iff₀ o, ← mul_div_cancel_right₀ (ω n M pos v) pos.ne'] at l'
    replace a := (a o).trans l'; replace b := (b o).trans l'
    have R : Resembles o δ 0 6 M (gal z ρ) (reference (𝔉 n M pos) (gal z ρ) δ) := by obtain k | k := k <;> rw [k]; exacts [p o _ pos, q o _ pos]
    have d := (near n M pos z e).trans l
    generalize u n M pos = u, reference .. = r, (act z).onMap (y n) = y at a b R d
    have lip {x y : L.Map Unit Unit} (d : dist x.graph y.graph ≤ θ / 3) e : (powers o).r e x ≤ (powers o).r e y + θ / 3 := by
      rw [Lin.Map.dist_graph] at d; linarith [(powers o).r_le_add_rk e x y, rk_nonneg (x - y).range]
    refine ⟨fun e h => ?_, fun e h => ?_⟩
    · linarith [r_mul o (r_mul o a (R.le e h) le_rfl) b (show (e - 10) * M.scale ≤ _ by linarith), lip ((dist_comm ..).trans_le d) ((e - 10) * M.scale)]
    have := r_mul o (r_mul o b (lip d ((10 - e) * M.scale)) le_rfl) a (show (6 - e) * M.scale ≤ _ by linarith)
    simp only [mul_assoc, Units.inv_mul, mul_one, Units.inv_mul_cancel_left] at this; linarith [R.ge e h]
  refine ⟨δ, m.1, y, mem, fun M _ pos => ?_, fun M _ pos => ?_, fun {w} t lie => ?_⟩
  · filter_upwards [lim M pos, ae_all_iff.2 (key · M pos)] with v lim key o θ p
    filter_upwards [half.eventually_le_const (div_pos p three_pos), lim.eventually_le_const (mul_pos (div_pos p three_pos) o)] with n using key n o θ
  · filter_upwards [ae_tendsto_zero (f := fun n v => liminf (fun k => .ofReal (ω n (M k) (pos k) v)) atTop)
      (fun n => by simp only [liminf_eq_iSup_iInf_of_nat']; exact .iSup fun _ => .iInf fun _ => meas ..)
      fun n => (lintegral_liminf_le' fun _ => meas ..).trans (liminf_le_of_frequently_le' (.of_forall fun _ => mean ..)),
      ae_all_iff.2 fun n => ae_all_iff.2 fun k => key n _ (pos k)] with v lim key o θ p
    obtain ⟨n, a, b⟩ := ((half.eventually_le_const (div_pos p three_pos)).and (lim.eventually_lt_const (ENNReal.ofReal_pos.2 (mul_pos (div_pos p three_pos) o)))).exists
    exact ⟨n, (frequently_lt_of_liminf_lt (h := b)).mono fun k l => key n k o θ a (ENNReal.ofReal_lt_ofReal_iff'.1 l).1.le⟩
  obtain ⟨M, _, scale⟩ : ∃ (M : Width τ) (_ : M.Linear), M.scale = Real.exp t := ⟨_, inferInstance, (GaussianVarieties.Pascal.levels matrices).scale_width (Real.exp_pos t)⟩
  have pos : 0 < M.scale := scale ▸ Real.exp_pos t
  have ind n := (On.indep_compl lie (lies n M pos)).symm
  have ind' n : Indep (u n M pos)⁻¹.1.graph w.graph := graph_inv (u n M pos) ▸ .of_apart (Class.relSymm _ (ind n).apart)
  filter_upwards [lim M pos, ae_rkAt_zero .snd w.graph, ae_all_iff.2 fun n => ae_all_iff.2 fun k : ℕ =>
    (poles n M pos w (ind n) (1 / (k + 1)) (by positivity)).and (poles' n M pos w (ind' n) (1 / (k + 1)) (by positivity))] with v lim zero h a b θ p
  obtain ⟨k, l⟩ := ((((continuousWithinAt_rkAt v 0 .snd w.graph).tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun _ => Set.mem_Ici.2 (by positivity)⟩))).eventually_lt_const (lt_add_of_pos_right _ (div_pos p four_pos))).exists
  filter_upwards [(half.add (((lim.mul_const M.scale).div_const (1 / (k + 1))).const_mul 2)).eventually_lt_const (u := θ / 2) (by simpa)] with n l' z e fix
  obtain ⟨h₁, h₂⟩ := h n k
  obtain ⟨mor, A, -, adm, -, eq, -⟩ := exists_factors (𝔉 n M pos) ne m
  obtain ⟨_, value⟩ := ((a.smul (spot_nonneg _) _).add (b.smul le_sup_right _)).value mor
  have comm {x : L.Map Unit Unit} (i : Indep x.graph w.graph) : Commute x w := by
    convert GaussianVarieties.Pascal.commute_diag i.symm; ext; simp [GaussianVarieties.Pascal.diag_apply]
  have c := comm (On.indep_compl lie (eq.symm.subst (motive := (On Tᶜ).HasMap)
    (Class.HasMap.comp (On.mono (Frame.on_scalar _ (.pow ρ Width.Linear.short)) bot_le) (On.mono (Frame.on_act _ adm.adm) (fresh n M pos))))).symm
  have c' := comm (ind' n); have d := near n M pos z (e.trans scale.symm)
  rw [fix, dist_comm] at d; generalize u n M pos = u, reference .. = r, (act z).onMap (y n) = y at h₁ h₂ value c c' d
  have := (pol_le_dist v _ _).trans (add_le_add le_rfl ((dist_mul_le ..).trans (add_le_add d (dist_self (w * w).graph).le)))
  rw [show u.1 * r * u⁻¹.1 * (w * w) = ((u.1 * w).comp r).comp (u⁻¹.1 * w) by simp only [← Lin.Map.mul_eq_comp, mul_assoc, c'.left_comm, c.left_comm]] at this
  simp only [Function.comp_apply] at l; linarith [pol_comp (val v) ((u.1 * w).comp r) (u⁻¹.1 * w), pol_comp (val v) (u.1 * w) r, value.pol_eq]

end Arakelov.Places
