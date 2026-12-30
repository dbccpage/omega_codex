import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetSums.ShearsTaylor
import Gln.AbcConjecture.Foundations.Preliminaries.Filtrations.GradingInvariants

open Filter Matrix
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
open FiniteVariables Finset Topology PeriodBoundConeSystems
variable {p w : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} (𝒥 : Jets W w (1 / 8) (AbuttingWindows p)) {a b : ℝ}

theorem dist_singleJetSum_sq_le_of_prob_ne (j) {E E' : NameSampleSpace → ZMod (p ^ w)} {m : ℝ} (u : JetTheory.Unif E) (u' : JetTheory.Unif E') (h : pr (fun ω => E ω ≠ E' ω) ≤ m) :
    dist (z1 𝒥 a b j E) (z1 𝒥 a b j E') ^ 2 ≤ 16 * (2 * √m + m * w * Real.log p) := by
  have k := 𝒥.modulusOfContinuity E E' (cf p w a b fun _ => j) 1 u u' fun l => sum_jetCoeff_le_one _ _ l
  have f := H_le_fano (Vars.loc₂ u.1 u'.1 (· - ·)) 0
  simp only [sub_ne_zero, ZMod.card, Nat.cast_pow, Real.log_pow] at f
  have e := Vars.binEntropy_le (eventProb_nonneg fun ω => E ω ≠ E' ω) (eventProb_le_one _)
  have s := Real.sqrt_le_sqrt h
  have l := mul_le_mul_of_nonneg_right h (mul_nonneg w.cast_nonneg (Real.log_natCast_nonneg p))
  refine (pow_le_pow_left₀ dist_nonneg k 2).trans ?_
  rw [NNReal.coe_one, mul_one, mul_pow, Real.sq_sqrt (H_nonneg _)]
  linarith
theorem proj_depthJetSum {σ Γ : Type} [Fintype σ] (d) {E : σ → NameSampleSpace → ZMod (p ^ w)} (s : σ → Prop) {Z : NameSampleSpace → Γ} (u : JetTheory.Unif fun ω α => E α ω)
    (f : ∀ α, s α → FunOf (E α) Z) (i : Indep (fun ω (α : {α // ¬s α}) => E α.1 ω) Z) :
    prZ Z (zt 𝒥 a b d E) = zt 𝒥 a b (fun α => if s α then d α else 0) E := by
  have x : FixX W Z (zt 𝒥 a b (fun α => if s α then d α else 0) E) := by
    rw [depthJetSum_ite_eq_subtype 𝒥 u]
    exact (jetSum_fixed 𝒥 (E := fun α : {α // s α} => E α.1) (unif_inst (u.reindex Subtype.val_injective)) _).imp_right
      fun h => h.mono fun _ _ e => funext fun α => f _ α.2 _ _ e
  refine proj_eq_of_dist_le_on_wordClosure (jetSum_fixed 𝒥 u d).1 x.2 fun y k k' => ?_
  have u' := u.reindex (Subtype.val_injective (p := fun α => ¬s α))
  have e : zt 𝒥 a b d E = 𝒥.comb (fun α : {α // ¬s α} => E α.1) (cf p w a b fun α => d α.1) ⊞₂ _ :=
    (depthJetSum_eq_boxAdd_ite 𝒥 u s d).trans (congrArg (· ⊞₂ _) (by rw [← jetSum_eq_comb]; convert depthJetSum_ite_eq_subtype 𝒥 (a := a) (b := b) u (¬s ·) d))
  have := 𝒥.prod (fun α : {α // ¬s α} => E α.1) Z (cf p w a b fun α => d α.1) 0 _ y u' i x ⟨k, k'⟩
  rw [comb_zero 𝒥 (unif_inst u'), zero_box] at this
  rw [e, dist_comm, box_comm, dist_box_self, box_comm]
  exact (abs_le_of_sq_le_sq' (by rw [this]; exact le_add_of_nonneg_right (sq_nonneg _)) dist_nonneg).2
theorem inner_singleJetSum_pair_eq {Γ : Type} {j} {E : NameSampleSpace → ZMod (p ^ w)} {Z : NameSampleSpace → Γ} (u : JetTheory.Unif E) (i : Indep E Z) (hj : j ≤ w) (hb : 2 * b ≤ p) :
    ip (z1 𝒥 a b j E) (FZ W (pair E Z)) = j * om a b := by
  refine (𝒥.mass' E Z (cf p w a b fun _ => j) u i).trans ?_
  rw [← card_window_mul_log_eq_windowMass hb, show wd (1 / 8) = Real.log (34 / 31) by unfold JetTheory.wd; norm_num, card_filter, Nat.cast_sum, sum_mul, mul_sum, ← sum_coe_sort (AbuttingWindows p)]
  refine sum_congr rfl fun l _ => ?_
  rcases j with _ | j
  · simp [cf]
  rw [sum_eq_single_of_mem (⟨j, hj⟩ : Fin w) (mem_univ _) fun i _ n => by
    rw [cf, if_neg fun k => n (Fin.ext (Nat.succ_injective k.2.2))]; simp]
  by_cases k : a ≤ l.1 ∧ l.1 < b <;> simp [cf, k]
theorem inner_singleJetSum_mod_pow_eq {j} {E : NameSampleSpace → ZMod (p ^ w)} (u : JetTheory.Unif E) (hj : j ≤ w) (hb : 2 * b ≤ p) :
    ip (z1 𝒥 a b j E) (FZ W fun ω => (E ω).val % p ^ j) = j * om a b := by
  have e : p ^ w = p ^ (w - j) * p ^ j := by rw [← pow_add, Nat.sub_add_cancel hj]
  have i : Indep (fun ω => (E ω).val / p ^ j) fun ω => (E ω).val % p ^ j :=
    (unif_pair_iff.1 (unif_equiv u (((Vars.finEquivZMod _).symm.trans (finCongr e)).trans finProdFinEquiv.symm))).2.2.mono
      (fun _ _ e => congrArg Fin.val e) fun _ _ e => congrArg Fin.val e
  have c : FZ W (pair E fun _ => ()) = FZ W (pair (fun ω => (E ω).val % p ^ j) fun ω => (E ω).val / p ^ j) :=
    varFiltration_congr (fun ω ω' e => Prod.ext (ZMod.val_injective _ (by
      rw [← Nat.mod_add_div (E ω).val (p ^ j), ← Nat.mod_add_div (E ω').val (p ^ j)]
      exact congrArg (fun x : ℕ × ℕ => x.1 + p ^ j * x.2) e)) rfl) fun _ _ e => congrArg (fun x : ZMod (p ^ w) × Unit => (x.1.val % p ^ j, x.1.val / p ^ j)) e
  have x : Fix (fun ω => (E ω).val % p ^ j) (z1 𝒥 a b j E) := fun g k => (𝒥.equi _ _ g (unif_unit u)).trans
    (𝒥.modp _ _ _ (unif_unit (u.variableMap₃ g)) (unif_unit u) fun _ l n z ω => by
      have : (n : ℕ) + 1 = j := by by_contra q; exact z (if_neg fun h => q h.2.2)
      rw [this]
      simpa using map_dvd (Int.castRingHom (ZMod (p ^ w))) (Nat.ModEq.dvd (n := p ^ j) (congrFun k ω).symm))
  rw [← inner_singleJetSum_pair_eq 𝒥 u (Vars.indep_const u.1) hj hb, c]
  refine le_antisymm ?_ ?_
  · rw [(varFiltration_pair i.symm).1]
    exact (le_add_of_nonneg_right (𝒥.pos E _ _ _ u i.1 ⟨variableFil_mem_wordClosure i.1, fix_varFiltration i.1⟩)).trans (coneInner_box_superadditive _ _ _)
  · rw [coneInner_comm, coneInner_comm (z1 _ _ _ _ _), ← (variableFil_laws _ W).proj _ _ _ (funOf_refl _) i]
    exact (proj_cone (cone_fix _).1 (cone_fix _).2 _).2.2.1 _ x

theorem depthJetSum_laws : ZtLaws 𝒥 a b where
  flat _ u := ⟨_, comb_flat 𝒥 u, fun _ _ _ => ⟨_, rfl⟩, fun _ _ j α => ⟨_, z1_eq 𝒥 u j α⟩⟩
  split d _ u := depthJetSum_eq_finsetBoxSum 𝒥 u d
  fib f s d _ u h := (jetSum_eq_boxF_fibers 𝒥 u f s d h).trans (finsetBoxSum_congr₃ fun x _ => depthJetSum_ite_eq_subtype 𝒥 u (f · = x) d)
  sub e _ _ u := jetSum_comp_embedding 𝒥 u e
  win d _ _ u := depthJetSum_split_window 𝒥 u d
  gram d d' _ a' b' u h hb := by
    rw [gram_inner_depthJetSum_eq 𝒥 u, card_window_mul_log_eq_windowMass (by linarith [min_le_left b b']), sum_congr rfl fun α _ => if_pos (h α)]
  nrm_le d E u := ⟨norm_depthJetSum_sq_le 𝒥 u d, 𝒥.mean E _ u, jetSum_fixed 𝒥 u d, fun _ => dist_clip_le_of_subGaussian fun k => 𝒥.moment E _ k u⟩
  eqv _ E g u := 𝒥.equi E _ g u
  tri d _ o v c u hd h := depthJetSum_triangular_change 𝒥 u hd o v c fun α γ z => (h α γ z).imp_right (by
    rintro (k | ⟨k, l⟩ | k)
    exacts [by simp [Nat.sub_eq_zero_of_le k], ((pow_dvd_pow _ (by omega)).trans (pow_one _).dvd).trans k, (pow_dvd_pow _ (by omega)).trans k])
  hat j _ _ _ := dist_singleJetSum_sq_le_of_prob_ne 𝒥 j
  proj d _ s _ := proj_depthJetSum 𝒥 d s
  mass _ _ _ u i hj hb := ⟨inner_singleJetSum_pair_eq 𝒥 u i hj hb, inner_singleJetSum_mod_pow_eq 𝒥 u hj hb⟩
  jet G j s s' l u hj := by
    have U := fun s => (polyJetSum_eq_depthJetSum_taylor 𝒥 (a := a) (b := b) u w.zero_le s (.inl rfl)).1
    have e : ∀ s s', zj 𝒥 a b j G (s + s') = zj 𝒥 a b j (fun ω => tay (G ω) s') s := fun s s' => by simp only [zj, tay_add l]
    refine ⟨U s, e s s', fun k => ?_⟩
    rw [← sub_add_cancel s s', e]
    exact (polyJetSum_eq_depthJetSum_taylor 𝒥 (U s') hj _ (.inr fun v => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (k v).symm)).2
theorem depthJetSum_laws_all : JetSumStatement := ⟨fun _ _ => abs_sub_log_div_le_one, fun _ _ _ _ _ 𝒥 _ _ => depthJetSum_laws 𝒥⟩

theorem sc_sq {t : ℝ} (h : 0 ≤ t) : (sc t : ℝ) ^ 2 = t⁻¹ := by
  rw [sc, NNReal.coe_inv, inv_pow, ← NNReal.coe_pow, NNReal.sq_sqrt, Real.coe_toNNReal _ h]
theorem atomSumsOnJointHats_holds : AtomSumsOnJointHats := fun {A w} 𝒮 b q t σ _ d ⟨ht, C, hC⟩ => by
  refine ⟨⟨4 * ((∑ α, d α : ℕ) * |C|) + 1, ?_⟩, fun ε e => ?_⟩
  · filter_upwards [hC, ht.eventually_gt_atTop 0] with j ⟨h7, hq⟩ t0 a T E u
    have s := sc_sq t0.le
    have s0 : (0 : ℝ) < sc (t j) := lt_of_le_of_ne (sc _).2 fun e => by rw [← e] at s; simp [eq_comm, t0.ne'] at s
    obtain ⟨n, -, -, c⟩ := (depthJetSum_laws (𝒮 (q j) h7).1 (a := a) (b := T)).nrm_le d E u
    rw [zs, dif_pos h7]
    generalize zt (𝒮 (q j) h7).1 a T d E = x at *
    have n' : (sc (t j) * nrm x) ^ 2 ≤ (∑ α, d α : ℕ) * |C| := by
      rw [mul_pow, s, inv_mul_le_iff₀ t0, mul_left_comm]
      exact n.trans (mul_le_mul_of_nonneg_left (hq.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_abs_self C) t0.le)) (Nat.cast_nonneg _))
    refine ⟨by rw [nrm_smul]; nlinarith [sq_nonneg (2 * (sc (t j) * nrm x) - 1), sq_nonneg (sc (t j) * nrm x)], fun r => ?_⟩
    rcases eq_or_ne r 0 with rfl | r0
    · rw [NNReal.coe_zero, zero_mul]; positivity
    have s1 : sc (t j) ≠ 0 := by exact_mod_cast s0.ne'
    obtain ⟨r, rfl⟩ : ∃ r', r = sc (t j) * r' := ⟨r / sc (t j), (mul_div_cancel₀ _ s1).symm⟩
    have r1 : 0 < r := pos_iff_ne_zero.2 (right_ne_zero_of_mul r0)
    have := mul_le_mul_of_nonneg_left ((le_div_iff₀ (by exact_mod_cast r1)).1 (c r r1)) (sq_nonneg (sc (t j) : ℝ))
    rw [Fil.smul_clip s1, HCone.dist_smul, NNReal.coe_mul]
    nlinarith
  · obtain ⟨δ, δ0, hδ⟩ : ∃ δ > (0 : ℝ), Fintype.card σ * δ ≤ ε := ⟨ε / (Fintype.card σ + 1), by positivity, by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith⟩
    filter_upwards [hC, ht.eventually_ge_atTop 1, ht.eventually_ge_atTop ((64 + 32 * w * |C|) / δ ^ 2)] with j ⟨h7, hq⟩ t1 t2 a T E V ⟨u, h⟩
    have t0 := one_pos.trans_le t1
    rw [zs, dif_pos h7, depthJetSum_eq_finsetBoxSum _ u, smul_finsetBoxSum]
    refine (lipschitz_dist_finsetBoxSum_le _ _ _).trans ((sum_le_card_nsmul _ _ δ fun α _ => ?_).trans (by simpa using hδ))
    have ex : ∃ E : Unit → NameSampleSpace → ZMod ((q j).1 ^ w), Hat (t j) E fun _ => V α := ⟨fun _ => E α, unif_inst (unif_unit (u.one α)), fun _ => h α⟩
    rw [zh, dif_pos ex, zs, dif_pos h7, HCone.dist_smul]
    obtain ⟨u', h'⟩ := ex.choose_spec
    generalize ex.choose = F at *
    have k := dist_singleJetSum_sq_le_of_prob_ne (𝒮 (q j) h7).1 (a := a) (b := T) (d α) (@JetTheory.Unif.one _ _ _ _ (fun _ _ => propDecidable _) _ u' ()) (u.one α) ((parts_lemma121 _ _ _).trans
      (add_le_add (h' ()).2 ((prob_congr₂ fun _ => ne_comm).trans_le (h α).2)))
    refine (abs_le_of_sq_le_sq' ?_ δ0.le).2
    rw [mul_pow, sc_sq t0.le, inv_mul_le_iff₀ t0]
    refine k.trans (le_trans ?_ ((div_le_iff₀ (by positivity)).1 t2))
    have i0 : 0 ≤ (t j)⁻¹ := by positivity
    have i1 : (t j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ t1
    have i4 : (t j)⁻¹ ^ 4 ≤ (t j)⁻¹ := pow_le_of_le_one i0 i1 four_ne_zero
    have r : √((t j)⁻¹ ^ 4 + (t j)⁻¹ ^ 4) ≤ 2 := Real.sqrt_le_iff.2 ⟨zero_le_two, by linarith⟩
    have l : (t j)⁻¹ ^ 4 * Real.log (q j).1 ≤ |C| := (mul_le_mul_of_nonneg_right i4 (Real.log_natCast_nonneg _)).trans (by
      rw [inv_mul_le_iff₀ t0]; exact hq.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_abs_self C) t0.le))
    have := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) w)
    nlinarith

end JetModuleSystems.U
