import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Parts.Part07
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.LowConeLaws
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.ChoiceOfPlaces
import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.PrimeSets.RankDropPrimes
import Gln.AbcConjecture.Foundations.JetTheory.Lifts.RationalFiltrations


open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
open PP PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open NumberField
theorem wt_le {L : Type} [Field L] [NumberField L] (Q : Finset (Plc L)) (𝒬 : Finset Nat.Primes) {f : Nat.Primes → ℝ} (h : ∀ q, 0 ≤ f q) :
    ∑ v ∈ Q, v.wt * (if v.p ∈ 𝒬 then f v.p else 0) ≤ ∑ q ∈ 𝒬, Real.log q.1 * f q := by
  simp only [mul_ite, mul_zero]
  rw [← Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to (g := Plc.p) (t := 𝒬) fun v a => (Finset.mem_filter.1 a).2]
  refine Finset.sum_le_sum fun q _ => ?_
  rw [Finset.sum_congr rfl fun v a => by rw [(Finset.mem_filter.1 a).2], ← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (h q)
  have q0 : (0 : ℝ) < q.1 := Nat.cast_pos.2 q.2.pos
  have k := MumfordTateTateForms.N.drop (.of fun _ _ : Unit => (q.1 : 𝓞 L)) (fun _ => Real.log q.1) 0 (fun _ => Real.log_natCast_nonneg _) (fun _ => le_rfl)
    (fun _ _ σ => by simp [Real.exp_log q0]) (((Q.filter (·.p ∈ 𝒬)).filter (·.p = q)).image Plc.I)
    (by simp only [Finset.mem_image]; rintro _ ⟨v, -, rfl⟩; exact v.max)
  rw [Finset.sum_image Plc.inj.injOn] at k
  refine (Finset.sum_congr rfl fun v a => ?_).le.trans (k.trans (by simp))
  have a : Ideal.Quotient.mk v.I q.1 = 0 := Ideal.Quotient.eq_zero_iff_mem.2 ((Finset.mem_filter.1 a).2 ▸ v.mem)
  have : Nontrivial (𝓞 L ⧸ v.I) := inferInstanceAs (Nontrivial v.k)
  rw [MumfordTateTateForms.N.rkI, rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (by simpa using q.2.ne_zero)),
    show Matrix.map (.of fun _ _ : Unit => (q.1 : 𝓞 L)) (Ideal.Quotient.mk v.I) = 0 from Matrix.ext fun _ _ => a, rank_zero]
  simp [Plc.wt, Plc.k]

variable {A : Arith} {dg : Degree A} {w : ℕ} {b : Base} {F : Fld} {ι : ExponentialSizeIndexSets b}
theorem par_lo (W : BoundedHeightWordSystem dg b F) {H : ℕ → ℝ} (h : Bud b H) {z} (t : Tight (fun _ => A.toLeveledPartitionPartyModel) (ι := ι) z)
    (l : ∀ᶠ j in (b.U : Filter ℕ), ∀ a c, A.Word ((z j a).step c) ∧ -dg.deg ((z j a).step c) ≤ H j) : W.S.par z ∈ W.K H ι := fun a => by
  obtain ⟨T, ⟨C, H', Fl⟩, -⟩ := head.2.2.2 A dg
  obtain ⟨c, hc⟩ := (GK.eventually_size_bound_atTop W.small ι).exists
  refine (W.L.U ι).lim_step (W.L.ui t) a ▸ WF.biInf_mem ((W.g H ι).top _) fun s => ValLat.subset_cl _ ⟨_, 1 + C * (2 * c), rfl, ?_⟩
  refine (hc.and l).mono fun j ⟨u, l⟩ => (GK.low W h).2 ?_
  have w' : A.Word (HarderNarasimhan.directSumSub fun a => (z j a).step s : A.M.Sub _) := by
    rw [subobjectDirectSum_eq_pi_map (W := A.toLeveledPartitionPartyModel)]; exact Arith.word_map _ (Arith.word_pi fun a => (l a s).1)
  have e : W.L.e (((W.L.dsV ι j).fil (FamT.toFil _ (z j))).step s) = _ := (W.L.lattice_directSum_eq _).trans (GK.directSum_eq_extension fun a => (z j a).step s)
  rw [e]
  refine ⟨Arith.word_pi fun _ => w', ?_⟩
  have u := GK.heightBound_mono u le_rfl (GK.H_le h j).1
  have h1 := (Fl _).upper _ _ _ u.small w'
  have h2 := mul_le_mul_of_nonneg_left u.errorTerm_le_two_mul (zero_le_one.trans H'.one_le)
  have h3 := Finset.sum_le_sum (s := Finset.univ) fun a _ => (l a s).2
  rw [Finset.sum_neg_distrib, ← T.deg_dsum _ fun a => (l a s).1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (card (B (F.L j))))
  have h5 : (card (ι.ι j × B (F.L j)) : ℝ) = card (ι.ι j) * card (B (F.L j)) := by rw [card_prod, Nat.cast_mul]
  rw [h5] at h2 ⊢
  linarith

theorem sc_sq {t : ℝ} (h : 0 ≤ t) : (sc t : ℝ) ^ 2 = t⁻¹ := by
  rw [sc, NNReal.coe_inv, inv_pow, ← NNReal.coe_pow, NNReal.sq_sqrt, Real.coe_toNNReal _ h]
theorem dist_reduction_clip (q) (y : A.M.F) (r) : dist (A.reduceFiltration q y) ((A.reduceFiltration q y).clip r) = dist y (y.clip r) := Fil.dist_clip_eq_of_law_eq₂ (Fil.law_mapVal _ _ _ _) r
def gV (t : ℝ) (β : ℕ) (V : NameSampleSpace → ℤ) : Ren := if h : Adm t β V then h.conj.choose else 1
theorem prob_renaming_coord_ne_le {t β V} (h : Adm t β V) : pr (fun ω => variableMap₂ (gV t β V) (iv (coord β 0)) ω ≠ V ω) ≤ t⁻¹ ^ 5 := by
  rw [gV, dif_pos h]; exact h.conj.choose_spec
abbrev yy (t : ℕ → ℝ) (β : ℕ → ℕ) (y : ℕ → A.M.F) (j : ℕ) (V : NameSampleSpace → ℤ) : A.M.F := sc (t j) • gV (t j) (β j) V • y j
def TightnessHypotheses (b : Base) (𝒮 : PrimeJetSystems A w) (𝒬 : ℕ → Finset Nat.Primes) (t a T : ℕ → ℝ) (n : ℕ) (β : ℕ → ℕ) (y : ℕ → A.M.F) : Prop := Tendsto t b.U atTop ∧
  ∃ C : ℝ, ∀ᶠ j in (b.U : Filter ℕ), (𝒬 j).Nonempty ∧ (∀ q ∈ 𝒬 j, Real.log q.1 ≤ C * t j ∧ t j ^ 5 ≤ q.1 ∧ q.1 ^ (w + 1) ≤ β j) ∧
    ReadsInMean 𝒮 (𝒬 j) (a j) (T j) n (iv (coord (β j) 0)) (t j / Real.log (t j)) (y j)
variable {𝒮 : PrimeJetSystems A w} {𝒬 : ℕ → Finset Nat.Primes} {t a T : ℕ → ℝ} {n : ℕ} {β : ℕ → ℕ} {y : ℕ → A.M.F}
theorem TightnessHypotheses.core (hZ : AtomSumsOnJointHats) (h : TightnessHypotheses b 𝒮 𝒬 t a T n β y) : ∃ f : ℕ → Nat.Primes → ℝ, (∀ j q, 0 ≤ f j q) ∧
    (∀ᶠ j in (b.U : Filter ℕ), ∑ q ∈ 𝒬 j, f j q ≤ (Real.log (t j))⁻¹ * (𝒬 j).card) ∧
    ∀ q : ℕ → Nat.Primes, (∀ᶠ j in (b.U : Filter ℕ), q j ∈ 𝒬 j) → Tendsto (fun j => f j (q j)) b.U (𝓝 0) → ∀ ε > 0,
      (∃ r, ∀ᶠ j in (b.U : Filter ℕ), ∀ g : Ren, dist (sc (t j) • g • y j) ((sc (t j) • g • y j).clip r) ≤ ε) ∧
      ∀ᶠ j in (b.U : Filter ℕ), ∀ g V, Loc V → pr (fun ω => variableMap₂ g (iv (coord (β j) 0)) ω ≠ V ω) ≤ 2 * (t j)⁻¹ ^ 5 →
        dist (A.reduceFiltration (q j) (sc (t j) • g • y j)) (zh 𝒮 (q j) (t j) (a j) (T j) n V) ≤ ε := by
  obtain ⟨top, C, h⟩ := h
  obtain ⟨f, hf⟩ := (h.mono fun _ a => a.2.2).choice
  have t3 := top.eventually_ge_atTop 3
  refine ⟨fun j q => |f j q / t j|, fun _ _ => abs_nonneg _, ?_, fun q hq lim ε ε0 => ?_⟩
  · filter_upwards [hf, t3] with j hf t3
    have : 0 < t j := by linarith
    rw [Finset.sum_congr rfl fun q _ => abs_of_nonneg (div_nonneg (hf.1 q) this.le), ← Finset.sum_div, div_le_iff₀ this]
    exact hf.2.1.trans_eq (by ring)
  have q7 : ∀ᶠ j in (b.U : Filter ℕ), 7 ≤ (q j).1 := by
    filter_upwards [h, hq, t3] with j h hq t3
    exact_mod_cast (show (7 : ℝ) ≤ _ from le_trans (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) t3 5)) (h.2.1 _ hq).2.1)
  obtain ⟨⟨D, z₁⟩, z₂⟩ := hZ 𝒮 b q t Unit (fun _ => n) ⟨top, C, by filter_upwards [q7, h, hq] with j a h hq using ⟨a, (h.2.1 _ hq).1⟩⟩
  have key : ∀ᶠ j in (b.U : Filter ℕ), ∀ g : Ren, ∃ E, JetTheory.Unif E ∧ pr (fun ω => E ω ≠ JetTheory.rs _ (variableMap₂ g (iv (coord (β j) 0))) ω) ≤ (t j)⁻¹ ^ 5 ∧
      dist (A.reduceFiltration (q j) (sc (t j) • g • y j)) (zs 𝒮 (q j) (t j) (a j) (T j) (fun _ : Unit => n) fun _ => E) ≤ ε / 4 := by
    filter_upwards [h, hq, t3, hf, q7, lim.eventually_le_const (show 0 < (ε / 4) ^ 2 by positivity)] with j h hq t3 hf q7 l g
    obtain ⟨-, h₂, h₃⟩ := h.2.1 _ hq
    have q0 : 0 < (q j).1 := (q j).2.pos
    have m : (q j).1 ^ w ≤ β j := (Nat.pow_le_pow_right q0 w.le_succ).trans h₃
    have b2 : 2 ≤ β j := le_trans (by omega) ((Nat.le_self_pow w.succ_ne_zero _).trans h₃)
    have : NeZero (β j) := ⟨by omega⟩
    have u := Vars.unif_coord_one b2 0
    obtain ⟨E, uE, -, e⟩ := Vars.exists_res m u (Vars.indep_const u.1)
    have e : pr (fun ω => E ω ≠ JetTheory.rs _ (iv (coord (β j) 0)) ω) ≤ ((q j).1 : ℝ)⁻¹ := by
      refine (le_trans (le_of_eq (by simp [JetTheory.rs, iv])) e).trans ?_
      rw [div_le_iff₀ (by positivity), le_inv_mul_iff₀ (by positivity)]
      exact_mod_cast pow_succ' (q j).1 w ▸ h₃
    refine ⟨_, uE.variableMap₃ g, ((parts_lemma122 g uE.1 ((loc_iv _ _).comp fun x : ℤ => (x : ZMod _))).trans_le e).trans ?_, ?_⟩
    · rw [inv_pow]; exact inv_anti₀ (by positivity) h₂
    have v : zt (𝒮 _ q7).1 (a j) (T j) (fun _ : Unit => n) (fun _ => variableMap₂ g E) = g • z1 (𝒮 _ q7).1 (a j) (T j) n E :=
      ((𝒮 _ q7).1.equi (fun _ : Unit => E) _ g (uE.comp (balanced_equiv (Equiv.funUnique Unit _).symm))).symm
    rw [zs, dif_pos q7, v, show A.reduceFiltration _ (_ • _) = _ from Fil.mapVal_smul _ _ _ _ _, HCone.dist_smul]
    refine (abs_le_of_sq_le_sq' (le_trans ?_ ((le_abs_self _).trans l)) (by positivity)).2
    rw [mul_pow, sc_sq (by linarith), div_eq_inv_mul (f _ _)]
    refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (hf.2.2 _ hq q7 E uE e)) (by positivity)
    rw [← _root_.dist_smul g (A.reduceFiltration _ _), ← reduction_smul]; rfl
  have U : ∀ {m} [NeZero m] {i} {E : NameSampleSpace → ZMod m}, JetTheory.Unif E → @JetTheory.Unif _ i fun ω (_ : Unit) => E ω :=
    fun u => u.comp (balanced_equiv (Equiv.funUnique Unit _).symm)
  refine ⟨⟨(2 * (|D| + 1) / ε).toNNReal, ?_⟩, ?_⟩
  · filter_upwards [key, z₁] with j key z g
    obtain ⟨E, u, -, d⟩ := key g
    have z := (z (a j) (T j) (fun _ => E) (U u)).2 (2 * (|D| + 1) / ε).toNNReal
    rw [← dist_reduction_clip (q j)]
    refine (dist_triangle4 _ _ (Fil.clip _ _) _).trans (le_trans (add_le_add_three d ?_
      ((((Fil.lipschitzWith_one_clip _).dist_le_mul _ _).trans_eq (by rw [NNReal.coe_one, one_mul, dist_comm])).trans d)) (show ε / 4 + ε / 2 + ε / 4 ≤ _ by linarith))
    rw [Real.coe_toNNReal _ (by positivity), div_mul_eq_mul_div, div_le_iff₀ ε0] at z
    refine le_of_mul_le_mul_left (z.trans ?_) (by positivity)
    nlinarith [le_abs_self D]
  · filter_upwards [key, z₂ _ (half_pos ε0), t3] with j key z t3 g V l p
    obtain ⟨E, u, e, d⟩ := key g
    have z := z (a j) (T j) (fun _ => E) (fun _ => V) ⟨U u, fun _ => ⟨l, (parts_lemma121 _ _ _).trans ((add_le_add e
      ((Vars.prob_mono₄ fun ω => mt fun e => congrArg _ e).trans p)).trans (by
        have : 3 * (t j)⁻¹ ≤ 1 := by rw [mul_inv_le_iff₀ (by linarith)]; linarith
        nlinarith [mul_le_mul_of_nonneg_right this (show 0 ≤ (t j)⁻¹ ^ 4 by positivity)]))⟩⟩
    rw [show ∀ x : Unit → _, finsetBoxSum Finset.univ x = x () from fun x => by simp [finsetBoxSum]] at z
    linarith [dist_triangle_right (A.reduceFiltration (q j) (sc (t j) • g • y j)) (zh 𝒮 (q j) (t j) (a j) (T j) n V) (zs 𝒮 (q j) (t j) (a j) (T j) (fun _ : Unit => n) fun _ => E)]
theorem pick (top : Tendsto t b.U atTop) (ne : ∀ᶠ j in (b.U : Filter ℕ), (𝒬 j).Nonempty) {f : ℕ → Nat.Primes → ℝ} (f0 : ∀ j q, 0 ≤ f j q) {c : ℝ}
    (h : ∀ᶠ j in (b.U : Filter ℕ), ∑ q ∈ 𝒬 j, f j q ≤ c * (Real.log (t j))⁻¹ * (𝒬 j).card) :
    ∃ q : ℕ → Nat.Primes, (∀ᶠ j in (b.U : Filter ℕ), q j ∈ 𝒬 j) ∧ Tendsto (fun j => f j (q j)) b.U (𝓝 0) := by
  obtain ⟨q, k⟩ := ((ne.and h).mono fun j a => Finset.exists_le_of_sum_le (g := fun _ => c * (Real.log (t j))⁻¹) a.1
    (a.2.trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]))).choice
  exact ⟨q, k.mono fun _ a => a.1, squeeze_zero' (.of_forall fun _ => f0 _ _) (k.mono fun _ a => a.2)
    (by simpa using (Real.tendsto_log_atTop.comp top).inv_tendsto_atTop.const_mul c)⟩
theorem TightnessHypotheses.tight (hZ : AtomSumsOnJointHats) (h : TightnessHypotheses b 𝒮 𝒬 t a T n β y) (V : IndexedVariables ι) : Tight (fun _ => A.toLeveledPartitionPartyModel) fun j x => yy t β y j (V j x) := fun ε e => by
  obtain ⟨f, f0, s, k⟩ := h.core hZ
  obtain ⟨q, a, l⟩ := pick h.1 (h.2.choose_spec.mono fun _ a => a.1) f0 (c := 1) (by simpa using s)
  exact (k q a l ε e).1.imp fun _ k => k.mono fun _ k _ => k _
theorem TightnessHypotheses.shows (hZ : AtomSumsOnJointHats) (h : TightnessHypotheses b 𝒮 𝒬 t a T n β y) (W : GlobalLocalConeSystem A b F) {H : ℕ → ℝ}
    (l : ∀ᶠ j in (b.U : Filter ℕ), (𝒬 j).card * t j ≤ H j * Real.log (t j)) : Shows W 𝒮 (mo b F H 𝒬) t a T n β (yy t β y) := by
  obtain ⟨f, f0, s, k⟩ := h.core hZ
  obtain ⟨top, C, hC⟩ := id h
  have L : Light b H fun j (v : Plc (F.L j)) => if v.p ∈ 𝒬 j then f j v.p else 0 := ⟨fun j v => ite_nonneg (f0 _ _) le_rfl, |C|, by
    filter_upwards [l, s, hC, top.eventually_gt_atTop 1] with j l s hC t1 Q
    have := Real.log_pos t1
    have t0 : 0 ≤ t j := by linarith
    refine (wt_le Q _ (f0 j)).trans ((Finset.sum_le_sum fun q a => mul_le_mul_of_nonneg_right ((hC.2.1 q a).1.trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) t0)) (f0 j q)).trans ?_)
    rw [← Finset.mul_sum, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left s t0).trans ?_) (abs_nonneg _)
    rw [mul_left_comm, inv_mul_le_iff₀ this]; linarith⟩
  refine eventually_inf_principal.2 (mem_of_superset (show _ ∈ Most b F H from .basic ⟨_, L, rfl⟩) fun v lim hv ι V hV => ?_)
  have k := k (fun j => (v j).p) hv (Tendsto.congr' (hv.mono fun j a => if_pos a) lim)
  have d : ∀ ε > 0, ∀ᶠ j in (b.U : Filter ℕ), ∀ x, dist (A.reduceFiltration (v j).p (yy t β y j (V j x))) (zh 𝒮 (v j).p (t j) (a j) (T j) n (V j x)) ≤ ε := fun ε e => by
    filter_upwards [(k ε e).2, hV, top.eventually_ge_atTop 0] with j k a t0 x
    exact k _ _ (a x).1 ((prob_renaming_coord_ne_le (a x)).trans (le_mul_of_one_le_left (by positivity) one_le_two))
  have t₁ : Tight (fun j => A.res (v j).p) fun j x => A.reduceFiltration (v j).p (yy t β y j (V j x)) := fun ε e => (h.tight hZ V ε e).imp fun r k =>
    k.mono fun j k x => (dist_reduction_clip _ _ r).trans_le (k x)
  have t₂ : Tight (fun j => A.res (v j).p) fun j x => zh 𝒮 (v j).p (t j) (a j) (T j) n (V j x) := fun ε e =>
    (t₁ (ε / 3) (by positivity)).imp fun r k => (k.and (d (ε / 3) (by positivity))).mono fun j k x => (dist_triangle4 _ _ _ _).trans
      ((add_le_add_three ((dist_comm _ _).trans_le (k.2 x)) (k.1 x) ((((Fil.lipschitzWith_one_clip _).dist_le_mul _ _).trans_eq (one_mul _)).trans (k.2 x))).trans_eq (by ring))
  rw [W.red_par _ _ _ (h.tight hZ V), ← dist_le_zero]
  refine le_of_forall_pos_le_add fun ε e => (abs_le_of_sq_le_sq' (le_of_tendsto ((W.Z v).par_dist _ _ t₁ t₂) ((d ε e).mono fun j k => ?_)) (by positivity)).2
  rw [div_le_iff₀ (ι.pos j), zero_add]
  exact (Finset.sum_le_sum fun x _ => pow_le_pow_left₀ dist_nonneg (k x) 2).trans_eq (by simp [mul_comm])

end JetModuleSystems.U
