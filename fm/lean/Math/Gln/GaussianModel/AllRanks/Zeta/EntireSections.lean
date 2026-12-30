import Gln.GaussianModel.AllRanks.Zeta.EulerProduct.ZetaOperator
import Gln.GaussianModel.AllRanks.Zeta.IntertwiningTranspose
import Gln.GaussianModel.AllRanks.Zeta.SectionPairing
import Gln.GaussianModel.AllRanks.Zeta.RowBump

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Grand.Jacquet

open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Topology Grand.Cusp
open Filter hiding join
open MeasureTheory hiding integral
open Grand.Edge (Mat rationalMatrix IsRapid IsBruhat hat power norm_power continuous_power)
open Real (exp)
open scoped ENNReal Classical
open Grand.Edge (join block parabolic face)
open RamanujanBound.Cusp.Volume (corner)
open Grand.Zeta (moment Fast)
open scoped Pointwise
open Module (finrank)

variable {n o : ℕ} {E : Type} [Field E] [NumberField E] {ι : Type} {ν : Measure (GA (n + 1) E)} {G Φ : Mat n (n + 1) E → ℂ} {F F' : ι → Mat n (n + 1) E → ℂ} {f : GA n E → ℂ} {s z : ℂ}
  {S : Finset (Place E)} {l : Filter ℝ}

def partner (Φ : Mat n (n + 1) E → ℂ) (f : GA n E → ℂ) (h : GA (n + 1) E) (z : ℂ) : GA n E → ℂ := op (fun X => sect true Φ h Xᵀ) (z - 1) f

def moved (y : GA (n + 1) E × GA n E) : GA (n + 1) E := para 1 y.2⁻¹ 0 * y.1

def density (Φ : Mat n (n + 1) E → ℂ) (y : GA (n + 1) E × GA n E) : ℂ := detNorm y.2 * Φ (join (1 : Mat n n E) 0 * (dual (moved y)).1)

theorem continuous_moved : Continuous (moved (n := n) (E := E)) := (continuous_parabolic₂ continuous_const continuous_snd.inv continuous_const).mul continuous_fst

theorem continuous_density (c : Continuous Φ) : Continuous (density Φ) :=
  (Complex.continuous_ofReal.comp continuous_detNorm.snd').mul (c.comp (continuous_const.matrix_mul (Units.continuous_val.comp (continuous_dual.comp continuous_moved))))

@[simp] theorem moved_one : moved (n := n) (E := E) (1, 1) = 1 := by simpa [moved] using parabolic_mul_parabolic (R := Adele E) (n := n) 1 1 1 1 0 0

theorem sect_parabolic_mul (d A x h) : sect true G (para d A x * h) = fun X => ((inorm d ^ n)⁻¹ : ℝ) * sect true G h (X * A.1) := by
  simp [para, mul_assoc, sect_corner, sect_parabolic, power_eq, detNorm_apply, Complex.cpow_neg]

theorem periods_parabolic_mul (d x h) : periods true F (para d 1 x * h) f = fun u => (((inorm d ^ n)⁻¹ : ℝ) : ℂ) • periods true F h f u := by
  ext; simp only [periods, sect_parabolic_mul, period_const_mul, tsum_mul_left, Units.val_one, Matrix.mul_one, smul_eq_mul]

theorem periods_const_mul (c : ℂ) (i h) : periods i F h (fun g => c * f g) = fun u => c • periods i F h f u := by
  ext; simp only [periods, period, mul_assoc, integral_const_mul, tsum_mul_left, smul_eq_mul]

theorem probe_moved_density_mul {μ : Measure (GA (n + 1) E × GA n E)} [IsFiniteMeasure μ] {C} (k : IsCompact C) (m : ∀ᵐ y ∂μ, y ∈ C) (b : Continuous Φ) (c : IsCusp f) (d : Decays f) :
    Probe μ moved fun y _ g => density Φ y * f g where
  finite := ‹_›
  measurable := continuous_moved.measurable
  compact := ⟨_, k.image continuous_moved, m.mono fun _ => Set.mem_image_of_mem _⟩
  joint _ := ((continuous_density b).measurable.comp measurable_fst).mul (c.1.measurable.comp measurable_snd)
  cusp _ _ := c.const_mul _
  decays _ _ := d.const_mul _
  differentiable _ _ := differentiable_const _
  bound _ K := by
    obtain ⟨A, d⟩ := d K
    obtain ⟨B, l⟩ := k.exists_bound_of_continuousOn (continuous_density b).continuousOn
    refine ⟨B * A, m.mono fun y m _ _ g => ?_⟩
    have := height_pos g
    rw [norm_mul, mul_left_comm]; exact mul_le_mul (l y m) (d g) (by positivity) ((norm_nonneg _).trans (l y m))

variable [NeZero n]

theorem probe_dual_partner (w : IsFlag ν) (b : IsBruhat Φ) (c : IsCusp f) (d : Decays f) : Probe ν dual (partner Φ f) where
  finite := w.finite
  measurable := preserving_dual.measurable
  compact := have ⟨_, k, m⟩ := w.compact; ⟨_, k.image continuous_dual, m.mono fun _ => Set.mem_image_of_mem _⟩
  joint z := by
    have v := Units.continuous_val (M := Mat n n E)
    have : Measurable fun p : GA (n + 1) E × GA n E => kernel (fun X => sect true Φ p.1 Xᵀ) p.2 := by
      simp only [kernel, mirror, tilde_transpose, tilde_sect b]
      refine .ite (measurableSet_le (continuous_detPos.measurable.comp measurable_snd) measurable_const) (Continuous.measurable ?_)
        ((continuous_power _).snd'.mul ((continuous_power _).fst'.mul ?_)).measurable
      · simpa only [Function.comp_def] using (continuous_sect b.rapid true).comp (continuous_fst.prodMk v.snd'.matrix_transpose)
      · simpa only [Function.comp_def] using (continuous_sect (bruhat_tilde b).rapid !true).comp (continuous_dual.fst'.prodMk (v.comp continuous_dual).snd'.matrix_transpose)
    exact (((((continuous_power (z - 1)).measurable.comp measurable_snd).mul (this.comp (measurable_fst.fst.prodMk measurable_snd))).mul
      (c.1.measurable.comp (measurable_fst.snd.mul measurable_snd))).stronglyMeasurable.integral_prod_right' (ν := .haar)).measurable
  cusp h _ := isCusp_op (bruhat_transpose (bruhat_sect b _ h)) c _
  decays h _ := decays_op (bruhat_transpose (bruhat_sect b _ h)) d _
  differentiable h g := (differentiable_op (bruhat_transpose (bruhat_sect b _ h)) c g).comp (differentiable_id.sub_const 1)
  bound R K :=
    have ⟨_, o, m⟩ := w.compact; have ⟨_, ne, u⟩ := under_sect b o true; have ⟨k, _, l⟩ := op_le d ne (R + 1) K; have ⟨_, u⟩ := u k
    ⟨_, m.mono fun h m _ r => l (u h m).transpose _ (norm_sub_le_of_le r norm_one.le)⟩

variable (two : 2 ≤ n) (c : IsCusp f)
include two c

theorem pairing_partner (a : IsBruhat G) (b : IsBruhat Φ) (l : n < z.re) :
    pairing ν Φ G (fun g => f (flip g)) z = ∫ h, zeta (sect false G (dual h)) (partner Φ f h (z + 1)) (z + 1) ∂ν := by
  refine congrArg _ (funext fun h => ?_)
  have t := bruhat_transpose (bruhat_sect b true h)
  rw [partner, add_sub_cancel_right, zeta_eq two (bruhat_sect a ..) (isCusp_op t c z) (by simp; linarith)]
  refine congrArg _ (funext fun B => ?_)
  rw [op_eq two t c l, ← integral_flip]
  simp only [power_flip, flip_mul, flip_flip, coe_flip]

theorem pairing_moved (a : IsBruhat G) (b : IsBruhat Φ) (u : IsUsual S Φ) (l : n < z.re) (m : ∀ᵐ h ∂ν, h ∈ unitsOff (n + 1) S) {L : ℂ}
    (e : ∀ F, IsBruhat F → IsUsual S F → ∀ g, op F (z + 1) f g = L * ∫ x in unitsOff n S, power (z + 1) x * F x.1 * f (g * x) ∂.haar) :
    pairing ν G Φ f z = L * ∫ h, ∫ B in unitsOff n S, density Φ (h, B) * zeta (sect true G (moved (h, B))) f z ∂.haar ∂ν := by
  rw [← integral_const_mul]
  refine integral_congr_ae (m.mono fun h m => ?_)
  have l' : n < (z + 1).re := by simp; linarith
  have t := bruhat_transpose (bruhat_sect b false (dual h))
  have i := integrable_power t.rapid l'
  have swap {μ : Measure (GA n E)} [SFinite μ] {k : GA n E → ℂ} (i : Integrable k μ) :
      ∫ B, k B * ∫ X, power z X * sect true G h X.1 * f (X * B) ∂.haar ∂μ = ∫ X, power z X * sect true G h X.1 * ∫ B, k B * f (X * B) ∂μ ∂.haar := by
    have := integral_integral_swap (f := fun B X => k B * (power z X * sect true G h X.1) * f (X * B)) <| (i.mul_prod (integrable_power (bruhat_sect a true h).rapid l)).mul_bdd
      (c.1.measurable.comp (measurable_snd.mul measurable_fst)).aestronglyMeasurable (.of_forall fun _ => c.bounded.choose_spec _)
    simp only [← integral_const_mul]; simpa only [mul_assoc, mul_left_comm (k _)] using this
  replace e := e _ t (usual_face (usual_right u (dual_mem_unitsOff m)))
  simp only [op_eq two t c l'] at e
  dsimp only
  rw [← integral_flip]
  simp only [power_flip, flip_flip, coe_flip, swap i, e, mul_left_comm _ L, integral_const_mul]
  rw [← swap i.integrableOn]
  congr 2; ext B
  rw [zeta_eq two (bruhat_sect a ..) c l, ← integral_mul_right_eq_self _ B⁻¹, ← integral_const_mul, ← integral_const_mul]
  congr 1; ext X
  have : density Φ (h, B) = power 1 B * sect false Φ (dual h) B.1ᵀ := by
    rw [density, moved, map_mul, Units.val_mul, ← Matrix.mul_assoc, join_mul_dual_parabolic, Matrix.one_mul, power_eq, Complex.cpow_one]; rfl
  have k := power_add (z + 1) (-z) B
  rw [add_neg_cancel_comm] at k
  simp only [this, k, moved, sect_parabolic_mul, power_mul, power_inv, inv_mul_cancel_right, Units.val_mul, map_one, one_pow, inv_one, Complex.ofReal_one]; ring

variable [Countable ι] (d : Decays f) (a : IsHalf atBot F) (a' : IsHalf atTop F') (can : Cancels F F') (van : Vanishes f s o)
include d a a' can van

theorem integral_moved (w : IsFlag ν) (b : IsBruhat Φ) (u : IsUsual S Φ) {C D} (k : IsCompact C) (k' : IsCompact D) (m : ∀ᵐ h ∂ν, h ∈ C) (sub : C ⊆ unitsOff (n + 1) S)
    (supp : ∀ h ∈ C, ∀ B ∈ unitsOff n S, density Φ (h, B) ≠ 0 → B ∈ D) {L : ℂ → ℂ} {σ : ℝ} (diff : Differentiable ℂ L) (ne : L (s + 1) ≠ 0)
    (e : ∀ F, IsBruhat F → IsUsual S F → ∀ z : ℂ, σ < z.re → ∀ g, op F z f g = L z * ∫ x in unitsOff n S, power z x * F x.1 * f (g * x) ∂.haar) :
    ∀ j ≤ o, ∫ y, density Φ y * moment (periods true F (moved y) f) j s ∂ν.prod (Measure.haar.restrict (unitsOff n S ∩ D)) = 0 := by
  have := w.finite
  have meas := (isOpen_unitsOff (n := n) (S := S)).measurableSet
  have : IsFiniteMeasure (Measure.haar.restrict (unitsOff n S ∩ D)) := isFiniteMeasure_restrict.2 (measure_inter_ne_top_of_right_ne_top k'.measure_ne_top)
  obtain ⟨Θ, cont, g, av⟩ := can.exists_glue two a a'
  have p := probe_dual_partner w b c d
  have q := probe_moved_density_mul (μ := ν.prod (Measure.haar.restrict (unitsOff n S ∩ D))) (k.prod k') ((Measure.quasiMeasurePreserving_fst.ae m).and
    (Measure.quasiMeasurePreserving_snd.ae ((ae_restrict_mem (meas.inter k'.measurableSet)).mono fun _ => And.right))) b.rapid.continuous c d
  have P := p.entire g cont false
  have Q := q.entire g cont true
  have order := p.le_order g cont false (z := s + 1) (o := o + 1) fun h g => by
    have t := bruhat_transpose (bruhat_sect b true h)
    rw [le_order_iff (p.differentiable h g)]
    simpa only [partner, iteratedDeriv_comp_sub_const _ (op (fun X => sect true Φ h Xᵀ) · f g), add_sub_cancel_right] using (le_order_iff (differentiable_op t c g)).1 (van _ t g)
  have der := q.iteratedDeriv_eq g cont true
  simp only [av _ (p.cusp _ _) (p.decays _ _), av _ (c.const_mul _) (d.const_mul _)] at P Q order der
  obtain ⟨σ₁, e₁⟩ := p.tsum_eq two a false
  obtain ⟨σ₂, e₂⟩ := q.tsum_eq two a true
  have D1 : Differentiable ℂ fun z => L (z + 1) := by fun_prop
  have main := eq_of_large (σ := max (max σ n) (max σ₁ σ₂)) (P.comp (differentiable_id.add_const 1)) (D1.mul Q) fun z l => by
    simp only [max_lt_iff] at l
    obtain ⟨i, e₂⟩ := e₂ z l.2.2
    refine (e₁ (z + 1) (by simp; linarith)).2.symm.trans ?_
    rw [Pi.mul_apply, ← e₂, ← tsum_mul_left]
    refine tsum_congr fun U => ?_
    rw [← pairing_partner two c (a.1 U) b l.1.2, ← w.exchange (a.1 U).rapid b.rapid c.1 c.2 l.1.2,
      pairing_moved two c (a.1 U) b u l.1.2 (m.mono sub) fun F b u => e F b u _ (by simp; linarith), integral_prod _ (i U)]
    refine congrArg _ (integral_congr_ae (m.mono fun h m => ?_))
    simp only [zeta, mul_left_comm _ (density ..), integral_const_mul]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero meas Set.inter_subset_left fun B r => mul_eq_zero_of_left (not_not.1 fun z => r.2 ⟨r.1, supp h m B r.1 z⟩) _
  have last : (o + 1 : ℕ) ≤ analyticOrderAt _ s := (le_order_iff (P.comp (differentiable_id.add_const 1))).2 fun j l =>
    (congrFun (iteratedDeriv_comp_add_const ..) s).trans ((le_order_iff P).1 order j l)
  rw [main, analyticOrderAt_mul (D1.analyticAt s) (Q.analyticAt s), (D1.analyticAt s).analyticOrderAt_eq_zero.2 ne, zero_add, le_order_iff Q] at last
  simp only [der] at last
  simpa only [periods_const_mul, Zeta.moment_smul, Nat.lt_succ_iff] using! last

theorem moment_second (eu : HasEuler f) (lt : (n - 1) / 2 < s.re) (j) (le : j ≤ o) : moment (periods true F 1 f) j s = 0 := by
  by_contra ne
  obtain ⟨M, eq⟩ : ∃ M : GA (n + 1) E → ℂ, ∀ h, M h = moment (periods true F h f) j s / moment (periods true F 1 f) j s := ⟨_, fun _ => rfl⟩
  have one : M 1 = 1 := (eq 1).trans (div_self ne)
  have cont : Continuous M := by
    obtain ⟨Θ, cont, g, av⟩ := can.exists_glue two a a'
    simpa only [funext eq, av f c d] using (continuous_moment g cont c.1 d true j s).div_const _
  obtain ⟨ν, w⟩ := exists_flag n E
  have := w.finite
  obtain ⟨C, k, m⟩ := w.compact
  obtain ⟨S, ⟨⟨L, σ, diff, nz, e⟩, sub⟩, un⟩ := ((eu.and (eventually_subset k)).and (eventually_ge_atTop (eventually_cofinite.1 a.unramified).toFinset)).exists
  obtain ⟨V, near, ⟨W, cpt, inside⟩, stable⟩ := exists_stable (n + 1) E
  obtain ⟨Φ, b, u, pos, val, narrow⟩ := exists_row_bump (S := S) (P := fun h => h ∈ V ∧ 0 < (M h).re)
    (.and near (((Complex.continuous_re.comp cont).tendsto 1).eventually_const_lt (by simp [one]))) fun v o g k m p => ⟨stable v g k m p.1, by
      have : IsUnramified v (total F) := not_not.1 fun h => o (Finset.mem_of_subset un (by simpa))
      convert p.2 using 2
      simp only [eq, a.periods_eq two c d]; unfold Jacquet.average; simp only [← mul_assoc _ g, this k m]⟩
  obtain ⟨D₀, k₀, proper⟩ := parabolic_proper (cpt.mul k.inv)
  obtain ⟨D, k', big⟩ := exists_compact_superset ((k₀.image continuous_snd.fst.inv).insert 1)
  have mem {h B} (p : h ∈ C) (q : B ∈ unitsOff n S) : moved (h, B) ∈ unitsOff (n + 1) S := mul_mem (mem_unitsOff.2 fun v o => by
    obtain ⟨x, y⟩ := mem_compact_iff.1 (mem_unitsOff.1 (inv_mem q) v o)
    refine mem_compact_iff.2 ⟨fun i j => ?_, by rwa [← GeneralLinearGroup.val_det_apply, det_parabolic₂, one_mul]⟩
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [x, -coe_units_inv]) (sub p)
  have zero := integral_moved two c d a a' can van w b u k k' m sub (fun h p B q z => by
    obtain ⟨g, v, d, x, e⟩ := narrow _ (mem p q) fun e => z (by simp [density, e])
    obtain ⟨y, i⟩ := exists_parabolic_inv_eq d (1 : GA n E) x
    have := Set.mul_mem_mul (inside v.1) (Set.inv_mem_inv.2 p)
    rw [← inv_mul_eq_iff_eq_mul.2 e, moved, ← mul_assoc, mul_inv_cancel_right, i, parabolic_mul_parabolic] at this
    exact interior_subset (big (.inr ⟨_, proper _ _ _ this, by simp⟩))) diff (nz _ (by simp; linarith)) e j le
  have meas := (isOpen_unitsOff (n := n) (S := S)).measurableSet.inter k'.measurableSet
  have ae : ∀ᵐ y ∂ν.prod (Measure.haar.restrict (unitsOff n S ∩ D)), y.1 ∈ C ∧ y.2 ∈ (unitsOff n S : Set _) ∩ D :=
    (Measure.quasiMeasurePreserving_fst.ae m).and (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem meas))
  have prod := (continuous_density b.rapid.continuous).mul (cont.comp continuous_moved)
  have int := prod.continuousOn.integrableOn_compact (μ := ν.prod (Measure.haar.restrict (unitsOff n S ∩ D))) (k.prod k')
  rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (s := C ×ˢ D) (ae.mono fun _ p => ⟨p.1, p.2.2⟩)] at int
  have null := (integral_eq_zero_iff_of_nonneg_ae (ae.mono fun y p => by
    by_cases z : Φ (join (1 : Mat n n E) 0 * (dual (moved y)).1) = 0
    · simp [density, z]
    obtain ⟨g, v, d, x, e⟩ := narrow _ (mem p.1 p.2.1) z
    have : M (moved y) = ((inorm d ^ n)⁻¹ : ℝ) * M g := by rw [e, eq, eq, periods_parabolic_mul, Zeta.moment_smul, smul_eq_mul, mul_div_assoc]
    simp only [Pi.zero_apply, Pi.mul_apply, Function.comp, RCLike.re_to_complex, density, this, mul_assoc, Complex.re_ofReal_mul]
    exact mul_nonneg (detNorm_pos _).le (mul_nonneg (pos _) (mul_pos (inv_pos.2 (pow_pos (inorm_pos d) n)) v.2).le)) int.re).1 (by
      rw [integral_re int]; simp only [Pi.mul_apply, Function.comp, eq, ← mul_div_assoc, integral_div, zero, zero_div, map_zero])
  obtain ⟨A, p, B, q, r⟩ := mem_nhds_prod_iff.1 ((Complex.continuous_re.comp prod).continuousAt.eventually_ne (x := (1, 1)) (y := 0) (by simp [density, val, one]))
  have := measure_mono_null r null
  rw [Measure.prod_prod, Measure.restrict_apply' meas] at this
  exact mul_ne_zero (w.pos A p) (Measure.measure_pos_of_mem_nhds _ (inter_mem q
    (inter_mem (isOpen_unitsOff.mem_nhds (one_mem _)) (mem_interior_iff_mem_nhds.1 (big (.inl rfl)))))).ne' this

end Grand.Jacquet
