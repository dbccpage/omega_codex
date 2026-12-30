import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.SpectralTheory.ApproximateIdentities
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralMeasure.MomentDeterminacy
noncomputable section
open NumberField Filter Topology MeasureTheory ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs
namespace ArtinSoluble.X.Fr.SpectralMeasureRelation
open A12.P3 A12.P3.SmoothApproximation
open scoped ArtinSoluble.X.A12.P3.SmoothApproximation.PoincareLemmaSymmetricSpace Classical

section
variable {X : Type} [MeasurableSpace X] {d d' F : X → ℂ} (ν ν' : Measure X) (f : IsFiniteMeasure ν) (f' : IsFiniteMeasure ν')

theorem boundedMeasurable_indicator (h : IsBoundedMeasurable₃ F) {S : Set X} (m : MeasurableSet S) : IsBoundedMeasurable₃ (S.indicator F) :=
  ⟨h.1.indicator m, h.2.imp fun _ l x => (norm_indicator_le_norm_self _ _).trans (l x)⟩
theorem boundedMeasurable_mul_pointwise : IsBoundedMeasurable₃ F → IsBoundedMeasurable₃ d → IsBoundedMeasurable₃ fun x => F x * d x := fun ⟨a, _, b⟩ ⟨c, _, d⟩ => ⟨a.mul c, _, fun x => norm_mul_le_of_le (b x) (d x)⟩

include f
theorem boundedMeasurable_integrable₂ : IsBoundedMeasurable₃ F → Integrable F ν := fun ⟨m, _, l⟩ => .of_bound m.aestronglyMeasurable _ (.of_forall l)

theorem norm_le {M B : ℝ} (l : ∀ x, ‖F x‖ ≤ M) (k : ∀ x, ‖d x‖ ≤ 1) (h : ν .univ ≤ .ofReal B) : ‖∫ x, F x * d x ∂ν‖ ≤ |M| * |B| :=
  (norm_integral_le_of_norm_le_const (.of_forall fun x => (norm_mul_le_of_le (l x) (k x)).trans ((mul_one M).trans_le (le_abs_self M)))).trans
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (abs_nonneg _) (h.trans (ENNReal.ofReal_le_ofReal (le_abs_self _)))) (abs_nonneg _))

theorem re_eq_one (m : Measurable d) (k : ∀ x, ‖d x‖ ≤ 1) {G : Type} [MeasurableSpace G] {μ : Measure G} {w : G → ℂ} (hw : MemLp w 2 μ)
    (e : ∫ x, d x ∂ν = ∫ g, w g * star (w g) ∂μ) (l : ν .univ ≤ eLpNorm w 2 μ * eLpNorm w 2 μ) : ∀ᵐ x ∂ν, (d x).re = 1 := by
  have I := boundedMeasurable_integrable₂ ν f ⟨m, _, k⟩
  have k (x) : RCLike.re (d x) ≤ 1 := (RCLike.re_le_norm _).trans (k x)
  refine (integral_eq_iff_of_ae_le I.re (integrable_const 1) (.of_forall k)).1 ((integral_mono I.re (integrable_const 1) k).antisymm ?_)
  have : inner ℂ hw.toLp hw.toLp = ∫ g, w g * star (w g) ∂μ := integral_congr_ae (hw.coeFn_toLp.mono fun _ e => congrArg (fun z => z * star z) e)
  rw [integral_re I, e, ← this, inner_self_eq_norm_mul_norm]
  simpa [Measure.real] using ENNReal.toReal_mono (ENNReal.mul_lt_top hw.eLpNorm_lt_top hw.eLpNorm_lt_top).ne l

include f'
theorem exists_add (m : Measurable d) (k : ∀ x, ‖d x‖ ≤ 1) (m' : Measurable d') (k' : ∀ x, ‖d' x‖ ≤ 1) : ∃ e : X → ℂ, Measurable e ∧ (∀ x, ‖e x‖ ≤ 1) ∧
    ∀ F, Integrable F ν → Integrable F ν' → ∫ x, F x * e x ∂(ν + ν') = ∫ x, F x * d x ∂ν + ∫ x, F x * d' x ∂ν' := by
  let e x := (ν.rnDeriv (ν + ν') x).toReal • d x + (ν'.rnDeriv (ν + ν') x).toReal • d' x
  have me : Measurable e := by fun_prop
  refine ⟨fun x => if ‖e x‖ ≤ 1 then e x else 0, me.ite (measurableSet_le me.norm measurable_const) measurable_const,
    fun x => by beta_reduce; split_ifs with h; exacts [h, by simp], fun F i i' => ?_⟩
  have a : ν ≪ ν + ν' := .add_right .rfl _
  have a' : ν' ≪ ν + ν' := .add_right' .rfl _
  rw [← integral_rnDeriv_smul a, ← integral_rnDeriv_smul a', ← integral_add ((integrable_rnDeriv_smul_iff a).2 (i.mul_bdd m.aestronglyMeasurable (.of_forall k)))
    ((integrable_rnDeriv_smul_iff a').2 (i'.mul_bdd m'.aestronglyMeasurable (.of_forall k')))]
  refine integral_congr_ae ?_
  filter_upwards [(ν.rnDeriv_add ν' _).symm.trans (ν + ν').rnDeriv_self, ν.rnDeriv_ne_top (ν + ν'), ν'.rnDeriv_ne_top (ν + ν')] with x s n n'
  rw [if_pos, mul_add, mul_smul_comm, mul_smul_comm]
  simp only [← mem_closedBall_zero_iff] at k k' ⊢
  exact convex_closedBall (0 : ℂ) 1 (k x) (k' x) ENNReal.toReal_nonneg ENNReal.toReal_nonneg ((ENNReal.toReal_add n n').symm.trans (congrArg ENNReal.toReal s))

end

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {Z : Fix k r} {Sg : Finset (RamanujanSelberg.Pl k)} {w w' κ β : RamanujanSelberg.G k r → ℂ} {v : RamanujanSelberg.Pl k} {j L : ℕ} {B B' : ℝ}
  {F : Dat k → ℂ} [IsCMField k]
set_option linter.unusedSectionVars false

theorem l2_lin (a : ℂ) (h : Z.L2 Sg w) (h' : Z.L2 Sg w') : Z.L2 Sg (a • w + w') :=
  ⟨(h.1.const_smul a).add h'.1, fun b g => congrArg₂ (a * · + ·) (h.2.1 b g) (h'.2.1 b g),
    fun v n x m g => congrArg₂ (a * · + ·) (h.2.2.1 v n x m g) (h'.2.2.1 v n x m g), (h.2.2.2.const_smul a).add h'.2.2.2⟩

theorem inH_smul_add (a : ℂ) (h : Z.InPoincareClosure Sg w) (h' : Z.InPoincareClosure Sg w') : Z.InPoincareClosure Sg (a • w + w') := by
  obtain ⟨H, -, e⟩ := exists_space Z Sg
  have e {w} (h : Z.L2 Sg w) := e w _ h h.2.2.2.coeFn_toLp
  exact (e (l2_lin a (l2 h) (l2 h'))).1 (H.add_mem (H.smul_mem a ((e (l2 h)).2 h)) ((e (l2 h')).2 h'))

theorem sobolev_smul_add (a : ℂ) (h : Z.Sob j B w) (h' : Z.Sob j B' w') : Z.Sob j (‖a‖ * |B| + |B'|) (a • w + w') := by
  have base {j w w'} (h : Z.Sob j B w) (h' : Z.Sob j B' w') : Z.Sob 0 (‖a‖ * |B| + |B'|) (a • w + w') := by
    obtain ⟨c, l⟩ := continuous_eLpNorm_le_of_sobolev h
    obtain ⟨c', l'⟩ := continuous_eLpNorm_le_of_sobolev h'
    refine sobolev_zero_iff.2 ⟨(c.const_smul a).add c', (CompatibilityTheory.MeasureTheory.eLpNorm_add_le (c.const_smul a).aestronglyMeasurable c'.aestronglyMeasurable one_le_two).trans ?_⟩
    rw [eLpNorm_const_smul, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity), ofReal_norm]
    grw [l, l', ← le_abs_self B, ← le_abs_self B']
  induction j generalizing w w' with
  | zero => exact base h h'
  | succ j ih =>
    exact sobolev_succ (continuous_eLpNorm_le_of_sobolev (base h h')) fun b => ⟨a • dr b w + dr b w', fun g => (((hasD_and_sobolev_dr h b).1 g).const_mul a).add ((hasD_and_sobolev_dr h' b).1 g),
      ih (hasD_and_sobolev_dr h b).2 (hasD_and_sobolev_dr h' b).2⟩

theorem finite_orbit (y : GL (Fin r) (v.adicCompletion k)) : (MulAction.orbit (RamanujanSelberg.KO v r) (y : _ ⧸ RamanujanSelberg.KO v r)).Finite := by
  let O := ((v.adicCompletionIntegers k).toSubring.matrix (n := Fin r)).toSubmonoid
  rw [show RamanujanSelberg.KO v r = O.units from Subgroup.ext fun _ => Bump.mem_integralPoints_iff_entries_inv]
  have := QuotientGroup.discreteTopology (Submonoid.isOpen_units (U := O) (Valued.isOpen_valuationSubring _).matrix)
  exact ((Submonoid.units_isCompact (S := O) (Bump.compact_int v).matrix).image
    ((QuotientGroup.continuous_mk (N := O.units)).comp (continuous_mul_const y))).finite_of_discrete.subset fun _ ⟨k, e⟩ => ⟨k, k.2, e⟩

theorem hecke_eq (y) : RamanujanSelberg.hecke v y w = fun g => ∑ h ∈ (finite_orbit y).toFinset, w (g * RamanujanSelberg.finitePlaceEmbedding v h.out) :=
  funext fun _ => finsum_mem_eq_finite_toFinset_sum _ _

theorem hecke_mul (h : Z.L2 Sg w) (n : v ∉ Sg) {a} (m : cpt v a ∈ RamanujanSelberg.KO v r) (y g) : RamanujanSelberg.hecke v y w (g * a) = RamanujanSelberg.hecke v y (fun g => w (g * a)) g := by
  simp only [hecke_eq]
  refine (Finset.sum_equiv (MulAction.toPerm (⟨_, m⟩⁻¹ : RamanujanSelberg.KO v r)) (fun i => ?_) fun i _ => ?_).symm
  · simp only [Set.Finite.mem_toFinset, ← MulAction.orbit_eq_iff, MulAction.toPerm_apply, MulAction.orbit_smul]
  obtain ⟨b, e⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO v r) ((cpt v a)⁻¹ • i.out)
  rw [MulAction.Quotient.mk_smul_out] at e
  rw [mul_assoc, jFin_mul, MulAction.toPerm_apply, show ((⟨_, m⟩⁻¹ : RamanujanSelberg.KO v r) • i).out = _ from e]
  simp only [map_mul, ← mul_assoc, h.2.2.1 v n _ b.2, h.2.2.1 v n _ m, smul_eq_mul]

theorem l2_heckeWord (h : Z.L2 Sg w) {l : LocalElementWord k r} (n : ∀ p ∈ l, p.1 ∉ Sg) : Z.L2 Sg (hkW l w) := by
  induction l with
  | nil => exact h
  | cons p l ih =>
    rw [List.forall_mem_cons] at n
    have h := ih n.2
    obtain ⟨T, -, e, -⟩ := exists_orbit h
    show Z.L2 Sg (RamanujanSelberg.hecke p.1 p.2 (hkW l w))
    refine ⟨?_, fun _ _ => by simp only [hecke_eq, mul_assoc, h.2.1], fun v o x m g => ?_, ?_⟩
    · rw [hecke_eq]; exact continuous_finset_sum _ fun _ _ => h.1.comp (continuous_mul_const _)
    · rw [hecke_mul h n.1, funext (h.2.2.1 v o x m)]
      obtain rfl | ne := eq_or_ne p.1 v
      exacts [by rwa [Bump.cpt_jFin], by rw [Bump.cpt_jFin_ne ne]; exact one_mem _]
    · rw [hecke_eq]; exact memLp_finset_sum _ fun _ _ => (Lp.memLp _).ae_eq (e _)

theorem int_R (t : IsAdelicTestFunction₂ Sg β) (c : Continuous w) (g) : Integrable (fun h => β h * w (g * h)) Z.μ :=
  ((t.1 []).1.mul (c.comp (continuous_const_mul g))).integrable_of_hasCompactSupport t.2.2.1.mul_right

theorem heckeWord_convolution_comm (h : Z.L2 Sg w) (t : IsAdelicTestFunction₂ Sg β) {l : LocalElementWord k r} (n : ∀ p ∈ l, p.1 ∉ Sg) : hkW l (Z.R β w) = Z.R β (hkW l w) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.forall_mem_cons] at n
    have h := l2_heckeWord h n.2
    show RamanujanSelberg.hecke p.1 p.2 (hkW l _) = Z.R β (RamanujanSelberg.hecke p.1 p.2 (hkW l w))
    rw [ih n.2, hecke_eq]
    refine funext fun g => (integral_finset_sum _ fun _ _ => int_R t h.1 _).symm.trans (congrArg (integral Z.μ) (funext fun a => ?_))
    rw [← Finset.mul_sum, mul_eq_mul_left_iff]
    exact (em' _).imp_left fun z => by rw [hecke_mul h n.1 ((t.2.2.2.2 _ n.1).1 a z), hecke_eq]

theorem R_left (a g) : Z.R (fun h => β (a⁻¹ * h)) w g = Z.R β w (g * a) := by
  rw [Fix.R, ← integral_mul_left_eq_self _ a]; simp only [Fix.R, inv_mul_cancel_left, mul_assoc]

theorem integrable_whittakerCoefficient (h : Z.L2 Sg w) : Integrable (fun u : AdelicUpperUnipotent k r => w (u.1 * 1) * (Z.χ u.1)⁻¹) (Z.μU.restrict Z.DU) := by
  obtain ⟨C, c, cov⟩ := PoincareLemmaSymmetricSpace.cocpt k r
  obtain ⟨B, l⟩ := c.exists_bound_of_continuousOn h.1.continuousOn
  simp only [mul_one]
  exact boundedMeasurable_integrable₂ _ inferInstance ⟨(h.1.comp continuous_subtype_val).measurable.mul (PoincareLemmaSymmetricSpace.cont_χ Z).measurable.inv, B, fun u =>
    (cov u).elim fun a m => by simpa [PoincareLemmaSymmetricSpace.norm_χ, h.2.1] using l _ m⟩

theorem isWhittakerSpectralMeasure_add (h : Z.L2 Sg w) (h' : Z.L2 Sg w') {ν ν' d d'} : Z.IsWhittakerSpectralMeasure Sg w ν d → Z.IsWhittakerSpectralMeasure Sg w' ν' d' →
    ∃ μ e, Z.IsWhittakerSpectralMeasure Sg (w + w') μ e ∧ ∀ F, IsBoundedMeasurable₃ F → ∫ x, F x * e x ∂μ = ∫ x, F x * d x ∂ν + ∫ x, F x * d' x ∂ν' := by
  rintro ⟨f, m, b, a, i⟩ ⟨f', m', b', a', i'⟩
  obtain ⟨e, me, be, H⟩ := exists_add ν ν' f f' m b m' b'
  refine ⟨_, e, ⟨isFiniteMeasureAdd, me, be, ae_add_measure_iff.2 ⟨a, a'⟩, fun l n => ⟨(i l n).1.add_measure (i' l n).1, ?_⟩⟩,
    fun F b => H F (boundedMeasurable_integrable₂ _ f b) (boundedMeasurable_integrable₂ _ f' b)⟩
  have add (l : LocalElementWord k r) : hkW l (w + w') = hkW l w + hkW l w' := by
    induction l with
    | nil => rfl
    | cons p l ih =>
      show RamanujanSelberg.hecke p.1 p.2 (hkW l _) = RamanujanSelberg.hecke p.1 p.2 (hkW l w) + RamanujanSelberg.hecke p.1 p.2 (hkW l w')
      ext; simp only [ih, hecke_eq, Pi.add_apply, Finset.sum_add_distrib]
  rw [H _ (i l n).1 (i' l n).1, (i l n).2, (i' l n).2]
  exact (integral_add (integrable_whittakerCoefficient (l2_heckeWord h n)) (integrable_whittakerCoefficient (l2_heckeWord h' n))).symm.trans
    (show _ = Z.WhittakerCoefficientAt (hkW l (w + w')) 1 by simp only [add, Fix.WhittakerCoefficientAt, Pi.add_apply, add_mul])

theorem integrable_eigenvalueWord {ν d} (s : Z.IsMixedSpectralMeasure Sg w κ ν d) (l : LocalElementWord k r) : Integrable (evW l) ν := by
  have := s.1
  rw [← Measure.restrict_eq_self_of_ae_mem (s := ArtinGaloisProofs.HeckeSpectralMeasurePair.SpectralCarrier Sg r) s.2.2.2.1]
  exact (ArtinGaloisProofs.HeckeSpectralMeasurePair.continuousOn_evalHeckeWord_spectralCarrier Sg l).integrableOn_compact (ArtinGaloisProofs.HeckeSpectralMeasurePair.isCompact_spectralCarrier Sg)

variable (Z Sg) in
def sp (F : Dat k → ℂ) (w κ : RamanujanSelberg.G k r → ℂ) : ℂ :=
  let m := Classical.epsilon fun m : Measure (Dat k) × (Dat k → ℂ) => Z.IsMixedSpectralMeasure Sg w κ m.1 m.2
  ∫ x, F x * m.2 x ∂m.1

variable (S2 : BilinearSpectralMeasure) (r0 : 0 < r)
include S2 r0

theorem sp_eq (b : IsBoundedMeasurable₃ F) (h : Z.L2 Sg w) (hκ : Z.L2 Sg κ) {ν d} (s : Z.IsMixedSpectralMeasure Sg w κ ν d) : sp Z Sg F w κ = ∫ x, F x * d x ∂ν :=
  (S2 k r Z r0 Sg w κ h hκ).2.1 _ _ ν d (Classical.epsilon_spec (p := fun m : Measure (Dat k) × (Dat k → ℂ) => Z.IsMixedSpectralMeasure Sg w κ m.1 m.2) ⟨(ν, d), s⟩) s F b

theorem exists_spectralMeasure_integral_eq (h : Z.L2 Sg w) (hκ : Z.L2 Sg κ) : ∃ ν d, Z.IsMixedSpectralMeasure Sg w κ ν d ∧ (∀ {F}, IsBoundedMeasurable₃ F → sp Z Sg F w κ = ∫ x, F x * d x ∂ν) ∧
    ν .univ ≤ eLpNorm w 2 (Z.μ.restrict Z.D) * eLpNorm κ 2 (Z.μ.restrict Z.D) :=
  let ⟨ν, d, s, l⟩ := (S2 k r Z r0 Sg w κ h hκ).1; ⟨ν, d, s, fun b => sp_eq S2 r0 b h hκ s, l⟩

theorem spectralIntegral_smul_add (b : IsBoundedMeasurable₃ F) (a : ℂ) (h : Z.L2 Sg w) (h' : Z.L2 Sg w') (hκ : Z.L2 Sg κ) : sp Z Sg F (a • w + w') κ = a * sp Z Sg F w κ + sp Z Sg F w' κ := by
  obtain ⟨_, _, s, e, -⟩ := exists_spectralMeasure_integral_eq S2 r0 h hκ
  obtain ⟨_, _, s', e', -⟩ := exists_spectralMeasure_integral_eq S2 r0 h' hκ
  obtain ⟨_, _, t, f, -⟩ := exists_spectralMeasure_integral_eq S2 r0 (l2_lin a h h') hκ
  rw [e b, e' b, f b, (S2 k r Z r0 Sg w κ h hκ).2.2.2.2 w' a _ _ _ _ _ _ h' s s' t F b]

theorem tendsto_sp_of_tendsto_eLpNorm (b : IsBoundedMeasurable₃ F) {f : ℕ → RamanujanSelberg.G k r → ℂ} (hf : ∀ t, Z.L2 Sg (f t)) (h : Z.L2 Sg w) (hκ : Z.L2 Sg κ)
    (T : Tendsto (fun t => eLpNorm (f t - w) 2 (Z.μ.restrict Z.D)) atTop (𝓝 0)) : Tendsto (fun t => sp Z Sg F (f t) κ) atTop (𝓝 (sp Z Sg F w κ)) := by
  obtain ⟨M, hM⟩ := b.2
  have T := (((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp T).mul_const (eLpNorm κ 2 (Z.μ.restrict Z.D)).toReal).abs.const_mul |M|
  rw [ENNReal.toReal_zero, zero_mul, abs_zero, mul_zero] at T
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun t => ?_) T)
  have e := spectralIntegral_smul_add S2 r0 b (-1) h (hf t) hκ
  have m := l2_lin (-1) h (hf t)
  simp only [neg_one_smul, neg_one_mul, neg_add_eq_sub] at e m
  obtain ⟨ν, d, s, f, l⟩ := exists_spectralMeasure_integral_eq S2 r0 m hκ
  rw [← e, f b]
  refine norm_le ν s.1 hM s.2.2.1 ?_
  rwa [Function.comp_apply, ← ENNReal.toReal_mul, ENNReal.ofReal_toReal (ENNReal.mul_lt_top m.2.2.2.eLpNorm_lt_top hκ.2.2.2.eLpNorm_lt_top).ne]

theorem ae_zero (SE : SpectralMeasureExists) (h : Z.L2 Sg w) (hκ : Z.L2 Sg κ) {X : Set (Dat k)} (m : MeasurableSet X) (H : ∀ ν, Z.IsSphericalSpectralMeasure Sg w ν → ν X = 0) {ν d}
    (s : Z.IsMixedSpectralMeasure Sg w κ ν d) : d =ᵐ[ν.restrict X] 0 := by
  refine (boundedMeasurable_integrable₂ ν s.1 ⟨s.2.1, _, s.2.2.1⟩).restrict.ae_eq_zero_of_forall_setIntegral_eq_zero fun N n _ => ?_
  obtain ⟨F, b, re, hF⟩ : ∃ F : Dat k → ℂ, IsBoundedMeasurable₃ F ∧ (∀ x, star (F x) = F x) ∧ ∀ (d : Dat k → ℂ) ν, ∫ x, F x * d x ∂ν = ∫ x in N ∩ X, d x ∂ν :=
    ⟨_, boundedMeasurable_indicator (F := 1) ⟨measurable_const, 1, by simp⟩ (n.inter m), by simp [Set.indicator], fun d ν => by
      rw [← integral_indicator (n.inter m)]; simp only [← Set.indicator_mul_left, Pi.one_apply, one_mul]⟩
  rw [Measure.restrict_restrict n, ← hF, ← sp_eq S2 r0 b h hκ s]
  have pos {w} (h : Z.L2 Sg w) : ∃ ν, Z.IsSphericalSpectralMeasure Sg w ν ∧ sp Z Sg F w w = ν.real (N ∩ X) := (SE k r Z r0 Sg w h.1 h.2.1 h.2.2.1 h.2.2.2).imp fun ν s =>
    ⟨s, by rw [sp_eq S2 r0 b h h ((S2 k r Z r0 Sg w w h h).2.2.1 ν s), hF]; exact (setIntegral_const 1).trans (mul_one _)⟩
  have symm {w κ} (h : Z.L2 Sg w) (hκ : Z.L2 Sg κ) : sp Z Sg F w κ = star (sp Z Sg F κ w) := by
    obtain ⟨_, _, s, e, -⟩ := exists_spectralMeasure_integral_eq S2 r0 h hκ
    obtain ⟨_, _, t, f, -⟩ := exists_spectralMeasure_integral_eq S2 r0 hκ h
    simp only [e b, f b, (S2 k r Z r0 Sg w κ h hκ).2.2.2.1 _ _ _ _ s t F b, re]
  obtain ⟨ν, s, e⟩ := pos h
  rw [Measure.real, measure_inter_null_of_null_right _ (H ν s)] at e
  by_contra ne
  obtain ⟨a, ha⟩ : ∃ a, a * sp Z Sg F w κ = -1 - sp Z Sg F κ κ / 2 := ⟨_, div_mul_cancel₀ _ ne⟩
  have u := l2_lin a h hκ
  obtain ⟨ν, -, f⟩ := pos u
  rw [spectralIntegral_smul_add S2 r0 b a h hκ u, symm h u, symm hκ u, spectralIntegral_smul_add S2 r0 b a h hκ h, spectralIntegral_smul_add S2 r0 b a h hκ hκ, e, symm hκ h] at f
  have p : 0 ≤ ν.real (N ∩ X) := measureReal_nonneg
  have f := congrArg Complex.re f
  simp [ha] at f
  linarith

variable (r) in
abbrev sums (Sg : Finset (RamanujanSelberg.Pl k)) : Set (Dat k) := {x | ∃ S, IsDatumOfIsobaricSum Sg r S x}

theorem exists_tendsto (SE : SpectralMeasureExists) (XM : IsobaricDataBorel) (S3 : SpectralMeasureNoShiftsEmbedded) (SA : SMa') {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] (Z : Fix k r) :
    ∃ j, ∀ Sg L, Z.Unr Sg → 0 < L → ∃ κ : ℕ → RamanujanSelberg.G k r → ℂ, (∀ t, Z.L2 Sg (κ t)) ∧ ∀ {w B ν d F}, Z.InPoincareClosure Sg w → ArtinGalois.AdelicMeasuresSpectralDensities.Lev L w → Z.Sob j B w →
      Z.IsWhittakerSpectralMeasure Sg w ν d → IsBoundedMeasurable₃ F → Tendsto (fun t => sp Z Sg ((sums r Sg).indicator F) w (κ t)) atTop (𝓝 (∫ x, F x * d x ∂ν)) := by
  obtain ⟨j, C, SA⟩ := SA k r Z r0
  refine ⟨j, fun Sg L un L0 => ?_⟩
  obtain ⟨α, h, near⟩ := Appr_holds k r Z r0 Sg L L0 un
  choose test lev κ hκ wc using h
  refine ⟨κ, hκ, fun {w B ν d F} h lv sob sm b => Metric.tendsto_nhds.2 fun ε ε0 => ?_⟩
  obtain ⟨M, hM⟩ := b.2
  obtain ⟨e, e0, lt⟩ := exists_pos_mul_lt ε0 (|M| * |C * L ^ C|)
  filter_upwards [near w j B (l2 h) lv sob e e0] with t ⟨s, i⟩
  have lR : ArtinGalois.AdelicMeasuresSpectralDensities.Lev L (Z.R (α t) w) := fun u a b g => by
    rw [← R_left]; exact congrArg (Z.R · w g) (funext fun x => by simpa only [mul_inv_rev, inv_inv] using lev t u a b x⁻¹)
  have iD := inH_smul_add (-1) h (i h)
  rw [neg_one_smul, neg_add_eq_sub] at iD
  obtain ⟨ν₁, d₁, s₁, le⟩ := (SA Sg _ L e un iD L0 (fun u a b g => congrArg₂ (· - ·) (lR u a b g) (lv u a b g)) e0.le s).1
  obtain ⟨ν₂, d₂, s₂, add⟩ := isWhittakerSpectralMeasure_add (l2 iD) (l2 h) s₁ sm
  have sR := sobolev_smul_add 1 s sob
  simp only [one_smul, sub_add_cancel] at s₂ sR
  obtain ⟨ν₃, d₃, s₃, eq, -⟩ := exists_spectralMeasure_integral_eq S2 r0 (l2 h) (hκ t)
  have m : MeasurableSet (sums r Sg) := (XM k r Sg).1
  have z := ae_imp_of_ae_restrict (ae_zero S2 r0 SE (l2 h) (hκ t) m.compl (fun ν => S3 k r Z r0 Sg w ν un h) s₃)
  have := s₃.1
  have s₄ : Z.IsWhittakerSpectralMeasure Sg (Z.R (α t) w) (ν₃.restrict (sums r Sg)) d₃ := by
    refine ⟨isFiniteMeasureRestrict _ _, s₃.2.1, s₃.2.2.1, ae_restrict_mem m, fun l n => ⟨(integrable_eigenvalueWord s₃ l).restrict, ?_⟩⟩
    show ∫ x in _, evW l x * d₃ x ∂ν₃ = Z.WhittakerCoefficientAt (hkW l _) 1
    rw [setIntegral_eq_integral_of_ae_compl_eq_zero (z.mono fun x e n => mul_eq_zero_of_right _ (e n)), heckeWord_convolution_comm (l2 h) (test t) n, wc t _ (l2_heckeWord (l2 h) n)]
    exact .trans (by simp only [evW, List.map_nil, List.prod_nil, star_one, mul_one]) (s₃.2.2.2.2 l [] (by rwa [List.append_nil]))
  simp only [eq (boundedMeasurable_indicator b m), ← Set.indicator_mul_left, integral_indicator m]
  rw [(SA Sg _ L _ un (i h) L0 lR (by positivity) sR).2 _ _ _ _ s₄ s₂ F b.1 b.2, add F b, dist_eq_norm, add_sub_cancel_right]
  exact (norm_le ν₁ s₁.1 hM s₁.2.2.1 le).trans_lt (by rwa [abs_mul, abs_of_pos e0, ← mul_assoc])

end ArtinSoluble.X.Fr.SpectralMeasureRelation
