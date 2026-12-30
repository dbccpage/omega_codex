import Gln.Functoriality.SmallRank.PadicGroups.Characters.ConvolutionOperators
import Gln.Functoriality.SmallRank.PadicGroups.Characters.GeneralLinearGroup
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
open scoped Topology ENNReal ComplexConjugate Classical Pointwise
open MeasureTheory Filter Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (twC)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.SupercuspidalOrbitalVanishing
open SymplecticTransfer.LB (pi_mul)
open SmoothConvolutionOperator
section gen
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] {μ : Measure G} [IsTwoSidedHaarMeasure μ]
  {z : G} {W : Set G} {ρ ρ' : Rp G} {l : ρ.Y →ₗ[ℂ] ℂ}
theorem cusp_abs (D : IsCentralZpowersDomain z W) (hs : SymplecticTransfer.Smooth ρ.π) (c : HasCompactCoefficientsModZpowers z ρ) (hl : IsSmoothFunctional₂ ρ l) {N : Subgroup G}
    (cN : IsClosed (N : Set G)) (hN : ∀ y, y ∈ SymplecticTransfer.LB.cv ρ.π N) [MeasurableSpace N] [BorelSpace N] (ν : Measure N)
    [ν.IsHaarMeasure] (w) (x y) (hW : ∀ u ∈ N, ∀ u' ∈ N, x * u * y ∈ W → x * u' * y ∈ W) :
    ∫ u, fw W ρ l w (x * u.1 * y) ∂ν = 0 := by
  have i : ∀ w, Integrable (fun u : N => fw W ρ l w (x * u.1 * y)) ν := fun w =>
    ((D.lcc_fw hs c hl w).1.continuous.comp (by fun_prop)).integrable_of_hasCompactSupport
      ((D.lcc_fw hs c hl w).2.comp_isClosedEmbedding (((Homeomorph.mulLeft x).trans (Homeomorph.mulRight y)).isClosedEmbedding.comp
        cN.isClosedEmbedding_subtypeVal))
  let L : ρ.Y →ₗ[ℂ] ℂ := ⟨⟨fun w => ∫ u, fw W ρ l (ρ.π x w) (x * u.1 * y) ∂ν, fun a b => by
    rw [← integral_add (i _) (i _)]; congr 1; ext u; simp only [fw, tr]; split_ifs <;> simp⟩, fun a b => by
    simp only [smul_eq_mul, RingHom.id_apply, ← integral_const_mul]; congr 1; ext u; simp only [fw, tr]
    split_ifs <;> simp⟩
  have k : SymplecticTransfer.LB.cv ρ.π N ≤ LinearMap.ker L := SymplecticTransfer.LB.coinvariantsKer_le₂ fun a ha ξ => by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    show ∫ u : N, _ ∂ν = ∫ u : N, _ ∂ν
    rw [← integral_mul_left_eq_self _ (⟨a, ha⟩ : N)]
    congr 1; ext u
    simp only [fw, tr, Subgroup.coe_mul, ← pi_mul]
    refine if_congr ⟨hW _ (mul_mem ha u.2) _ u.2, hW _ u.2 _ (mul_mem ha u.2)⟩ ?_ rfl
    congr 3; group
  have := k (hN (ρ.π x⁻¹ w))
  rwa [LinearMap.mem_ker, show L _ = ∫ u : N, fw W ρ l (ρ.π x (ρ.π x⁻¹ w)) (x * u.1 * y) ∂ν from rfl,
    LocalHarmonicAnalysis.Jac.pi_inv'] at this
theorem tw_all {κ : G →* ℂˣ} (k : IsLocallyConstant κ) (g : ρ.Good) (c : HasCompactCoefficientsModZpowers z ρ) : (twC ρ κ).Good ∧ HasCompactCoefficientsModZpowers z (twC ρ κ) ∧
    ∀ l : ρ.Y →ₗ[ℂ] ℂ, IsSmoothFunctional₂ ρ l → IsSmoothFunctional₂ (twC ρ κ) l := by
  have k1 : ∀ᶠ x in 𝓝 (1 : G), κ x = 1 := by simpa using k.eventually_eq 1
  have ap : ∀ x (y : ρ.Y), (twC ρ κ).π x y = (κ x : ℂ) • ρ.π x y := fun _ _ => rfl
  refine ⟨⟨LocalHarmonicAnalysis.Jac.smooth_iff.2 fun y => ?_, LocalHarmonicAnalysis.Jac.irr_tw g.2⟩, fun l y hl => (c l y ?_).mono fun x h e => h ?_,
    fun l hl => ?_⟩
  · filter_upwards [k1, LocalHarmonicAnalysis.Jac.smooth_iff.1 g.1 y] with x a b
    show (κ x : ℂ) • ρ.π x y = y
    rw [a, b]; exact one_smul _ _
  · filter_upwards [k1, hl] with x a b y
    have := b y
    rwa [ap, a, Units.val_one, one_smul] at this
  · exact (LinearMap.map_smul l (κ x : ℂ) (ρ.π x y)).trans (smul_eq_zero_of_right _ e)
  · filter_upwards [k1, hl] with x a b y
    show l ((κ x : ℂ) • ρ.π x y) = l y
    rw [a, Units.val_one, one_smul]; exact b y
theorem integratedOperator_sum_smul_eq_zero {ι : Type} (hs : SymplecticTransfer.Smooth ρ'.π) (s : Finset ι) (b : ι → ℂ) (f : ι → G → ℂ) (h : ∀ i, IsLocallyConstantCompactSupport₂ (f i))
    (h0 : ∀ i, opR μ ρ' (f i) = 0) : IsLocallyConstantCompactSupport₂ (∑ i ∈ s, b i • f i) ∧ opR μ ρ' (∑ i ∈ s, b i • f i) = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨isLocallyConstantCompactSupport_zero, op_zero hs⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ⟨IsLocallyConstantCompactSupport.lin (h a) ih.1 _, by rw [op_lin hs (h a) ih.1, h0, ih.2, smul_zero, add_zero]⟩
theorem cen_ne (g : ρ.Good) {a : ℂ} (h : ρ.π z = a • 1) : a ≠ 0 := by
  rintro rfl
  have := g.2.1
  obtain ⟨y, hy⟩ := exists_ne (0 : ρ.Y)
  exact hy (LocalHarmonicAnalysis.Jac.pi_eq_zero.1 (by rw [h]; simp))
theorem ex_cen (D : IsCentralZpowersDomain z W) (g : ρ.Good) : ∃ a : ℂ, ρ.π z = a • 1 :=
  WhittakerFunctionals.schur_gen ρ.π g.1 g.2 _ fun x => by rw [← map_mul, ← map_mul, D.cen]
end gen
theorem exists_nth_roots_vandermonde_weights {n : ℕ} (hn : 0 < n) {c : ℂ} (hc : c ≠ 0) : ∃ (t : Fin n → ℂˣ) (b : Fin n → ℂ), (∀ i, (t i : ℂ) ^ n = c) ∧
    ∀ m : Fin n, ∑ i, b i * ((t i)⁻¹ : ℂˣ) ^ (m : ℕ) = 1 := by
  obtain ⟨d, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hn
  have hd : d ≠ 0 := fun e => hc (by rw [e, zero_pow hn.ne'])
  have hζ := Complex.isPrimitiveRoot_exp n hn.ne'
  set ζ := Complex.exp (2 * Real.pi * Complex.I / n)
  let t : Fin n → ℂˣ := fun i => Units.mk0 (d * ζ ^ (i : ℕ)) (mul_ne_zero hd (pow_ne_zero _ (hζ.ne_zero hn.ne')))
  have inj : Function.Injective fun i => (((t i)⁻¹ : ℂˣ) : ℂ) := fun i j e => by
    have e := congrArg Units.val (inv_injective (Units.ext e))
    exact Fin.ext (hζ.pow_inj i.2 j.2 (mul_left_cancel₀ hd e))
  obtain ⟨b, hb⟩ := Matrix.vecMul_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2
    (det_vandermonde_ne_zero_iff.2 inj).isUnit) fun _ => 1
  exact ⟨t, b, fun i => by simp only [t, Units.val_mk0]; rw [mul_pow, ← pow_mul, mul_comm (i : ℕ), pow_mul, hζ.pow_eq_one]; simp,
    fun m => congrFun hb m⟩
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
theorem detValuation_one : vd (1 : GLv (Fin n) v) = 0 := detValuation_eq_iff.2 (by simp)
theorem wd (hn : 0 < n) : IsCentralZpowersDomain (z0 v n) (GLUniformizerDomain v n) := ⟨fun x => by simpa only [zpow_one] using z0_comm 1 x, isClopen_WG hn,
  existsUnique_z0_zpow_mul_mem_WG hn, (mem_glUniformizerDomain_iff hn).2 (by rw [detValuation_one]; omega), fun _ => exists_isCompact_WG_inter_zpow_mul hn⟩
theorem vd_conj_eq (x g : GLv (Fin n) v) : vd (x⁻¹ * g * x) = vd g := by simp only [detValuation_mul, detValuation_inv]; ring
theorem pe (hn : 0 < n) : ConjugationProperOn (z0 v n) (GLUniformizerDomain v n) {g | Ell g} := ⟨ell_open hn, fun Q Q' hQ hQ' s => by
  have f1 := ((hQ.prod hQ').image ((isLocallyConstant_detValuation.continuous.comp continuous_fst).sub
    (isLocallyConstant_detValuation.continuous.comp continuous_snd))).finite_of_discrete.preimage (f := fun k : ℤ => k * n)
    (mul_left_injective₀ (by exact_mod_cast hn.ne')).injOn
  obtain ⟨C, a, b⟩ := exists_isCompact_conj_of_elliptic hn hQ (f1.isCompact_biUnion (f := fun k => (z0 v n ^ k * ·) '' Q')
    fun k _ => hQ'.image (by fun_prop)) s
  refine ⟨C, a, fun x hx g hg k y hy e => b x hx g hg (Set.mem_biUnion (x := k) ⟨(g, y), ⟨hg, hy⟩, ?_⟩ ⟨y, hy, e.symm⟩)⟩
  have := congrArg vd e
  rw [vd_conj_eq, detValuation_mul, vd_z0_zpow] at this
  show vd g - vd y = k * n
  omega⟩
theorem cc {ρ : Rp (GLv (Fin n) v)} (h : AutomorphicRepresentationsGL.SC ρ) : HasCompactCoefficientsModZpowers (z0 v n) ρ := fun l y hl => by
  obtain ⟨m, -, hm⟩ := (LocalHarmonicAnalysis.Jac.glD v (Fin n)).exists_J hl
  obtain ⟨C, a, b⟩ := (LocalHarmonicAnalysis.Jac.glD v (Fin n)).cusp_cpt h.2.1.1 (AutomorphicRepresentationsGL.Red.cusp_fin h.2.2) m y
  have k : SymplecticTransfer.LB.cv ρ.π ((LocalHarmonicAnalysis.Jac.glD v (Fin n)).J m) ≤ LinearMap.ker l := SymplecticTransfer.LB.coinvariantsKer_le₂ fun j hj x => by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact hm j hj x
  refine ⟨C, a, fun x hx => ?_⟩
  obtain ⟨κ, h1, h2, h3⟩ := b x fun e => hx (k e)
  refine ⟨κ ⟨0, h.1⟩, _, h3, ?_⟩
  have : (LocalHarmonicAnalysis.Jac.glD v (Fin n)).t κ = z0 v n ^ κ ⟨0, h.1⟩ := ((LocalHarmonicAnalysis.Jac.glD v (Fin n)).φ_t h1).trans (Units.ext (by
    rw [LocalHarmonicAnalysis.Jac.uniformizerTorus_val, z0_val, smul_one_eq_diagonal]; congr 1; ext1 a; rw [h2 a ⟨0, h.1⟩ trivial]))
  rw [this, z0_comm, inv_mul_cancel_right]
def χu (t : ℂˣ) : (Fv F v)ˣ →* ℂˣ := (zpowersHom ℂˣ t).comp (vdMonoidHom.comp (GeneralLinearGroup.scalar (Fin 1)))
theorem χu_eq (t : ℂˣ) {u : (Fv F v)ˣ} {k : ℤ} (h : ‖u.val‖ = SymplecticTransfer.qv v ^ (-k)) : χu t u = t ^ k := by
  have : vd (GeneralLinearGroup.scalar (Fin 1) u) = k := detValuation_eq_iff.2 (by rw [← h]; simp)
  rw [← this]; rfl
theorem χu_det (t : ℂˣ) (g : GLv (Fin n) v) : (χu t).comp GeneralLinearGroup.det g = t ^ vd g := χu_eq t (norm_det_eq_zpow_detValuation g)
theorem vd_z0_eq : vd (z0 v n) = n := by simpa only [zpow_one, one_mul] using vd_z0_zpow (v := v) (n := n) 1
variable [MeasurableSpace (GLv (Fin n) v)] [LG (GLv (Fin n) v)] {μ : Measure (GLv (Fin n) v)} [IsTwoSidedHaarMeasure μ]
  {ρ ρ' : Rp (GLv (Fin n) v)}
theorem ut (h : AutomorphicRepresentationsGL.SC ρ) (g' : ρ'.Good) {l} (hl : IsSmoothFunctional₂ ρ l) {y} (h0 : opR μ ρ' (fw (GLUniformizerDomain v n) ρ l y) ≠ 0) : DefiniteUnitaryGroup.IsUnramifiedTwist ρ' ρ := by
  have D := wd (v := v) h.1
  obtain ⟨a, ha⟩ := ex_cen D h.2.1
  obtain ⟨a', ha'⟩ := ex_cen D g'
  obtain ⟨t, b, h1, h2⟩ := exists_nth_roots_vandermonde_weights h.1 (div_ne_zero (cen_ne g' ha') (cen_ne h.2.1 ha))
  have T := fun i => tw_all (z := z0 v n) (κ := (χu (t i)).comp GeneralLinearGroup.det) (by
    rw [show ⇑((χu (t i)).comp GeneralLinearGroup.det) = _ from funext (χu_det _)]
    exact isLocallyConstant_detValuation.comp fun k => t i ^ k) h.2.1 (cc h)
  have e : fw (GLUniformizerDomain v n) ρ l y = ∑ i, b i • fw (GLUniformizerDomain v n) (twC ρ ((χu (t i)).comp GeneralLinearGroup.det)) l y := by
    ext g
    simp only [Finset.sum_apply, Pi.smul_apply, fw, tr, smul_eq_mul]
    split_ifs with e
    · obtain ⟨e1, e2⟩ := (mem_glUniformizerDomain_iff h.1).1 e
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le e1
      rw [← one_mul (l _), ← h2 ⟨m, by omega⟩, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      show _ = b i * l (((χu (t i)).comp GeneralLinearGroup.det g⁻¹ : ℂ) • ρ.π g⁻¹ y)
      rw [χu_det, detValuation_inv, hm, map_smul]; simp [mul_assoc]
    · simp
  obtain ⟨i, hi⟩ := not_forall.1 fun h3 => h0 (e ▸ (integratedOperator_sum_smul_eq_zero g'.1 _ b _
    (fun i => D.lcc_fw (T i).1.1 (T i).2.1 ((T i).2.2 l hl) y) h3).2)
  obtain ⟨E, hE⟩ := D.iso_of_operator_coefficient_ne_zero (T i).1 (T i).2.1 ((T i).2.2 l hl) g' (a := a') (by
    show ((χu (t i)).comp GeneralLinearGroup.det (z0 v n) : ℂ) • ρ.π _ = _
    rw [χu_det, vd_z0_eq, ha, smul_smul, zpow_natCast, Units.val_pow_eq_pow_val, h1,
      div_mul_cancel₀ _ (cen_ne h.2.1 ha)]; rfl) ha' hi
  refine ⟨χu (t i), fun u hu => ?_, E.symm, fun g y => E.injective (by simp [hE])⟩
  rw [χu_eq _ (k := 0) (SymplecticTransfer.norm_of_val v hu), zpow_zero]
def wH {r : ℝ} (hr : r ≠ 0) : GLv (Fin n) v →* ℝ :=
  ⟨⟨fun g => r ^ vd g, by rw [detValuation_one, zpow_zero]⟩, fun x y => by
    show r ^ vd (x * y) = r ^ vd x * r ^ vd y; rw [detValuation_mul, zpow_add₀ hr]⟩
theorem wH_apply_eq_pow_vd {r : ℝ} (hr : r ≠ 0) (g : GLv (Fin n) v) : wH hr g = r ^ vd g := rfl
theorem isLocallyConstant_wH {r : ℝ} (hr : r ≠ 0) : IsLocallyConstant (wH (v := v) (n := n) hr) :=
  IsLocallyConstant.comp (f := vd) isLocallyConstant_detValuation (fun k : ℤ => r ^ k)
theorem orth (h : AutomorphicRepresentationsGL.SC ρ) : ∃ e : ℂ, e ≠ 0 ∧
    ∀ l y, IsSmoothFunctional₂ ρ l → ∀ y', opR μ ρ (fw (GLUniformizerDomain v n) ρ l y) y' = (e * l y') • y := by
  have D := wd (v := v) h.1
  obtain ⟨a, ha⟩ := ex_cen D h.2.1
  obtain ⟨e, he⟩ := D.matrixCoefficient_orthogonality (μ := μ) lGrp_GLv h.2.1 (cc h) ha
  have a0 : 0 < (‖a‖ ^ 2)⁻¹ := inv_pos.2 (pow_pos (norm_pos_iff.2 (cen_ne h.2.1 ha)) _)
  have r0 := Real.rpow_pos_of_pos a0 (n : ℝ)⁻¹
  refine ⟨e, D.e_ne lGrp_GLv h.2.1 (cc h) ha (wH r0.ne') (fun x => zpow_pos r0 _) (isLocallyConstant_wH _) ?_ he, he⟩
  rw [wH_apply_eq_pow_vd, vd_z0_eq, zpow_natCast, Real.rpow_inv_natCast_pow a0.le h.1.ne', inv_mul_cancel₀ (inv_pos.1 a0).ne']
theorem cuspidal_supercuspidal_matrixCoeff (h : AutomorphicRepresentationsGL.SC ρ) {l} (hl : IsSmoothFunctional₂ ρ l) (y) : CuspLoc (fw (GLUniformizerDomain v n) ρ l y) := fun c hc _ _ ν _ x x' =>
  cusp_abs (wd h.1) h.2.1.1 (cc h) hl (SymplecticTransfer.isClosed_unipotentRadicalGL _) (h.2.2 c hc) ν y x x' fun u hu u' hu' => by
    have k : ∀ u ∈ MaximalUnipotentRadical v c, vd u = 0 := fun u hu => detValuation_eq_iff.2 (by rw [(SymplecticTransfer.mem_unipotentRadicalGL.1 hu).det]; simp)
    simp only [mem_glUniformizerDomain_iff h.1, detValuation_mul, k u hu, k u' hu']; exact id
end SimpleTraceFormula.SupercuspidalOrbitalVanishing
open SimpleTraceFormula.SupercuspidalOrbitalVanishing in
theorem SimpleTraceFormula.supercuspidalCoefficients_holds : SimpleTraceFormula.SupercuspidalCoefficients := fun _ _ _ v n _ _ μ _ hn => ⟨fun _ hf hc => van hn μ hf.1.continuous hc, fun ρ h => by
  have D := wd (v := v) hn
  obtain ⟨a, ha⟩ := ex_cen D h.2.1
  obtain ⟨e, e0, he⟩ := orth (μ := μ) h
  obtain ⟨h1, h2, h3⟩ := char_all D (pe hn) lGrp_GLv h.2.1 (adm_gl h.2.1) (cc h) e0 he
  refine ⟨⟨a, cen_ne h.2.1 ha, ha⟩, exists_smL_apply_eq_one lGrp_GLv h.2.1, h1, h2, e, e0, fun l y hl =>
    ⟨D.lcc_fw h.2.1.1 (cc h) hl y, cuspidal_supercuspidal_matrixCoeff h hl y, he l y hl, ?_, fun g hg => ?_,
      fun ρ' g' h0 => ⟨ut h g' hl h0, fun z a b => D.iso_of_operator_coefficient_ne_zero h.2.1 (cc h) hl g' a b h0⟩⟩⟩
  · have : opR μ ρ (fW ρ l y) = LinearMap.toSpanSingleton ℂ _ y ∘ₗ (e • l) := LinearMap.ext (he l y hl)
    rw [trR, this, SmoothConvolutionOperator.finiteRankTrace_comp, show (e • l) ∘ₗ LinearMap.toSpanSingleton ℂ _ y = (e * l y) • LinearMap.id from
      LinearMap.ext fun c => by simp [mul_comm, mul_left_comm], map_smul, LinearMap.trace_id]; simp
  · rw [← h3 l y hl _ (ell_inv hn hg)]
    simp only [OrbitalIntegralModUniformizer, fW, Orb, mem_glUniformizerDomain_iff hn, vd_conj_eq]
    split_ifs
    · simp only [_root_.mul_inv_rev, inv_inv, mul_assoc]
    · simp⟩
theorem SimpleTraceFormula.sco : SimpleTraceFormula.SmoothOperatorCalculus → SimpleTraceFormula.QuotientIntegralExistence → SimpleTraceFormula.SupercuspidalCoefficients := fun _ _ => SimpleTraceFormula.supercuspidalCoefficients_holds
