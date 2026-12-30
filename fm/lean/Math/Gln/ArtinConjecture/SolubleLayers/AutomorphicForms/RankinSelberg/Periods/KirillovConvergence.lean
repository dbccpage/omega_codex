import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.Periods.Defs
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.PeterssonNorm.RankReduction
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.LandauLemma
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ChangeOfAdditiveCharacter
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace ArtinSoluble.X.A12.Per
open AutomorphicRepresentationsGL hiding SC
open RankinSelbergTheory hiding nd
open _root_.CMBaseChange
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ}

namespace KirillovConvergence
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
open SymplecticTransfer.E2 (nd)
variable {v : Pl K}

theorem landau {X : Type} [MeasurableSpace X] {m : Measure X} {F : X → NNReal} (hF : Measurable F) {l : X → ℝ} (hl : Measurable l) {Z : ℂ → ℂ} {x₀ σ x : ℝ}
    (h : ∀ s : ℂ, x₀ < s.re → Integrable (fun a => F a • Complex.exp (s * l a)) m ∧ ∫ a, F a • Complex.exp (s * l a) ∂m = Z s)
    (d : ∀ s : ℂ, σ < s.re → DifferentiableAt ℂ Z s) (lt : σ < x) : Integrable (fun a => F a • Complex.exp (x * l a)) m := by
  simp only [← integrable_withDensity_iff_integrable_smul hF, ← integral_withDensity_eq_integral_smul hF] at h ⊢
  generalize m.withDensity _ = m at h ⊢
  have key (y : ℝ) : Integrable (fun a => Complex.exp (y * l a)) m ↔ ∫⁻ a, .ofReal (Real.exp (-y * -l a)) ∂m ≠ ⊤ := by
    rw [Integrable, and_iff_right (Measurable.aestronglyMeasurable (by fun_prop)), hasFiniteIntegral_iff_norm, lt_top_iff_ne_top]
    simp [Complex.norm_exp]
  obtain ⟨b, b1, b2⟩ := exists_ge_ge (x₀ + 2) x
  have int (y : ℝ) (lt : x₀ < y) := (key y).1 (h y lt).1
  refine (key x).2 (RankinSelbergTheory.ZetaIntegralConvergence₂.landau2 (L := fun a => -l a) hl.neg (c := -b) (r := b - σ) (Z := fun w => Z (-w)) (by linarith) (by linarith) (by linarith)
    (int (2 * b - σ) (by linarith)) (int (b - 1) (by linarith)) (fun w hw => ((d _ ?_).comp w (differentiable_neg w)).differentiableWithinAt) ?_
    (by linarith) (by linarith))
  · have := (Complex.re_le_norm _).trans_lt (mem_ball_iff_norm.1 hw)
    simp at this ⊢; linarith
  · filter_upwards [((Complex.continuous_re.comp continuous_neg).tendsto ((-b : ℝ) : ℂ)).eventually_const_lt (u := x₀) (by simp; linarith)] with w hw
    simpa using (h _ hw).2

theorem exists_room {P : Polynomial ℂ} (h : ∀ s : ℂ, 1 ≤ s.re → P.eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) ≠ 0) :
    ∃ σ < 1, ∀ s : ℂ, σ < s.re → P.eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) ≠ 0 := by
  have fin : {x : ℝ | ∃ s : ℂ, s.re = x ∧ P.eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = 0}.Finite := by
    refine (((P.finite_setOf_isRoot fun e => h 1 le_rfl (by simp [e])).image fun z => -Real.logb (SymplecticTransfer.qv v) ‖z‖)).subset ?_
    rintro _ ⟨s, rfl, e⟩
    exact ⟨_, e, by simp only [Complex.norm_cpow_eq_rpow_re_of_pos (SymplecticTransfer.residueCard_pos₃ v), Real.logb_rpow (SymplecticTransfer.residueCard_pos₃ v) (SymplecticTransfer.one_lt_residueCard₇ v).ne', Complex.neg_re, neg_neg]⟩
  obtain ⟨σ, lt, k⟩ := (fin.eventually_all.2 fun x ⟨s, e, z⟩ => eventually_gt_nhds (a := 1) (b := x) (not_le.1 fun le => h s (le.trans e.ge) z)).exists_lt
  exact ⟨σ, lt, fun s a z => (k _ ⟨s, rfl, z⟩).not_gt a⟩

theorem conj_mem {ρ ρ' : AutomorphicComparison.Rp (GLv (Fin n) v)} (c : Ex.IsComplexConjugateRep ρ ρ') {ψ W} (h : W ∈ Wh ρ ψ) : (fun g => star (W g)) ∈ Wh ρ' ψ⁻¹ := by
  obtain ⟨e, d, de, ed, eq⟩ := c
  obtain ⟨Λ, a, y, rfl⟩ := h
  refine ⟨⟨⟨fun y => star (Λ (d y)), by simp⟩, by simp⟩, fun u hu y => ?_, e y, by simp [← eq, de]⟩
  rw [← ed y, ← eq, AddChar.inv_apply', Circle.coe_inv_eq_conj]; simp [de, a u hu]

theorem det_pos (g : GLv (Fin n) v) : 0 < ‖g.val.det‖ := norm_pos_iff.2 (GeneralLinearGroup.det g).ne_zero

theorem integrable {ρ ρ' : AutomorphicComparison.Rp (GLv (Fin (n + 1)) v)} (c : Ex.IsComplexConjugateRep ρ ρ') {ψ Λ Λ'} (S : LocalHarmonicAnalysis.MirabolicRankinSelberg.WhittakerFunctionalData ρ.π ψ Λ) (S' : LocalHarmonicAnalysis.MirabolicRankinSelberg.WhittakerFunctionalData ρ'.π ψ⁻¹ Λ') {P Pd ε}
    (le : LEpsilonFactorsOfEq ρ ρ' ψ P Pd ε) {σ x : ℝ} (nz : ∀ s : ℂ, σ < s.re → P.eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) ≠ 0) (lt : σ < x) {W} (h : W ∈ Wh ρ ψ) (j : ℕ) :
    Integrable (fun g => W g * star (W g) * Norm.ball n j v (SymplecticTransfer.eA _ _ ᵥ* g.val) * nd x g) (LocalHarmonicAnalysis.MirabolicRankinSelberg.mN (n + 1) v) := by
  let f g := W g * star (W g) * Norm.ball n j v (SymplecticTransfer.eA _ _ ᵥ* g.val)
  have cv : LocalHarmonicAnalysis.MirabolicRankinSelberg.Cv f := by
    obtain ⟨y, a⟩ := S.wh.1 h
    obtain ⟨y', b⟩ := S'.wh.1 (conj_mem c h)
    have := LocalHarmonicAnalysis.MirabolicRankinSelberg.convergent_fE S S' (y, y', LocalHarmonicAnalysis.MirabolicRankinSelberg.bl (SymplecticTransfer.eA _ _) (-j))
    unfold LocalHarmonicAnalysis.MirabolicRankinSelberg.fE at this
    rwa [← a, ← b] at this
  have eq (s g) : ‖f g‖₊ • Complex.exp (s * Real.log ‖g.val.det‖) = f g * nd s g := by
    rw [nd, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (det_pos g).ne'), Complex.ofReal_log (det_pos g).le, mul_comm s, NNReal.smul_def, Complex.real_smul]
    refine congrArg (· * _) ?_
    simp only [f, Norm.ball, LocalHarmonicAnalysis.MirabolicRankinSelberg.ballIndicator_apply]; split_ifs <;> simp [Complex.mul_conj', pow_two]
  obtain ⟨e, la, ev⟩ := le.1.2.1 (fun s => intN fun g => f g * nd s g) ⟨_, h, _, conj_mem c h, _, (LocalHarmonicAnalysis.MirabolicRankinSelberg.bl (SymplecticTransfer.eA _ _) (-j)).2, rfl⟩
  obtain ⟨x₀, H⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.ev_lR.1 ((cv.int 0).and ((LocalHarmonicAnalysis.MirabolicRankinSelberg.ev_lR.2 ev).and (LocalHarmonicAnalysis.MirabolicRankinSelberg.ev_lR.2 ⟨σ, nz⟩)))
  have cl : Continuous fun g : GLv (Fin (n + 1)) v => Real.log ‖g.val.det‖ := .log (Units.continuous_val.matrix_det.norm) fun g => (det_pos g).ne'
  show Integrable (fun g => f g * nd x g) _
  clear_value f
  refine (landau (m := LocalHarmonicAnalysis.MirabolicRankinSelberg.mN (n + 1) v) cv.1.nnnorm.measurable cl.measurable (x₀ := x₀) (σ := σ)
    (Z := fun s => e s / P.eval ((SymplecticTransfer.qv v : ℂ) ^ (-s))) (fun s hs => ?_)
    (fun s hs => (LocalCoefficientsStatement.LocalCoefficientFormulas.l1_diff (SymplecticTransfer.one_lt_residueCard₇ v) la s).div (RankinSelbergTheory.LocalZetaIntegrals₂.dXs v P s) (nz s hs)) lt).congr (.of_forall (eq x))
  obtain ⟨a, b, z⟩ := H s hs
  simp only [eq, sub_zero] at a b ⊢
  exact ⟨a, by rw [b, mul_div_cancel_right₀ _ z, LocalHarmonicAnalysis.MirabolicRankinSelberg.quotientIntegral_eq_integral₂ a (cv.1.mul (LocalHarmonicAnalysis.MirabolicRankinSelberg.continuous_normDetPow _))]⟩

theorem bound_of_integrable {f : GLv (Fin n) v → ℂ} {j : ℕ} (sm : ∀ κ ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin n) j, ∀ g, f (g * κ) = f g)
    (h : Integrable (Norm.iwasawaCoordFunction f) (Norm.iwasawaCoordinateMeasure n v)) : ∃ C, ∀ μ, (SymplecticTransfer.δnh v μ ^ 2)⁻¹ * ‖f (SymplecticTransfer.tμ n v μ)‖ ≤ C := by
  let U : Set (SymplecticTransfer.IntegralGLSubgroup v (Fin n)) := Subtype.val ⁻¹' SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin n) j
  have o : IsOpen U := (SymplecticTransfer.principalCongruenceSubgroupGL_open j).preimage continuous_subtype_val
  have pos : 0 < (SymplecticTransfer.normalizedHaar _ Set.univ).real U := ENNReal.toReal_pos (o.measure_ne_zero _ ⟨1, (SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin n) j).one_mem⟩) (measure_ne_top _ _)
  refine ⟨(∫ p, ‖Norm.iwasawaCoordFunction f p‖ ∂Norm.iwasawaCoordinateMeasure n v) / (SymplecticTransfer.normalizedHaar _ Set.univ).real U, fun μ => (le_div_iff₀' pos).2
    (le_of_eq_of_le ?_ (setIntegral_le_integral (s := {μ} ×ˢ U) h.norm (.of_forall fun _ => norm_nonneg _)))⟩
  rw [setIntegral_congr_fun ((measurableSet_singleton μ).prod o.measurableSet) (g := fun _ => (SymplecticTransfer.δnh v μ ^ 2)⁻¹ * ‖f (SymplecticTransfer.tμ n v μ)‖)
    fun p m => by simp [Norm.iwasawaCoordFunction, sm _ m.2, Set.mem_singleton_iff.1 m.1]]
  simp [Norm.iwasawaCoordinateMeasure]

theorem bound {ρ : AutomorphicComparison.Rp (GLv (Fin (n + 1)) v)} (sm : SymplecticTransfer.Smooth ρ.π) {ψ W} (h : W ∈ Wh ρ ψ) {ε : ℝ}
    (int : ∀ j, Integrable (fun g => W g * star (W g) * Norm.ball n j v (SymplecticTransfer.eA _ _ ᵥ* g.val) * nd (-(ε * 2) + 1 : ℝ) g) (LocalHarmonicAnalysis.MirabolicRankinSelberg.mN (n + 1) v)) :
    ∀ᶠ C in atTop, ∀ μ, ‖W (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ (SymplecticTransfer.tμ n v μ))‖ ≤ C * SymplecticTransfer.δnh v μ * ‖(SymplecticTransfer.tμ n v μ).val.det‖ ^ ε := by
  obtain ⟨cont, left, right⟩ := LocalHarmonicAnalysis.WhittakerTypeLFactors.whittaker_function_smooth sm h
  obtain ⟨j, j0, r, r'⟩ := ((eventually_gt_atTop 0).and (right.and (LocalHarmonicAnalysis.WhittakerTypeLFactors.whittakerModel_eventually_congruence_invariant sm h n.le_succ))).exists
  have := Norm.integrable_of_ball (G := fun g => (‖W g‖ : ℂ) ^ 2 * nd (-(ε * 2) : ℝ) g) j0 (.mul (by fun_prop) (LocalHarmonicAnalysis.MirabolicRankinSelberg.continuous_normDetPow _))
    (fun u hu g => by simp [left u hu, nd, hu.det, Circle.norm_coe])
    (fun κ m g => by rw [r κ m, SymplecticTransfer.E2.normDetPow_mul, SymplecticTransfer.E2.normDetPow_of_mem_integralGL _ (SymplecticTransfer.principalCongruenceSubgroupGL_le₄ _ m), mul_one]) ((int j).congr (.of_forall fun g => by
      simp only [nd, Complex.ofReal_add, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 (det_pos g).ne'), Complex.star_def, Complex.mul_conj', Complex.ofReal_one]; ring))
  obtain ⟨C, hC⟩ := bound_of_integrable (j := j) (fun κ m g => by
    simp only [r' κ m, nd, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_det, Units.val_mul, det_mul, norm_mul, SymplecticTransfer.norm_det_K (SymplecticTransfer.principalCongruenceSubgroupGL_le₄ _ m), mul_one]) this
  filter_upwards [eventually_ge_atTop 0, (tendsto_pow_atTop two_ne_zero).eventually_ge_atTop C] with B B0 le μ
  have a := LocalHarmonicAnalysis.Sph.δnh_pos (v := v) μ
  have b := det_pos (SymplecticTransfer.tμ n v μ)
  have k := (hC μ).trans le
  rw [norm_mul, nd, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_det, Complex.norm_cpow_eq_rpow_re_of_pos b, Complex.ofReal_re, Real.rpow_neg b.le, Real.rpow_mul b.le, Real.rpow_two,
    inv_mul_le_iff₀' (by positivity), mul_inv_le_iff₀ (by positivity), norm_pow, Complex.norm_real, norm_norm, ← mul_pow, ← mul_pow] at k
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) k

theorem of_torus {ρ : AutomorphicComparison.Rp (GLv (Fin (n + 1)) v)} (sm : SymplecticTransfer.Smooth ρ.π) {ψ} {ε : ℝ} (pos : 0 < ε)
    (bd : ∀ W ∈ Wh ρ ψ, ∀ᶠ C in atTop, ∀ μ, ‖W (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ (SymplecticTransfer.tμ n v μ))‖ ≤ C * SymplecticTransfer.δnh v μ * ‖(SymplecticTransfer.tμ n v μ).val.det‖ ^ ε)
    (a : (Fv K v)ˣ) {W} (h : W ∈ Wh ρ (ψ.mulShift a)) : Sharp W := by
  obtain ⟨d, hd⟩ : ∃ d, (fun g => W (SymplecticTransfer.dg d * g)) ∈ Wh ρ ((ψ.mulShift a).mulShift ↑a⁻¹) := ⟨_, LocalLanglandsCorrespondence.psi.whittaker_mulShift h a⁻¹⟩
  rw [AddChar.mulShift_mulShift, Units.mul_inv, AddChar.mulShift_one] at hd
  have comm (μ) : Commute (SymplecticTransfer.dg d) (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ (SymplecticTransfer.tμ n v μ)) := by
    rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_t, SymplecticTransfer.tμ]; exact Units.ext (by simp [SymplecticTransfer.diagonalGL_val, mul_comm])
  obtain ⟨j, r⟩ := (LocalHarmonicAnalysis.WhittakerTypeLFactors.whittakerModel_eventually_congruence_invariant sm h n.le_succ).exists
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover (fun x : SymplecticTransfer.IntegralGLSubgroup v (Fin n) => (fun κ : SymplecticTransfer.IntegralGLSubgroup v (Fin n) => x.1⁻¹ * κ.1) ⁻¹' SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin n) j)
    fun x => ((SymplecticTransfer.principalCongruenceSubgroupGL_open j).preimage (by fun_prop)).mem_nhds (by simp)
  obtain ⟨C, hC⟩ := (s.eventually_all.2 fun x _ => bd _ (LocalHarmonicAnalysis.WhittakerTypeLFactors.whittakerModel_rightTranslate_mem hd ((SymplecticTransfer.dg d)⁻¹ * LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ x.1))).exists
  refine ⟨ε, C, pos, fun μ κ m => ?_⟩
  obtain ⟨x, a, b⟩ := Set.mem_iUnion₂.1 (hs.ge (Set.mem_univ ⟨κ, m⟩))
  have := hC x a μ
  rw [(comm μ).left_comm, mul_inv_cancel_left, ← map_mul, ← r (x.1⁻¹ * κ) b, mul_assoc, mul_inv_cancel_left] at this
  exact this

end KirillovConvergence

theorem sharp {k : CharactersWithLocalConditions.Fld} [NumberField k] {π : Cusp k (Fin (n + 1))} (u : π.Unitary) (a : kˣ) (w : Pl k) :
    ∀ W ∈ Wh (π.loc w) (ψd a w), Sharp W := by
  have sha (π : Cusp k (Fin (n + 1))) v := RankinSelbergTheory.Main.sha k _ π v _ n.succ_pos (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne v)
  choose P Pd ε le using fun v => LocalHarmonicAnalysis.MirabolicRankinSelberg.exists_LE _ _ _ n.succ_pos n.succ_pos (sha π v).1 (sha (HeckeEigenvalueBound.bar π) v).1 (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne v)
    (sha π v).2 (sha _ v).2
  obtain ⟨σ, lt, nz⟩ := KirillovConvergence.exists_room (RankinSelbergTheory.Main.localFactorsHaveNoPoles_holds k _ _ π _ P Pd ε n.succ_pos n.succ_pos u (HeckeEigenvalueBound.bar_unitary u) (fun v => by rw [RankinSelbergTheory.standard_characters_eq]; exact le v) w)
  obtain ⟨_, le⟩ := ((le w).resolve_left (·.1.false)).resolve_left (·.1.false)
  obtain ⟨Λ, S⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.exists_whittakerFunctionalData_of_generic (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont w) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne w) (sha π w).1 (sha π w).2
  have c : Continuous ⇑(LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi w)⁻¹ := S.c.comp continuous_neg
  obtain ⟨Λ', S'⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.exists_whittakerFunctionalData_of_generic c (inv_ne_one.2 S.c1) (sha (HeckeEigenvalueBound.bar π) w).1 (RankinSelbergTheory.Main.sha k _ _ w _ n.succ_pos c (inv_ne_one.2 S.c1)).2
  exact fun W h => KirillovConvergence.of_torus S.s (ε := (1 - σ) / 4) (by linarith)
    (fun W h => KirillovConvergence.bound S.s h (KirillovConvergence.integrable (HeckeEigenvalueBound.isConjugate_loc_bar π w) S S' le nz (by linarith) h)) (Units.map (algebraMap k (Fv k w)).toMonoidHom a) h

end ArtinSoluble.X.A12.Per
