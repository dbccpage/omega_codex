import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.SatakeMultisets
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.GammaVerticalStrips
import Gln.Functoriality.SmallRank.LFunctions.DirichletSeriesPositivity.Places
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.FunctionalEquation
section
open NumberField Matrix MeasureTheory ComplexConjugate Complex Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.HeckeEigenvalueBound
open AutomorphicRepresentationsGL SymplecticTransfer Polynomial
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR Xs residueCardNegPow_ne_zero poly_ev)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
abbrev qS (S : Finset (Pl K)) (v : {v : Pl K // v ∉ S}) : ℝ := qv v.1
abbrev rs {n : ℕ} (S : Finset (Pl K)) (α : Pl K → Fin n → ℂ) (v : {v : Pl K // v ∉ S}) : Fin n → ℂ := α v.1
theorem qS2 (S : Finset (Pl K)) (v) : 2 ≤ qS S v := two_le_residueCard₃ v.1
theorem summable_qS_rpow (S : Finset (Pl K)) : ∀ σ : ℝ, 1 < σ → Summable fun v => qS S v ^ (-σ) := fun σ h =>
  (summable_residueCard_rpow_neg₂ (F := K) h).subtype _
theorem euler_link {S : Finset (Pl K)} {P : Pl K → ℂ[X]} {α : Pl K → Fin n → ℂ} {β : Pl K → Fin m → ℂ} {C : ℝ}
    (h0 : ∀ v, (P v).eval 0 = 1) (hP : ∀ v ∉ S, P v = RankinSelbergTheory.rankinSelbergEulerPolynomial (α v) (β v))
    (hα : ∀ v ∉ S, ∀ i, ‖α v i‖ ≤ qv v ^ C) (hβ : ∀ v ∉ S, ∀ j, ‖β v j‖ ≤ qv v ^ C) {Q f : ℂ → ℂ}
    (hf : LfK P Q f) : ∀ᶠ s in lR, f s * ∏ v ∈ S, (P v).eval (Xs v s) =
      Q s * cexp (∑' x, lt (qS S) (rs S α) (rs S β) s x) := by
  have e1 : ∀ᶠ s in lR, ∀ v ∈ S, (P v).eval (Xs v s) ≠ 0 := (eventually_all_finset S).2 fun v _ =>
    poly_ev (v := v) fun e => by simpa [e] using h0 v
  have e2 : ∀ᶠ s in lR, 2 * C + 2 < s.re := ev_lR.2 ⟨2 * C + 2, fun s h => h⟩
  filter_upwards [ev_lR.2 hf, e1, e2] with s ⟨a, ha, fa⟩ nz hs
  have hα' : ∀ v i, ‖rs S α v i‖ ≤ qS S v ^ C := fun v => hα v.1 v.2
  have hβ' : ∀ v j, ‖rs S β v j‖ ≤ qS S v ^ C := fun v => hβ v.1 v.2
  have sm := lt_sum (qS2 S) (summable_qS_rpow S) hα' hβ' (s := s) (by linarith)
  have hb : ∀ v i j, ‖rs S α v i * rs S β v j * (qS S v : ℂ) ^ (-s)‖ < 1 := fun v i j => by
    have q0 : 0 < qS S v := zero_lt_two.trans_le (qS2 S v)
    rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos q0, neg_re]
    calc ‖rs S α v i‖ * ‖rs S β v j‖ * qS S v ^ (-s.re) ≤ qS S v ^ C * qS S v ^ C * qS S v ^ (-s.re) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul (hα' v i) (hβ' v j) (norm_nonneg _)
            ((norm_nonneg _).trans (hα' v i))) (Real.rpow_pos_of_pos q0 _).le
      _ = qS S v ^ (2 * C - s.re) := by rw [← Real.rpow_add q0, ← Real.rpow_add q0]; ring_nf
      _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith [qS2 S v]) (by linarith)
  have p := prod_eul (fun v => zero_lt_two.trans_le (qS2 S v)) (rs S α) (rs S β) sm hb
  have p' : HasProd (fun v : {v : Pl K // v ∉ S} => ((P v.1).eval (Xs v.1 s))⁻¹)
      (cexp (∑' x, lt (qS S) (rs S α) (rs S β) s x)) := by
    convert p using 2 with v
    rw [hP v.1 v.2, RankinSelbergTheory.rankinSelbergEulerPolynomial_eval]; rfl
  have g := (S.hasProd fun v => ((P v).eval (Xs v s))⁻¹).mul_isCompl (t := {v | v ∉ S}) isCompl_compl p'
  rw [fa, ha.unique g, mul_comm (∏ v ∈ S, _) (cexp _), mul_assoc, mul_assoc, ← Finset.prod_mul_distrib,
    Finset.prod_congr rfl fun v hv => inv_mul_cancel₀ (nz v hv), Finset.prod_const_one, mul_one]
end RankinSelbergTheory.HeckeEigenvalueBound
end
end
section
open NumberField Matrix MeasureTheory ComplexConjugate Complex Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.HeckeEigenvalueBound
open AutomorphicRepresentationsGL SymplecticTransfer Polynomial
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR Xs residueCardNegPow_ne_zero poly_ev)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi psi_cont psi_ne)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
theorem good_gen (hF : FacEx) {π : Cusp K (Fin n)} (hn : 0 < n) (u : π.Unitary) (v : Pl K) :
    (π.loc v).Good ∧ Generic (π.loc v) (psi v) := by
  have h := (hF K n π true hn u).1 v
  exact ⟨h.1, RankinSelbergTheory.C4.ψt v ▸ h.2.2⟩
theorem exists_local_factor_data (hF : FacEx) {π : Cusp K (Fin n)} {π' : Cusp K (Fin m)} (hn : 0 < n) (hm : 0 < m)
    (u : π.Unitary) (u' : π'.Unitary) : ∃ P Pd ε, IsLocalFactorData π π' P Pd ε := by
  choose P Pd ε h using fun v => LocalHarmonicAnalysis.MirabolicRankinSelberg.exists_LE _ _ (psi v) hn hm (good_gen hF hn u v).1
    (good_gen hF hm u' v).1 (psi_cont v) (psi_ne v) (good_gen hF hn u v).2 (good_gen hF hm u' v).2
  exact ⟨P, Pd, ε, h⟩
theorem localFactor_eq_eulerPolynomial_of_unramified (hF : FacEx) {π : Cusp K (Fin n)} {π' : Cusp K (Fin m)} (hn : 0 < n) (hm : 0 < m)
    (u : π.Unitary) (u' : π'.Unitary) {S : Finset (Pl K)} {α : Pl K → Fin n → ℂ} {β : Pl K → Fin m → ℂ}
    (hα : Sat π S α) (hβ : Sat π' S β) {P Pd ε} (J : IsLocalFactorData π π' P Pd ε) :
    (∀ v, (P v).eval 0 = 1) ∧ ∀ v ∉ S, P v = RankinSelbergTheory.rankinSelbergEulerPolynomial (α v) (β v) :=
  ⟨fun v => (RankinSelbergTheory.C4.le_zero (J v)).1, fun v hv => (le_unr hn hm (good_gen hF hn u v).1 (good_gen hF hm u' v).1
    (hα v hv) (hβ v hv) (psi_cont v) (psi_ne v) (good_gen hF hn u v).2 (good_gen hF hm u' v).2 (J v)).1⟩
theorem exists_common_satake_exponent {π : Cusp K (Fin n)} {π' : Cusp K (Fin m)} (u : π.Unitary) (u' : π'.Unitary)
    {S : Finset (Pl K)} {α : Pl K → Fin n → ℂ} {β : Pl K → Fin m → ℂ} (hα : Sat π S α) (hβ : Sat π' S β) :
    ∃ C : ℝ, (∀ v ∉ S, ∀ i, ‖α v i‖ ≤ qv v ^ C) ∧ ∀ v ∉ S, ∀ j, ‖β v j‖ ≤ qv v ^ C := by
  obtain ⟨C, hC⟩ := crude_holds₂ K n π u
  obtain ⟨C', hC'⟩ := crude_holds₂ K m π' u'
  have q1 := fun v : Pl K => (one_lt_residueCard₇ v).le
  exact ⟨max C C', fun v hv i => (hC v _ (hα v hv) i).1.trans (Real.rpow_le_rpow_of_exponent_le (q1 v) (le_max_left _ _)),
    fun v hv j => (hC' v _ (hβ v hv) j).1.trans (Real.rpow_le_rpow_of_exponent_le (q1 v) (le_max_right _ _))⟩
theorem isTwistedConjugate_bar (π : Cusp K (Fin n)) : IsTwistedConjugate π (bar π) 0 := fun φ => by
  rw [mem_bar]
  have : (fun g => conj (φ g * (ad g : ℂ) ^ (((0 : ℝ) : ℂ) * I))) = star φ := by
    funext g; simp
  exact Iff.of_eq (congrArg (· ∈ π.1) this).symm
def cS {S : Finset (Pl K)} (α : Pl K → Fin n → ℂ) (v : {v : Pl K // v ∉ S}) (k : ℕ) : ℝ := ‖tp (α v.1) k‖ ^ 2
theorem lt_cS {S : Finset (Pl K)} {α : Pl K → Fin n → ℂ} {γ : Pl K → Fin n → ℂ}
    (hγ : ∀ v ∉ S, ms (γ v) = ms fun i => conj (α v i)) (s : ℂ) (x) :
    lt (qS S) (rs S α) (rs S γ) s x = DirichletSeriesPositivity.logEulerSeriesTermComplex (qS S) (cS α) s x := by
  simp only [lt, DirichletSeriesPositivity.logEulerSeriesTermComplex, cS, rs]
  rw [tp_eq_of_ms_eq (hγ x.1.1 x.1.2), powerSum_conj, mul_conj, normSq_eq_norm_sq]
theorem ser_cS {S : Finset (Pl K)} {α : Pl K → Fin n → ℂ} {γ : Pl K → Fin n → ℂ}
    (hγ : ∀ v ∉ S, ms (γ v) = ms fun i => conj (α v i)) (σ : ℝ) (x) :
    DirichletSeriesPositivity.logEulerSeriesTerm (qS S) (cS α) σ x = ‖lt (qS S) (rs S α) (rs S γ) σ x‖ := by
  rw [lt_cS hγ, DirichletSeriesPositivity.logEulerSeriesTermComplex, DirichletSeriesPositivity.logEulerSeriesTerm]
  have q0 : 0 < qS S x.1 := zero_lt_two.trans_le (qS2 S x.1)
  rw [norm_div, norm_mul, norm_cpow_eq_rpow_re_of_pos q0]
  simp only [Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (by unfold cS; positivity), show ‖((x.2 : ℂ) + 1)‖ = x.2 + 1 by norm_cast]
  congr 2; simp
end RankinSelbergTheory.HeckeEigenvalueBound
end
end
section
open NumberField Matrix MeasureTheory ComplexConjugate Complex Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.HeckeEigenvalueBound
open AutomorphicRepresentationsGL SymplecticTransfer Polynomial
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR Xs residueCardNegPow_ne_zero poly_ev qc0)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
theorem differentiable_residueCard_cpow_neg (v : Pl K) : Differentiable ℂ (Xs v) := fun s =>
  (differentiable_neg.const_cpow (.inl qc0)) s
theorem differentiable_prod_localFactor (S : Finset (Pl K)) (P : Pl K → ℂ[X]) : Differentiable ℂ fun s => ∏ v ∈ S, (P v).eval (Xs v s) :=
  Differentiable.fun_finsetProd fun v _ => (P v).differentiable.comp (differentiable_residueCard_cpow_neg v)
theorem rankinSelberg_conj_entire_and_summable (hE : ConjugateRankinSelbergEntire) (hF : FacEx) {π : Cusp K (Fin n)} (hn : 0 < n) (u : π.Unitary) {S : Finset (Pl K)}
    {α : Pl K → Fin n → ℂ} (hα : Sat π S α) : ∃ (F : ℂ → ℂ) (x₀ : ℝ), Differentiable ℂ F ∧
      (∀ s : ℂ, x₀ < s.re → F s = (s - 1) * cexp (∑' x, DirichletSeriesPositivity.logEulerSeriesTermComplex (qS S) (cS α) s x)) ∧
      Summable (DirichletSeriesPositivity.logEulerSeriesTerm (qS S) (cS α) x₀) := by
  obtain ⟨γ, hγ, hms⟩ := sat_bar hα
  have ub := bar_unitary u
  obtain ⟨P, Pd, ε, J⟩ := exists_local_factor_data hF hn hn u ub
  obtain ⟨h0, hP⟩ := localFactor_eq_eulerPolynomial_of_unramified hF hn hn u ub hα hγ J
  obtain ⟨C, hCα, hCγ⟩ := exists_common_satake_exponent u ub hα hγ
  obtain ⟨f, fd, -, hf⟩ := (hE K n n π (bar π) P Pd ε hn hn u ub J).2 rfl
    (fun s => s - 1 - ((0 : ℝ) : ℂ) * I) (Or.inr ⟨0, isTwistedConjugate_bar π, rfl⟩)
  obtain ⟨x₀, hx⟩ := ev_lR.1 (euler_link h0 hP hCα hCγ hf)
  have hα' : ∀ v i, ‖rs S α v i‖ ≤ qS S v ^ C := fun v => hCα v.1 v.2
  have hγ' : ∀ v i, ‖rs S γ v i‖ ≤ qS S v ^ C := fun v => hCγ v.1 v.2
  refine ⟨fun s => f s * ∏ v ∈ S, (P v).eval (Xs v s), max x₀ (2 * C + 2), fd.mul (differentiable_prod_localFactor S P),
    fun s hs => ?_, ?_⟩
  · show f s * _ = _
    rw [hx s ((le_max_left _ _).trans_lt hs)]
    simp only [Complex.ofReal_zero, zero_mul, sub_zero]
    congr 2
    exact tsum_congr fun x => lt_cS hms s x
  · have q1 : ∀ v, 1 ≤ qS S v := fun v => by linarith [qS2 S v]
    refine Summable.of_nonneg_of_le (fun x => ?_) (fun x => ?_) (summable_maj (n := n) (m := n) (qS2 S) (summable_qS_rpow S)
      (a := max x₀ (2 * C + 2) - 2 * C) (by linarith [le_max_right x₀ (2 * C + 2)]))
    · rw [ser_cS hms]; exact norm_nonneg _
    · rw [ser_cS hms]
      have := lt_le q1 hα' hγ' ((max x₀ (2 * C + 2) : ℝ) : ℂ) x
      simpa using this
theorem jacquetShalika_summable (hE : ConjugateRankinSelbergEntire) (hF : FacEx) {π : Cusp K (Fin n)} (hn : 0 < n) (u : π.Unitary) {S : Finset (Pl K)}
    {α : Pl K → Fin n → ℂ} (hα : Sat π S α) : ∀ s : ℝ, 1 < s → Summable (DirichletSeriesPositivity.logEulerSeriesTerm (qS S) (cS α) s) := by
  obtain ⟨F, x₀, Fd, hFe, hs⟩ := rankinSelberg_conj_entire_and_summable hE hF hn u hα
  refine DirichletSeriesPositivity.landauExp _ (qS S) (cS α) (fun s => F s / (s - 1)) 1 (max x₀ 2) (fun v => by linarith [qS2 S v])
    (fun v k => by unfold cS; positivity) ?_ ?_ ?_
  · exact DirichletSeriesPositivity.ser_mono (fun v => by linarith [qS2 S v]) (fun v k => by unfold cS; positivity) (le_max_left _ _) hs
  · exact Fd.differentiableOn.div (differentiableOn_id.sub_const 1) fun s hs e => by
      have : s.re = 1 := by simpa using congrArg re (sub_eq_zero.1 e)
      have h : 1 < s.re := hs
      linarith
  · intro s hs
    have s1 : s - 1 ≠ 0 := fun e => by
      have : s.re = 1 := by simpa using congrArg re (sub_eq_zero.1 e)
      linarith [le_max_right x₀ 2]
    rw [hFe s ((le_max_left _ _).trans_lt hs), mul_div_cancel_left₀ _ s1]
end RankinSelbergTheory.HeckeEigenvalueBound
end
end
section
open NumberField Matrix MeasureTheory ComplexConjugate Complex Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.HeckeEigenvalueBound
open AutomorphicRepresentationsGL SymplecticTransfer
open LocalHarmonicAnalysis.Sph (HeckeFormulaConstant es ind)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem gauss (n : ℕ) : (∑ i ∈ Finset.range n, (i : ℝ)) * 2 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, add_mul, ih]; push_cast; ring
theorem δ_univ {v : Pl K} : δnh v (ind (Finset.univ : Finset (Fin n))) = 1 := by
  unfold δnh ind
  simp only [Finset.mem_univ, if_true, Int.cast_one, mul_one]
  rw [← Real.rpow_sum_of_pos q0]
  have : ∑ i : Fin n, -(((n : ℝ) - 1) / 2 - i) = 0 := by
    have g := gauss n
    rw [← Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) n] at g
    simp only [neg_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  rw [this, Real.rpow_zero]
theorem heckeConstant_univ {v : Pl K} : HeckeFormulaConstant v (Finset.univ : Finset (Fin n)) = 1 := by
  have c := heckeConstant_mul_sum_eq_one (v := v) (Finset.univ : Finset (Fin n))
  rw [Finset.powersetCard_self, Finset.sum_singleton, δ_univ, inv_one, mul_one] at c
  exact c
theorem dat_re {π : Cusp K (Fin n)} (hn : 0 < n) (u : π.Unitary) (D : LocalHarmonicAnalysis.NumberFieldFlath.Dat π) : D.s.re = 0 := by
  obtain ⟨s0, h0, hc⟩ := u
  obtain ⟨φ, ⟨hφ, -⟩, φ0⟩ := (LocalHarmonicAnalysis.flathAll K n π).ne
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have e : rt (scA (aI 1) : GA K (Fin n)) φ = Complex.exp (s0 * (1 : ℝ)) • φ := funext fun g => by
    rw [rightTranslate_apply₂, ← adelicScalar_comm, hc φ hφ 1 g]; rfl
  have i0 : D.i ⟨φ, hφ⟩ ≠ 0 := fun z => φ0 (congrArg Subtype.val (D.inj (z.trans (map_zero D.i).symm)))
  have := D.eqv (scA (aI 1)) ⟨φ, hφ⟩
  have k : ∀ hm, (⟨rt (scA (aI 1) : GA K (Fin n)) φ, hm⟩ : π.1) = Complex.exp (s0 * (1 : ℝ)) • ⟨φ, hφ⟩ :=
    fun hm => Subtype.ext e
  rw [k, map_smul] at this
  have := congrArg (‖·‖) this
  rw [norm_smul, norm_smul, LinearIsometryEquiv.norm_map] at this
  have := mul_right_cancel₀ (norm_pos_iff.2 i0).ne' this
  rw [tG_scA_aI, Complex.norm_exp, Complex.norm_exp, Complex.re_mul_ofReal, Complex.re_mul_ofReal, h0] at this
  have e : Real.exp D.s.re = 1 := by simpa using this.symm
  exact (Real.exp_eq_one_iff _).1 e
theorem norm_esymm_top_eq_one {π : Cusp K (Fin n)} (hn : 0 < n) (u : π.Unitary) {v : Pl K} {α : Fin n → ℂ}
    (h : HeckeM (π.loc v) α) : ‖es n α‖ = 1 := by
  obtain ⟨D⟩ := LocalHarmonicAnalysis.NumberFieldFlath.dat π
  have e := eig_cen π v h D
  rw [heckeConstant_univ, Complex.ofReal_one, one_mul, Complex.norm_exp, Complex.re_mul_ofReal, dat_re hn u D, zero_mul,
    Real.exp_zero] at e
  exact inv_eq_one.1 e
theorem newton_eq (α : Fin n → ℂ) (k : ℕ) : (k : ℂ) * es k α = (-1) ^ (k + 1) *
    ∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 < k, (-1) ^ a.1 * es a.1 α * tp α a.2 := by
  have := congrArg (MvPolynomial.aeval α) (MvPolynomial.mul_esymm_eq_sum (Fin n) ℂ k)
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, MvPolynomial.aeval_esymm_eq_multiset_esymm,
    Finset.esymm_map_val, MvPolynomial.psum, MvPolynomial.aeval_X] at this
  exact this
theorem gs (j : ℕ) : ∑ i ∈ Finset.range j, (2 : ℝ) ^ i ≤ 2 ^ j := by
  rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; norm_num
theorem newton (α : Fin n → ℂ) (hn : 0 < n) (h : ‖es n α‖ = 1) : ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((2 : ℝ) ^ (n + 1))⁻¹ < ‖tp α k‖ := by
  by_contra! H
  set ε : ℝ := ((2 : ℝ) ^ (n + 1))⁻¹
  have ε0 : 0 ≤ ε := by positivity
  have ε1 : ε ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have key : ∀ j ≤ n, 1 ≤ j → ‖es j α‖ ≤ ε * ∑ i ∈ Finset.range j, ‖es i α‖ := fun j hj j1 => by
    have e := congrArg (‖·‖) (newton_eq α j)
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast] at e
    have jp : (1 : ℝ) ≤ j := by exact_mod_cast j1
    calc ‖es j α‖ ≤ j * ‖es j α‖ := le_mul_of_one_le_left (norm_nonneg _) jp
      _ = _ := e
      _ ≤ ∑ a ∈ Finset.HasAntidiagonal.antidiagonal j with a.1 < j, ‖es a.1 α‖ * ε := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
          simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at ha
          rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          exact mul_le_mul_of_nonneg_left (H a.2 (by omega) (by omega)) (norm_nonneg _)
      _ = ε * ∑ i ∈ Finset.range j, ‖es i α‖ := by
          rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
            if_neg (lt_irrefl _), add_zero, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i hi => by rw [if_pos (Finset.mem_range.1 hi), mul_comm]
  have bd : ∀ j ≤ n, ‖es j α‖ ≤ 2 ^ j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      rcases Nat.eq_zero_or_pos j with rfl | j1
      · simp [esymm_zero_eq_one₃]
      refine (key j hj j1).trans ?_
      calc ε * ∑ i ∈ Finset.range j, ‖es i α‖ ≤ 1 * ∑ i ∈ Finset.range j, (2 : ℝ) ^ i :=
            mul_le_mul ε1 (Finset.sum_le_sum fun i hi => ih i (Finset.mem_range.1 hi) (by
              have := Finset.mem_range.1 hi; omega)) (Finset.sum_nonneg fun _ _ => norm_nonneg _) zero_le_one
        _ ≤ 2 ^ j := by rw [one_mul]; exact gs j
  have := key n le_rfl hn
  rw [h] at this
  have s : ∑ i ∈ Finset.range n, ‖es i α‖ ≤ 2 ^ n := by
    calc _ ≤ ∑ i ∈ Finset.range n, (2 : ℝ) ^ i := Finset.sum_le_sum fun i hi => bd i (Finset.mem_range.1 hi).le
      _ ≤ 2 ^ n := gs n
  have : (1 : ℝ) ≤ ε * 2 ^ n := this.trans (mul_le_mul_of_nonneg_left s ε0)
  have e2 : ε * 2 ^ n = 1 / 2 := by
    simp only [ε, pow_succ]; field_simp
  linarith
end RankinSelbergTheory.HeckeEigenvalueBound
end
end
section
open NumberField Matrix MeasureTheory ComplexConjugate Complex Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.HeckeEigenvalueBound
open AutomorphicRepresentationsGL SymplecticTransfer Polynomial
open LocalHarmonicAnalysis.Sph (HeckeFormulaConstant es ind)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR Xs residueCardNegPow_ne_zero poly_ev qc0)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
structure IsRankinSelbergFinitePart (π : Cusp K (Fin n)) (S : Finset (Pl K)) (α : Pl K → Fin n → ℂ) where
  f : ℂ → ℂ
  P : Pl K → ℂ[X]
  γ : Pl K → Fin n → ℂ
  fd : Differentiable ℂ f
  hP : ∀ v ∉ S, P v = RankinSelbergTheory.rankinSelbergEulerPolynomial (α v) (γ v)
  hms : ∀ v ∉ S, ms (γ v) = ms fun i => conj (α v i)
  e : ∀ T, S ⊆ T → ∃ x₀ : ℝ, (∀ s : ℂ, x₀ < s.re → f s * ∏ v ∈ T, (P v).eval (Xs v s) =
    (s - 1) * cexp (∑' x, DirichletSeriesPositivity.logEulerSeriesTermComplex (qS T) (cS α) s x)) ∧ Summable (DirichletSeriesPositivity.logEulerSeriesTerm (qS T) (cS α) x₀)
theorem sat_mono {m : ℕ} {π : Cusp K (Fin m)} {S T : Finset (Pl K)} {α : Pl K → Fin m → ℂ} (h : Sat π S α) (hT : S ⊆ T) :
    Sat π T α := fun v hv => h v fun z => hv (hT z)
theorem rankinSelbergData_ex (hE : ConjugateRankinSelbergEntire) (hF : FacEx) {π : Cusp K (Fin n)} (hn : 0 < n) (u : π.Unitary) {S : Finset (Pl K)}
    {α : Pl K → Fin n → ℂ} (hα : Sat π S α) : Nonempty (IsRankinSelbergFinitePart π S α) := by
  obtain ⟨γ, hγ, hms⟩ := sat_bar hα
  have ub := bar_unitary u
  obtain ⟨P, Pd, ε, J⟩ := exists_local_factor_data hF hn hn u ub
  obtain ⟨h0, hP⟩ := localFactor_eq_eulerPolynomial_of_unramified hF hn hn u ub hα hγ J
  obtain ⟨C, hCα, hCγ⟩ := exists_common_satake_exponent u ub hα hγ
  obtain ⟨f, fd, -, hf⟩ := (hE K n n π (bar π) P Pd ε hn hn u ub J).2 rfl
    (fun s => s - 1 - ((0 : ℝ) : ℂ) * I) (Or.inr ⟨0, isTwistedConjugate_bar π, rfl⟩)
  refine ⟨⟨f, P, γ, fd, hP, hms, fun T hT => ?_⟩⟩
  have nT : ∀ v ∉ T, v ∉ S := fun v hv z => hv (hT z)
  obtain ⟨x₀, hx⟩ := ev_lR.1 (euler_link (S := T) h0 (fun v hv => hP v (nT v hv)) (fun v hv => hCα v (nT v hv))
    (fun v hv => hCγ v (nT v hv)) hf)
  have hα' : ∀ v i, ‖rs T α v i‖ ≤ qS T v ^ C := fun v => hCα v.1 (nT _ v.2)
  have hγ' : ∀ v i, ‖rs T γ v i‖ ≤ qS T v ^ C := fun v => hCγ v.1 (nT _ v.2)
  have hms' : ∀ v ∉ T, ms (γ v) = ms fun i => conj (α v i) := fun v hv => hms v (nT v hv)
  refine ⟨max x₀ (2 * C + 2), fun s hs => ?_, ?_⟩
  · rw [hx s ((le_max_left _ _).trans_lt hs)]
    simp only [Complex.ofReal_zero, zero_mul, sub_zero]
    congr 2
    exact tsum_congr fun x => lt_cS hms' s x
  · have q1 : ∀ v, 1 ≤ qS T v := fun v => by linarith [qS2 T v]
    refine Summable.of_nonneg_of_le (fun x => ?_) (fun x => ?_) (summable_maj (n := n) (m := n) (qS2 T) (summable_qS_rpow T)
      (a := max x₀ (2 * C + 2) - 2 * C) (by linarith [le_max_right x₀ (2 * C + 2)]))
    · rw [ser_cS hms']; exact norm_nonneg _
    · rw [ser_cS hms']
      have := lt_le q1 hα' hγ' ((max x₀ (2 * C + 2) : ℝ) : ℂ) x
      simpa using this
theorem not_sum_inv (T : Finset (Pl K)) : ¬ Summable fun v : {v : Pl K // v ∉ T} => (qS T v)⁻¹ := by
  have h := (DirichletSeriesPositivity.placesNF K (T : Set (Pl K)) T.finite_toSet).2.2
  intro z
  apply h
  let e : {v : Pl K // v ∉ T} ≃ ↥((T : Set (Pl K))ᶜ) := Equiv.subtypeEquivRight fun v => by simp
  refine (e.summable_iff (f := fun v : ↥((T : Set (Pl K))ᶜ) => ((Ideal.absNorm v.1.asIdeal : ℕ) : ℝ)⁻¹)).1 ?_
  convert z using 1
  funext v
  simp [e, qS, SymplecticTransfer.qv]
theorem not_sum (hn : 0 < n) {π : Cusp K (Fin n)} (u : π.Unitary) {T : Finset (Pl K)} {α : Pl K → Fin n → ℂ}
    (hα : Sat π T α) : ¬ Summable (DirichletSeriesPositivity.logEulerSeriesTerm (qS T) (cS α) (1 / n)) := by
  intro z
  have nn : ∀ x, 0 ≤ DirichletSeriesPositivity.logEulerSeriesTerm (qS T) (cS α) (1 / n) x := fun x => by
    unfold DirichletSeriesPositivity.logEulerSeriesTerm cS
    have : 0 < qS T x.1 := zero_lt_two.trans_le (qS2 T x.1)
    positivity
  have z2 := ((summable_prod_of_nonneg nn).1 z).2
  set c : ℝ := (((2 : ℝ) ^ (n + 1))⁻¹) ^ 2 / n
  have c0 : 0 < c := by positivity
  refine not_sum_inv T (Summable.of_nonneg_of_le (fun v => (inv_pos.2 (zero_lt_two.trans_le (qS2 T v))).le)
    (fun v => ?_) (z2.mul_left c⁻¹))
  obtain ⟨k, k1, kn, hk⟩ := newton (α v.1) hn (norm_esymm_top_eq_one hn u (hα v.1 v.2))
  have q2 := qS2 T v
  have q0 : 0 < qS T v := by linarith
  have one := ((summable_prod_of_nonneg nn).1 z).1 v
  have le1 : DirichletSeriesPositivity.logEulerSeriesTerm (qS T) (cS α) (1 / n) (v, k - 1) ≤ ∑' j, DirichletSeriesPositivity.logEulerSeriesTerm (qS T) (cS α) (1 / n) (v, j) :=
    one.le_tsum (k - 1) fun j _ => nn _
  have kk : ((k - 1 : ℕ) : ℝ) + 1 = k := by
    rw [Nat.cast_sub k1]; push_cast; ring
  have low : c * (qS T v)⁻¹ ≤ DirichletSeriesPositivity.logEulerSeriesTerm (qS T) (cS α) (1 / n) (v, k - 1) := by
    simp only [DirichletSeriesPositivity.logEulerSeriesTerm, cS, kk, Nat.sub_add_cancel k1]
    have kp : (0 : ℝ) < k := by exact_mod_cast k1
    have kn' : (k : ℝ) ≤ n := by exact_mod_cast kn
    have np : (0 : ℝ) < n := by exact_mod_cast hn
    have e1 : (qS T v)⁻¹ ≤ qS T v ^ (-((k : ℝ) * (1 / n))) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by
        rw [neg_le_neg_iff, mul_one_div, div_le_one np]; exact kn')
    have e2 : (((2 : ℝ) ^ (n + 1))⁻¹) ^ 2 ≤ ‖tp (α v.1) k‖ ^ 2 := pow_le_pow_left₀ (by positivity) hk.le 2
    have e3 : (1 : ℝ) / n ≤ 1 / k := one_div_le_one_div_of_le kp kn'
    calc c * (qS T v)⁻¹ = (((2 : ℝ) ^ (n + 1))⁻¹) ^ 2 * (qS T v)⁻¹ * (1 / n) := by simp only [c]; ring
      _ ≤ ‖tp (α v.1) k‖ ^ 2 * qS T v ^ (-((k : ℝ) * (1 / n))) * (1 / k) := by
          gcongr
      _ = _ := by ring
  calc (qS T v)⁻¹ = c⁻¹ * (c * (qS T v)⁻¹) := by field_simp
    _ ≤ c⁻¹ * ∑' j, DirichletSeriesPositivity.logEulerSeriesTerm (qS T) (cS α) (1 / n) (v, j) :=
        mul_le_mul_of_nonneg_left (low.trans le1) (inv_pos.2 c0).le
end RankinSelbergTheory.HeckeEigenvalueBound
end
end
section
open NumberField Matrix MeasureTheory ComplexConjugate Complex Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.HeckeEigenvalueBound
open AutomorphicRepresentationsGL SymplecticTransfer Polynomial
open LocalHarmonicAnalysis.Sph (HeckeFormulaConstant es ind)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR Xs residueCardNegPow_ne_zero poly_ev qc0)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def FT {π : Cusp K (Fin n)} {S : Finset (Pl K)} {α : Pl K → Fin n → ℂ} (B : IsRankinSelbergFinitePart π S α) (T : Finset (Pl K)) (s : ℂ) : ℂ :=
  B.f s * ∏ v ∈ T, (B.P v).eval (Xs v s)
theorem differentiable_FT {π : Cusp K (Fin n)} {S : Finset (Pl K)} {α : Pl K → Fin n → ℂ} (B : IsRankinSelbergFinitePart π S α) (T : Finset (Pl K)) :
    Differentiable ℂ (FT B T) := B.fd.mul (differentiable_prod_localFactor T B.P)
theorem hp_open (σ : ℝ) : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const continuous_re
theorem ser_nn {P : Type} {q : P → ℝ} {c : P → ℕ → ℝ} (hq : ∀ v, 1 ≤ q v) (hc : ∀ v k, 0 ≤ c v k) (s : ℝ) (x) :
    0 ≤ DirichletSeriesPositivity.logEulerSeriesTerm q c s x := by
  unfold DirichletSeriesPositivity.logEulerSeriesTerm
  have : 0 < q x.1 := zero_lt_one.trans_le (hq x.1)
  have := hc x.1 (x.2 + 1)
  positivity
theorem norm_complexSeriesTerm_le {P : Type} {q : P → ℝ} {c : P → ℕ → ℝ} (hq : ∀ v, 1 ≤ q v) (hc : ∀ v k, 0 ≤ c v k) {σ : ℝ} {s : ℂ}
    (h : σ ≤ s.re) (x) : ‖DirichletSeriesPositivity.logEulerSeriesTermComplex q c s x‖ ≤ DirichletSeriesPositivity.logEulerSeriesTerm q c σ x := by
  have q0 : 0 < q x.1 := zero_lt_one.trans_le (hq x.1)
  unfold DirichletSeriesPositivity.logEulerSeriesTermComplex DirichletSeriesPositivity.logEulerSeriesTerm
  rw [norm_div, norm_mul, norm_cpow_eq_rpow_re_of_pos q0, Complex.norm_real, Real.norm_of_nonneg (hc _ _),
    show ‖((x.2 : ℂ) + 1)‖ = x.2 + 1 by norm_cast]
  have : (-(((x.2 : ℂ) + 1) * s)).re = -((x.2 + 1) * s.re) := by simp
  rw [this]
  gcongr <;> first | exact hc _ _ | exact hq _ | nlinarith [(Nat.cast_nonneg x.2 : (0 : ℝ) ≤ x.2)]
theorem differentiableOn_tsum_complexSeriesTerm {P : Type} {q : P → ℝ} {c : P → ℕ → ℝ} (hq : ∀ v, 1 ≤ q v) (hc : ∀ v k, 0 ≤ c v k) {σ : ℝ}
    (hs : ∀ s : ℝ, σ < s → Summable (DirichletSeriesPositivity.logEulerSeriesTerm q c s)) :
    DifferentiableOn ℂ (fun s => ∑' x, DirichletSeriesPositivity.logEulerSeriesTermComplex q c s x) {s | σ < s.re} := fun s0 h0 => by
  obtain ⟨σ1, h1, h2⟩ := exists_between (show σ < s0.re from h0)
  have := differentiableOn_tsum_of_summable_norm (hs σ1 h1) (F := fun x s => DirichletSeriesPositivity.logEulerSeriesTermComplex q c s x)
    (fun x => Differentiable.differentiableOn (by
      unfold DirichletSeriesPositivity.logEulerSeriesTermComplex
      have : (q x.1 : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le (hq x.1)).ne'
      exact ((((differentiable_id.const_mul _).neg.const_cpow (.inl this)).const_mul _).div_const _)))
    (hp_open σ1) fun x w hw => norm_complexSeriesTerm_le hq hc (le_of_lt hw) x
  exact (this.differentiableAt ((hp_open σ1).mem_nhds h2)).differentiableWithinAt
variable {π : Cusp K (Fin n)} {S : Finset (Pl K)} {α : Pl K → Fin n → ℂ}
theorem cS_nn (v : {v : Pl K // v ∉ S}) (k : ℕ) : 0 ≤ cS α v k := by unfold cS; positivity
theorem q1S (T : Finset (Pl K)) (v) : 1 ≤ qS T v := by linarith [qS2 T v]
theorem pole (B : IsRankinSelbergFinitePart π S α) (hn : 0 < n) (u : π.Unitary) (hα : Sat π S α) {T : Finset (Pl K)} (hT : S ⊆ T) :
    FT B T 1 ≠ 0 := by
  obtain ⟨x₀, he, hs⟩ := B.e T hT
  intro z
  have d : Differentiable ℂ (dslope (FT B T) 1) :=
    differentiableOn_univ.1 ((differentiableOn_dslope Filter.univ_mem).2 (differentiable_FT B T).differentiableOn)
  have := DirichletSeriesPositivity.landauExp _ (qS T) (cS α) (dslope (FT B T) 1) 0 (max x₀ 2) (q1S T) cS_nn
    (DirichletSeriesPositivity.ser_mono (q1S T) cS_nn (le_max_left _ _) hs) d.differentiableOn (fun s hs' => by
      have s1 : s ≠ 1 := fun e => by rw [e] at hs'; simp at hs' <;> linarith [le_max_right x₀ 2]
      rw [dslope_of_ne _ s1, slope_def_field, z, sub_zero, FT, he s ((le_max_left _ _).trans_lt hs'),
        mul_div_cancel_left₀ _ (sub_ne_zero.2 s1)]) (1 / n) (by positivity)
  exact not_sum hn u (sat_mono hα hT) this
theorem jacquetShalika_summable_of_subset (B : IsRankinSelbergFinitePart π S α) {T : Finset (Pl K)} (hT : S ⊆ T) :
    ∀ s : ℝ, 1 < s → Summable (DirichletSeriesPositivity.logEulerSeriesTerm (qS T) (cS α) s) := by
  obtain ⟨x₀, he, hs⟩ := B.e T hT
  refine DirichletSeriesPositivity.landauExp _ (qS T) (cS α) (fun s => FT B T s / (s - 1)) 1 (max x₀ 2) (q1S T) cS_nn
    (DirichletSeriesPositivity.ser_mono (q1S T) cS_nn (le_max_left _ _) hs) ?_ ?_
  · exact (differentiable_FT B T).differentiableOn.div (differentiableOn_id.sub_const 1) fun s hs e => by
      have : s.re = 1 := by simpa using congrArg re (sub_eq_zero.1 e)
      have h : 1 < s.re := hs
      linarith
  · intro s hs
    have s1 : s - 1 ≠ 0 := fun e => by
      have : s.re = 1 := by simpa using congrArg re (sub_eq_zero.1 e)
      linarith [le_max_right x₀ 2]
    show _ = FT B T s / (s - 1)
    rw [FT, he s ((le_max_left _ _).trans_lt hs), mul_div_cancel_left₀ _ s1]
theorem cont (B : IsRankinSelbergFinitePart π S α) {T : Finset (Pl K)} (hT : S ⊆ T) (s : ℂ) (hs : 1 < s.re) :
    FT B T s = (s - 1) * cexp (∑' x, DirichletSeriesPositivity.logEulerSeriesTermComplex (qS T) (cS α) s x) := by
  obtain ⟨x₀, he, -⟩ := B.e T hT
  have dg : DifferentiableOn ℂ (fun s => (s - 1) * cexp (∑' x, DirichletSeriesPositivity.logEulerSeriesTermComplex (qS T) (cS α) s x)) {s | 1 < s.re} :=
    (differentiableOn_id.sub_const 1).mul (differentiableOn_tsum_complexSeriesTerm (q1S T) cS_nn (jacquetShalika_summable_of_subset B hT)).cexp
  have m : max 1 x₀ < (((max 1 x₀ + 1 : ℝ) : ℂ)).re := by simp
  exact ((differentiable_FT B T).differentiableOn.analyticOnNhd (hp_open 1)).eqOn_of_preconnected_of_eventuallyEq
    (dg.analyticOnNhd (hp_open 1)) (convex_halfSpace_re_gt 1).isPreconnected
    ((le_max_left _ _).trans_lt m)
    (mem_of_superset ((hp_open _).mem_nhds m) fun s hs => he s ((le_max_right _ _).trans_lt hs)) hs
end RankinSelbergTheory.HeckeEigenvalueBound
end
end
section
open NumberField Matrix MeasureTheory ComplexConjugate Complex Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.HeckeEigenvalueBound
open AutomorphicRepresentationsGL SymplecticTransfer Polynomial
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR Xs residueCardNegPow_ne_zero poly_ev qc0)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem jacquetShalika_norm_sq_lt (hE : ConjugateRankinSelbergEntire) (hF : FacEx) {π : Cusp K (Fin n)} (hn : 0 < n) (u : π.Unitary) {S : Finset (Pl K)}
    {α : Pl K → Fin n → ℂ} (hα : Sat π S α) (v₀ : Pl K) (hv : v₀ ∉ S) (i : Fin n) : ‖α v₀ i‖ ^ 2 < qv v₀ := by
  classical
  obtain ⟨B⟩ := rankinSelbergData_ex hE hF hn u hα
  by_contra! H
  set T := insert v₀ S
  have hT : S ⊆ T := Finset.subset_insert _ _
  have q1 : 1 < qv v₀ := one_lt_residueCard₇ v₀
  set a : ℝ := ‖α v₀ i‖ ^ 2
  have a1 : 1 < a := q1.trans_le H
  set s₀ : ℝ := Real.logb (qv v₀) a
  have s1 : 1 ≤ s₀ := by
    rw [Real.le_logb_iff_rpow_le q1 (by linarith), Real.rpow_one]; exact H
  have qs : (qv v₀ : ℝ) ^ s₀ = a := Real.rpow_logb (by linarith) q1.ne' (by linarith)
  have X : Xs v₀ (s₀ : ℂ) = ((a⁻¹ : ℝ) : ℂ) := by
    rw [Xs, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (by linarith), Real.rpow_neg (by linarith), qs]
  obtain ⟨j, hj⟩ : ∃ j, B.γ v₀ j = conj (α v₀ i) := by
    have : conj (α v₀ i) ∈ ms (B.γ v₀) := by
      rw [B.hms v₀ hv]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
    obtain ⟨j, -, e⟩ := Multiset.mem_map.1 this
    exact ⟨j, e⟩
  have z : (B.P v₀).eval (Xs v₀ (s₀ : ℂ)) = 0 := by
    rw [B.hP v₀ hv, RankinSelbergTheory.rankinSelbergEulerPolynomial_eval, eul, X]
    refine Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
    rw [hj, mul_conj, normSq_eq_norm_sq]
    have : (a : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans a1).ne'
    push_cast
    field_simp
    simp [a]
  have F0 : FT B T s₀ = 0 := by
    rw [FT, Finset.prod_insert hv, z, zero_mul, mul_zero]
  rcases s1.lt_or_eq with h | h
  · rw [cont B hT _ (by simpa using h)] at F0
    exact mul_ne_zero (sub_ne_zero.2 fun e => by
      have := congrArg re e; simp at this; linarith) (Complex.exp_ne_zero _) F0
  · rw [← h] at F0
    exact pole B hn u hα hT (by simpa using F0)
theorem js (hE : ConjugateRankinSelbergEntire) (hF : FacEx) : JacquetShalikaBound₂ := fun K _ _ n π S α hn u hα =>
  ⟨fun v hv i => jacquetShalika_norm_sq_lt hE hF hn u hα v hv i, fun s hs => (rankinSelbergData_ex hE hF hn u hα).elim fun B => jacquetShalika_summable_of_subset B
    (Finset.Subset.refl S) s hs⟩
end RankinSelbergTheory.HeckeEigenvalueBound
end
end
section
open NumberField Matrix MeasureTheory ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.HeckeEigenvalueBound
open AutomorphicRepresentationsGL SymplecticTransfer
open LocalHarmonicAnalysis.Sph (HeckeFormulaConstant es ind)
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
theorem heckeConstant_congr_card {T T' : Finset (Fin n)} (h : T.card = T'.card) : HeckeFormulaConstant v T = HeckeFormulaConstant v T' := by
  have c := heckeConstant_mul_sum_eq_one (v := v) T
  have c' := heckeConstant_mul_sum_eq_one (v := v) T'
  rw [h] at c
  have p : (0 : ℝ) < ∑ S ∈ Finset.powersetCard T'.card (Finset.univ : Finset (Fin n)), (δnh v (ind S))⁻¹ := by
    by_contra z; push Not at z
    have := mul_le_mul_of_nonneg_left z (LocalHarmonicAnalysis.Sph.zero_lt_CT (v := v) T).le
    rw [c, mul_zero] at this; linarith
  exact mul_right_cancel₀ p.ne' (c.trans c'.symm)
theorem ind_add_compl (T : Finset (Fin n)) : ind T + ind Tᶜ = ind (Finset.univ : Finset (Fin n)) := by
  funext i; by_cases h : i ∈ T <;> simp [ind, h]
theorem δ_compl (T : Finset (Fin n)) : δnh v (ind Tᶜ) = (δnh v (ind T))⁻¹ := by
  have := LocalHarmonicAnalysis.Sph.δnh_add (v := v) (ind T) (ind Tᶜ)
  rw [ind_add_compl, δ_univ] at this
  exact eq_inv_of_mul_eq_one_right this.symm
theorem ind_rev (T : Finset (Fin n)) : ind (T.map Fin.revPerm.toEmbedding) = ind T ∘ Fin.revPerm := by
  funext i
  simp only [ind, Function.comp_apply, Finset.mem_map_equiv]
  simp
theorem sig_compl {k : ℕ} (hk : k ≤ n) :
    ∑ S ∈ Finset.powersetCard (n - k) (Finset.univ : Finset (Fin n)), (δnh v (ind S))⁻¹ =
      ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), (δnh v (ind S))⁻¹ := by
  have e1 : ∑ S ∈ Finset.powersetCard (n - k) (Finset.univ : Finset (Fin n)), (δnh v (ind S))⁻¹ =
      ∑ U ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), δnh v (ind U) := by
    refine Finset.sum_nbij' (fun S => Sᶜ) (fun U => Uᶜ) (fun S hS => ?_) (fun U hU => ?_) (fun S _ => compl_compl S)
      (fun U _ => compl_compl U) (fun S _ => ?_)
    · simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS ⊢
      rw [Finset.card_compl, Fintype.card_fin, hS]; omega
    · simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hU ⊢
      rw [Finset.card_compl, Fintype.card_fin, hU]
    · rw [δ_compl]
  rw [e1]
  refine Finset.sum_nbij' (fun U => U.map Fin.revPerm.toEmbedding) (fun W => W.map Fin.revPerm.toEmbedding)
    (fun U hU => ?_) (fun W hW => ?_) (fun U _ => ?_) (fun W _ => ?_) (fun U _ => ?_)
  · simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.card_map] at hU ⊢; exact hU
  · simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.card_map] at hW ⊢; exact hW
  · ext i; simp
  · ext i; simp
  · rw [ind_rev, LocalHarmonicAnalysis.Sph.δnh_rev, inv_inv]
theorem heckeConstant_compl (T : Finset (Fin n)) : HeckeFormulaConstant v Tᶜ = HeckeFormulaConstant v T := by
  have c := heckeConstant_mul_sum_eq_one (v := v) T
  have c' := heckeConstant_mul_sum_eq_one (v := v) Tᶜ
  rw [Finset.card_compl, Fintype.card_fin, sig_compl (Finset.card_le_univ T |>.trans_eq (Fintype.card_fin n))] at c'
  have p : (0 : ℝ) < ∑ S ∈ Finset.powersetCard T.card (Finset.univ : Finset (Fin n)), (δnh v (ind S))⁻¹ := by
    by_contra z; push Not at z
    have := mul_le_mul_of_nonneg_left z (LocalHarmonicAnalysis.Sph.zero_lt_CT (v := v) T).le
    rw [c, mul_zero] at this; linarith
  exact mul_right_cancel₀ p.ne' (c'.trans c.symm)
theorem es_card_eq_prod₂ (α : Fin n → ℂ) : es n α = ∏ i, α i := by
  have := Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  rw [Finset.card_univ, Fintype.card_fin] at this
  simp [es, this]
theorem esymm_compl₂ (α : Fin n → ℂ) (h0 : ∀ i, α i ≠ 0) {k : ℕ} (hk : k ≤ n) :
    es (n - k) α = es n α * es k α⁻¹ := by
  rw [es_card_eq_prod₂]
  unfold es
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun S => Sᶜ) (fun U => Uᶜ) (fun S hS => ?_) (fun U hU => ?_) (fun S _ => compl_compl S)
    (fun U _ => compl_compl U) (fun S _ => ?_)
  · simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS ⊢
    rw [Finset.card_compl, Fintype.card_fin, hS]; omega
  · simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hU ⊢
    rw [Finset.card_compl, Fintype.card_fin, hU]
  · simp only [Pi.inv_apply]
    rw [Finset.prod_inv_distrib, ← Finset.prod_compl_mul_prod S]
    have : ∏ i ∈ Sᶜ, α i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => h0 i
    rw [mul_comm (∏ i ∈ Sᶜ, α i), mul_assoc, mul_inv_cancel₀ this, mul_one]
end RankinSelbergTheory.HeckeEigenvalueBound
end
end
section
open NumberField Matrix MeasureTheory ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace RankinSelbergTheory.HeckeEigenvalueBound
open AutomorphicRepresentationsGL SymplecticTransfer
open LocalHarmonicAnalysis.Sph (HeckeFormulaConstant es ind)
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
theorem tμ_add (μ ν : Fin n → ℤ) : tμ n v (μ + ν) = tμ n v μ * tμ n v ν := by
  apply Units.ext
  rw [tμ, tμ, tμ, Units.val_mul, diagonalGL_val, diagonalGL_val, diagonalGL_val, diagonal_mul_diagonal]
  congr 1; funext i
  rw [Pi.add_apply, _root_.zpow_add, Units.val_mul]
theorem tμ_neg_ind (T : Finset (Fin n)) :
    tμ n v (-(ind T)) = (tμ n v (ind (Finset.univ : Finset (Fin n))))⁻¹ * tμ n v (ind Tᶜ) := by
  have e : -(ind T) = -(ind (Finset.univ : Finset (Fin n))) + ind Tᶜ := by
    funext i; by_cases h : i ∈ T <;> simp [ind, h]
  have n1 : tμ n v (-(ind (Finset.univ : Finset (Fin n)))) = (tμ n v (ind (Finset.univ : Finset (Fin n))))⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← tμ_add, neg_add_cancel]
    apply Units.ext; simp [tμ, diagonalGL_val]
  rw [e, tμ_add, n1]
variable {ρ : Rp (GLv (Fin n) v)} {α : Fin n → ℂ} {y : ρ.Y}
theorem cen_eig (hs : Smooth ρ.π) (h : HeckeM ρ α) (hy : ∀ k ∈ IntegralGLSubgroup v (Fin n), ρ.π k y = y) :
    ρ.π (tμ n v (ind (Finset.univ : Finset (Fin n)))) y = es n α • y := by
  have _i : IsProbabilityMeasure (normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ) := haarN_univ_prob
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun l => ?_)
  have := hecke_eig hs h hy l Finset.univ
  have c : ∀ k : IntegralGLSubgroup v (Fin n), l (ρ.π (k.1 * tμ n v (ind Finset.univ)) y) =
      l (ρ.π (tμ n v (ind (Finset.univ : Finset (Fin n)))) y) := fun k => by
    rw [tμ_comm, map_mul, Module.End.mul_apply, hy k k.2]
  simp only [c, integral_const, probReal_univ, one_smul, Finset.card_univ, Fintype.card_fin, heckeConstant_univ,
    Complex.ofReal_one, one_mul] at this
  rw [map_sub, map_smul, this, smul_eq_mul, sub_self]
theorem mul_inv_centralUniformizer_comm (k : GLv (Fin n) v) : k * (tμ n v (ind (Finset.univ : Finset (Fin n))))⁻¹ =
    (tμ n v (ind (Finset.univ : Finset (Fin n))))⁻¹ * k := by
  rw [mul_inv_eq_iff_eq_mul, mul_assoc, tμ_comm, ← mul_assoc, inv_mul_cancel, one_mul]
theorem inv_eig (hs : Smooth ρ.π) (h : HeckeM ρ α) (hy : ∀ k ∈ IntegralGLSubgroup v (Fin n), ρ.π k y = y) (l : ρ.Y →ₗ[ℂ] ℂ)
    (T : Finset (Fin n)) : ∫ k : IntegralGLSubgroup v (Fin n), l (ρ.π (k.1 * tμ n v (-(ind T))) y) ∂normalizedHaar _ Set.univ =
      HeckeFormulaConstant v T * es T.card α⁻¹ * l y := by
  set u := tμ n v (ind (Finset.univ : Finset (Fin n)))
  have h0 := hecke_ne h
  have en : es n α ≠ 0 := by rw [es_card_eq_prod₂]; exact Finset.prod_ne_zero_iff.2 fun i _ => h0 i
  have ce := cen_eig hs h hy
  have ui : ρ.π u⁻¹ y = (es n α)⁻¹ • y := by
    rw [eq_inv_smul_iff₀ en, ← map_smul, ← ce, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
  have := hecke_eig hs h hy (l ∘ₗ ρ.π u⁻¹) Tᶜ
  have c : ∀ k : IntegralGLSubgroup v (Fin n), l (ρ.π (k.1 * tμ n v (-(ind T))) y) =
      (l ∘ₗ ρ.π u⁻¹) (ρ.π (k.1 * tμ n v (ind Tᶜ)) y) := fun k => by
    rw [tμ_neg_ind, ← mul_assoc, mul_inv_centralUniformizer_comm, mul_assoc, map_mul, Module.End.mul_apply]; rfl
  simp only [c]
  rw [this, heckeConstant_compl, LinearMap.comp_apply, ui, map_smul, smul_eq_mul, Finset.card_compl, Fintype.card_fin,
    esymm_compl₂ α h0 (Finset.card_le_univ T |>.trans_eq (Fintype.card_fin n))]
  field_simp
def contragredientViaStar (ρ : Rp (GLv (Fin n) v)) : Rp (GLv (Fin n) v) := ⟨ρ.Y, ρ.π.comp starGLHom⟩
set_option maxHeartbeats 2000000 in
theorem star_int (f : IntegralGLSubgroup v (Fin n) → ℂ) :
    ∫ k, f ⟨starGL k.1, starGL_mem_integralGLSubgroup.2 k.2⟩ ∂normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ = ∫ k, f k ∂normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ := by
  let σ : IntegralGLSubgroup v (Fin n) ≃ₜ IntegralGLSubgroup v (Fin n) :=
    { toFun := fun k => ⟨starGL k.1, starGL_mem_integralGLSubgroup.2 k.2⟩
      invFun := fun k => ⟨starGL k.1, starGL_mem_integralGLSubgroup.2 k.2⟩
      left_inv := fun k => Subtype.ext (starGL_starGL _)
      right_inv := fun k => Subtype.ext (starGL_starGL _)
      continuous_toFun := (continuous_starGL.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_starGL.comp continuous_subtype_val).subtype_mk _ }
  let σh : IntegralGLSubgroup v (Fin n) →* IntegralGLSubgroup v (Fin n) :=
    { toFun := σ, map_one' := Subtype.ext starGL_one, map_mul' := fun a b => Subtype.ext (starGL_mul _ _) }
  have hm : (normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ).map σ = normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ := by
    have : IsProbabilityMeasure ((normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ).map σ) :=
      Measure.isProbabilityMeasure_map σ.continuous.measurable.aemeasurable
    have : ((normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ).map σ).IsHaarMeasure :=
      Measure.isHaarMeasure_map_of_isFiniteMeasure _ σh σ.continuous σ.surjective
    exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure ((normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ).map σ)
      (normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ)
  have mp : MeasurePreserving σ (normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ) (normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ) :=
    ⟨σ.continuous.measurable, hm⟩
  have := mp.integral_comp σ.measurableEmbedding f
  exact this
theorem eig_star (hs : Smooth ρ.π) (h : HeckeM ρ α) (hy : ∀ k ∈ IntegralGLSubgroup v (Fin n), ρ.π k y = y) :
    Eig (contragredientViaStar ρ) y (fun k => es k α⁻¹) := fun l T => by
  let l' : ρ.Y →ₗ[ℂ] ℂ := l
  have := star_int (v := v) (n := n) fun k => l' (ρ.π (k.1 * starGL (tμ n v (ind T))) y)
  show ∫ k : IntegralGLSubgroup v (Fin n), l' (ρ.π (starGL (k.1 * tμ n v (ind T))) y) ∂normalizedHaar _ Set.univ = _
  simp only [starGL_mul]
  rw [this, starGL_tμ]
  have e : (fun i => -ind T i.rev) = -(ind (T.map Fin.revPerm.toEmbedding)) := by
    rw [ind_rev]; rfl
  rw [e, inv_eig hs h hy l', Finset.card_map, heckeConstant_congr_card (Finset.card_map _)]
  rfl
theorem eig_iso {ρ' : Rp (GLv (Fin n) v)} (e : ρ.Y ≃ₗ[ℂ] ρ'.Y) (he : ∀ g y, e (ρ.π g y) = ρ'.π g (e y)) {c : ℕ → ℂ}
    (h : Eig ρ y c) : Eig ρ' (e y) c := fun l T => by
  have := h (l ∘ₗ e.toLinearMap) T
  simpa [he] using this
end RankinSelbergTheory.HeckeEigenvalueBound
end
end
section
open NumberField Matrix MeasureTheory ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace RankinSelbergTheory.HeckeEigenvalueBound
open AutomorphicRepresentationsGL SymplecticTransfer
open LocalHarmonicAnalysis.Sph (HeckeFormulaConstant es ind)
open AutomorphicComparison (Rp GLv)
section loc
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
theorem tμ_neg_mul (T : Finset (Fin n)) : tμ n v (-(ind T)) * tμ n v (ind T) = 1 := by
  rw [← tμ_add, neg_add_cancel]; apply Units.ext; simp [tμ, diagonalGL_val]
set_option maxHeartbeats 1000000 in
theorem dual_inv {ρ ρ' : Rp (GLv (Fin n) v)} {α β : Fin n → ℂ} (g : ρ.Good) (g' : ρ'.Good) (d : IsDual ρ ρ')
    (h : HeckeM ρ α) (h' : HeckeM ρ' β) : ms β = ms α⁻¹ := by
  have _i : IsProbabilityMeasure (normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ) := haarN_univ_prob
  obtain ⟨y', y0, hy'⟩ := h'.1
  obtain ⟨B, B0, hB⟩ := d
  have ex : ∃ a, B a y' ≠ 0 := by
    by_contra! z
    let R : Submodule ℂ ρ'.Y :=
      { carrier := {b | ∀ a, B a b = 0}
        add_mem' := fun ha hb a => (by simp [ha a, hb a])
        zero_mem' := fun a => (by simp)
        smul_mem' := fun c b hb a => (by simp [hb a]) }
    rcases g'.2.2 R (fun k b hb a => by
      show B a (ρ'.π k b) = 0
      rw [← hB k⁻¹, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      exact hb _) with r | r
    · exact y0 ((Submodule.eq_bot_iff R).1 r y' z)
    · exact B0 (LinearMap.ext fun a => LinearMap.ext fun b => by
        have : b ∈ R := r ▸ Submodule.mem_top
        simpa using this a)
  obtain ⟨a, ha⟩ := ex
  let D : LocalHarmonicAnalysis.GelfandKazhdan.AD ρ.π (IntegralGLSubgroup v (Fin n)) fun _ => 1 := ⟨g.1, integralGLSubgroup_compact, LocalHarmonicAnalysis.GelfandKazhdan.chr_one _⟩
  set w := LocalHarmonicAnalysis.GelfandKazhdan.av D a
  have hw : ∀ k ∈ IntegralGLSubgroup v (Fin n), ρ.π k w = w := fun k hk => by
    simpa using LocalHarmonicAnalysis.GelfandKazhdan.smul_action_average D hk a
  have bk : ∀ k ∈ IntegralGLSubgroup v (Fin n), ∀ x, B (ρ.π k x) y' = B x y' := fun k hk x => by
    conv_lhs => rw [← hy' k hk]
    rw [hB]
  have bw : ∀ k ∈ IntegralGLSubgroup v (Fin n), ∀ z, B w (ρ'.π k z) = B w z := fun k hk z => by
    conv_lhs => rw [← hw k hk]
    rw [hB]
  have w0 : B w y' ≠ 0 := by
    have := LocalHarmonicAnalysis.GelfandKazhdan.linear_av_eq_integral D a (B.flip y')
    simp only [LinearMap.flip_apply, one_mul] at this
    rw [show (fun k : IntegralGLSubgroup v (Fin n) => B (ρ.π k a) y') = fun _ => B a y' from funext fun k => bk k k.2 a,
      integral_const, probReal_univ, one_smul] at this
    rw [this]; exact ha
  refine multiset_eq_of_esymm_eq₂ fun k hk => ?_
  obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (by simpa using hk)
  have E1 := inv_eig g.1 h hw (B.flip y') T
  have E2 := hecke_eig g'.1 h' hy' (B w) T
  have c1 : ∀ k : IntegralGLSubgroup v (Fin n), B.flip y' (ρ.π (k.1 * tμ n v (-(ind T))) w) = B w (ρ'.π (tμ n v (ind T)) y') :=
    fun k => by
      rw [LinearMap.flip_apply, map_mul, Module.End.mul_apply, bk k k.2, ← hB (tμ n v (ind T)),
        ← Module.End.mul_apply, ← map_mul, mul_eq_one_comm.1 (tμ_neg_mul T), map_one, Module.End.one_apply]
  have c2 : ∀ k : IntegralGLSubgroup v (Fin n), B w (ρ'.π (k.1 * tμ n v (ind T)) y') = B w (ρ'.π (tμ n v (ind T)) y') :=
    fun k => by rw [map_mul, Module.End.mul_apply, bw k k.2]
  simp only [c1, integral_const, probReal_univ, one_smul] at E1
  simp only [c2, integral_const, probReal_univ, one_smul] at E2
  rw [LinearMap.flip_apply, hT] at E1
  rw [hT] at E2
  have c0 : (HeckeFormulaConstant v T : ℂ) ≠ 0 := by exact_mod_cast (LocalHarmonicAnalysis.Sph.zero_lt_CT T).ne'
  have := E1.symm.trans E2
  exact (mul_left_cancel₀ c0 (mul_right_cancel₀ w0 this)).symm
end loc
end RankinSelbergTheory.HeckeEigenvalueBound
end
end
section
open NumberField Matrix MeasureTheory ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace RankinSelbergTheory.HeckeEigenvalueBound
open AutomorphicRepresentationsGL SymplecticTransfer
open LocalHarmonicAnalysis.Sph (HeckeFormulaConstant es ind)
open AutomorphicComparison (Rp GLv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem sat_dual {π : Cusp K (Fin n)} {S : Finset (Pl K)} {α : Pl K → Fin n → ℂ} (h : Sat π S α) :
    ∃ γ, Sat π.dual S γ ∧ ∀ v ∉ S, ms (γ v) = ms (α v)⁻¹ := by
  have key : ∀ v ∉ S, ∃ γ, HeckeM (π.dual.loc v) γ ∧ ms γ = ms (α v)⁻¹ := fun v hv => by
    obtain ⟨sm, j, y, j0, j1, j2, hy⟩ := sph_vec π v (h v hv)
    have y0 : y ≠ 0 := fun z => j0 (by rw [z, map_zero])
    have il : π.dual.IsLoc v (contragredientViaStar (π.loc v)) :=
      (LocalCoefficients.locF_holds K n π v).2.2.2.2.2.2.1 (contragredientViaStar (π.loc v)) ⟨LinearEquiv.refl ℂ _, fun g y => rfl⟩
    obtain ⟨f, hf⟩ := (LocalCoefficients.locF_holds K n π.dual v).2.2.1 _ il
    have g' := (LocalCoefficients.locF_holds K n π.dual v).1.1
    let ys : (contragredientViaStar (π.loc v)).Y := y
    have fy : f ys ≠ 0 := fun z => y0 (f.injective (z.trans (map_zero f).symm))
    have sy : ∀ k ∈ IntegralGLSubgroup v (Fin n), (π.dual.loc v).π k (f ys) = f ys := fun k hk => by
      rw [← hf k ys]
      show f ((π.loc v).π (starGL k) y) = f y
      rw [hy _ (starGL_mem_integralGLSubgroup.2 hk)]
    obtain ⟨γ, hγ⟩ := hecke_ex g' ⟨f ys, fy, sy⟩
    refine ⟨γ, hγ, multiset_eq_of_esymm_eq₂ fun k hk => ?_⟩
    exact eig_uniq fy (eig_of g'.1 hγ sy) (eig_iso f hf (eig_star sm (h v hv) hy)) hk
  choose! γ h1 h2 using key
  exact ⟨γ, h1, h2⟩
theorem sat_conj {π : Cusp K (Fin n)} (u : π.Unitary) {S : Finset (Pl K)} {α : Pl K → Fin n → ℂ} (h : Sat π S α) :
    ∀ v ∉ S, ms (fun i => conj (α v i)) = ms (α v)⁻¹ := fun v hv => by
  obtain ⟨γ, hγ, hms⟩ := sat_bar h
  have d : IsDual (π.loc v) ((bar π).loc v) := (LocalCoefficients.locF_holds K n π v).2.2.2.2.2.2.2 u (bar π) rfl
  rw [← hms v hv]
  exact dual_inv (LocalCoefficients.locF_holds K n π v).1.1 (LocalCoefficients.locF_holds K n (bar π) v).1.1 d (h v hv) (hγ v hv)
end RankinSelbergTheory.HeckeEigenvalueBound
end
end
section
open NumberField Matrix MeasureTheory ComplexConjugate Complex Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace RankinSelbergTheory.HeckeEigenvalueBound
open AutomorphicRepresentationsGL SymplecticTransfer Polynomial
open LocalHarmonicAnalysis.Sph (HeckeFormulaConstant es ind)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR Xs residueCardNegPow_ne_zero poly_ev qc0)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem sat_ex {m : ℕ} (π : Cusp K (Fin m)) : ∃ (S : Finset (Pl K)) (α : Pl K → Fin m → ℂ), Sat π S α := by
  obtain ⟨α, h⟩ := RankinSelbergTheory.C4.ae_hecke π
  refine ⟨(Filter.eventually_cofinite.1 h).toFinset, α, fun v hv => ?_⟩
  by_contra c
  exact hv ((Set.Finite.mem_toFinset _).2 c)
theorem key_id {π : Cusp K (Fin n)} {S : Finset (Pl K)} {α : Pl K → Fin n → ℂ} (B : IsRankinSelbergFinitePart π S α)
    {γ : Pl K → Fin n → ℂ} (hms : ∀ v ∉ S, ms (γ v) = ms fun i => conj (α v i)) {P : Pl K → ℂ[X]} {C : ℝ}
    (h0 : ∀ v, (P v).eval 0 = 1) (hP : ∀ v ∉ S, P v = RankinSelbergTheory.rankinSelbergEulerPolynomial (α v) (γ v))
    (hCα : ∀ v ∉ S, ∀ i, ‖α v i‖ ≤ qv v ^ C) (hCγ : ∀ v ∉ S, ∀ j, ‖γ v j‖ ≤ qv v ^ C) {Q f : ℂ → ℂ}
    (dQ : Differentiable ℂ Q) (df : Differentiable ℂ f) (hf : LfK P Q f) (s : ℂ) :
    (s - 1) * (f s * ∏ v ∈ S, (P v).eval (Xs v s)) = Q s * FT B S s := by
  obtain ⟨x₀, he, -⟩ := B.e S (Finset.Subset.refl S)
  have E := euler_link h0 hP hCα hCγ hf
  have := RankinSelbergTheory.C4.ext_lR (f := fun s => (s - 1) * (f s * ∏ v ∈ S, (P v).eval (Xs v s)))
    (g := fun s => Q s * FT B S s) ((differentiable_id.sub_const 1).mul (df.mul (differentiable_prod_localFactor S P)))
    (dQ.mul (differentiable_FT B S)) ((E.and (ev_lR.2 ⟨x₀, fun s h => h⟩)).mono fun s ⟨e1, e2⟩ => by
      rw [e1, FT, he s e2]
      have : (∑' x, lt (qS S) (rs S α) (rs S γ) s x) = ∑' x, DirichletSeriesPositivity.logEulerSeriesTermComplex (qS S) (cS α) s x :=
        tsum_congr fun x => lt_cS hms s x
      rw [this]; ring)
  exact congrFun this s
theorem bar_dual (hE : ConjugateRankinSelbergEntire) (hF : FacEx) {π : Cusp K (Fin n)} (hn : 0 < n) (u : π.Unitary) : bar π = π.dual := by
  obtain ⟨S, α, hα⟩ := sat_ex π
  obtain ⟨B⟩ := rankinSelbergData_ex hE hF hn u hα
  obtain ⟨γ, hγ, hms⟩ := sat_dual hα
  have hms' : ∀ v ∉ S, ms (γ v) = ms fun i => conj (α v i) := fun v hv =>
    (hms v hv).trans (sat_conj u hα v hv).symm
  have ud := u.dual
  obtain ⟨P, Pd, ε, J⟩ := exists_local_factor_data hF hn hn u ud
  obtain ⟨h0, hP⟩ := localFactor_eq_eulerPolynomial_of_unramified hF hn hn u ud hα hγ J
  obtain ⟨C, hCα, hCγ⟩ := exists_common_satake_exponent u ud hα hγ
  have KE := (hE K n n π π.dual P Pd ε hn hn u ud J).2 rfl
  have p := pole B hn u hα (Finset.Subset.refl S)
  have d0 : IsTwistedConjugate π π.dual 0 := by
    by_cases hd : ∃ t, IsTwistedConjugate π π.dual t
    · obtain ⟨t, ht⟩ := hd
      obtain ⟨f, fd, -, hf⟩ := KE (fun s => s - 1 - t * I) (Or.inr ⟨t, ht, rfl⟩)
      have k1 := key_id B hms' h0 hP hCα hCγ (by fun_prop) fd hf 1
      simp only [sub_self, zero_mul, zero_sub] at k1
      have : (t : ℂ) * I = 0 := by
        rcases mul_eq_zero.1 k1.symm with z | z
        · simpa using z
        · exact absurd z p
      have t0 : t = 0 := by simpa using this
      exact t0 ▸ ht
    · push Not at hd
      obtain ⟨f, fd, -, hf⟩ := KE 1 (Or.inl ⟨hd, rfl⟩)
      have k1 := key_id B hms' h0 hP hCα hCγ (differentiable_const 1) fd hf 1
      simp only [sub_self, zero_mul, Pi.one_apply, one_mul] at k1
      exact absurd k1.symm p
  refine Subtype.ext (Submodule.ext fun (φ : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) => ?_)
  rw [mem_bar, d0 φ]
  have : (fun g => conj (φ g * (ad g : ℂ) ^ (((0 : ℝ) : ℂ) * I))) = star φ := by funext g; simp
  rw [this]
theorem isTwistedConjugate_iff_isTwistedContragredient (hE : ConjugateRankinSelbergEntire) (hF : FacEx) {π π' : Cusp K (Fin n)} (hn : 0 < n) (u : π.Unitary) (t : ℝ) :
    IsTwistedConjugate π π' t ↔ Du π π' t := by
  have bd := bar_dual hE hF hn u
  let d : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ := fun g => (abI (adelicDet g) : ℂ) ^ ((t : ℂ) * I)
  let d' : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ := fun g => (abI (adelicDet g) : ℂ) ^ (-((t : ℂ) * I))
  have dd : ∀ g, d g * d' g = 1 := fun g => by
    simp only [d, d']
    rw [← Complex.cpow_add _ _ (by exact_mod_cast (ideleNorm_pos₂ _).ne'), add_neg_cancel, Complex.cpow_zero]
  have d0 : ∀ g, d g ≠ 0 := fun g => left_ne_zero_of_mul_eq_one (dd g)
  have adg : ∀ g : AutomorphicRepresentationsGL.GA K (Fin n), (ad g : ℂ) = (abI (adelicDet g) : ℂ) := fun g => rfl
  have key : IsTwistedConjugate π π' t ↔ (π'.twAbs (t * I)).1 = (bar π).1 := by
    rw [Cusp.twAbs_val]
    constructor
    · intro h
      ext φ
      rw [mem_bar, Submodule.mem_map]
      constructor
      · rintro ⟨ψ, hψ, rfl⟩
        have := (h ψ).1 hψ
        convert this using 1
        funext g; simp [mulFn, adg, mul_comm]
      · intro hφ
        refine ⟨mulFn d' φ, (h _).2 ?_, ?_⟩
        · convert hφ using 1
          funext g
          simp only [mulFn, LinearMap.coe_mk, AddHom.coe_mk, Pi.star_apply, adg]
          rw [mul_comm (d' g), mul_assoc, mul_comm (d' g), dd, mul_one]; rfl
        · funext g
          simp only [mulFn, LinearMap.coe_mk, AddHom.coe_mk]
          rw [← mul_assoc, dd, one_mul]
    · intro h ψ
      have e : ∀ ψ : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ, (fun g => conj (ψ g * (ad g : ℂ) ^ ((t : ℂ) * I))) = star (mulFn d ψ) :=
        fun ψ => by funext g; simp [mulFn, adg, d, mul_comm]
      rw [e, ← mem_bar, ← h]
      constructor
      · intro hψ; exact Submodule.mem_map_of_mem hψ
      · rintro ⟨ψ', hψ', e'⟩
        have : ψ' = ψ := funext fun g => by
          have := congrFun e' g
          simp only [mulFn, LinearMap.coe_mk, AddHom.coe_mk] at this
          exact mul_left_cancel₀ (d0 g) this
        exact this ▸ hψ'
  rw [key, bd]
  constructor
  · intro h; exact ⟨rfl, Subtype.ext h⟩
  · rintro ⟨h, e⟩; exact congrArg Subtype.val e
end RankinSelbergTheory.HeckeEigenvalueBound
end
end
section
open NumberField ComplexConjugate Complex
noncomputable section
namespace RankinSelbergTheory.HeckeEigenvalueBound
open AutomorphicRepresentationsGL
def NonvanishingOnLineOne : Prop := ∀ (K : Type) [Field K] [NumberField K] (n m : ℕ) (π : Cusp K (Fin n)) (π' : Cusp K (Fin m))
  (S : Finset (Pl K)) (α : Pl K → Fin n → ℂ) (β : Pl K → Fin m → ℂ) (Q f : ℂ → ℂ), 0 < n → 0 < m →
  π.Unitary → π'.Unitary → Sat π S α → Sat π' S β → ((n ≠ m ∧ Q = 1) ∨ ∃ h : m = n, IsPoleCancellingFactor π (h ▸ π') Q) →
  Differentiable ℂ f → (∀ s : ℂ, 1 < s.re → f s = Q s * cexp (∑' x, lt (qS S) (rs S α) (rs S β) s x)) →
  ∀ s : ℂ, s.re = 1 → f s ≠ 0
end RankinSelbergTheory.HeckeEigenvalueBound
end
end
section
open NumberField Matrix MeasureTheory ComplexConjugate Complex Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.HeckeEigenvalueBound
open AutomorphicRepresentationsGL SymplecticTransfer Polynomial
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR Xs residueCardNegPow_ne_zero poly_ev qc0)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
theorem ser_anti {P : Type} {q : P → ℝ} {c : P → ℕ → ℝ} (hq : ∀ v, 1 ≤ q v) (hc : ∀ v k, 0 ≤ c v k) {σ σ' : ℝ}
    (h : σ ≤ σ') (x) : DirichletSeriesPositivity.logEulerSeriesTerm q c σ' x ≤ DirichletSeriesPositivity.logEulerSeriesTerm q c σ x := by
  have := norm_complexSeriesTerm_le hq hc (s := (σ' : ℂ)) (σ := σ) (by simpa using h) x
  refine le_trans (le_of_eq ?_) this
  have q0 : 0 < q x.1 := zero_lt_one.trans_le (hq x.1)
  unfold DirichletSeriesPositivity.logEulerSeriesTermComplex DirichletSeriesPositivity.logEulerSeriesTerm
  rw [norm_div, norm_mul, norm_cpow_eq_rpow_re_of_pos q0, Complex.norm_real, Real.norm_of_nonneg (hc _ _),
    show ‖((x.2 : ℂ) + 1)‖ = x.2 + 1 by norm_cast]
  congr 2; simp
theorem lt_le_ser (S : Finset (Pl K)) (α : Pl K → Fin n → ℂ) (β : Pl K → Fin m → ℂ) (s : ℂ) (x) :
    ‖lt (qS S) (rs S α) (rs S β) s x‖ ≤ (DirichletSeriesPositivity.logEulerSeriesTerm (qS S) (cS α) s.re x + DirichletSeriesPositivity.logEulerSeriesTerm (qS S) (cS β) s.re x) / 2 := by
  have q0 : 0 < qS S x.1 := zero_lt_two.trans_le (qS2 S x.1)
  simp only [lt, DirichletSeriesPositivity.logEulerSeriesTerm, cS, rs]
  rw [norm_div, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos q0, show ‖((x.2 : ℂ) + 1)‖ = x.2 + 1 by norm_cast]
  have e : (-(((x.2 : ℂ) + 1) * s)).re = -((x.2 + 1) * s.re) := by simp
  rw [e]
  have r0 : 0 ≤ qS S x.1 ^ (-((x.2 + 1 : ℝ) * s.re)) := (Real.rpow_pos_of_pos q0 _).le
  have k0 : (0 : ℝ) < x.2 + 1 := by positivity
  have am : ‖tp (α x.1.1) (x.2 + 1)‖ * ‖tp (β x.1.1) (x.2 + 1)‖ ≤
      (‖tp (α x.1.1) (x.2 + 1)‖ ^ 2 + ‖tp (β x.1.1) (x.2 + 1)‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖tp (α x.1.1) (x.2 + 1)‖ - ‖tp (β x.1.1) (x.2 + 1)‖)]
  have := mul_le_mul_of_nonneg_right am r0
  calc ‖tp (α x.1.1) (x.2 + 1)‖ * ‖tp (β x.1.1) (x.2 + 1)‖ * qS S x.1 ^ (-((x.2 + 1 : ℝ) * s.re)) / (x.2 + 1)
      ≤ (‖tp (α x.1.1) (x.2 + 1)‖ ^ 2 + ‖tp (β x.1.1) (x.2 + 1)‖ ^ 2) / 2 * qS S x.1 ^ (-((x.2 + 1 : ℝ) * s.re)) /
        (x.2 + 1) := div_le_div_of_nonneg_right this k0.le
    _ = _ := by ring
theorem logSeries_differentiableOn_one_lt_re {S : Finset (Pl K)} {α : Pl K → Fin n → ℂ} {β : Pl K → Fin m → ℂ}
    (ha : ∀ s : ℝ, 1 < s → Summable (DirichletSeriesPositivity.logEulerSeriesTerm (qS S) (cS α) s)) (hb : ∀ s : ℝ, 1 < s → Summable (DirichletSeriesPositivity.logEulerSeriesTerm (qS S) (cS β) s)) :
    (∀ s : ℂ, 1 < s.re → Summable (lt (qS S) (rs S α) (rs S β) s)) ∧
      DifferentiableOn ℂ (fun s => ∑' x, lt (qS S) (rs S α) (rs S β) s x) {s | 1 < s.re} := by
  have q1 := q1S (K := K) S
  refine ⟨fun s hs => Summable.of_norm_bounded (((ha _ hs).add (hb _ hs)).div_const 2) (lt_le_ser S α β s), ?_⟩
  intro s0 h0
  obtain ⟨σ1, h1, h2⟩ := exists_between (show 1 < s0.re from h0)
  have := differentiableOn_tsum_of_summable_norm (((ha _ h1).add (hb _ h1)).div_const 2)
    (F := fun x s => lt (qS S) (rs S α) (rs S β) s x) (fun x => Differentiable.differentiableOn (by
      unfold lt
      have : (qS S x.1 : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_two.trans_le (qS2 S x.1)).ne'
      exact ((((differentiable_id.const_mul _).neg.const_cpow (.inl this)).const_mul _).div_const _)))
    (hp_open σ1) fun x w hw => (lt_le_ser S α β w x).trans (by
      have hw : σ1 ≤ w.re := le_of_lt hw
      gcongr
      · exact ser_anti q1 cS_nn hw x
      · exact ser_anti q1 cS_nn hw x)
  exact (this.differentiableAt ((hp_open σ1).mem_nhds h2)).differentiableWithinAt
end RankinSelbergTheory.HeckeEigenvalueBound
end
end
section
open NumberField Matrix MeasureTheory ComplexConjugate Complex Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.HeckeEigenvalueBound
open AutomorphicRepresentationsGL SymplecticTransfer Polynomial
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR Xs residueCardNegPow_ne_zero poly_ev qc0)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
theorem poly_prod {f : ℂ → ℂ} (hf : Poly f) (S : Finset (Pl K)) (P : Pl K → ℂ[X]) :
    Poly fun s => f s * ∏ v ∈ S, (P v).eval (Xs v s) := fun a b => by
  obtain ⟨C, N, hC⟩ := hf a b
  have ex : ∀ v : Pl K, ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Metric.closedBall (0 : ℂ) (qv v ^ (-a)), ‖(P v).eval z‖ ≤ M := fun v => by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (qv v ^ (-a))).exists_bound_of_continuousOn
      (P v).continuous.continuousOn
    exact ⟨max M 0, le_max_right _ _, fun z hz => (hM z hz).trans (le_max_left _ _)⟩
  choose M M0 hM using ex
  refine ⟨C * ∏ v ∈ S, M v, N, fun s h1 h2 => ?_⟩
  have bX : ∀ v ∈ S, ‖(P v).eval (Xs v s)‖ ≤ M v := fun v _ => hM v _ (by
    rw [Metric.mem_closedBall, dist_zero_right, LocalHarmonicAnalysis.MirabolicRankinSelberg.Xs, norm_cpow_eq_rpow_re_of_pos (residueCard_pos₃ v), neg_re]
    exact Real.rpow_le_rpow_of_exponent_le (one_lt_residueCard₇ v).le (by linarith))
  rw [norm_mul, norm_prod]
  have p : ∏ v ∈ S, ‖(P v).eval (Xs v s)‖ ≤ ∏ v ∈ S, M v := Finset.prod_le_prod₀ (fun v _ => norm_nonneg _) bX
  have c0 : 0 ≤ C * (1 + |s.im|) ^ N := (norm_nonneg _).trans (hC s h1 h2)
  calc ‖f s‖ * ∏ v ∈ S, ‖(P v).eval (Xs v s)‖ ≤ C * (1 + |s.im|) ^ N * ∏ v ∈ S, M v :=
        mul_le_mul (hC s h1 h2) p (Finset.prod_nonneg fun v _ => norm_nonneg _) c0
    _ = _ := by ring
theorem cont_pair {S : Finset (Pl K)} {α : Pl K → Fin n → ℂ} {β : Pl K → Fin m → ℂ} {P : Pl K → ℂ[X]} {C : ℝ}
    (h0 : ∀ v, (P v).eval 0 = 1) (hP : ∀ v ∉ S, P v = RankinSelbergTheory.rankinSelbergEulerPolynomial (α v) (β v))
    (hCα : ∀ v ∉ S, ∀ i, ‖α v i‖ ≤ qv v ^ C) (hCβ : ∀ v ∉ S, ∀ j, ‖β v j‖ ≤ qv v ^ C)
    (hd : DifferentiableOn ℂ (fun s => ∑' x, lt (qS S) (rs S α) (rs S β) s x) {s | 1 < s.re})
    {Q f : ℂ → ℂ} (dQ : Differentiable ℂ Q) (df : Differentiable ℂ f) (hf : LfK P Q f) (s : ℂ) (hs : 1 < s.re) :
    f s * ∏ v ∈ S, (P v).eval (Xs v s) = Q s * cexp (∑' x, lt (qS S) (rs S α) (rs S β) s x) := by
  obtain ⟨x₀, hx⟩ := ev_lR.1 (euler_link h0 hP hCα hCβ hf)
  have m : max 1 x₀ < (((max 1 x₀ + 1 : ℝ) : ℂ)).re := by simp
  exact ((df.mul (differentiable_prod_localFactor S P)).differentiableOn.analyticOnNhd (hp_open 1)).eqOn_of_preconnected_of_eventuallyEq
    ((dQ.differentiableOn.mul hd.cexp).analyticOnNhd (hp_open 1)) (convex_halfSpace_re_gt 1).isPreconnected
    ((le_max_left _ _).trans_lt m)
    (mem_of_superset ((hp_open _).mem_nhds m) fun s hs => hx s ((le_max_right _ _).trans_lt hs)) hs
end RankinSelbergTheory.HeckeEigenvalueBound
end
end
section
open NumberField Matrix MeasureTheory ComplexConjugate Complex Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.HeckeEigenvalueBound
open AutomorphicRepresentationsGL SymplecticTransfer Polynomial
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR Xs residueCardNegPow_ne_zero poly_ev qc0)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
theorem jacquetShalika_summable_of_unitary (hE : ConjugateRankinSelbergEntire) (hF : FacEx) {π : Cusp K (Fin n)} (hn : 0 < n) (u : π.Unitary) {S : Finset (Pl K)}
    {α : Pl K → Fin n → ℂ} (hα : Sat π S α) : ∀ s : ℝ, 1 < s → Summable (DirichletSeriesPositivity.logEulerSeriesTerm (qS S) (cS α) s) := fun s hs =>
  (rankinSelbergData_ex hE hF hn u hα).elim fun B => jacquetShalika_summable_of_subset B (Finset.Subset.refl S) s hs
theorem norm_satake_mul_cpow_lt_one (hE : ConjugateRankinSelbergEntire) (hF : FacEx) {π : Cusp K (Fin n)} {π' : Cusp K (Fin m)} (hn : 0 < n) (hm : 0 < m)
    (u : π.Unitary) (u' : π'.Unitary) {S : Finset (Pl K)} {α : Pl K → Fin n → ℂ} {β : Pl K → Fin m → ℂ}
    (hα : Sat π S α) (hβ : Sat π' S β) {s : ℂ} (hs : 1 < s.re) (v : {v : Pl K // v ∉ S}) (i : Fin n) (j : Fin m) :
    ‖rs S α v i * rs S β v j * (qS S v : ℂ) ^ (-s)‖ < 1 := by
  have a := jacquetShalika_norm_sq_lt hE hF hn u hα v.1 v.2 i
  have b := jacquetShalika_norm_sq_lt hE hF hm u' hβ v.1 v.2 j
  have q1 : 1 < qS S v := one_lt_residueCard₇ v.1
  have q0 : 0 < qS S v := by linarith
  rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos q0, neg_re]
  have ab : ‖rs S α v i‖ * ‖rs S β v j‖ < qS S v := by
    have h1 : (‖rs S α v i‖ * ‖rs S β v j‖) ^ 2 < qS S v ^ 2 := by
      rw [mul_pow]
      calc ‖rs S α v i‖ ^ 2 * ‖rs S β v j‖ ^ 2 ≤ ‖rs S α v i‖ ^ 2 * qS S v :=
            mul_le_mul_of_nonneg_left b.le (sq_nonneg _)
        _ < qS S v * qS S v := mul_lt_mul_of_pos_right a q0
        _ = _ := by ring
    exact lt_of_pow_lt_pow_left₀ 2 q0.le h1
  have r : qS S v ^ (-s.re) < (qS S v)⁻¹ := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_lt_rpow_of_exponent_lt q1 (by linarith)
  calc ‖rs S α v i‖ * ‖rs S β v j‖ * qS S v ^ (-s.re) < qS S v * (qS S v)⁻¹ := by
        by_cases z : ‖rs S α v i‖ * ‖rs S β v j‖ = 0
        · rw [z, zero_mul]; positivity
        · exact mul_lt_mul'' ab r (by positivity) (Real.rpow_pos_of_pos q0 _).le
    _ = 1 := mul_inv_cancel₀ q0.ne'
end RankinSelbergTheory.HeckeEigenvalueBound
end
end
section
open NumberField Matrix MeasureTheory ComplexConjugate Complex Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.WhittakerEstimates
open AutomorphicRepresentationsGL SymplecticTransfer
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi psi_cont psi_ne psi_unram)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open RankinSelbergTheory.HeckeEigenvalueBound (differentiable_FT rankinSelbergData_ex pole cont jacquetShalika_summable_of_subset lt lt_cS prod_eul norm_complexSeriesTerm_le q1S cS_nn cS qS rs)
section loc
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
theorem schur_conj (μ : Fin n → ℤ) (y : Fin n → ℂ) : schur μ (fun i => conj (y i)) = conj (schur μ y) := by
  have e : ∀ y : Fin n → ℂ, schur μ y = (∏ i, y i) ^ lastZ μ * JT (fun i => μ i - lastZ μ) y := fun _ => rfl
  rw [e, e, JT_map_conj, map_mul, map_zpow₀, map_prod]
theorem cs_conj {ψ : AddChar (Fv F v) Circle} {α : Fin n → ℂ} {W : GL (Fin n) (Fv F v) → ℂ} (h : IsCasselmanShalika ψ α W) :
    IsCasselmanShalika ψ⁻¹ (fun i => conj (α i)) (fun g => conj (W g)) := fun u μ k hk hu => by
  show conj (W (u * tμ n v μ * k)) = _
  rw [h u μ k hk hu, map_mul, AddChar.inv_apply', Circle.coe_inv_eq_conj]
  congr 1
  split_ifs
  · rw [map_mul, schur_conj, Complex.conj_ofReal]
  · simp
end loc
theorem ab_lt {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : a ^ 2 < q) (h2 : b ^ 2 < q) : a * b < q := by
  nlinarith [sq_nonneg (a - b)]
theorem q_le {q σ : ℝ} (hq : 1 ≤ q) (h : 1 < σ) : q ≤ q ^ σ := by
  simpa using Real.rpow_le_rpow_of_exponent_le hq h.le
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem finPart (hE : ConjugateRankinSelbergEntire) (hF : FacEx) (π : Cusp K (Fin n))
    (W : ∀ v : Pl K, GLv (Fin n) v → ℂ) (hn : 0 < n) (u : π.Unitary) (hW : Adm true π W) :
    ∃ (T : Finset (Pl K)) (F : ℂ → ℂ), Differentiable ℂ F ∧ F 1 ≠ 0 ∧
      (∀ v ∉ T, W v 1 = 1 ∧ ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), ∀ g, W v (g * k) = W v g) ∧
      ∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ T} =>
        PsiE (W v.1) (fun g => conj (W v.1 g)) (SymplecticTransfer.integralVectorIndicator n v.1) s) (F s / (s - 1)) := by
  classical
  obtain ⟨S, α, hα⟩ := RankinSelbergTheory.GammaVerticalStrips.ex_sat π
  have e := hW.2.and (psi_unram (F := K))
  let T : Finset (Pl K) := S ∪ e.toFinset
  have hT : S ⊆ T := Finset.subset_union_left
  have nS : ∀ v ∉ T, v ∉ S := fun v hv z => hv (hT z)
  have good : ∀ v ∉ T, (W v 1 = 1 ∧ ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), ∀ g, W v (g * k) = W v g) ∧ Unram v (psi v) :=
    fun v hv => by_contra fun z => hv (Finset.mem_union_right _ ((Set.Finite.mem_toFinset e).2 z))
  obtain ⟨B⟩ := rankinSelbergData_ex hE hF hn u hα
  have hjs := (RankinSelbergTheory.HeckeEigenvalueBound.js hE hF K n π S α hn u hα).1
  have cs : ∀ v ∉ T, IsCasselmanShalika (psi v) (α v) (W v) := fun v hv => cs_of_fix (RankinSelbergTheory.C4.gw hF hn u v) (hα v (nS v hv))
    (good v hv).2 (RankinSelbergTheory.C4.ψt v ▸ (hW.1 v)) (good v hv).1.1 (good v hv).1.2
  refine ⟨T, RankinSelbergTheory.HeckeEigenvalueBound.FT B T, differentiable_FT B T, pole B hn u hα hT, fun v hv => (good v hv).1, fun s hs => ?_⟩
  let γ : Pl K → Fin n → ℂ := fun v i => conj (α v i)
  have hms : ∀ v ∉ T, ms (γ v) = ms fun i => conj (α v i) := fun _ _ => rfl
  have hlt := lt_cS (S := T) hms s
  have hsum : Summable (lt (qS T) (rs T α) (rs T γ) s) :=
    Summable.of_norm_bounded (jacquetShalika_summable_of_subset B hT s.re hs) fun x => by
      rw [hlt]; exact norm_complexSeriesTerm_le (q1S T) cS_nn le_rfl x
  have hab : ∀ v ∉ T, ∀ i j, ‖α v i * γ v j‖ < qv v ^ s.re := fun v hv i j => by
    rw [norm_mul, show ‖γ v j‖ = ‖α v j‖ from Complex.norm_conj _]
    exact (ab_lt (norm_nonneg _) (norm_nonneg _) (hjs v (nS v hv) i) (hjs v (nS v hv) j)).trans_le
      (q_le (one_lt_residueCard₇ v).le hs)
  have hb : ∀ v i j, ‖rs T α v i * rs T γ v j * ((qS T v : ℝ) : ℂ) ^ (-s)‖ < 1 := fun v i j => by
    have q0 : 0 < qS T v := residueCard_pos₃ v.1
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos q0, neg_re, Real.rpow_neg q0.le]
    have := hab v.1 v.2 i j
    exact (mul_inv_lt_iff₀ (Real.rpow_pos_of_pos q0 _)).2 (by simpa using this)
  have P := prod_eul (fun v => (residueCard_pos₃ v.1 : 0 < qS T v)) (rs T α) (rs T γ) hsum hb
  have e1 : RankinSelbergTheory.HeckeEigenvalueBound.FT B T s / (s - 1) = cexp (∑' x, lt (qS T) (rs T α) (rs T γ) s x) := by
    have s1 : s - 1 ≠ 0 := fun z => by
      have : s.re = 1 := by simpa using congrArg re (sub_eq_zero.1 z)
      linarith
    rw [cont B hT s hs, mul_div_cancel_left₀ _ s1]
    exact congrArg cexp (tsum_congr fun x => (hlt x).symm)
  rw [e1]
  convert P using 2 with v
  exact psiE_eq_inv_eulerFactor (cs v.1 v.2) (cs_conj (cs v.1 v.2)) (fun i => hecke_ne (hα v.1 (nS _ v.2)) i)
    (fun i => (map_ne_zero _).2 (hecke_ne (hα v.1 (nS _ v.2)) i)) (hab v.1 v.2)
end RankinSelbergTheory.WhittakerEstimates
end
end
section
open NumberField Matrix MeasureTheory ComplexConjugate Complex Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.PrimeSeriesDivergence
open AutomorphicRepresentationsGL SymplecticTransfer Polynomial HeckeEigenvalueBound
open LocalHarmonicAnalysis.Sph (HeckeFormulaConstant es ind)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR Xs residueCardNegPow_ne_zero poly_ev qc0)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ} {S : Finset (Pl K)} {α : Pl K → Fin n → ℂ} {β : Pl K → Fin m → ℂ}
theorem not_sum' (hn : 0 < n) {T : Finset (Pl K)} {α : Pl K → Fin n → ℂ} (hα : ∀ v ∉ T, ‖es n (α v)‖ = 1) :
    ¬ Summable (DirichletSeriesPositivity.logEulerSeriesTerm (qS T) (cS α) (1 / n)) := by
  intro z
  have nn : ∀ x, 0 ≤ DirichletSeriesPositivity.logEulerSeriesTerm (qS T) (cS α) (1 / n) x := fun x => by
    unfold DirichletSeriesPositivity.logEulerSeriesTerm cS
    have : 0 < qS T x.1 := zero_lt_two.trans_le (qS2 T x.1)
    positivity
  have z2 := ((summable_prod_of_nonneg nn).1 z).2
  set c : ℝ := (((2 : ℝ) ^ (n + 1))⁻¹) ^ 2 / n
  have c0 : 0 < c := by positivity
  refine not_sum_inv T (Summable.of_nonneg_of_le (fun v => (inv_pos.2 (zero_lt_two.trans_le (qS2 T v))).le)
    (fun v => ?_) (z2.mul_left c⁻¹))
  obtain ⟨k, k1, kn, hk⟩ := newton (α v.1) hn (hα v.1 v.2)
  have q2 := qS2 T v
  have q0 : 0 < qS T v := by linarith
  have one := ((summable_prod_of_nonneg nn).1 z).1 v
  have le1 : DirichletSeriesPositivity.logEulerSeriesTerm (qS T) (cS α) (1 / n) (v, k - 1) ≤ ∑' j, DirichletSeriesPositivity.logEulerSeriesTerm (qS T) (cS α) (1 / n) (v, j) :=
    one.le_tsum (k - 1) fun j _ => nn _
  have kk : ((k - 1 : ℕ) : ℝ) + 1 = k := by
    rw [Nat.cast_sub k1]; push_cast; ring
  have low : c * (qS T v)⁻¹ ≤ DirichletSeriesPositivity.logEulerSeriesTerm (qS T) (cS α) (1 / n) (v, k - 1) := by
    simp only [DirichletSeriesPositivity.logEulerSeriesTerm, cS, kk, Nat.sub_add_cancel k1]
    have kp : (0 : ℝ) < k := by exact_mod_cast k1
    have kn' : (k : ℝ) ≤ n := by exact_mod_cast kn
    have np : (0 : ℝ) < n := by exact_mod_cast hn
    have e1 : (qS T v)⁻¹ ≤ qS T v ^ (-((k : ℝ) * (1 / n))) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by
        rw [neg_le_neg_iff, mul_one_div, div_le_one np]; exact kn')
    have e2 : (((2 : ℝ) ^ (n + 1))⁻¹) ^ 2 ≤ ‖tp (α v.1) k‖ ^ 2 := pow_le_pow_left₀ (by positivity) hk.le 2
    have e3 : (1 : ℝ) / n ≤ 1 / k := one_div_le_one_div_of_le kp kn'
    calc c * (qS T v)⁻¹ = (((2 : ℝ) ^ (n + 1))⁻¹) ^ 2 * (qS T v)⁻¹ * (1 / n) := by simp only [c]; ring
      _ ≤ ‖tp (α v.1) k‖ ^ 2 * qS T v ^ (-((k : ℝ) * (1 / n))) * (1 / k) := by
          gcongr
      _ = _ := by ring
  calc (qS T v)⁻¹ = c⁻¹ * (c * (qS T v)⁻¹) := by field_simp
    _ ≤ c⁻¹ * ∑' j, DirichletSeriesPositivity.logEulerSeriesTerm (qS T) (cS α) (1 / n) (v, j) :=
        mul_le_mul_of_nonneg_left (low.trans le1) (inv_pos.2 c0).le
theorem q0 (v : {v : Pl K // v ∉ S}) : (qS S v : ℂ) ≠ 0 := qc0
theorem complexSeriesTerm_ofReal {c} (σ : ℝ) (x) : DirichletSeriesPositivity.logEulerSeriesTermComplex (qS S) c σ x = DirichletSeriesPositivity.logEulerSeriesTerm (qS S) c σ x := by
  simp only [DirichletSeriesPositivity.logEulerSeriesTermComplex, DirichletSeriesPositivity.logEulerSeriesTerm, ofReal_div, ofReal_mul, ofReal_cpow (residueCard_pos₃ x.1.1).le]; push_cast; rfl
theorem summable_complexSeriesTerm (h : ∀ s : ℝ, 1 < s → Summable (DirichletSeriesPositivity.logEulerSeriesTerm (qS S) (cS α) s)) {s : ℂ} (hs : 1 < s.re) :
    Summable (DirichletSeriesPositivity.logEulerSeriesTermComplex (qS S) (cS α) s) := (h _ hs).of_norm_bounded (norm_complexSeriesTerm_le (q1S S) cS_nn le_rfl)
theorem summable_logSeries_of_one_lt_re (h : ∀ s : ℝ, 1 < s → Summable (DirichletSeriesPositivity.logEulerSeriesTerm (qS S) (cS α) s))
    (h' : ∀ s : ℝ, 1 < s → Summable (DirichletSeriesPositivity.logEulerSeriesTerm (qS S) (cS β) s)) {s : ℂ} (hs : 1 < s.re) :
    Summable (lt (qS S) (rs S α) (rs S β) s) := ((h _ hs).add (h' _ hs)).of_norm_bounded fun x => by
  have p := residueCard_pos₃ x.1.1
  simp only [lt, DirichletSeriesPositivity.logEulerSeriesTerm, cS, norm_div, norm_mul, norm_cpow_eq_rpow_re_of_pos p, show ‖((x.2 : ℂ) + 1)‖ = x.2 + 1 by norm_cast,
    show (-(((x.2 : ℂ) + 1) * s)).re = -((x.2 + 1) * s.re) by simp, ← add_div, ← add_mul]
  gcongr
  nlinarith [sq_nonneg (‖tp (α x.1.1) (x.2 + 1)‖ - ‖tp (β x.1.1) (x.2 + 1)‖), norm_nonneg (tp (α x.1.1) (x.2 + 1)),
    norm_nonneg (tp (β x.1.1) (x.2 + 1))]
theorem conj_residueCard_cpow (v : {v : Pl K // v ∉ S}) (z : ℂ) : conj ((qS S v : ℂ) ^ z) = (qS S v : ℂ) ^ conj z := by
  rw [cpow_conj _ _ (by rw [arg_ofReal_of_nonneg (residueCard_pos₃ v.1).le]; exact Real.pi_pos.ne), conj_ofReal]
theorem nvA {π : Cusp K (Fin n)} {π' : Cusp K (Fin m)} (hn : 0 < n) (hm : 0 < m) (u : π.Unitary) (u' : π'.Unitary)
    (hα : Sat π S α) (hβ : Sat π' S β) (B : IsRankinSelbergFinitePart π S α) (B' : IsRankinSelbergFinitePart π' S β) {f : ℂ → ℂ} (df : Differentiable ℂ f)
    (e : ∀ s : ℂ, 1 < s.re → f s = cexp (∑' x, lt (qS S) (rs S α) (rs S β) s x)) (t : ℝ) : f (1 + t * I) ≠ 0 := fun z => by
  let γ : Pl K → Fin (n + m) → ℂ := fun v => Fin.append (α v) fun j => conj (β v j) * (qv v : ℂ) ^ (t * I)
  have a := jacquetShalika_summable_of_subset B (Finset.Subset.refl S)
  have b := jacquetShalika_summable_of_subset B' (Finset.Subset.refl S)
  have k : ∀ s x, DirichletSeriesPositivity.logEulerSeriesTermComplex (qS S) (cS γ) s x = DirichletSeriesPositivity.logEulerSeriesTermComplex (qS S) (cS α) s x + DirichletSeriesPositivity.logEulerSeriesTermComplex (qS S) (cS β) s x +
      lt (qS S) (rs S α) (rs S β) (s + t * I) x + conj (lt (qS S) (rs S α) (rs S β) (conj s + t * I) x) := fun s x => by
    have e1 : tp (γ x.1.1) (x.2 + 1) = tp (α x.1.1) (x.2 + 1) +
        conj (tp (β x.1.1) (x.2 + 1)) * (qS S x.1 : ℂ) ^ (((x.2 : ℂ) + 1) * (t * I)) := by
      simp only [tp, γ, Fin.sum_univ_add, Fin.append_left, Fin.append_right, mul_pow, map_sum, map_pow, Finset.sum_mul,
        ← cpow_nat_mul]; push_cast; rfl
    have e3 : (qS S x.1 : ℂ) ^ (((x.2 : ℂ) + 1) * (t * I)) ≠ 0 := fun z => q0 _ ((cpow_eq_zero_iff _ _).1 z).1
    have e4 : conj ((qS S x.1 : ℂ) ^ (((x.2 : ℂ) + 1) * (t * I))) = ((qS S x.1 : ℂ) ^ (((x.2 : ℂ) + 1) * (t * I)))⁻¹ := by
      rw [conj_residueCard_cpow, ← cpow_neg]; simp
    have e5 : (qS S x.1 : ℂ) ^ (-(((x.2 : ℂ) + 1) * (s + t * I))) =
        (qS S x.1 : ℂ) ^ (-(((x.2 : ℂ) + 1) * s)) * ((qS S x.1 : ℂ) ^ (((x.2 : ℂ) + 1) * (t * I)))⁻¹ := by
      rw [← cpow_neg, ← cpow_add _ _ (q0 _)]; congr 1; ring
    have e6 : conj ((qS S x.1 : ℂ) ^ (-(((x.2 : ℂ) + 1) * (conj s + t * I)))) =
        (qS S x.1 : ℂ) ^ (-(((x.2 : ℂ) + 1) * s)) * (qS S x.1 : ℂ) ^ (((x.2 : ℂ) + 1) * (t * I)) := by
      rw [conj_residueCard_cpow, ← cpow_add _ _ (q0 _)]; congr 1; simp; ring
    have e7 : conj ((x.2 : ℂ) + 1) = x.2 + 1 := by simp
    simp only [DirichletSeriesPositivity.logEulerSeriesTermComplex, cS, lt, ← normSq_eq_norm_sq, ← mul_conj, e1, map_mul, map_div₀, e4, e5, e6, e7,
      map_add _ (tp _ _), conj_conj]
    generalize (qS S x.1 : ℂ) ^ (((x.2 : ℂ) + 1) * (t * I)) = U at e3
    generalize (qS S x.1 : ℂ) ^ (-(((x.2 : ℂ) + 1) * s)) = X
    field_simp; ring
  have sm : ∀ s : ℂ, 1 < s.re → _ := fun s hs => And.intro (And.intro (summable_complexSeriesTerm a hs) (summable_complexSeriesTerm b hs)) (And.intro
    (summable_logSeries_of_one_lt_re a b (s := s + t * I) (by simpa using hs)) (summable_logSeries_of_one_lt_re a b (s := conj s + t * I) (by simpa using hs)).star)
  have d1 : Differentiable ℂ fun s => f (s + t * I) := df.comp (by fun_prop)
  have d2 : Differentiable ℂ fun s => conj (f (conj s + t * I)) := fun s => by
    have := (d1 (conj s)).conj_conj
    rwa [conj_conj] at this
  have ds : ∀ {g : ℂ → ℂ}, Differentiable ℂ g → Differentiable ℂ (dslope g 1) := fun d =>
    differentiableOn_univ.1 ((differentiableOn_dslope univ_mem).2 d.differentiableOn)
  refine not_sum' (T := S) (α := γ) (by omega) (fun v hv => ?_) (DirichletSeriesPositivity.landauExp _ (qS S) (cS γ) (fun s => HeckeEigenvalueBound.FT B S s * HeckeEigenvalueBound.FT B' S s *
    dslope (fun s => f (s + t * I)) 1 s * dslope (fun s => conj (f (conj s + t * I))) 1 s) 0 2 (q1S S) cS_nn ?_
    ((((differentiable_FT B S).mul (differentiable_FT B' S)).mul (ds d1)).mul (ds d2)).differentiableOn (fun s hs => ?_) _ (by positivity))
  · have p := norm_esymm_top_eq_one hn u (hα v hv)
    have p' := norm_esymm_top_eq_one hm u' (hβ v hv)
    rw [es_card_eq_prod₂, norm_prod] at p p' ⊢
    simp [γ, Fin.prod_univ_add, p, p', norm_cpow_eq_rpow_re_of_pos (residueCard_pos₃ v)]
  · obtain ⟨⟨s1, s2⟩, s3, s4⟩ := sm (2 : ℝ) (by simp)
    exact summable_ofReal.1 ((((s1.add s2).add s3).add s4).congr fun x => (k _ x).symm.trans (complexSeriesTerm_ofReal 2 x))
  · have h1 : 1 < s.re := by linarith
    have s1 : s ≠ 1 := fun e => by simp [e] at h1
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := sm s h1
    have := sub_ne_zero.2 s1
    simp only [← starRingEnd_apply] at a4
    rw [tsum_congr (k s), ((a1.add a2).add a3).tsum_add a4, (a1.add a2).tsum_add a3, a1.tsum_add a2, dslope_of_ne _ s1,
      dslope_of_ne _ s1, slope_def_field, slope_def_field, cont B (Finset.Subset.refl S) s h1, cont B' (Finset.Subset.refl S) s h1,
      e (s + t * I) (by simpa using h1), e (conj s + t * I) (by simpa using h1), map_one, z, ← Complex.exp_conj, conj_tsum]
    simp only [exp_add, map_zero, sub_zero]; field_simp
theorem nvB {π : Cusp K (Fin n)} (B : IsRankinSelbergFinitePart π S α) {τ : ℝ} (h0 : τ ≠ 0) : HeckeEigenvalueBound.FT B S (1 + τ * I) ≠ 0 := fun z => by
  have a := jacquetShalika_summable_of_subset B (Finset.Subset.refl S)
  have d1 : Differentiable ℂ fun s => HeckeEigenvalueBound.FT B S (s + τ * I) := (differentiable_FT B S).comp (by fun_prop)
  have d2 := (differentiableOn_univ.1 ((differentiableOn_dslope (c := 1) univ_mem).2 d1.differentiableOn)).continuous
  have d3 := (differentiable_FT B S).continuous
  let W : ℂ → ℂ := fun s => HeckeEigenvalueBound.FT B S s ^ 3 * (dslope (fun s => HeckeEigenvalueBound.FT B S (s + τ * I)) 1 s / (s + τ * I - 1)) ^ 4 *
    (HeckeEigenvalueBound.FT B S (s + 2 * (τ * I)) / (s + 2 * (τ * I) - 1)) * (s - 1)
  have c : ContinuousAt W 1 := (((d3.continuousAt.pow 3).mul ((d2.continuousAt.div (by fun_prop) (by simp [h0])).pow 4)).mul
    ((d3.comp (by fun_prop)).continuousAt.div (by fun_prop) (by simp [h0]))).mul (by fun_prop)
  have t : Tendsto (fun σ : ℝ => ‖W σ‖) (𝓝[>] 1) (𝓝 0) := by
    simpa [W] using ((c.tendsto.comp (continuous_ofReal.tendsto' 1 1 rfl)).norm.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1)))
  refine absurd (ge_of_tendsto t (eventually_nhdsWithin_of_forall fun σ (hσ : 1 < σ) => show 1 ≤ _ from ?_)) (by norm_num)
  have n1 : (σ : ℂ) ≠ 1 := by exact_mod_cast hσ.ne'
  have n2 : (σ : ℂ) + τ * I - 1 ≠ 0 := fun e => h0 (by simpa using congrArg im e)
  have n3 : (σ : ℂ) + 2 * (τ * I) - 1 ≠ 0 := fun e => h0 (by simpa using congrArg im e)
  have n4 := sub_ne_zero.2 n1
  have s1 := (summable_complexSeriesTerm a (s := σ) hσ).mul_left 3
  have s2 := (summable_complexSeriesTerm a (s := σ + τ * I) (by simpa using hσ)).mul_left 4
  have s3 := summable_complexSeriesTerm a (s := σ + 2 * (τ * I)) (by simpa using hσ)
  have e : W σ = cexp (∑' x, (3 * DirichletSeriesPositivity.logEulerSeriesTermComplex (qS S) (cS α) σ x + 4 * DirichletSeriesPositivity.logEulerSeriesTermComplex (qS S) (cS α) (σ + τ * I) x +
      DirichletSeriesPositivity.logEulerSeriesTermComplex (qS S) (cS α) (σ + 2 * (τ * I)) x)) := by
    rw [(s1.add s2).tsum_add s3, s1.tsum_add s2, tsum_mul_left, tsum_mul_left, exp_add, exp_add,
      show (3 : ℂ) = (3 : ℕ) by simp, show (4 : ℂ) = (4 : ℕ) by simp, exp_nat_mul, exp_nat_mul]
    simp only [W, dslope_of_ne _ n1, slope_def_field, z, sub_zero]
    rw [cont B (Finset.Subset.refl S) σ hσ, cont B (Finset.Subset.refl S) _ (by simpa using hσ),
      cont B (Finset.Subset.refl S) _ (by simpa using hσ), mul_div_cancel_left₀ _ n3, div_right_comm, mul_div_cancel_left₀ _ n2]
    field_simp
  rw [e, norm_exp, Real.one_le_exp_iff, re_tsum ((s1.add s2).add s3)]
  refine tsum_nonneg fun x => ?_
  obtain ⟨w, hw⟩ : ∃ w, w = (qS S x.1 : ℂ) ^ (-(((x.2 : ℂ) + 1) * (τ * I))) := ⟨_, rfl⟩
  have w1 : w.re ^ 2 + w.im ^ 2 = 1 := by
    rw [sq, sq, ← normSq_apply, normSq_eq_norm_sq, hw, norm_cpow_eq_rpow_re_of_pos (residueCard_pos₃ x.1.1)]; simp
  have e1 : DirichletSeriesPositivity.logEulerSeriesTermComplex (qS S) (cS α) (σ + τ * I) x = DirichletSeriesPositivity.logEulerSeriesTermComplex (qS S) (cS α) σ x * w := by
    simp only [DirichletSeriesPositivity.logEulerSeriesTermComplex, hw, mul_add ((x.2 : ℂ) + 1), neg_add, cpow_add _ _ (q0 _)]; ring
  have e2 : DirichletSeriesPositivity.logEulerSeriesTermComplex (qS S) (cS α) (σ + 2 * (τ * I)) x = DirichletSeriesPositivity.logEulerSeriesTermComplex (qS S) (cS α) σ x * (w * w) := by
    simp only [DirichletSeriesPositivity.logEulerSeriesTermComplex, hw, two_mul, mul_add ((x.2 : ℂ) + 1), neg_add, cpow_add _ _ (q0 _)]; ring
  have p := ser_nn (q1S S) (cS_nn (α := α)) σ x
  rw [e1, e2, complexSeriesTerm_ofReal]
  simp only [add_re, mul_re, ofReal_re, ofReal_im, re_ofNat, im_ofNat, mul_im, zero_mul, mul_zero, sub_zero, add_zero]
  nlinarith [mul_nonneg p (sq_nonneg (1 + w.re))]
theorem nv (hE : ConjugateRankinSelbergEntire) (hF : FacEx) : NonvanishingOnLineOne := by
  intro K _ _ n m π π' S α β Q f hn hm u u' hα hβ k df e s hs
  obtain ⟨B⟩ := rankinSelbergData_ex hE hF hn u hα
  obtain ⟨B'⟩ := rankinSelbergData_ex hE hF hm u' hβ
  rw [show s = 1 + s.im * I from Complex.ext (by simp [hs]) (by simp)]
  rcases k with ⟨-, rfl⟩ | ⟨rfl, ⟨-, rfl⟩ | ⟨t, d, rfl⟩⟩
  · exact nvA hn hm u u' hα hβ B B' df (by simpa using e) _
  · exact nvA hn hm u u' hα hβ B B' df (by simpa using e) _
  obtain ⟨_, d⟩ := (isTwistedConjugate_iff_isTwistedContragredient hE hF hn u t).1 d
  obtain ⟨γ, hγ, hms⟩ := sat_dual hα
  have k : ∀ s x, lt (qS S) (rs S α) (rs S β) s x = DirichletSeriesPositivity.logEulerSeriesTermComplex (qS S) (cS α) (s - t * I) x := fun s x => by
    have := GammaVerticalStrips.satake_multiset_twAbs (hβ x.1.1 x.1.2) (z := t * I) (α := γ x.1.1) (by rw [d]; exact hγ x.1.1 x.1.2)
    have e1 : tp (β x.1.1) (x.2 + 1) = conj (tp (α x.1.1) (x.2 + 1)) * (qS S x.1 : ℂ) ^ (((x.2 : ℂ) + 1) * (t * I)) := by
      rw [tp_eq_of_ms_eq this, ← powerSum_conj, tp_eq_of_ms_eq ((sat_conj u hα _ x.1.2).trans (hms _ x.1.2).symm)]
      simp only [tp, mul_pow, Finset.sum_mul, ← cpow_nat_mul]; push_cast; rfl
    simp only [lt, DirichletSeriesPositivity.logEulerSeriesTermComplex, cS, e1, ← normSq_eq_norm_sq, ← mul_conj, mul_sub, neg_sub, sub_eq_add_neg (_ * (t * I)),
      cpow_add _ _ (q0 _)]
    ring
  have := C4.ext_lR df ((differentiable_FT B S).comp (differentiable_id.sub_const (t * I))) (ev_lR.2 ⟨1, fun s hs => by
    rw [e s hs, Function.comp_apply, id, cont B (Finset.Subset.refl S) _ (by simpa using hs), tsum_congr (k s)]; ring⟩)
  rw [this, Function.comp_apply, id, show 1 + s.im * I - t * I = 1 + (s.im - t : ℝ) * I by push_cast; ring]
  by_cases z : s.im - t = 0
  · simpa [z] using pole B hn u hα (Finset.Subset.refl S)
  · exact nvB B z
theorem ent (hE : ConjugateRankinSelbergEntire) (hF : FacEx) (hP : Part) : Ent := by
  intro k _ n m π π' P Pd ε hn hm u u' J
  have J := C4.areFiniteLocalFactors_iff_isLocalFactorData.1 J
  have E := hE k n m π π' P Pd ε hn hm u u' J
  refine ⟨fun h => ?_, fun t d => ?_⟩
  · by_cases e : n = m
    · subst e; exact E.2 rfl 1 (.inl ⟨fun t d => h t ((isTwistedConjugate_iff_isTwistedContragredient hE hF hn u t).1 d), rfl⟩)
    · exact E.1 e
  obtain rfl := d.1
  obtain ⟨f, a, b, c⟩ := E.2 rfl _ (.inr ⟨t, (isTwistedConjugate_iff_isTwistedContragredient hE hF hn u t).2 d, rfl⟩)
  refine ⟨f, a, b, fun z => ?_, c⟩
  obtain ⟨D⟩ := C4.exDat hF crude_holds₂ hn hn u u'
  obtain ⟨g, L, dg, -, l, g0, e⟩ := (hP k n n π π' D.S D.α D.β hn hn u u' D.h D.h').2 t d
  obtain ⟨E, hE⟩ := (D.ep hn hn J).1
  obtain ⟨x, -, hx⟩ := id hE
  have := C4.ext_lR (a.mul (differentiable_prod_localFactor D.S P)) dg (by
    filter_upwards [C4.eventually_eq_of_isFinitePart hE c, ev_lR.2 ⟨x, hx⟩, ev_lR.2 ⟨1, fun _ h => h⟩] with s p q r
    have h1 := C4.hp_mod (S := D.S) (e := fun v => (P v).eval (Xs v s)) (g := Set.mulIndicator {v | v ∉ D.S}
      fun v => (eul (D.α v) (D.β v) ((qv v : ℂ) ^ (-s)))⁻¹) q.2.2 (fun v hv => by
        rw [Set.mulIndicator_of_notMem (by simpa using hv), inv_mul_cancel₀ (q.2.1 v)]) fun v hv => by
        rw [Set.mulIndicator_of_mem (by simpa using hv), (D.unr hn hn J v hv).1, rankinSelbergEulerPolynomial_eval]; rfl
    rw [Pi.mul_apply, p, e s r, mul_assoc, ← h1.unique (hasProd_subtype_iff_mulIndicator.1 (l s r))])
  exact g0 (1 + t * I) (by simp) (by rw [← this, Pi.mul_apply, z, zero_mul])
end RankinSelbergTheory.PrimeSeriesDivergence
end
end
