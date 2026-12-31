import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.LocalFactors
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.LandauLemma
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.AdditiveEulerProduct
import Gln.Functoriality.SmallRank.LFunctions.GL2ConverseTheorem.GaussianFunctionalEquation02
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp.Eu
open AutomorphicRepresentationsGL hiding WBC
open RankinSelbergTheory RankinSelbergTheory.LocalIntegrandEulerProduct
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular)
open SymplecticTransfer (IntegralGLSubgroup UniT supA)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : RankinSelbergTheory.Pl K}
theorem xI0 {m : ℕ} (hm : n ≤ m) (W : GLv (Fin m) v → ℂ) (g : GLv (Fin n) v) : xI 0 W g = W (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb hm g) := by
  have : LocalHarmonicAnalysis.MirabolicRankinSelberg.mM v 0 n Set.univ = 1 := by
    rw [← (LocalHarmonicAnalysis.MirabolicRankinSelberg.isAddHaarMeasure_and_matrixNormBall_zero (v := v) (j := 0) (m := n)).2]; congr 1; exact (Set.eq_univ_of_forall fun x a => a.elim0).symm
  show ∫ x, W (blk m g x) ∂LocalHarmonicAnalysis.MirabolicRankinSelberg.mM v 0 n = _
  simp only [LocalHarmonicAnalysis.MirabolicRankinSelberg.blk_eq hm, show ∀ x : Fin 0 → Fin n → Fv K v, of x = 0 from fun x => funext fun a => a.elim0, LocalHarmonicAnalysis.MirabolicRankinSelberg.lowerUnipotent_zero₃, mul_one,
    integral_const, Measure.real, this]
  simp
theorem localIntegrand_zero_apply (A : ∀ v : RankinSelbergTheory.Pl K, GLv (Fin (n + 1)) v → ℂ) (B : ∀ v : RankinSelbergTheory.Pl K, GLv (Fin n) v → ℂ) (s : ℂ) (v) (g) :
    LocalIntegrand 0 A B s v g = A v (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ g) * B v g * DetNormPower₂ (s - 1 / 2) v g := by
  simp only [LocalIntegrand, fJ, DetNormPower₂, xI0 n.le_succ, zero_mul, pow_zero, Complex.ofReal_one, one_mul]
  congr 2
  push_cast; ring
structure Fam (ψ : ∀ v : RankinSelbergTheory.Pl K, AddChar (Fv K v) Circle) (A : ∀ v : RankinSelbergTheory.Pl K, GLv (Fin (n + 1)) v → ℂ)
    (B : ∀ v : RankinSelbergTheory.Pl K, GLv (Fin n) v → ℂ) : Prop where
  cA : ∀ v, Continuous (A v)
  cB : ∀ v, Continuous (B v)
  nA : ∀ v u, UniT u → ∀ g, A v (u * g) = (ψ v (supA u.val) : ℂ) * A v g
  nB : ∀ v u, UniT u → ∀ g, B v (u * g) = ((ψ v)⁻¹ (supA u.val) : ℂ) * B v g
  aA : AeS A
  aB : AeS B
variable {ψ : ∀ v : RankinSelbergTheory.Pl K, AddChar (Fv K v) Circle} {A : ∀ v : RankinSelbergTheory.Pl K, GLv (Fin (n + 1)) v → ℂ}
  {B : ∀ v : RankinSelbergTheory.Pl K, GLv (Fin n) v → ℂ}
theorem almostEverywhereSpherical_comp_embedding₂ (h : AeS A) : AeS (fun v (g : GLv (Fin n) v) => A v (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ g)) := h.mono fun v a =>
  ⟨by simp [a.1], fun k hk g => by
    show A v (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ (g * k)) = A v (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ g)
    rw [map_mul]; exact a.2 _ (RankinSelbergTheory.LocalIntegrandEulerProduct.emb_K _ hk) _⟩
theorem Fam.integrand_aestronglyMeasurable (H : Fam ψ A B) (s : ℂ) : AeS (LocalIntegrand 0 A B s) := by
  filter_upwards [almostEverywhereSpherical_comp_embedding₂ H.aA, H.aB, localFactor_aestronglyMeasurable (K := K) (n := n) (s - 1 / 2)] with v a b c
  refine ⟨by simp only [localIntegrand_zero_apply, a.1, b.1, c.1, mul_one], fun k hk g => ?_⟩
  simp only [localIntegrand_zero_apply]
  rw [a.2 k hk, b.2 k hk, c.2 k hk]
theorem Fam.cont (H : Fam ψ A B) (s v) : Continuous (LocalIntegrand 0 A B s v) := by
  have : LocalIntegrand 0 A B s v = fun g => A v (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ g) * B v g * DetNormPower₂ (s - 1 / 2) v g := funext (localIntegrand_zero_apply A B s v)
  rw [this]
  exact (((H.cA v).comp (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_cont _)).mul (H.cB v)).mul (pow_cont v _)
theorem Fam.N (H : Fam ψ A B) (s v u) (hu : UniT u) (g) : LocalIntegrand 0 A B s v (u * g) = LocalIntegrand 0 A B s v g := by
  simp only [localIntegrand_zero_apply, DetNormPower₂]
  rw [map_mul, H.nA v _ (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_uni _ hu), LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_sup, H.nB v u hu, Units.val_mul, Matrix.det_mul, hu.det, one_mul,
    AddChar.inv_apply']
  have : (ψ v (supA u.val) : ℂ) * ((ψ v (supA u.val))⁻¹ : Circle) = 1 := by
    rw [Circle.coe_inv_eq_conj, Complex.mul_conj, Circle.normSq_coe]; simp
  linear_combination (A v (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ g) * B v g * ((‖g.val.det‖ : ℝ) : ℂ) ^ (s - 1 / 2)) * this
theorem Fam.mul_whittakerProducts_eq_pureTensor (H : Fam ψ A B) (a b : ArchimedeanGL₃ K n → ℂ) (s : ℂ) (h : G K n) :
    (a h.1 * ∏ᶠ v, A v (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ (cp v h.2))) * (b h.1 * ∏ᶠ v, B v (cp v h.2)) * ((ad h : ℝ) : ℂ) ^ (s - 1 / 2) =
      pW (fun x => a x * b x * ((adI x : ℝ) : ℂ) ^ (s - 1 / 2)) (LocalIntegrand 0 A B s) h := by
  have h1 := finite_mulSupport_cp_of_aeS (almostEverywhereSpherical_comp_embedding₂ H.aA) h.2
  have h2 := finite_mulSupport_cp_of_aeS H.aB h.2
  have h3 := finite_mulSupport_cp_of_aeS (localFactor_aestronglyMeasurable (K := K) (n := n) (s - 1 / 2)) h.2
  have e : ∏ᶠ v, LocalIntegrand 0 A B s v (cp v h.2) =
      (∏ᶠ v, A v (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ (cp v h.2))) * (∏ᶠ v, B v (cp v h.2)) * ∏ᶠ v, DetNormPower₂ (s - 1 / 2) v (cp v h.2) := by
    rw [← finprod_mul_distrib h1 h2, ← finprod_mul_distrib ((h1.union h2).subset (Function.mulSupport_mul _ _)) h3]
    exact finprod_congr fun v => localIntegrand_zero_apply A B s v _
  rw [pW, e, ad_cpow]; ring
theorem Fam.euler (H : Fam ψ A B) {μ : Measure (G K n)} {DN ν c} (E : IsEulerConstant μ DN ν c) (s : ℂ) {f : ArchimedeanGL₃ K n → ℂ}
    (cf : Continuous f) (nf : ∀ u, IsArchimedeanUnitriangular u → ∀ g, f (u * g) = f g)
    (hi : IntegrableOn (pW f (LocalIntegrand 0 A B s)) DN μ) {a : ℂ} (ha : HasProd (fun v => PsiJ (psi v) 0 (A v) (B v) s) a) :
    ∫ g in DN, pW f (LocalIntegrand 0 A B s) g ∂μ = c * (∫ x, f x ∂ν) * a := by
  by_cases h0 : f = 0
  · subst h0; simp [pW]
  by_cases e : ∀ v, LocalIntegrand 0 A B s v ≠ 0
  · obtain ⟨-, -, a', x, y⟩ := (E f (LocalIntegrand 0 A B s) cf nf (H.cont s) (fun v u hu g => H.N s v u hu g) (H.integrand_aestronglyMeasurable s)).1 hi h0 e
    rw [y, x.unique ha]
  · obtain ⟨v, hv⟩ := not_forall_not.1 e
    rw [ha.unique (hasProd_zero_of_exists_eq_zero ⟨v, by rw [← unipotentQuotientIntegral_localIntegrand, hv]; simp [intN]⟩)]
    simp [pW_eq_zero_of_local_eq_zero (H.integrand_aestronglyMeasurable s) f hv]
end UnitaryConverseTheorem.Cp.Eu
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Complex
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp.Eu
open AutomorphicRepresentationsGL hiding WBC
open RankinSelbergTheory RankinSelbergTheory.LocalIntegrandEulerProduct RankinSelbergTheory.C4
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv Rp)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular)
open SymplecticTransfer (IntegralGLSubgroup UniT supA)
open BaseChangeAndInduction.GL2ConverseAnalysis (PolyBoundedInVerticalStrips)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : RankinSelbergTheory.Pl K}
theorem integralMatrix_of_mem_typeLevel {t : SimpleTraceFormula.SimpleSupercuspidalType v n} {r} {g} (h : g ∈ TypeCongruenceSet t r) : SymplecticTransfer.IsIntegralMatrix₃ v g.val := by
  obtain ⟨⟨a, ha, e⟩, b, c⟩ := h
  have ia := (SymplecticTransfer.mem_integralGLSubgroup.1 (t.le ha)).1
  have q1 : (SymplecticTransfer.qv v)⁻¹ ^ r ≤ 1 := pow_le_one₀ (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ v).le) (inv_le_one_of_one_le₀ (SymplecticTransfer.one_lt_residueCard₇ v).le)
  intro i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last =>
      rw [show g.val (Fin.last n) (Fin.last n) = (g.val (Fin.last n) (Fin.last n) - 1) + 1 by ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (c.trans q1) (by simp))
    | cast j => exact (b j).2.trans q1
  | cast i =>
    induction j using Fin.lastCases with
    | last => exact (b i).1.trans q1
    | cast j => have := ia i j; rw [e] at this; simpa using this
theorem K'_le {t : SimpleTraceFormula.SimpleSupercuspidalType v n} {ω f} (L : RamifiedLocalData t ω f) : L.K' ≤ IntegralGLSubgroup v (Fin (n + 1)) := fun k hk =>
  SymplecticTransfer.mem_integralGLSubgroup.2 ⟨integralMatrix_of_mem_typeLevel (by rw [← L.hK]; exact hk), integralMatrix_of_mem_typeLevel (by rw [← L.hK]; exact inv_mem hk)⟩
theorem zetaIntegral_zero_eq_unipotentQuotientIntegral (ψ) (A : GLv (Fin (n + 1)) v → ℂ) (B : GLv (Fin n) v → ℂ) (s : ℂ) :
    PsiJ ψ 0 A B s = intN fun g => A (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ g) * B g * ((‖g.val.det‖ : ℝ) : ℂ) ^ (s - 1 / 2) := by
  simp only [PsiJ]
  congr 1; funext h
  rw [show ∫ x : Fin 0 → Fin n → Fv K v, A (blk (n + 1) h x) ∂SymplecticTransfer.normalizedAddHaar _ {x | ∀ a b, ‖x a b‖ ≤ 1} = xI 0 A h from rfl, xI0 n.le_succ]
  simp only [zero_mul, pow_zero, Complex.ofReal_one, one_mul]
  congr 2
  push_cast; ring
theorem unipotentQuotientIntegral_const_mul {m} (c : ℂ) (f : GLv (Fin m) v → ℂ) : intN (fun g => c * f g) = c * intN f := by
  simp only [intN, integral_const_mul, ← tsum_mul_left]
  exact tsum_congr fun μ => by ring
theorem mono {t : SimpleTraceFormula.SimpleSupercuspidalType v n} {ω f} (L : RamifiedLocalData t ω f) (W' : GLv (Fin n) v → ℂ) : ∃ d : ℝ, 0 < d ∧ ∀ s,
    PsiJ (psi v) 0 (L.w true) W' s = (d : ℂ) ^ (s - 1 / 2) * PsiJ (psi v) 0 (L.w true) W' (1 / 2) := by
  obtain ⟨x, -, hx⟩ := L.sup1
  have d0 : 0 < ‖x.val.det‖ := norm_pos_iff.2 ((Matrix.isUnit_iff_isUnit_det _).1 x.isUnit).ne_zero
  refine ⟨_, d0, fun s => ?_⟩
  rw [zetaIntegral_zero_eq_unipotentQuotientIntegral, zetaIntegral_zero_eq_unipotentQuotientIntegral, ← unipotentQuotientIntegral_const_mul]
  congr 1; funext h
  by_cases z : L.w true (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ h) = 0
  · simp [z]
  obtain ⟨u, k, hk, hu, e⟩ := hx _ z
  have : ‖h.val.det‖ = ‖x.val.det‖ := by
    have := congrArg (fun g : GLv (Fin (n + 1)) v => ‖g.val.det‖) e
    simpa [LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_det, Matrix.det_mul, hu.det, SymplecticTransfer.norm_det_K (K'_le L hk)] using this
  rw [this]; simp; ring
theorem halfPlaneBound_cpow {d : ℝ} (hd : 0 < d) (α a : ℝ) : PolyBoundedInVerticalStrips α fun s => (d : ℂ) ^ ((a : ℂ) * (s - 1 / 2)) := by
  have dc : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd.ne'
  refine ⟨(Differentiable.const_cpow (by fun_prop) (.inl dc)).differentiableOn, fun p q _ =>
    ⟨Real.exp (|Real.log d| * (|a| * (|p| + |q| + 1))), 0, fun s x y => ?_⟩⟩
  rw [norm_cpow_eq_rpow_re_of_pos hd, pow_zero, mul_one, Real.rpow_def_of_pos hd]
  refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have : ((a : ℂ) * (s - 1 / 2)).re = a * (s.re - 1 / 2) := by simp
  rw [this, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_le]; constructor <;> linarith [le_abs_self p, neg_abs_le p, le_abs_self q, neg_abs_le q, abs_nonneg p, abs_nonneg q]
theorem sgn_w {π : Cusp K (Fin n)} (hn : 0 < n) (u : π.Unitary) {w} (h : Fac false π w) (x : ArchimedeanGL₃ K n) :
    w ((centralMinusOne K n).1 * x) * ∏ᶠ v, centralCharacterNegOne (π.loc v) = w x := by
  obtain ⟨D⟩ := exDat RankinSelbergTheory.Main.facEx RankinSelbergTheory.HeckeEigenvalueBound.crude_holds₂ hn hn u u
  choose W a b using fun v => (D.g' v).inv.one
  let W' : ∀ v : RankinSelbergTheory.Pl K, GLv (Fin n) v → ℂ := fun v => if v ∈ D.S then W v else D.W' v
  have p : ∀ v, W' v ∈ Wh (π.loc v) (psi v)⁻¹ ∧ W' v 1 = 1 := fun v => by
    simp only [W']; split_ifs with e
    exacts [⟨a v, b v⟩, ⟨(D.w' v e).1, cs_one (D.w' v e).2⟩]
  obtain ⟨φ, -, s, e⟩ := h W' (D.adm' (fun v => (p v).1) fun v hv => if_neg hv)
  have : PartialWhittakerCoefficient (χb K false) 1 φ (centralMinusOne K n * (x, 1)) = PartialWhittakerCoefficient (χb K false) 1 φ (x, 1) := by
    have iv : ∀ g, φ (centralMinusOne K n * g) = φ g := s.inv _
    simp only [PartialWhittakerCoefficient, ← mul_assoc, mul_comm_centralElement]; simp only [mul_assoc, iv]
  simp only [e, pW, Prod.fst_mul, Prod.snd_mul, mul_one, cp_zz_eq_scalar_neg_one, whittaker_apply_neg_one (D.g' _).good (p _).1, (p _).2, map_one, finprod_one] at this
  exact this
theorem sgn_pow {π : Cusp K (Fin n)} (hn : 0 < n) (u : π.Unitary) {w} (h : Fac false π w) (m : ℕ) (x : ArchimedeanGL₃ K n) :
    w ((centralMinusOne K n).1 ^ m * x) * (∏ᶠ v, centralCharacterNegOne (π.loc v)) ^ m = w x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_assoc, pow_succ, ← mul_assoc (w _), ih, sgn_w hn u h]
theorem neg_scalar {A : Type} [CommRing A] : (-1 : GL (Fin n) A) = GeneralLinearGroup.scalar (Fin n) (-1) :=
  Units.ext (Matrix.ext fun a b => by by_cases e : a = b <;> simp [e])
theorem archimedeanSign_eq_pow : TotallyRealFunctoriality.sgI K n = (centralMinusOne K n).1 ^ n := by
  rw [TotallyRealFunctoriality.sgI, map_pow, Prod.pow_fst, neg_scalar]; rfl
theorem iT_zz_eq_self : iT (centralMinusOne K n) = centralMinusOne K n := by
  show iT (rationalToAdelicGL₄ K _ (GeneralLinearGroup.scalar (Fin n) (-1))) = rationalToAdelicGL₄ K _ (GeneralLinearGroup.scalar (Fin n) (-1))
  rw [iT_ratG]
  congr 1
  exact Units.ext (Matrix.ext fun a b => by
    show (((GeneralLinearGroup.scalar (Fin n) (-1 : Kˣ))⁻¹ : GL (Fin n) K).val) b a = _
    rw [← map_inv, inv_neg_one]
    by_cases e : a = b
    · simp [e]
    · simp [e, Ne.symm e])
theorem tI_zz_mul (y : ArchimedeanGL₃ K n) : tI ((centralMinusOne K n).1 * y) = (centralMinusOne K n).1 * tI y := by
  have e : (centralMinusOne K n).1 * y = (centralMinusOne K n * (y, 1)).1 := rfl
  rw [e, ← antidiagonal_mul_inverseTranspose_fst, adelicInvTranspose_mul, iT_zz_eq_self, ← mul_assoc, mul_comm_centralElement, mul_assoc]; rfl
theorem tI_zz_pow_mul (m : ℕ) (y : ArchimedeanGL₃ K n) : tI ((centralMinusOne K n).1 ^ m * y) = (centralMinusOne K n).1 ^ m * tI y := by
  induction m generalizing y with
  | zero => simp
  | succ m ih => rw [pow_succ, mul_assoc, ih, tI_zz_mul, mul_assoc]
theorem dualWhittaker_archimedeanSign_mul_finprod_sign {π : Cusp K (Fin n)} (hn : 0 < n) (u : π.Unitary) {w} (h : Fac false π w) (x : ArchimedeanGL₃ K n) :
    TotallyRealFunctoriality.dualWhittakerArchimedean w (TotallyRealFunctoriality.sgI K n * x) * (∏ᶠ v, centralCharacterNegOne (π.loc v)) ^ n = TotallyRealFunctoriality.dualWhittakerArchimedean w x := by
  show w (tI (TotallyRealFunctoriality.sgI K n * x)) * _ = w (tI x)
  rw [archimedeanSign_eq_pow, tI_zz_pow_mul, sgn_pow hn u h]
theorem sgn_in {t : SimpleTraceFormula.SimpleSupercuspidalType v n} {ρ : Rp (GLv (Fin n) v)} {l} (g : ρ.Good) (gn : Generic ρ (psi v)) (h : t.In ρ l) :
    centralCharacterNegOne ρ = t.χ (GeneralLinearGroup.scalar _ (-1)) := by
  obtain ⟨y, y0, hJ, -⟩ := h
  have a := LocalHarmonicAnalysis.RankinSelbergGammaFactors.X.sgn_spec (LocalHarmonicAnalysis.WhittakerTypeLFactors.wt_good (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne v) g gn)
  have b := hJ _ (t.cen (-1) (by simp))
  rw [a] at b
  exact smul_left_injective ℂ y0 (by simpa using b)
end UnitaryConverseTheorem.Cp.Eu
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Complex
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp.Eu
open AutomorphicRepresentationsGL hiding WBC
open RankinSelbergTheory RankinSelbergTheory.LocalIntegrandEulerProduct RankinSelbergTheory.C4
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv Rp)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular)
open SymplecticTransfer (IntegralGLSubgroup UniT supA)
open BaseChangeAndInduction.GL2ConverseAnalysis (PolyBoundedInVerticalStrips)
open CharactersWithLocalConditions (Fld)
theorem exists_entire_glue_of_functional_equation {α : ℝ} (a1 : α < 1 / 2) {L1 L2 : ℂ → ℂ} (b1 : PolyBoundedInVerticalStrips α L1) (b2 : PolyBoundedInVerticalStrips α L2)
    (eq : ∀ s : ℂ, α < s.re → s.re < 1 - α → L1 s = L2 (1 - s)) : ∃ I : ℂ → ℂ, Differentiable ℂ I ∧ Poly I ∧
      (∀ s : ℂ, α < s.re → I s = L1 s) ∧ ∀ s : ℂ, s.re < 1 - α → I s = L2 (1 - s) := by
  let I : ℂ → ℂ := fun s => if 1 / 2 ≤ s.re then L1 s else L2 (1 - s)
  have e1 : ∀ s : ℂ, α < s.re → I s = L1 s := fun s p => by
    simp only [I]; split_ifs with h
    · rfl
    · exact (eq s p (by linarith)).symm
  have e2 : ∀ s : ℂ, s.re < 1 - α → I s = L2 (1 - s) := fun s p => by
    simp only [I]; split_ifs with h
    · exact eq s (by linarith) p
    · rfl
  refine ⟨I, fun s => ?_, fun a b => ?_, e1, e2⟩
  · by_cases h : α < s.re
    · exact ((b1.1.differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds h))).congr_of_eventuallyEq
        (((isOpen_lt continuous_const continuous_re).eventually_mem h).mono e1)
    · have h' : s.re < 1 - α := by linarith
      exact ((b2.1.differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds (by simp; linarith))).comp s
        (by fun_prop : DifferentiableAt ℂ (fun s : ℂ => 1 - s) s)).congr_of_eventuallyEq
        (((isOpen_lt continuous_re continuous_const).eventually_mem h').mono e2)
  · obtain ⟨C1, N1, c1⟩ := b1.2 (1 / 2) (max b 1) a1
    obtain ⟨C2, N2, c2⟩ := b2.2 (1 / 2) (max (1 - a) 1) a1
    refine ⟨|C1| + |C2|, N1 + N2, fun s x y => ?_⟩
    have o : 1 ≤ 1 + |s.im| := by simp
    simp only [I]; split_ifs with h
    · refine (c1 _ h (y.trans (le_max_left _ _))).trans ?_
      exact mul_le_mul ((le_abs_self _).trans (by simp)) (pow_le_pow_right₀ o (by simp)) (by positivity) (by positivity)
    · have r : (1 - s).re = 1 - s.re := by simp
      refine (c2 _ (by rw [r]; linarith) (by rw [r]; exact (by linarith : 1 - s.re ≤ 1 - a).trans (le_max_left _ _))).trans ?_
      simp only [sub_im, one_im, zero_sub, abs_neg]
      exact mul_le_mul ((le_abs_self _).trans (by simp)) (pow_le_pow_right₀ o (by simp)) (by positivity) (by positivity)
theorem hp_all {ι : Type} {S T : Finset ι} (dj : Disjoint S T) {Ψ m e : ι → ℂ} {E : ℂ}
    (p : HasProd (fun v : {v // v ∉ S} => (m v.1)⁻¹) E) (h1 : ∀ v ∉ S, Ψ v = (m v)⁻¹ * e v) (h2 : ∀ v ∉ S, v ∉ T → e v = 1) :
    HasProd Ψ (E * (∏ v ∈ T, e v) * ∏ u ∈ S, Ψ u) := by
  have p1 : HasProd (fun v => if v ∈ S then 1 else (m v)⁻¹) E := by
    rw [← hasProd_subtype_iff_of_mulSupport_subset (s := {v | v ∉ S}) fun v h k => h (if_pos k)]
    exact p.congr_fun fun v => if_neg v.2
  have p2 := hasProd_prod_of_ne_finset_one (L := .unconditional _) (s := T) (f := fun v => if v ∈ T then e v else 1)
    fun v h => if_neg h
  have p3 := hasProd_prod_of_ne_finset_one (L := .unconditional _) (s := S) (f := fun u => if u ∈ S then Ψ u else 1) fun v h => if_neg h
  rw [Finset.prod_ite_mem, Finset.inter_self] at p2 p3
  refine ((p1.mul p2).mul p3).congr_fun fun v => ?_
  by_cases a : v ∈ S
  · simp [a, Finset.disjoint_left.1 dj a]
  by_cases b : v ∈ T
  · simp [a, b, h1 v a]
  · simp [a, b, h1 v a, h2 v a b]
variable {k : Fld} [NumberField k] {n : ℕ} {D : Dat k n}
def PatchedLocalWhittaker (L : D.L) (b : Bool) (ξ : ∀ v : SymplecticTransfer.Pf k D.S, GLv (Fin (n + 1)) v.1 → ℂ) (v : AutomorphicTensorProduct.Pl k) : GLv (Fin (n + 1)) v → ℂ :=
  if h : v ∈ D.S then (L v).w b else ξ ⟨v, h⟩
theorem patchedLocalWhittaker_of_mem (L : D.L) (b ξ) {v} (h : v ∈ D.S) : PatchedLocalWhittaker L b ξ v = (L v).w b := dif_pos h
theorem patchedLocalWhittaker_of_notMem (L : D.L) (b ξ) {v} (h : v ∉ D.S) : PatchedLocalWhittaker L b ξ v = ξ ⟨v, h⟩ := dif_neg h
end UnitaryConverseTheorem.Cp.Eu
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Complex
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp.Eu
open AutomorphicRepresentationsGL hiding WBC
open RankinSelbergTheory RankinSelbergTheory.LocalIntegrandEulerProduct RankinSelbergTheory.C4
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv Rp)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular)
open SymplecticTransfer (IntegralGLSubgroup UniT supA)
open BaseChangeAndInduction.GL2ConverseAnalysis (PolyBoundedInVerticalStrips)
open CharactersWithLocalConditions (Fld)
variable {k : Fld} [NumberField k] {n : ℕ} {D : Dat k n} (L : D.L) {ξ : ∀ v : SymplecticTransfer.Pf k D.S, GLv (Fin (n + 1)) v.1 → ℂ}
theorem almostEverywhereSpherical_patchedLocalWhittaker (hξ : Pure (LocalWhittakerSpaces D.φ) ξ) (b) : AeS (PatchedLocalWhittaker L b ξ) := by
  have s : ∀ᶠ v in cofinite, ∀ h : v ∉ D.S, SymplecticTransfer.IsNormalizedSphericalGL (ξ ⟨v, h⟩) := by
    refine eventually_cofinite.2 (((eventually_cofinite.1 hξ.2).image Subtype.val).subset fun v hv => ?_)
    push Not at hv; obtain ⟨h, n⟩ := hv; exact ⟨⟨v, h⟩, n, rfl⟩
  filter_upwards [s, D.S.eventually_cofinite_notMem] with v a h
  rw [patchedLocalWhittaker_of_notMem L b ξ h]
  exact ⟨(a h).1, fun k hk g => congrFun ((a h).2 k hk) g⟩
theorem globalWhittakerProduct_eq_pureTensor (hξ : Pure (LocalWhittakerSpaces D.φ) ξ) (b W) : GlobalWhittakerProduct₂ L b W (productOutside ξ) = pW W (PatchedLocalWhittaker L b ξ) := funext fun g => by
  have fin := finite_mulSupport_cp_of_aeS (almostEverywhereSpherical_patchedLocalWhittaker L hξ b) g.2
  have e1 : ∏ᶠ v, PatchedLocalWhittaker L b ξ v (cp v g.2) = (∏ u ∈ D.S, PatchedLocalWhittaker L b ξ u (cp u g.2)) * ∏ v ∈ (fin.toFinset ∪ D.S) \ D.S, PatchedLocalWhittaker L b ξ v (cp v g.2) := by
    rw [finprod_eq_prod_of_mulSupport_subset (s := fin.toFinset ∪ D.S) _ (fun v hv => Finset.mem_coe.2 (Finset.mem_union_left _ (fin.mem_toFinset.2 hv))), mul_comm,
      Finset.prod_sdiff Finset.subset_union_right]
  have e2 : productOutside ξ g.2 = ∏ v ∈ (fin.toFinset ∪ D.S) \ D.S, PatchedLocalWhittaker L b ξ v (cp v g.2) := by
    rw [← BaseChangeAndInduction.Ai.fpS (S := D.S) (fun v => PatchedLocalWhittaker L b ξ v (cp v g.2)) _ fun v h1 h2 => by_contra fun c => h1 (by simp [fin.mem_toFinset.2 c])]
    exact finprod_congr fun v => by rw [patchedLocalWhittaker_of_notMem L b ξ v.2]
  rw [GlobalWhittakerProduct₂, pW, e1, e2, mul_assoc, mul_comm (∏ v ∈ (fin.toFinset ∪ D.S) \ D.S, _)]
  congr 2
  exact Finset.prod_congr rfl fun u h => by rw [patchedLocalWhittaker_of_mem L b ξ h]
variable {π : Cusp k (Fin n)} {W' : ∀ v : RankinSelbergTheory.Pl k, GLv (Fin n) v → ℂ}
theorem mem_Wh_of_adm (hW : Adm false π W') (v) : W' v ∈ Wh (π.loc v) (psi v)⁻¹ := by simpa [ψb] using hW.1 v
theorem genericWhittaker_loc_of_unitary (hn : 0 < n) (u : π.Unitary) (v) : IsIrreducibleGeneric₂ (π.loc v) (psi v)⁻¹ :=
  have h := (RankinSelbergTheory.Main.facEx k n π false hn u).1 v
  GW_psi_inv_of_generic_false h.1 h.2.2
theorem localFamily_patchedLocalWhittaker (F : LF D) (hn : 0 < n) (hξ : Pure (LocalWhittakerSpaces D.φ) ξ) (u : π.Unitary) (hW : Adm false π W') (b) :
    Fam (fun v => psi v) (PatchedLocalWhittaker L b ξ) W' := by
  have wX : ∀ v (h : v ∉ D.S), PatchedLocalWhittaker L b ξ v ∈ Wh (rho D.φ v) (psi v) := fun v h => by
    rw [← localAdditiveCharacter_eq]; exact mem_whittakerModel_of_notMem F hξ (fun v h => patchedLocalWhittaker_of_notMem L b ξ h) v h
  refine ⟨fun v => ?_, fun v => (genericWhittaker_loc_of_unitary hn u v).cont (mem_Wh_of_adm hW v), fun v u' hu g => ?_, fun v u' hu g => whittaker_unipotent_mul₅ (mem_Wh_of_adm hW v) hu g,
    almostEverywhereSpherical_patchedLocalWhittaker L hξ b, hW.2⟩
  · by_cases h : v ∈ D.S
    · rw [patchedLocalWhittaker_of_mem L b ξ h]; exact (SymplecticTransfer.FSmooth.isLocallyConstant ((L v).sm b)).continuous
    · exact (localAdditiveCharacter_eq v ▸ genericWhittaker_localRep_of_notMem F v h : IsIrreducibleGeneric₂ (rho D.φ v) (psi v)).cont (wX v h)
  · by_cases h : v ∈ D.S
    · rw [patchedLocalWhittaker_of_mem L b ξ h]; exact (L v).wh b u' hu g
    · exact whittaker_unipotent_mul₅ (wX v h) hu g
theorem localFamily_tilde_patchedLocalWhittaker (F : LF D) (hn : 0 < n) (hξ : Pure (LocalWhittakerSpaces D.φ) ξ) (u : π.Unitary) (hW : Adm false π W') (b) :
    Fam (fun v => (psi v)⁻¹) (fun v => tilde (PatchedLocalWhittaker L b ξ v)) fun v => tilde (W' v) := by
  have H := localFamily_patchedLocalWhittaker L F hn hξ u hW b
  exact ⟨fun v => tilde_cont (H.cA v), fun v => tilde_cont (H.cB v),
    fun v u hu g => tilde_N (fun u hu g => by simpa using H.nA v u hu g) u hu g,
    fun v u hu g => by simpa using tilde_N (H.nB v) u hu g, aeS_tilde H.aA, aeS_tilde H.aB⟩
end UnitaryConverseTheorem.Cp.Eu
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Complex
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp.Eu
open AutomorphicRepresentationsGL hiding WBC
open RankinSelbergTheory RankinSelbergTheory.LocalIntegrandEulerProduct RankinSelbergTheory.C4
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv Rp)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular)
open SymplecticTransfer (IntegralGLSubgroup UniT supA)
open BaseChangeAndInduction.GL2ConverseAnalysis (PolyBoundedInVerticalStrips)
open CharactersWithLocalConditions (Fld)
variable {k : Fld} [NumberField k] {n : ℕ}
theorem side {ψ : ∀ v : RankinSelbergTheory.Pl k, AddChar (Fv k v) Circle} {A : ∀ v : RankinSelbergTheory.Pl k, GLv (Fin (n + 1)) v → ℂ}
    {B : ∀ v : RankinSelbergTheory.Pl k, GLv (Fin n) v → ℂ} (H : Fam ψ A B) {μ : Measure (G k n)} {DN ν c} (E : IsEulerConstant μ DN ν c) {a b : ArchimedeanGL₃ k n → ℂ}
    {Y : G k (n + 1) → ℂ} {Φ : G k n → ℂ} (hY : ∀ h, Y (em n.le_succ h) = a h.1 * ∏ᶠ v, A v (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ (cp v h.2)))
    (hΦ : ∀ h, Φ h = b h.1 * ∏ᶠ v, B v (cp v h.2)) (ca : Continuous a) (cb : Continuous b)
    (nab : ∀ u, IsArchimedeanUnitriangular u → ∀ g, a (u * g) * b (u * g) = a g * b g) (s : ℂ)
    (hi : IntegrableOn (fun h => Y (em n.le_succ h) * Φ h * ((ad h : ℝ) : ℂ) ^ (s - 1 / 2)) DN μ) {p : ℂ}
    (hp : HasProd (fun v => PsiJ (psi v) 0 (A v) (B v) s) p) :
    ∫ h in DN, Y (em n.le_succ h) * Φ h * ((ad h : ℝ) : ℂ) ^ (s - 1 / 2) ∂μ =
      c * (∫ x, a x * b x * ((adI x : ℝ) : ℂ) ^ (s - 1 / 2) ∂ν) * p := by
  have key : (fun h => Y (em n.le_succ h) * Φ h * ((ad h : ℝ) : ℂ) ^ (s - 1 / 2)) =
      pW (fun x => a x * b x * ((adI x : ℝ) : ℂ) ^ (s - 1 / 2)) (LocalIntegrand 0 A B s) := funext fun h => by
    rw [hY, hΦ]; exact H.mul_whittakerProducts_eq_pureTensor a b s h
  rw [key] at hi ⊢
  exact H.euler E s ((ca.mul cb).mul (cpow_cont _)) (fun u hu g => by
    show a (u * g) * b (u * g) * ((adI (u * g) : ℝ) : ℂ) ^ (s - 1 / 2) = a g * b g * ((adI g : ℝ) : ℂ) ^ (s - 1 / 2)
    rw [nab u hu, archimedeanAbsDet_unipotent_mul hu]) hi hp
theorem int_of (hU : UnitaryConverseTheorem.Cp.Unfolding₂) (h1 : 1 ≤ n) {b} {Y : G k (n + 1) → ℂ} (g : IsGaugeBounded b Y) {μ : Measure (G k n)} {DN}
    (hμ : μ.IsHaarMeasure) (hDN : IsRationalFundamentalDomain 0 μ DN) : ∃ x₀ : ℝ, ∀ Φ : G k n → ℂ, Continuous Φ → (∃ B, ∀ h, ‖Φ h‖ ≤ B) → ∀ s : ℂ, x₀ < s.re →
      IntegrableOn (fun h => Y (em n.le_succ h) * Φ h * ((ad h : ℝ) : ℂ) ^ (s - 1 / 2)) DN μ := by
  obtain ⟨D₀, hD₀⟩ := (L2.exists_fundamentalDomain_holds k n μ hμ).1 n
  obtain ⟨x₀, i, -⟩ := hU k n h1 b Y g μ D₀ DN hμ hD₀ hDN
  refine ⟨x₀, fun Φ c ⟨B, hB⟩ s hs => ?_⟩
  refine Integrable.mono' ((i s.re hs).const_mul B) (Continuous.aestronglyMeasurable ?_).restrict (.of_forall fun h => ?_)
  · refine ((g.cont.comp (RankinSelbergTheory.C2.em_cont _)).mul c).mul ?_
    exact (Complex.continuous_ofReal.comp (continuous_ideleNorm₃.comp continuous_adelicDet)).cpow continuous_const fun x => .inl (by simpa using (show 0 < abI (adelicDet x) from RankinSelbergTheory.ad_pos x))
  · have p := RankinSelbergTheory.ad_pos h
    have e : ‖((ad h : ℝ) : ℂ) ^ (s - 1 / 2)‖ = ad h ^ (s.re - 1 / 2) := by
      rw [norm_cpow_eq_rpow_re_of_pos p]; simp
    rw [norm_mul, norm_mul, e]
    have := mul_le_mul_of_nonneg_left (hB h) (norm_nonneg (Y (em n.le_succ h)))
    have q : 0 ≤ ad h ^ (s.re - 1 / 2) := (Real.rpow_pos_of_pos p _).le
    nlinarith [mul_le_mul_of_nonneg_right this q]
variable {π : Cusp k (Fin n)} {W' : ∀ v : RankinSelbergTheory.Pl k, GLv (Fin n) v → ℂ} {w : ArchimedeanGL₃ k n → ℂ}
theorem continuous_and_bounded_pureTensorWhittaker (hF : Fac false π w) (hW : Adm false π W') : Continuous (pW w W') ∧ ∃ B, ∀ h, ‖pW w W' h‖ ≤ B := by
  obtain ⟨φ, -, s, e⟩ := hF W' hW
  rw [← e]
  obtain ⟨B, hB⟩ := mg0 s
  refine ⟨RankinSelbergTheory.C2.W_cont (L2.ps_χb false) s.cont 1, B, fun h => RankinSelbergTheory.C2.norm_partialWhittakerCoefficient_le (L2.ps_χb false) fun u => ?_⟩
  simpa using hB (u.1.1 * h)
theorem wN (hF : Fac false π w) (hW : Adm false π W') {g₀ : G k n} (h0 : pW w W' g₀ ≠ 0) (u : ArchimedeanGL₃ k n) (hu : IsArchimedeanUnitriangular u) (x : ArchimedeanGL₃ k n) :
    w (u * x) = cb false u * w x := by
  obtain ⟨φ, -, s, e⟩ := hF W' hW
  have a := whittakerCoeff_archimedean_unipotent_mul false s hu ((x, g₀.2) : G k n)
  rw [e] at a
  have hP : ∏ᶠ v, W' v (cp v g₀.2) ≠ 0 := fun z => h0 (by simp [pW, z])
  have : ((u, 1) : G k n) * (x, g₀.2) = (u * x, g₀.2) := by simp
  rw [this] at a
  exact mul_right_cancel₀ hP (by simpa [pW, mul_assoc] using a)
end UnitaryConverseTheorem.Cp.Eu
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Complex
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp.Eu
open AutomorphicRepresentationsGL hiding WBC
open RankinSelbergTheory RankinSelbergTheory.LocalIntegrandEulerProduct RankinSelbergTheory.C4
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv Rp)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular)
open SymplecticTransfer (IntegralGLSubgroup UniT supA)
open BaseChangeAndInduction.GL2ConverseAnalysis (PolyBoundedInVerticalStrips)
open CharactersWithLocalConditions (Fld)
variable {k : Fld} [NumberField k] {n : ℕ} {D : Dat k n} (L : D.L) {ξ : ∀ v : SymplecticTransfer.Pf k D.S, GLv (Fin (n + 1)) v.1 → ℂ}
  {π : Cusp k (Fin n)} {W' : ∀ v : RankinSelbergTheory.Pl k, GLv (Fin n) v → ℂ} {w : ArchimedeanGL₃ k n → ℂ}
def GW' (D : Dat k n) (L : D.L) : Prop :=
  ∀ W ∈ D.𝒲, ∀ ξ ∈ Pif (LocalWhittakerSpaces D.φ), ∀ b, IsGaugeBounded true (GlobalWhittakerProduct₂ L b W ξ) ∧ IsGaugeBounded false (dualWhittaker₃ (GlobalWhittakerProduct₂ L b W ξ))
theorem continuous_archimedeanEmbedding₄ : Continuous (archimedeanEmbedding (K := k) n.le_succ) :=
  continuous_fst.comp ((RankinSelbergTheory.C2.em_cont n.le_succ).comp (continuous_id.prodMk continuous_const))
theorem archimedeanEmbedding_mul₃ (a b : ArchimedeanGL₃ k n) : archimedeanEmbedding n.le_succ (a * b) = archimedeanEmbedding n.le_succ a * archimedeanEmbedding n.le_succ b := by
  have : ((a * b, 1) : G k n) = (a, 1) * (b, 1) := by simp
  simp only [archimedeanEmbedding, this, map_mul, Prod.fst_mul]
theorem both (F : LF D) (hU : UnitaryConverseTheorem.Cp.Unfolding₂) (hG : GW' D L) (hn : 0 < n) {μ : Measure (G k n)} {DN ν c} (hμ : μ.IsHaarMeasure)
    (hDN : IsRationalFundamentalDomain 0 μ DN) (E : IsEulerConstant μ DN ν c) {W} (hW : W ∈ D.𝒲) (hξ : Pure (LocalWhittakerSpaces D.φ) ξ) (u : π.Unitary) (cw : Continuous w)
    (hF : Fac false π w) (hA : Adm false π W') (h0 : ∃ g, pW w W' g ≠ 0) : ∃ x₁ : ℝ, ∀ s : ℂ, x₁ < s.re →
      (∀ p, HasProd (fun v => PsiJ (psi v) 0 (PatchedLocalWhittaker L true ξ v) (W' v) s) p →
        ∫ h in DN, GlobalWhittakerProduct₂ L true W (productOutside ξ) (em n.le_succ h) * pW w W' h * ((ad h : ℝ) : ℂ) ^ (s - 1 / 2) ∂μ =
          c * (∫ x, W (archimedeanEmbedding n.le_succ x) * w x * ((adI x : ℝ) : ℂ) ^ (s - 1 / 2) ∂ν) * p) ∧
      (∀ p, HasProd (fun v => PsiJ (psi v) 0 (tilde (PatchedLocalWhittaker L false ξ v)) (tilde (W' v)) s) p →
        ∫ h in DN, dualWhittaker₃ (GlobalWhittakerProduct₂ L false W (productOutside ξ)) (em n.le_succ h) * dualWhittaker₃ (pW w W') h * ((ad h : ℝ) : ℂ) ^ (s - 1 / 2) ∂μ =
          c * (∫ x, TotallyRealFunctoriality.dualWhittakerArchimedean W (archimedeanEmbedding n.le_succ x) * TotallyRealFunctoriality.dualWhittakerArchimedean w x * ((adI x : ℝ) : ℂ) ^ (s - 1 / 2) ∂ν) * p) := by
  have mem : productOutside ξ ∈ Pif (LocalWhittakerSpaces D.φ) := Submodule.subset_span ⟨ξ, hξ, rfl⟩
  obtain ⟨x1, i1⟩ := int_of hU hn (hG W hW _ mem true).1 hμ hDN
  obtain ⟨x2, i2⟩ := int_of hU hn (hG W hW _ mem false).2 hμ hDN
  obtain ⟨cP, B, hB⟩ := continuous_and_bounded_pureTensorWhittaker hF hA
  obtain ⟨g₀, h₀⟩ := h0
  have nw := wN hF hA h₀
  have f := D.fam
  refine ⟨max x1 x2, fun s hs => ⟨fun p hp => ?_, fun p hp => ?_⟩⟩
  · refine side (localFamily_patchedLocalWhittaker L F hn hξ u hA true) E (a := fun x => W (archimedeanEmbedding n.le_succ x)) (b := w) (fun h => ?_) (fun h => rfl)
      ((f.cont W hW).comp continuous_archimedeanEmbedding₄) cw (fun u hu g => ?_) s (i1 _ cP ⟨B, hB⟩ s ((le_max_left _ _).trans_lt hs)) hp
    · rw [globalWhittakerProduct_eq_pureTensor L hξ, pW, RankinSelbergTheory.RootExchange₂.fst_em]
      congr 1
      exact finprod_congr fun v => by rw [RankinSelbergTheory.RootExchange₂.cp_em_eq_emb]
    · rw [archimedeanEmbedding_mul₃, f.wh W hW _ (archimedeanEmbedding_unipotent _ hu), cb_emI_eq, nw u hu]
      linear_combination (W (archimedeanEmbedding n.le_succ g) * w g) * archimedeanCharacter_true_mul_false u
  · refine side (localFamily_tilde_patchedLocalWhittaker L F hn hξ u hA false) E (a := fun x => TotallyRealFunctoriality.dualWhittakerArchimedean W (archimedeanEmbedding n.le_succ x)) (b := TotallyRealFunctoriality.dualWhittakerArchimedean w) (fun h => ?_)
      (fun h => pW_Jg_mul_iT w W' h) ((f.cont W hW).comp (continuous_archimedeanDualInvolution.comp continuous_archimedeanEmbedding₄)) (cw.comp continuous_archimedeanDualInvolution) (fun u hu g => ?_) s
      (i2 _ (cP.comp (continuous_const.mul RankinSelbergTheory.continuous_adelicInvTranspose)) ⟨B, fun h => hB _⟩ s ((le_max_right _ _).trans_lt hs)) hp
    · rw [globalWhittakerProduct_eq_pureTensor L hξ]
      refine (pW_Jg_mul_iT W (PatchedLocalWhittaker L false ξ) (em n.le_succ h)).trans ?_
      rw [RankinSelbergTheory.RootExchange₂.fst_em]
      congr 1
      exact finprod_congr fun v => by rw [RankinSelbergTheory.RootExchange₂.cp_em_eq_emb]
    · show W (tI (archimedeanEmbedding n.le_succ (u * g))) * w (tI (u * g)) = W (tI (archimedeanEmbedding n.le_succ g)) * w (tI g)
      have c1 := archimedeanCharacter_true_mul_false (adelicOuterInvolution ((archimedeanEmbedding (K := k) n.le_succ u, 1) : G k (n + 1))).1
      rw [cb_false_starA_eq_cb_true (archimedeanEmbedding_unipotent _ hu), cb_emI_eq] at c1
      rw [archimedeanEmbedding_mul₃, tI_mul₂, tI_mul₂, f.wh W hW _ (star_archimedean_unipotent (archimedeanEmbedding_unipotent _ hu)), nw _ (star_archimedean_unipotent hu), cb_false_starA_eq_cb_true hu]
      linear_combination (W (tI (archimedeanEmbedding n.le_succ g)) * w (tI g)) * c1
theorem polynomialGrowth_zero : Poly (0 : ℂ → ℂ) := fun a b => ⟨0, 0, fun s _ _ => by simp⟩
theorem zero_case {C : ℂ} {μ : Measure (G k n)} {DN} {W} (h0 : ¬ ∃ g, pW w W' g ≠ 0) :
    ∃ (I : ℂ → ℂ) (x₁ : ℝ), Differentiable ℂ I ∧ Poly I ∧ ∀ s : ℂ, x₁ < s.re →
      I s = ∫ h in DN, GlobalWhittakerProduct₂ L true W (productOutside ξ) (em n.le_succ h) * pW w W' h * ((ad h : ℝ) : ℂ) ^ (s - 1 / 2) ∂μ ∧
      I (1 - s) = C * ∫ h in DN, dualWhittaker₃ (GlobalWhittakerProduct₂ L false W (productOutside ξ)) (em n.le_succ h) * dualWhittaker₃ (pW w W') h * ((ad h : ℝ) : ℂ) ^ (s - 1 / 2) ∂μ := by
  have z : ∀ g, pW w W' g = 0 := fun g => by_contra fun e => h0 ⟨g, e⟩
  exact ⟨0, 0, differentiable_const 0, polynomialGrowth_zero, fun s _ => by simp [z, dualWhittaker₃]⟩
theorem van_case (F : LF D) (hU : UnitaryConverseTheorem.Cp.Unfolding₂) (hG : GW' D L) (hn : 0 < n) {C : ℂ} {μ : Measure (G k n)} {DN ν c} (hμ : μ.IsHaarMeasure)
    (hDN : IsRationalFundamentalDomain 0 μ DN) (E : IsEulerConstant μ DN ν c) {W} (hW : W ∈ D.𝒲) (hξ : Pure (LocalWhittakerSpaces D.φ) ξ) (u : π.Unitary) (cw : Continuous w)
    (hF : Fac false π w) (hA : Adm false π W') {u₀} (hu : u₀ ∈ D.S) (hv : ¬ ∃ l, (D.t u₀).In (π.loc u₀) l) :
    ∃ (I : ℂ → ℂ) (x₁ : ℝ), Differentiable ℂ I ∧ Poly I ∧ ∀ s : ℂ, x₁ < s.re →
      I s = ∫ h in DN, GlobalWhittakerProduct₂ L true W (productOutside ξ) (em n.le_succ h) * pW w W' h * ((ad h : ℝ) : ℂ) ^ (s - 1 / 2) ∂μ ∧
      I (1 - s) = C * ∫ h in DN, dualWhittaker₃ (GlobalWhittakerProduct₂ L false W (productOutside ξ)) (em n.le_succ h) * dualWhittaker₃ (pW w W') h * ((ad h : ℝ) : ℂ) ^ (s - 1 / 2) ∂μ := by
  by_cases h0 : ∃ g, pW w W' g ≠ 0
  swap
  · exact zero_case L h0
  obtain ⟨x₁, hx⟩ := both L F hU hG hn hμ hDN E hW hξ u cw hF hA h0
  have g := ((RankinSelbergTheory.Main.facEx k n π false hn u).1 u₀).1
  refine ⟨0, x₁, differentiable_const 0, polynomialGrowth_zero, fun s hs => ?_⟩
  have z := fun s => (L u₀).van (π.loc u₀) g hv (W' u₀) (mem_Wh_of_adm hA u₀) s
  have p1 : HasProd (fun v => PsiJ (psi v) 0 (PatchedLocalWhittaker L true ξ v) (W' v) s) 0 := hasProd_zero_of_exists_eq_zero ⟨u₀, by
    rw [patchedLocalWhittaker_of_mem L true ξ hu]; exact (z s).1⟩
  have p2 : HasProd (fun v => PsiJ (psi v) 0 (tilde (PatchedLocalWhittaker L false ξ v)) (tilde (W' v)) s) 0 := hasProd_zero_of_exists_eq_zero ⟨u₀, by
    rw [patchedLocalWhittaker_of_mem L false ξ hu]; exact (z s).2⟩
  rw [((hx s hs).1 0 p1), ((hx s hs).2 0 p2)]
  simp
end UnitaryConverseTheorem.Cp.Eu
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Complex
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp.Eu
open AutomorphicRepresentationsGL hiding WBC
open RankinSelbergTheory RankinSelbergTheory.LocalIntegrandEulerProduct RankinSelbergTheory.C4
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv Rp)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular)
open SymplecticTransfer (IntegralGLSubgroup UniT supA)
open BaseChangeAndInduction.GL2ConverseAnalysis (PolyBoundedInVerticalStrips)
open CharactersWithLocalConditions (Fld)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : RankinSelbergTheory.Pl K}
theorem halfPlaneBound_zetaIntegral_ramified {t : SimpleTraceFormula.SimpleSupercuspidalType v n} {ω f} (Ld : RamifiedLocalData t ω f) (W' : GLv (Fin n) v → ℂ) (α : ℝ) : PolyBoundedInVerticalStrips α (PsiJ (psi v) 0 (Ld.w true) W') := by
  obtain ⟨d, d0, h⟩ := mono Ld W'
  have e : PsiJ (psi v) 0 (Ld.w true) W' = fun s => (d : ℂ) ^ (((1 : ℝ) : ℂ) * (s - 1 / 2)) * PsiJ (psi v) 0 (Ld.w true) W' (1 / 2) :=
    funext fun s => by rw [h s]; simp
  rw [e]
  exact (halfPlaneBound_cpow d0 α 1).mul (BaseChangeAndInduction.GL2ConverseAnalysis.PolyBoundedInVerticalStrips.const _ _)
theorem halfPlaneBound_zetaIntegral_tilde_ramified {t : SimpleTraceFormula.SimpleSupercuspidalType v n} {ω f} (Ld : RamifiedLocalData t ω f) {ρ : Rp (GLv (Fin n) v)} {l} (g : ρ.Good) (hi : t.In ρ l) {W'}
    (hW : W' ∈ Wh ρ (psi v)⁻¹) (α : ℝ) : PolyBoundedInVerticalStrips α (PsiJ (psi v) 0 (tilde (Ld.w false)) (tilde W')) := by
  obtain ⟨d, d0, h⟩ := mono Ld W'
  have e : PsiJ (psi v) 0 (tilde (Ld.w false)) (tilde W') = fun s => l ^ f * ((SymplecticTransfer.qv v : ℂ) ^ (((f : ℝ) : ℂ) * (s - 1 / 2)) *
      ((d : ℂ) ^ (((-1 : ℝ) : ℂ) * (s - 1 / 2)) * PsiJ (psi v) 0 (Ld.w true) W' (1 / 2))) := funext fun s => by
    have := Ld.fe ρ l g hi W' hW (1 - s)
    rw [sub_sub_cancel] at this
    rw [this, h (1 - s), mul_zpow, ← cpow_int_mul, mul_assoc]
    congr 3
    · push_cast; ring
    · push_cast; ring
  rw [e]
  exact (BaseChangeAndInduction.GL2ConverseAnalysis.PolyBoundedInVerticalStrips.const _ _).mul ((halfPlaneBound_cpow (SymplecticTransfer.residueCard_pos₃ v) α f).mul ((halfPlaneBound_cpow d0 α (-1)).mul (BaseChangeAndInduction.GL2ConverseAnalysis.PolyBoundedInVerticalStrips.const _ _)))
theorem alg {c c₀ C Sg Sb Qh Ms Md1 g Es Ed1 Te T' Ss S' Ls Ep : ℂ} (hE : Es = c₀ * Ls * g * Ep * Ed1) (hM : Md1 = g * Ms)
    (hT : T' = Sb * Ep * Te) (hS : S' = Qh * Ls * Ss) (hC : C * Sg * Sb * Qh = c₀) :
    c * Ms * (Es * Te * Ss) = C * (c * (Sg * Md1) * (Ed1 * T' * S')) := by
  rw [hE, hM, hT, hS, ← hC]; ring
variable {k : Fld} [NumberField k] {D : Dat k n}
def FunctionalEquationConstant₄ (D : Dat k n) : ℂ := D.nice.choose * ((∏ u ∈ D.S, (D.t u).χ (GeneralLinearGroup.scalar _ (-1)) ^ n) *
  ∏ u ∈ D.S, ((SymplecticTransfer.qv u : ℂ) ^ (1 / 2 : ℂ)) ^ D.f u)⁻¹
theorem cc_id {π : Cusp k (Fin n)} (hn : 0 < n) (u : π.Unitary) {l} (hl : TotallyRealFunctoriality.TwS D.S D.t π l) {T : Finset (AutomorphicTensorProduct.Pl k)} (dj : Disjoint D.S T)
    (h1 : ∀ v ∉ D.S, v ∉ T → centralCharacterNegOne (π.loc v) = 1) :
    FunctionalEquationConstant₄ D * (∏ᶠ v, centralCharacterNegOne (π.loc v)) ^ n * (∏ v ∈ T, centralCharacterNegOne (π.loc v) ^ n) * ∏ u ∈ D.S, ((SymplecticTransfer.qv u : ℂ) ^ (1 / 2 : ℂ)) ^ D.f u = D.nice.choose := by
  have fe := RankinSelbergTheory.Main.facEx k n π true hn u
  have gn : ∀ v, Generic (π.loc v) (psi v) := fun v => by simpa [ψb] using (fe.1 v).2.2
  have wt := fun v => LocalHarmonicAnalysis.WhittakerTypeLFactors.wt_good (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne v) (fe.1 v).1 (gn v)
  have hA : (∏ u ∈ D.S, (D.t u).χ (GeneralLinearGroup.scalar _ (-1)) ^ n) = ∏ u ∈ D.S, centralCharacterNegOne (π.loc u) ^ n :=
    Finset.prod_congr rfl fun u h => by rw [sgn_in (fe.1 u).1 (gn u) (hl.2 u h)]
  have hS : (∏ᶠ v, centralCharacterNegOne (π.loc v)) ^ n = (∏ u ∈ D.S, centralCharacterNegOne (π.loc u) ^ n) * ∏ v ∈ T, centralCharacterNegOne (π.loc v) ^ n := by
    rw [finprod_eq_prod_of_mulSupport_subset (s := D.S ∪ T) _ (fun v hv => by
      by_contra c
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, not_or] at c
      exact hv (h1 v c.1 c.2)), Finset.prod_union dj, mul_pow, Finset.prod_pow, Finset.prod_pow]
  have hB : (∏ v ∈ T, centralCharacterNegOne (π.loc v) ^ n) * ∏ v ∈ T, centralCharacterNegOne (π.loc v) ^ n = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun v _ => by rw [← mul_pow, LocalHarmonicAnalysis.RankinSelbergGammaFactors.X.sgn_sq (wt v), one_pow]
  have A0 : (∏ u ∈ D.S, centralCharacterNegOne (π.loc u) ^ n) ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (LocalHarmonicAnalysis.MirabolicRankinSelberg.sgn_ne (fe.1 v).1)
  have Q0 : (∏ u ∈ D.S, ((SymplecticTransfer.qv u : ℂ) ^ (1 / 2 : ℂ)) ^ D.f u) ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => zpow_ne_zero _ (by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => LocalHarmonicAnalysis.MirabolicRankinSelberg.qc0 h.1)
  rw [FunctionalEquationConstant₄, hA, hS]
  generalize (∏ u ∈ D.S, centralCharacterNegOne (π.loc u) ^ n) = A at *
  generalize (∏ u ∈ D.S, ((SymplecticTransfer.qv u : ℂ) ^ (1 / 2 : ℂ)) ^ D.f u) = Q at *
  generalize (∏ v ∈ T, centralCharacterNegOne (π.loc v) ^ n) = B at *
  have e : D.nice.choose * (A * Q)⁻¹ * (A * B) * B * Q = D.nice.choose * (B * B) * ((A * Q)⁻¹ * (A * Q)) := by ring
  rw [e, hB, inv_mul_cancel₀ (mul_ne_zero A0 Q0)]; ring
end UnitaryConverseTheorem.Cp.Eu
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Complex
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp.Eu
open AutomorphicRepresentationsGL hiding WBC
open RankinSelbergTheory RankinSelbergTheory.LocalIntegrandEulerProduct RankinSelbergTheory.C4
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv Rp)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular)
open SymplecticTransfer (IntegralGLSubgroup UniT supA)
open BaseChangeAndInduction.GL2ConverseAnalysis (PolyBoundedInVerticalStrips)
open CharactersWithLocalConditions (Fld)
variable {k : Fld} [NumberField k] {n : ℕ} {D : Dat k n} (L : D.L) {ξ : ∀ v : SymplecticTransfer.Pf k D.S, GLv (Fin (n + 1)) v.1 → ℂ}
  {π : Cusp k (Fin n)} {W' : ∀ v : RankinSelbergTheory.Pl k, GLv (Fin n) v → ℂ} {w : ArchimedeanGL₃ k n → ℂ}
theorem tw_case (F : LF D) (hU : UnitaryConverseTheorem.Cp.Unfolding₂) (hG : GW' D L) (hn : 0 < n) {μ : Measure (G k n)} {DN ν c} (hμ : μ.IsHaarMeasure)
    (hDN : IsRationalFundamentalDomain 0 μ DN) (E : IsEulerConstant μ DN ν c) {W} (hW : W ∈ D.𝒲) (hξ : Pure (LocalWhittakerSpaces D.φ) ξ) (u : π.Unitary) (cw : Continuous w)
    (hF : Fac false π w) (hA : Adm false π W') {l} (hl : TotallyRealFunctoriality.TwS D.S D.t π l) {α : ℝ} {g E' Ed M Md : ℂ → ℂ} (a1 : α < 1 / 2)
    (cM : TotallyRealFunctoriality.Cont ν α W w M) (cMd : TotallyRealFunctoriality.Cont ν α (TotallyRealFunctoriality.dualWhittakerArchimedean W) (fun h => TotallyRealFunctoriality.dualWhittakerArchimedean w (TotallyRealFunctoriality.sgI k n * h)) Md)
    (fe : ∀ s : ℂ, α < s.re → s.re < 1 - α → Md (1 - s) = g s * M s) (dE : Differentiable ℂ E') (pE : Poly E')
    (dEd : Differentiable ℂ Ed) (pEd : Poly Ed)
    (H : ∀ P Pd ε, D.φ.LE π P Pd ε → (∀ s : ℂ, D.x₀ ≤ s.re →
      HasProd (fun v : {v // v ∉ D.S} => ((D.φ.D v).map fun a => evq v.1 (P v a) s).prod⁻¹) (E' s) ∧
      HasProd (fun v : {v // v ∉ D.S} => ((D.φ.D v).map fun a => evq v.1 (Pd v a) s).prod⁻¹) (Ed s)) ∧
      ∀ s : ℂ, α < s.re → s.re < 1 - α → E' s = D.nice.choose * (∏ u ∈ D.S, (l u * (SymplecticTransfer.qv u : ℂ) ^ (-s)) ^ D.f u) * g s *
        (∏ᶠ v : {v // v ∉ D.S}, ((D.φ.D v).map fun a => ε v a s).prod) * Ed (1 - s))
    (h0 : ∃ g, pW w W' g ≠ 0) : ∃ (I : ℂ → ℂ) (x₁ : ℝ), Differentiable ℂ I ∧ Poly I ∧ ∀ s : ℂ, x₁ < s.re →
      I s = ∫ h in DN, GlobalWhittakerProduct₂ L true W (productOutside ξ) (em n.le_succ h) * pW w W' h * ((ad h : ℝ) : ℂ) ^ (s - 1 / 2) ∂μ ∧
      I (1 - s) = FunctionalEquationConstant₄ D * ∫ h in DN, dualWhittaker₃ (GlobalWhittakerProduct₂ L false W (productOutside ξ)) (em n.le_succ h) * dualWhittaker₃ (pW w W') h * ((ad h : ℝ) : ℂ) ^ (s - 1 / 2) ∂μ := by
  obtain ⟨P, Pd, ε, le, e, e', T, x, Lc⟩ := loc_ex F hn hξ (fun v h => patchedLocalWhittaker_of_notMem L true ξ h) u hA
  obtain ⟨H1, H2⟩ := H P Pd ε le
  obtain ⟨xb, hb⟩ := both L F hU hG hn hμ hDN E hW hξ u cw hF hA h0
  obtain ⟨xM, iM⟩ := cM.2.2
  obtain ⟨xD, iD⟩ := cMd.2.2
  have gπ := fun v => ((RankinSelbergTheory.Main.facEx k n π false hn u).1 v).1
  have hT : ∀ v ∈ T, v ∉ D.S := fun v h c => Finset.disjoint_left.1 Lc.dj c h
  let Ψ : AutomorphicTensorProduct.Pl k → ℂ → ℂ := fun u => PsiJ (psi u) 0 ((L u).w true) (W' u)
  let Ψ' : AutomorphicTensorProduct.Pl k → ℂ → ℂ := fun u => PsiJ (psi u) 0 (tilde ((L u).w false)) (tilde (W' u))
  let Sg : ℂ := (∏ᶠ v, centralCharacterNegOne (π.loc v)) ^ n
  let L1 : ℂ → ℂ := fun s => c * M s * (E' s * (∏ v ∈ T, e v s) * ∏ u ∈ D.S, Ψ u s)
  let L2 : ℂ → ℂ := fun s => FunctionalEquationConstant₄ D * (c * (Sg * Md s) * (Ed s * (∏ v ∈ T, e' v s) * ∏ u ∈ D.S, Ψ' u s))
  have b1 : PolyBoundedInVerticalStrips α L1 := ((BaseChangeAndInduction.GL2ConverseAnalysis.PolyBoundedInVerticalStrips.const α _).mul ⟨cM.1, cM.2.1⟩).mul (((BaseChangeAndInduction.GL2ConverseAnalysis.PolyBoundedInVerticalStrips.of dE pE).mul (BaseChangeAndInduction.GL2ConverseAnalysis.PolyBoundedInVerticalStrips.prod T fun v m =>
    .of (Lc.ent v (hT v m)).1 (Lc.ent v (hT v m)).2.1)).mul (BaseChangeAndInduction.GL2ConverseAnalysis.PolyBoundedInVerticalStrips.prod D.S fun u _ => halfPlaneBound_zetaIntegral_ramified (L u) (W' u) α))
  have b2 : PolyBoundedInVerticalStrips α L2 := (BaseChangeAndInduction.GL2ConverseAnalysis.PolyBoundedInVerticalStrips.const α _).mul (((BaseChangeAndInduction.GL2ConverseAnalysis.PolyBoundedInVerticalStrips.const α _).mul ((BaseChangeAndInduction.GL2ConverseAnalysis.PolyBoundedInVerticalStrips.const α _).mul ⟨cMd.1, cMd.2.1⟩)).mul
    (((BaseChangeAndInduction.GL2ConverseAnalysis.PolyBoundedInVerticalStrips.of dEd pEd).mul (BaseChangeAndInduction.GL2ConverseAnalysis.PolyBoundedInVerticalStrips.prod T fun v m => .of (Lc.ent v (hT v m)).2.2.1 (Lc.ent v (hT v m)).2.2.2)).mul
      (BaseChangeAndInduction.GL2ConverseAnalysis.PolyBoundedInVerticalStrips.prod D.S fun u m => halfPlaneBound_zetaIntegral_tilde_ramified (L u) (gπ u) (hl.2 u m) (mem_Wh_of_adm hA u) α)))
  have eq : ∀ s : ℂ, α < s.re → s.re < 1 - α → L1 s = L2 (1 - s) := fun s p q => by
    have x3 : ∏ᶠ v : {v // v ∉ D.S}, ((D.φ.D v).map fun a => ε v a s).prod = ∏ v ∈ T, mε D ε v s := by
      refine (BaseChangeAndInduction.Ai.fpS (S := D.S) (fun v => mε D ε v s) T fun v m1 m2 => (Lc.one v m2 m1).2.2.1 s).trans ?_
      rw [Finset.sdiff_eq_self_of_disjoint Lc.dj.symm]
    have x4 : ∏ v ∈ T, e' v (1 - s) = (∏ v ∈ T, centralCharacterNegOne (π.loc v) ^ n) * (∏ v ∈ T, mε D ε v s) * ∏ v ∈ T, e v s := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun v m => Lc.fe v (hT v m) s
    have x5 : ∏ u ∈ D.S, Ψ' u (1 - s) = (∏ u ∈ D.S, ((SymplecticTransfer.qv u : ℂ) ^ (1 / 2 : ℂ)) ^ D.f u) *
        (∏ u ∈ D.S, (l u * (SymplecticTransfer.qv u : ℂ) ^ (-s)) ^ D.f u) * ∏ u ∈ D.S, Ψ u s := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun u m => ?_
      simp only [Ψ, Ψ']
      rw [(L u).fe (π.loc u) (l u) (gπ u) (hl.2 u m) (W' u) (mem_Wh_of_adm hA u) s, ← mul_zpow, sub_eq_add_neg (1 / 2 : ℂ) s,
        cpow_add _ _ LocalHarmonicAnalysis.MirabolicRankinSelberg.qc0, mul_left_comm]
    have := cc_id hn u hl Lc.dj fun v m1 m2 => (Lc.one v m1 m2).2.2.2
    have h2 := H2 s p q
    rw [x3] at h2
    exact alg h2 (fe s p q) x4 x5 this
  obtain ⟨I, dI, pI, i1, i2⟩ := exists_entire_glue_of_functional_equation a1 b1 b2 eq
  refine ⟨I, max (max 1 (max x D.x₀)) (max xb (max xM xD)), dI, pI, fun s hs => ?_⟩
  have t1 : 1 < s.re := by simp only [max_lt_iff] at hs; exact hs.1.1
  have t2 : x < s.re := by simp only [max_lt_iff] at hs; exact hs.1.2.1
  have t3 : D.x₀ ≤ s.re := by simp only [max_lt_iff] at hs; exact hs.1.2.2.le
  have t4 : xb < s.re := by simp only [max_lt_iff] at hs; exact hs.2.1
  have t5 : xM < s.re := by simp only [max_lt_iff] at hs; exact hs.2.2.1
  have t6 : xD < s.re := by simp only [max_lt_iff] at hs; exact hs.2.2.2
  have p1 := hp_all Lc.dj (Ψ := fun v => PsiJ (psi v) 0 (PatchedLocalWhittaker L true ξ v) (W' v) s) (m := fun v => mq D P v s) (e := fun v => e v s)
    (H1 s t3).1 (fun v h => (Lc.val s t2 v h).2.2.1) fun v h t => by rw [(Lc.one v h t).1]; rfl
  have p2 := hp_all Lc.dj (Ψ := fun v => PsiJ (psi v) 0 (tilde (PatchedLocalWhittaker L false ξ v)) (tilde (W' v)) s) (m := fun v => mq D Pd v s)
    (e := fun v => e' v s) (H1 s t3).2 (fun v h => by
      rw [patchedLocalWhittaker_of_notMem L false ξ h, ← patchedLocalWhittaker_of_notMem L true ξ h]; exact (Lc.val s t2 v h).2.2.2) fun v h t => by rw [(Lc.one v h t).2.1]; rfl
  have r1 : ∏ u ∈ D.S, PsiJ (psi u) 0 (PatchedLocalWhittaker L true ξ u) (W' u) s = ∏ u ∈ D.S, Ψ u s :=
    Finset.prod_congr rfl fun u m => by simp only [Ψ]; rw [patchedLocalWhittaker_of_mem L true ξ m]
  have r2 : ∏ u ∈ D.S, PsiJ (psi u) 0 (tilde (PatchedLocalWhittaker L false ξ u)) (tilde (W' u)) s = ∏ u ∈ D.S, Ψ' u s :=
    Finset.prod_congr rfl fun u m => by simp only [Ψ']; rw [patchedLocalWhittaker_of_mem L false ξ m]
  rw [r1] at p1
  rw [r2] at p2
  refine ⟨?_, ?_⟩
  · rw [i1 s (by linarith), (hb s t4).1 _ p1, ← (iM s t5).2]
  · have q : ∫ x, TotallyRealFunctoriality.dualWhittakerArchimedean W (archimedeanEmbedding n.le_succ x) * TotallyRealFunctoriality.dualWhittakerArchimedean w x * ((adI x : ℝ) : ℂ) ^ (s - 1 / 2) ∂ν = Sg * Md s := by
      rw [(iD s t6).2, ← integral_const_mul]
      congr 1; funext y
      rw [← dualWhittaker_archimedeanSign_mul_finprod_sign hn u hF y]; ring
    rw [i2 (1 - s) (by simp; linarith), sub_sub_cancel, (hb s t4).2 _ p2, q]
end UnitaryConverseTheorem.Cp.Eu
namespace UnitaryConverseTheorem.Cp
open Eu RankinSelbergTheory.LocalIntegrandEulerProduct
open CharactersWithLocalConditions (Fld)
theorem tEul : EulerProductOfUnfolding := by
  intro hS hLF hGW hU I k _ n D L
  have F : LF D := hLF I k n D
  have hG : GW' D L := hGW I k n D L
  have hn : 0 < n := by have := D.hn; omega
  obtain ⟨-, nice⟩ := D.nice.choose_spec.choose_spec
  refine ⟨FunctionalEquationConstant₄ D, fun μ DN hμ hDN π u => ?_⟩
  obtain ⟨ν, hν⟩ := (RankinSelbergTheory.L1.sec k n).1
  obtain ⟨c, -, E⟩ := euler_ex RankinSelbergTheory.Eu.euler hμ hDN hν
  by_cases hT : ∃ l, TotallyRealFunctoriality.TwS D.S D.t π l
  · obtain ⟨l, hl⟩ := hT
    obtain ⟨α, g, E', Ed, -, a1, ⟨w, cw, w0, wF, hw⟩, dE, pE, dEd, pEd, H⟩ := nice π l hl
    refine ⟨w, w0, wF, fun W hW ξ hξ W' hA => ?_⟩
    by_cases h0 : ∃ g, RankinSelbergTheory.pW w W' g ≠ 0
    · obtain ⟨M, Md, cM, cMd, fe⟩ := hw ν hν W hW
      exact tw_case L F hU hG hn hμ hDN E hW hξ u cw wF hA hl a1 cM cMd fe dE pE dEd pEd H h0
    · exact zero_case L h0
  · obtain ⟨u₀, hu, hv⟩ : ∃ u₀ ∈ D.S, ¬ ∃ l, (D.t u₀).In (π.loc u₀) l := by
      by_contra c
      push Not at c
      choose! l hl using c
      exact hT ⟨l, u, hl⟩
    have fe := RankinSelbergTheory.Main.facEx k n π false hn u
    obtain ⟨-, i, w, cw, w1, -, hw⟩ := fe
    have wF := hw π u i
    refine ⟨w, fun z => by simp [z] at w1, wF, fun W hW ξ hξ W' hA => ?_⟩
    exact van_case L F hU hG hn hμ hDN E hW hξ u cw wF hA hu hv
end UnitaryConverseTheorem.Cp
end
end
