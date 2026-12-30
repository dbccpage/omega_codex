import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Seminorms
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.AdditiveEulerProduct
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DecayStatements
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.EqualRankStatements
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal ContDiff FourierTransform
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.A1
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
open SymplecticTransfer (UniT supA eA)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb xk LeadingInclusionMatrix upperLeftEmbedMatrix)
variable (K) in
def realPlaceAlgHom (w : RP K) : ArchimedeanCompletionProduct K →ₐ[ℝ] ℝ := (Pi.evalAlgHom ℝ _ w).comp (AlgHom.fst ℝ _ _)
variable (K) in
def complexPlaceAlgHom (w : CP K) : ArchimedeanCompletionProduct K →ₐ[ℝ] ℂ := (Pi.evalAlgHom ℝ _ w).comp (AlgHom.snd ℝ _ _)
variable (K m) in
def ιK : GL (Fin m) (ArchimedeanCompletionProduct K) →* ArchimedeanGL₃ K m :=
  (MonoidHom.pi fun w => GeneralLinearGroup.map (realPlaceAlgHom K w).toRingHom).prod
    (MonoidHom.pi fun w => GeneralLinearGroup.map (complexPlaceAlgHom K w).toRingHom)
variable (K m) in
def lK : Matrix (Fin m) (Fin m) (ArchimedeanCompletionProduct K) →ₗ[ℝ] ArchimedeanMatrixAlgebra₂ K m :=
  (LinearMap.pi fun w => (realPlaceAlgHom K w).mapMatrix.toLinearMap).prod (LinearMap.pi fun w => (complexPlaceAlgHom K w).mapMatrix.toLinearMap)
theorem lK_one_eq_one : lK K m 1 = 1 := Prod.ext (funext fun w => map_one (realPlaceAlgHom K w).mapMatrix) (funext fun w => map_one (complexPlaceAlgHom K w).mapMatrix)
theorem rI_iota_eq_lK (g : GL (Fin m) (ArchimedeanCompletionProduct K)) : rI (ιK K m g) = lK K m g.val := rfl
variable (K m) in
def eK : ArchimedeanGLEmbedding K m (ArchimedeanCompletionProduct K) := ⟨ιK K m, lK K m, fun g => by rw [rI_iota_eq_lK, map_sub, lK_one_eq_one, add_sub_cancel]⟩
variable (K) in
def trL : ArchimedeanCompletionProduct K →ₗ[ℝ] ℝ := (∑ w, (LinearMap.proj w).comp (LinearMap.fst ℝ _ _)) +
  ∑ w, (2 : ℝ) • Complex.reLm.comp ((LinearMap.proj w).comp (LinearMap.snd ℝ _ _))
theorem archimedeanTrace_apply (x : ArchimedeanCompletionProduct K) : trL K x = ∑ w, x.1 w + ∑ w, 2 * (x.2 w).re := by simp [trL]
variable (K) in
def trK (b : Bool) : ArchimedeanCompletionProduct K →ₗ[ℝ] ℝ := (if b then 1 else -1 : ℝ) • trL K
theorem trK_isND (b : Bool) : IsNondegenerateTraceForm (trK K b) := fun x h => by
  have := h (x.1, fun w => conj (x.2 w))
  simp only [trK, LinearMap.smul_apply, archimedeanTrace_apply, smul_eq_mul, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply] at this
  have e : ∑ w, x.1 w * x.1 w + ∑ w, 2 * (conj (x.2 w) * x.2 w).re = 0 := by
    rcases b
    · simp only [Bool.false_eq_true, if_false, neg_mul, one_mul, neg_eq_zero] at this; exact this
    · simpa using this
  have p1 : ∀ w, 0 ≤ x.1 w * x.1 w := fun w => mul_self_nonneg _
  have c : ∀ w, (conj (x.2 w) * x.2 w).re = Complex.normSq (x.2 w) := fun w => by
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
  have p2 : ∀ w, 0 ≤ 2 * (conj (x.2 w) * x.2 w).re := fun w => by
    rw [c]; have := Complex.normSq_nonneg (x.2 w); positivity
  rw [add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun w _ => p1 w) (Finset.sum_nonneg fun w _ => p2 w),
    Finset.sum_eq_zero_iff_of_nonneg (fun w _ => p1 w), Finset.sum_eq_zero_iff_of_nonneg (fun w _ => p2 w)] at e
  refine Prod.ext (funext fun w => mul_self_eq_zero.1 (e.1 w (Finset.mem_univ _))) (funext fun w => ?_)
  have := e.2 w (Finset.mem_univ _)
  rw [c] at this
  simpa using this
theorem inN_archimedeanInclusion {u : GL (Fin m) (ArchimedeanCompletionProduct K)} (h : UniT u) : IsArchimedeanUnitriangular (ιK K m u) := ⟨fun w => h.map _, fun w => h.map _⟩
theorem cb_iota_eq_cH (b : Bool) (u : GL (Fin m) (ArchimedeanCompletionProduct K)) : cb b (ιK K m u) = cH (trK K b) u := by
  have e : ∑ w, supA ((ιK K m u).1 w).val + ∑ w, 2 * (supA ((ιK K m u).2 w).val).re = trL K (supA u.val) := by
    rw [archimedeanTrace_apply]
    congr 1
    · exact Finset.sum_congr rfl fun w _ => SymplecticTransfer.superdiagonalSum_map₂ (realPlaceAlgHom K w).toRingHom u.val
    · exact Finset.sum_congr rfl fun w _ => congrArg (fun z : ℂ => 2 * z.re) (SymplecticTransfer.superdiagonalSum_map₂ (complexPlaceAlgHom K w).toRingHom u.val)
  rcases b
  · simp only [cb, genericUnipotentCharacter, cH, trK, Bool.false_eq_true, if_false, LinearMap.smul_apply, smul_eq_mul, e, Real.fourierChar_apply]
    rw [← Circle.coe_exp, ← Circle.coe_inv_eq_conj, ← Circle.exp_neg]
    congr 2; ring
  · simp only [cb, genericUnipotentCharacter, cH, trK, if_true, LinearMap.smul_apply, one_smul, e, Real.fourierChar_apply]
    rw [← Circle.coe_exp]
theorem archimedeanEmbedding_archimedeanInclusion (h : n ≤ m) (g : GL (Fin n) (ArchimedeanCompletionProduct K)) : archimedeanEmbedding h (ιK K n g) = ιK K m (emb h g) :=
  Prod.ext (funext fun w => by rw [LocalIntegrandEulerProduct.archimedeanEmbedding_fst]; exact (RankinSelbergTheory.RootExchange₂.emb_map _ h g).symm)
    (funext fun w => by rw [LocalIntegrandEulerProduct.archimedeanEmbedding_snd]; exact (RankinSelbergTheory.RootExchange₂.emb_map _ h g).symm)
theorem bs_finiteAdelic (b : Bool) (a : GF K m) : IsWhittakerBasePoint (eK K m) (χb K b) (trK K b) ((1, a) : G K m) := fun φ h u hu z => by
  rw [show ((1, a) : G K m) * ((eK K m).ι u, 1) = (((eK K m).ι u, 1) : G K m) * (1, a) by simp, mul_assoc,
]
  exact (LocalIntegrandEulerProduct.whittakerCoeff_archimedean_unipotent_mul b h (inN_archimedeanInclusion (K := K) hu) ((1, a) * z)).trans (by rw [cb_iota_eq_cH])
end RankinSelbergTheory.A1
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal ContDiff FourierTransform
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.A1
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
open SymplecticTransfer (UniT supA eA)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb xk LeadingInclusionMatrix upperLeftEmbedMatrix)
def mI (g : ArchimedeanGL₃ K n) : Matrix (Fin n) (Fin n) (ArchimedeanCompletionProduct K) := fun i j => (fun w => (g.1 w).val i j, fun w => (g.2 w).val i j)
theorem archimedeanMatrix_mul₃ (a b : ArchimedeanGL₃ K n) : mI (a * b) = mI a * mI b := Matrix.ext fun i j => Prod.ext
  (funext fun w => by simp [mI, Matrix.mul_apply, Prod.fst_sum, Finset.sum_apply])
  (funext fun w => by simp [mI, Matrix.mul_apply, Prod.snd_sum, Finset.sum_apply])
theorem archimedeanMatrix_one : mI (1 : ArchimedeanGL₃ K n) = 1 := Matrix.ext fun i j => Prod.ext (funext fun w => by
    simp [mI, Matrix.one_apply]; split_ifs <;> rfl) (funext fun w => by simp [mI, Matrix.one_apply]; split_ifs <;> rfl)
variable (K n) in
def ιinv : ArchimedeanGL₃ K n →* GL (Fin n) (ArchimedeanCompletionProduct K) where
  toFun g := ⟨mI g, mI g⁻¹, by rw [← archimedeanMatrix_mul₃, mul_inv_cancel, archimedeanMatrix_one], by rw [← archimedeanMatrix_mul₃, inv_mul_cancel, archimedeanMatrix_one]⟩
  map_one' := Units.ext archimedeanMatrix_one
  map_mul' a b := Units.ext (archimedeanMatrix_mul₃ a b)
theorem ιK_inv (g : ArchimedeanGL₃ K n) : ιK K n (ιinv K n g) = g := Prod.ext (funext fun w => Units.ext (Matrix.ext fun i j => rfl))
  (funext fun w => Units.ext (Matrix.ext fun i j => rfl))
theorem inv_ιK (g : GL (Fin n) (ArchimedeanCompletionProduct K)) : ιinv K n (ιK K n g) = g := Units.ext (Matrix.ext fun i j => rfl)
theorem uni_inv {u : ArchimedeanGL₃ K n} (h : IsArchimedeanUnitriangular u) : UniT (ιinv K n u) := fun i j l => Prod.ext
  (funext fun w => by
    change (u.1 w).val i j = ((1 : Matrix (Fin n) (Fin n) (ArchimedeanCompletionProduct K)) i j).1 w
    rw [(h.1 w) i j l]; by_cases e : i = j <;> simp [Matrix.one_apply, e])
  (funext fun w => by
    change (u.2 w).val i j = ((1 : Matrix (Fin n) (Fin n) (ArchimedeanCompletionProduct K)) i j).2 w
    rw [(h.2 w) i j l]; by_cases e : i = j <;> simp [Matrix.one_apply, e])
theorem ent_cont (i j : Fin n) : Continuous fun g : ArchimedeanGL₃ K n => (ιinv K n g).val i j := by
  have c1 : ∀ w, Continuous fun g : ArchimedeanGL₃ K n => (g.1 w).val i j := fun w =>
    (SymplecticTransfer.gl_entry_cont (A := ℝ) i j).comp (continuous_apply w |>.comp continuous_fst)
  have c2 : ∀ w, Continuous fun g : ArchimedeanGL₃ K n => (g.2 w).val i j := fun w =>
    (SymplecticTransfer.gl_entry_cont (A := ℂ) i j).comp (continuous_apply w |>.comp continuous_snd)
  exact (continuous_pi c1).prodMk (continuous_pi c2)
def xr (k : ℕ) (hk : k < n) (g : GL (Fin n) (ArchimedeanCompletionProduct K)) : Fin (k + 1) → ArchimedeanCompletionProduct K := fun j => g.val ⟨k, hk⟩ (Fin.castLE (by omega) j)
theorem xr_mul_emb_of_uniT (k : ℕ) (hk : k < n) (v : GL (Fin n) (ArchimedeanCompletionProduct K)) (hv : UniT v) (h : GL (Fin (k + 1)) (ArchimedeanCompletionProduct K)) :
    xr k hk (v * emb (by omega) h) = eA (k + 1) (ArchimedeanCompletionProduct K) ᵥ* h.val := funext fun j => by
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.lastBasisVector_vecMul₂]
  simp only [xr, Units.val_mul, Matrix.mul_apply, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply]
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · rw [hv _ _ le_rfl, Matrix.one_apply_eq, one_mul]
    simp only [Fin.castLE]
    rw [dif_pos ⟨Nat.lt_succ_self k, j.2⟩]
    rfl
  · intro l _ hl
    by_cases a : (l : ℕ) < k
    · rw [hv ⟨k, hk⟩ l (Fin.mk_le_mk.2 a.le), Matrix.one_apply_ne (by intro e; rw [← e] at a; exact lt_irrefl _ a), zero_mul]
    · have : k < (l : ℕ) := lt_of_le_of_ne (not_lt.1 a) (fun e => hl (Fin.ext e.symm))
      simp only [Fin.val_castLE]
      rw [dif_neg (by omega), Matrix.one_apply_ne (by intro e; rw [Fin.ext_iff] at e; simp at e; omega), mul_zero]
  · simp
def sS (k : ℕ) (x : Fin (k + 1) → ArchimedeanCompletionProduct K) : Matrix (Fin (k + 1)) (Fin (k + 1)) (ArchimedeanCompletionProduct K) :=
  1 + vecMulVec (Pi.single (Fin.last k) 1) (x - eA (k + 1) (ArchimedeanCompletionProduct K))
theorem lastRowMatrix_lastBasis (k : ℕ) : sS (K := K) k (eA (k + 1) (ArchimedeanCompletionProduct K)) = 1 := by simp [sS]
theorem lastBasis_vecMul_lastRowMatrix (k : ℕ) (x : Fin (k + 1) → ArchimedeanCompletionProduct K) : eA (k + 1) (ArchimedeanCompletionProduct K) ᵥ* sS k x = x := by
  rw [sS, vecMul_add, vecMul_one, vecMul_vecMulVec]
  have : eA (k + 1) (ArchimedeanCompletionProduct K) ⬝ᵥ Pi.single (Fin.last k) 1 = 1 := by
    rw [dotProduct_single, mul_one]; simp [eA, Fin.last]
  rw [this, one_smul, add_sub_cancel]
theorem det_lastRowMatrix (k : ℕ) (x : Fin (k + 1) → ArchimedeanCompletionProduct K) : (sS k x).det = x (Fin.last k) := by
  rw [sS, vecMulVec_eq (ι := Fin 1), det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct, Pi.single_apply, eA, Fin.last]
theorem contDiff_sS (k : ℕ) : ContDiff ℝ ∞ (sS (K := K) k) := by
  let L : (Fin (k + 1) → ArchimedeanCompletionProduct K) →ₗ[ℝ] Matrix (Fin (k + 1)) (Fin (k + 1)) (ArchimedeanCompletionProduct K) :=
    { toFun := fun x => vecMulVec (Pi.single (Fin.last k) 1) x
      map_add' := fun a b => by simp [vecMulVec_add]
      map_smul' := fun a b => by rw [RingHom.id_apply, vecMulVec_smul] }
  have : sS (K := K) k = fun x => 1 + (LinearMap.toContinuousLinearMap L) (x - eA (k + 1) (ArchimedeanCompletionProduct K)) := funext fun x => rfl
  rw [this]; fun_prop
def Λ (r : ArchimedeanCompletionProduct K) : ℝ := ∑ w, Real.log (r.1 w) + ∑ w, Real.log (Complex.normSq (r.2 w))
theorem Λ_smooth {r : ArchimedeanCompletionProduct K} (h : IsUnit r) : ContDiffAt ℝ ∞ Λ r := by
  obtain ⟨h1, h2⟩ := Prod.isUnit_iff.1 h
  refine (ContDiffAt.sum fun w _ => ?_).add (ContDiffAt.sum fun w _ => ?_)
  · exact (Real.contDiffAt_log.2 (isUnit_iff_ne_zero.1 (Pi.isUnit_iff.1 h1 w))).comp r
      ((contDiff_apply ℝ ℝ w).comp contDiff_fst).contDiffAt
  · have : ContDiff ℝ ∞ fun r : ArchimedeanCompletionProduct K => Complex.normSq (r.2 w) := by
      simp only [Complex.normSq_apply]
      have c1 : ContDiff ℝ ∞ fun r : ArchimedeanCompletionProduct K => (r.2 w).re := Complex.reCLM.contDiff.comp ((contDiff_apply ℝ ℂ w).comp contDiff_snd)
      have c2 : ContDiff ℝ ∞ fun r : ArchimedeanCompletionProduct K => (r.2 w).im := Complex.imCLM.contDiff.comp ((contDiff_apply ℝ ℂ w).comp contDiff_snd)
      exact (c1.mul c1).add (c2.mul c2)
    exact (Real.contDiffAt_log.2 (Complex.normSq_pos.2 (isUnit_iff_ne_zero.1 (Pi.isUnit_iff.1 h2 w))).ne').comp r this.contDiffAt
theorem archimedeanAbsDet_archimedeanInclusion (g : GL (Fin n) (ArchimedeanCompletionProduct K)) : adI (ιK K n g) = Real.exp (Λ g.val.det) := by
  have u : IsUnit g.val.det := g.isUnit.map (Matrix.detMonoidHom)
  obtain ⟨h1, h2⟩ := Prod.isUnit_iff.1 u
  rw [Λ, Real.exp_add, Real.exp_sum, Real.exp_sum]
  show AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((ιK K n g, (1 : GF K n)) : G K n)) = _
  unfold AutomorphicRepresentationsGL.abI AutomorphicRepresentationsGL.adelicDet
  have e1 : ∀ w, GeneralLinearGroup.det ((ιK K n g).1 w) = (g.val.det).1 w := fun w => by
    simp only [ιK, MonoidHom.prod_apply, MonoidHom.pi_apply]
    exact (RingHom.map_det (realPlaceAlgHom K w).toRingHom g.val).symm
  have e2 : ∀ w, GeneralLinearGroup.det ((ιK K n g).2 w) = (g.val.det).2 w := fun w => by
    simp only [ιK, MonoidHom.prod_apply, MonoidHom.pi_apply]
    exact (RingHom.map_det (complexPlaceAlgHom K w).toRingHom g.val).symm
  simp only [Prod.fst, Prod.snd] at e1 e2 ⊢
  rw [show ∏ᶠ v, ‖ev v ((GeneralLinearGroup.det (1 : GL (Fin n) (FiniteAdeles₄ K))) : FiniteAdeles₄ K)‖ = 1 by simp]
  rw [mul_one]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [e1, ← Real.log_abs, Real.exp_log (abs_pos.2 (isUnit_iff_ne_zero.1 (Pi.isUnit_iff.1 h1 w)))]
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [e2, Real.exp_log (Complex.normSq_pos.2 (isUnit_iff_ne_zero.1 (Pi.isUnit_iff.1 h2 w))), Complex.normSq_eq_norm_sq]
end RankinSelbergTheory.A1
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal ContDiff FourierTransform
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.A1
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
open SymplecticTransfer (UniT supA eA)
theorem iteratedDeriv_cexp_mul_ofReal (c : ℂ) (i : ℕ) : iteratedDeriv i (fun u : ℝ => Complex.exp (c * u)) = fun u : ℝ => c ^ i * Complex.exp (c * u) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ, ih]
    funext u
    have : HasDerivAt (fun u : ℝ => c ^ i * Complex.exp (c * u)) (c ^ i * (Complex.exp (c * u) * (c * 1))) u :=
      (((hasDerivAt_id u).ofReal_comp.const_mul c).cexp).const_mul _
    rw [this.deriv]; ring
theorem norm_iteratedFDeriv_cexp_mul_I (t u : ℝ) (i : ℕ) : ‖iteratedFDeriv ℝ i (fun u : ℝ => Complex.exp (t * Complex.I * u)) u‖ = |t| ^ i := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_cexp_mul_ofReal, norm_mul, norm_pow,
    show (t : ℂ) * Complex.I * u = ((t * u : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  simp
theorem twist {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {O K0 : Set V} (hO : IsOpen O) (hK : IsCompact K0)
    (hKO : K0 ⊆ O) {Φ : V → ℂ} (hΦ : ContDiff ℝ ∞ Φ) (hs : tsupport Φ ⊆ K0) {L : V → ℝ} (hL : ContDiffOn ℝ ∞ L O) :
    PolynomialBumpFamily K0 fun t x => Φ x * Complex.exp (t * Complex.I * L x) := by
  have e : ∀ t : ℝ, ContDiff ℝ ∞ fun u : ℝ => Complex.exp (t * Complex.I * u) := fun t =>
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have g : ∀ t : ℝ, ContDiffOn ℝ ∞ (fun x => Complex.exp (t * Complex.I * L x)) O := fun t =>
    (e t).comp_contDiffOn hL
  refine ⟨fun t => smooth_smul hO hΦ (g t) (hs.trans hKO), fun t => (tsupport_mul_subset_left).trans hs, fun N => ?_⟩
  obtain ⟨A, A1, hA⟩ := unif hK continuous_id (fun x _ => hΦ.contDiffAt) N
  obtain ⟨D, D1, hD⟩ := unif hK continuous_id (fun x hx => at_of hO hL (hKO hx)) N
  refine ⟨2 ^ N * A * (N.factorial * D ^ N), N, by positivity, fun t j hj x hx => ?_⟩
  have c : ∀ i ≤ N, ‖iteratedFDeriv ℝ i (fun x => Complex.exp (t * Complex.I * L x)) x‖ ≤ N.factorial * (1 + |t|) ^ N * D ^ N :=
    fun i hi => by
      refine (norm_comp isOpen_univ (e t).contDiffOn hO hL (mapsTo_univ _ _) (hKO hx) (C := (1 + |t|) ^ N) (D := D)
        (fun l (hl : l ≤ i) => by
          rw [norm_iteratedFDeriv_cexp_mul_I]
          exact (pow_le_pow_left₀ (abs_nonneg t) (by linarith [abs_nonneg t]) l).trans
            (pow_le_pow_right₀ (by linarith [abs_nonneg t]) (hl.trans hi)))
        fun l l1 hl => (hD l (hl.trans hi) x hx).trans (le_self_pow₀ D1 (by omega))).trans ?_
      have := (1 + |t|) ^ N
      calc (i.factorial : ℝ) * (1 + |t|) ^ N * D ^ i ≤ N.factorial * (1 + |t|) ^ N * D ^ N := by
            gcongr
        _ = _ := rfl
  have := norm_iteratedFDeriv_smul_le_two_pow hO hΦ.contDiffOn (g t) (hKO hx) (n := j) (fun i hi => hA i (hi.trans hj) x hx)
    fun i hi => c i (hi.trans hj)
  refine this.trans ?_
  have : (0 : ℝ) ≤ 1 + |t| := by positivity
  calc 2 ^ j * A * (N.factorial * (1 + |t|) ^ N * D ^ N) ≤ 2 ^ N * A * (N.factorial * (1 + |t|) ^ N * D ^ N) := by
        gcongr; exact one_le_two
    _ = _ := by ring
end RankinSelbergTheory.A1
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal ContDiff FourierTransform
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.A1
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
open SymplecticTransfer (UniT supA eA)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb xk)
variable (K n m) in
def OperatorFamilyInductionStep (hnm : n ≤ m) (b : Bool) (k : ℕ) (hk : k ≤ n) : Prop := ∀ Ω ∈ 𝓝 (1 : ArchimedeanGL₃ K n), ∃ (F : ArchimedeanGL₃ K n → ℂ) (T : ℝ → HOp (ArchimedeanCompletionProduct K) m),
  GoodOperatorFamily (eK K m) T ∧ Continuous F ∧ F 1 = 1 ∧
  (∀ u v (h : GL (Fin k) (ArchimedeanCompletionProduct K)), UniT u → UniT v → F (ιK K n (u * v * emb hk h)) = cH (trK K b) u * F (ιK K n (v * emb hk h))) ∧
  (∀ v (h : GL (Fin k) (ArchimedeanCompletionProduct K)), UniT v → F (ιK K n (v * emb hk h)) ≠ 0 →
    ∃ u, IsArchimedeanUnitriangular u ∧ ∃ ρ ∈ Ω, ιK K n (v * emb hk h) = u * ρ ∧ 0 ≤ F ρ) ∧
  ∀ t φ a (h : GL (Fin k) (ArchimedeanCompletionProduct K)), IsSmoothBoundedCuspidal φ → PartialWhittakerCoefficient (χb K b) 1 (lift (op (eK K m) (T t)) φ) ((1, a) * (ιK K m (emb (hk.trans hnm) h), 1)) =
    F (ιK K n (emb hk h)) * (adI (ιK K n (emb hk h)) : ℂ) ^ (-(t * Complex.I)) * PartialWhittakerCoefficient (χb K b) 1 φ (1, a)
theorem cH_mul_of_uniT (tr : ArchimedeanCompletionProduct K →ₗ[ℝ] ℝ) {u v : GL (Fin n) (ArchimedeanCompletionProduct K)} (hu : UniT u) (hv : UniT v) :
    cH tr (u * v) = cH tr u * cH tr v := by
  rw [cH, SymplecticTransfer.superdiagonalSum_mul hu hv, map_add, Real.fourierChar.map_add_eq_mul, Circle.coe_mul]; rfl
theorem cH_emb_eq (tr : ArchimedeanCompletionProduct K →ₗ[ℝ] ℝ) (h : n ≤ m) (u : GL (Fin n) (ArchimedeanCompletionProduct K)) : cH tr (emb h u) = cH tr u := by
  rw [cH, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_sup]; rfl
theorem continuous_cb (b : Bool) : Continuous (cb (K := K) (n := n) b) := by
  have : Continuous (genericUnipotentCharacter : ArchimedeanGL₃ K n → ℂ) := by
    unfold genericUnipotentCharacter
    have c1 : ∀ w, Continuous fun u : ArchimedeanGL₃ K n => supA (u.1 w).val := fun w => by
      unfold supA
      exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => by
        split_ifs
        exacts [(SymplecticTransfer.gl_entry_cont (A := ℝ) i j).comp ((continuous_apply w).comp continuous_fst), continuous_const]
    have c2 : ∀ w, Continuous fun u : ArchimedeanGL₃ K n => (supA (u.2 w).val).re := fun w => by
      refine Complex.continuous_re.comp ?_
      unfold supA
      exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => by
        split_ifs
        exacts [(SymplecticTransfer.gl_entry_cont (A := ℂ) i j).comp ((continuous_apply w).comp continuous_snd), continuous_const]
    fun_prop
  cases b
  · exact Complex.continuous_conj.comp this
  · exact this
theorem cH_one_eq_one (tr : ArchimedeanCompletionProduct K →ₗ[ℝ] ℝ) : cH tr (1 : GL (Fin n) (ArchimedeanCompletionProduct K)) = 1 := by
  have e := cH_mul_of_uniT tr (UniT.one (A := ArchimedeanCompletionProduct K) (ι := Fin n)) UniT.one
  rw [mul_one] at e
  have n1 : ‖cH tr (1 : GL (Fin n) (ArchimedeanCompletionProduct K))‖ = 1 := Circle.norm_coe _
  have : cH tr (1 : GL (Fin n) (ArchimedeanCompletionProduct K)) ≠ 0 := fun z => by rw [z, norm_zero] at n1; exact zero_ne_one n1
  exact (mul_right_eq_self₀.1 e.symm).resolve_right this
theorem cb_one_eq_one (b : Bool) : cb b (1 : ArchimedeanGL₃ K n) = 1 := by
  rw [← map_one (ιK K n), cb_iota_eq_cH, cH_one_eq_one]
theorem emb_fin_zero (hk : 0 ≤ n) (h : GL (Fin 0) (ArchimedeanCompletionProduct K)) : emb hk h = 1 := by
  rw [Subsingleton.elim h 1, map_one]
theorem kp0 (hnm : n ≤ m) (b : Bool) : OperatorFamilyInductionStep K n m hnm b 0 n.zero_le := fun Ω hΩ => by
  refine ⟨cb b, fun _ => id, GoodOperatorFamily.id, continuous_cb b, ?_, fun u v h hu hv => ?_, fun v h hv _ => ?_, fun t φ a h s => ?_⟩
  · exact cb_one_eq_one b
  · rw [emb_fin_zero, mul_one, mul_one, cb_iota_eq_cH, cb_iota_eq_cH, cH_mul_of_uniT _ hu hv]
  · refine ⟨_, inN_archimedeanInclusion (hv.mul (by rw [emb_fin_zero]; exact UniT.one)), 1, mem_of_mem_nhds hΩ, (mul_one _).symm, ?_⟩
    rw [cb_one_eq_one]; exact zero_le_one
  · rw [emb_fin_zero, emb_fin_zero, map_one, map_one, Prod.mk_one_one, mul_one, cb_one_eq_one, LocalIntegrandEulerProduct.archimedeanAbsDet_one, Complex.ofReal_one, Complex.one_cpow,
      one_mul, one_mul, op_id]
    rfl
end RankinSelbergTheory.A1
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal ContDiff FourierTransform
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.A1
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
open SymplecticTransfer (UniT supA eA)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb xk)
theorem toGL_one : toGL (1 : Matrix (Fin n) (Fin n) (ArchimedeanCompletionProduct K)) = 1 := Units.ext (toGL_val isUnit_one)
theorem key (k : ℕ) (h : GL (Fin (k + 1)) (ArchimedeanCompletionProduct K)) (hu : IsUnit (sS k (eA (k + 1) (ArchimedeanCompletionProduct K) ᵥ* h.val))) :
    ∃ g' u', h * (toGL (sS k (eA (k + 1) (ArchimedeanCompletionProduct K) ᵥ* h.val)))⁻¹ = xk (Nat.lt_succ_self k) u' * emb (Nat.le_succ k) g' := by
  refine LocalHarmonicAnalysis.MirabolicRankinSelberg.mirabolic_decomposition₂ ?_
  set x := eA (k + 1) (ArchimedeanCompletionProduct K) ᵥ* h.val
  rw [Units.val_mul, toGL_inv hu, ← vecMul_vecMul]
  have e : x = eA (k + 1) (ArchimedeanCompletionProduct K) ᵥ* sS k x := (lastBasis_vecMul_lastRowMatrix k x).symm
  calc x ᵥ* Ring.inverse (sS k x) = (eA (k + 1) (ArchimedeanCompletionProduct K) ᵥ* sS k x) ᵥ* Ring.inverse (sS k x) := by rw [← e]
    _ = _ := by rw [vecMul_vecMul, Ring.mul_inverse_cancel _ hu, vecMul_one]
theorem archimedeanAbsDet_emb_succ (k : ℕ) {hk1 : k + 1 ≤ n} (h : GL (Fin (k + 1)) (ArchimedeanCompletionProduct K)) (hu : IsUnit (sS k (eA (k + 1) (ArchimedeanCompletionProduct K) ᵥ* h.val)))
    {g' u'} (e : h * (toGL (sS k (eA (k + 1) (ArchimedeanCompletionProduct K) ᵥ* h.val)))⁻¹ = xk (Nat.lt_succ_self k) u' * emb (Nat.le_succ k) g') :
    adI (ιK K n (emb hk1 h)) = adI (ιK K n (emb (by omega) g')) * Real.exp (Λ ((eA (k + 1) (ArchimedeanCompletionProduct K) ᵥ* h.val) (Fin.last k))) := by
  have : h = xk (Nat.lt_succ_self k) u' * emb (Nat.le_succ k) g' * toGL (sS k (eA (k + 1) (ArchimedeanCompletionProduct K) ᵥ* h.val)) := by
    rw [← e, inv_mul_cancel_right]
  conv_lhs => rw [this]
  rw [map_mul, map_mul, map_mul, map_mul, LocalIntegrandEulerProduct.archimedeanAbsDet_mul, LocalIntegrandEulerProduct.archimedeanAbsDet_mul, LocalIntegrandEulerProduct.archimedeanAbsDet_unipotent (inN_archimedeanInclusion (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_uni _ (LocalHarmonicAnalysis.MirabolicRankinSelberg.uniT_xk _ _))),
    one_mul, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_emb, archimedeanAbsDet_archimedeanInclusion (emb hk1 _), LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_det, toGL_val hu, det_lastRowMatrix]
theorem cpow_exp (r : ℝ) (z : ℂ) : ((Real.exp r : ℝ) : ℂ) ^ z = Complex.exp (r * z) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos r).ne'), ← Complex.ofReal_log (Real.exp_pos r).le,
    Real.log_exp]
end RankinSelbergTheory.A1
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal ContDiff FourierTransform
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.A1
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
open SymplecticTransfer (UniT supA eA)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb xk)
theorem kirillovStep_succ (hnm : n ≤ m) (b : Bool) (k : ℕ) (hk1 : k + 1 ≤ n) (hkm : k + 1 < m) (IH : OperatorFamilyInductionStep K n m hnm b k (by omega)) :
    OperatorFamilyInductionStep K n m hnm b (k + 1) hk1 := by
  intro Ω hΩ
  have hk0 : k ≤ n := by omega
  have hk : k < n := by omega
  obtain ⟨V, Vo, V1, VV⟩ := exists_open_nhds_one_mul_subset hΩ
  obtain ⟨F, T, hT, Fc, F1, Fe, Fs, Fw⟩ := IH V (Vo.mem_nhds V1)
  set c : (Fin (k + 1) → ArchimedeanCompletionProduct K) → ArchimedeanGL₃ K n := fun x => ιK K n (emb hk1 (toGL (sS k x))⁻¹) with hc
  set O := {x : Fin (k + 1) → ArchimedeanCompletionProduct K | IsUnit (sS k x)}
  have Oo : IsOpen O := unit_open (contDiff_sS k)
  have cc : ContinuousOn c O := isEmbedding_rI.continuousOn_iff.2 (emb_smooth (eK K n) hk1 (inv_smooth (contDiff_sS k))).continuousOn
  have c0 : c (eA (k + 1) (ArchimedeanCompletionProduct K)) = 1 := by simp [c, lastRowMatrix_lastBasis, toGL_one]
  set U' := O ∩ c ⁻¹' {z | z⁻¹ ∈ V}
  have U'o : IsOpen U' := cc.isOpen_inter_preimage Oo (Vo.preimage continuous_inv)
  have eU : eA (k + 1) (ArchimedeanCompletionProduct K) ∈ U' := ⟨by simp [O, lastRowMatrix_lastBasis], by simp [c0, V1]⟩
  set a := euclideanModelEquiv (ArchimedeanCompletionProduct K) (k + 1)
  obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 (U'o.preimage a.continuous) (a.symm (eA (k + 1) (ArchimedeanCompletionProduct K))) (by simpa using eU)
  let β : ContDiffBump (a.symm (eA (k + 1) (ArchimedeanCompletionProduct K))) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  set Φ : (Fin (k + 1) → ArchimedeanCompletionProduct K) → ℂ := fun x => ((β (a.symm x) : ℝ) : ℂ)
  set K0 := a '' Metric.closedBall (a.symm (eA (k + 1) (ArchimedeanCompletionProduct K))) (ε / 2)
  have hK0 : IsCompact K0 := (isCompact_closedBall _ _).image a.continuous
  have K0U : K0 ⊆ U' := by
    rintro _ ⟨z, hz, rfl⟩
    exact hε (Metric.closedBall_subset_ball (by linarith) hz)
  have Φsm : ContDiff ℝ ∞ Φ := Complex.ofRealCLM.contDiff.comp (β.contDiff.comp a.symm.contDiff)
  have Φsu : tsupport Φ ⊆ K0 := fun x hx => by
    have h1 := tsupport_comp_subset (g := Complex.ofReal) Complex.ofReal_zero (fun x => β (a.symm x)) hx
    have h2 := tsupport_comp_subset_preimage (fun z => β z) a.symm.continuous h1
    rw [β.tsupport_eq] at h2
    exact ⟨a.symm x, h2, a.apply_symm_apply x⟩
  have Φ0 : ∀ x, x ∉ K0 → Φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (Φsu h)
  have Φ1 : Φ (eA (k + 1) (ArchimedeanCompletionProduct K)) = 1 := by
    simp only [Φ]; rw [β.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))]; simp
  have Φn : ∀ x, 0 ≤ Φ x := fun x => Complex.zero_le_real.2 (β.nonneg)
  have hL : ContDiffOn ℝ ∞ (fun x : Fin (k + 1) → ArchimedeanCompletionProduct K => -Λ (x (Fin.last k))) O := fun x hx => by
    have u : IsUnit (x (Fin.last k)) := det_lastRowMatrix k x ▸ hx.map Matrix.detMonoidHom
    exact ((Λ_smooth u).comp x (contDiff_apply ℝ (ArchimedeanCompletionProduct K) (Fin.last k)).contDiffAt).neg.contDiffWithinAt
  have P := twist Oo hK0 (fun x hx => (K0U hx).1) Φsm Φsu hL
  obtain ⟨S, hS, Sw⟩ := step (eK K m) (trK_isND (K := K) b) hkm (contDiff_sS k) hK0 (fun x hx => (K0U hx).1) P
  set p : ArchimedeanGL₃ K n → Fin (k + 1) → ArchimedeanCompletionProduct K := fun g => xr k hk (ιinv K n g)
  have pc : Continuous p := continuous_pi fun j => ent_cont _ _
  have pe : ∀ v (h : GL (Fin (k + 1)) (ArchimedeanCompletionProduct K)), UniT v → p (ιK K n (v * emb hk1 h)) = eA (k + 1) (ArchimedeanCompletionProduct K) ᵥ* h.val :=
    fun v h hv => by simp only [p, inv_ιK]; exact xr_mul_emb_of_uniT k hk v hv h
  have gv : ∀ v (h : GL (Fin (k + 1)) (ArchimedeanCompletionProduct K)) (g' : GL (Fin k) (ArchimedeanCompletionProduct K)) u',
      h * (toGL (sS k (eA (k + 1) (ArchimedeanCompletionProduct K) ᵥ* h.val)))⁻¹ = xk (Nat.lt_succ_self k) u' * emb (Nat.le_succ k) g' →
      ιK K n (v * emb hk1 h) * c (eA (k + 1) (ArchimedeanCompletionProduct K) ᵥ* h.val) = ιK K n (v * emb hk1 (xk (Nat.lt_succ_self k) u') * emb hk0 g') :=
    fun v h g' u' e => by
      simp only [c, ← map_mul, mul_assoc]
      rw [e, map_mul (emb hk1), LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_emb]
  refine ⟨fun g => Φ (p g) * F (g * c (p g)), fun t => S t ∘ T t, hS.comp hT, ?_, ?_, fun u v h hu hv => ?_,
    fun v h hv h0 => ?_, fun t φ a' h s => ?_⟩
  · exact continuous_mul_of_tsupport_subset Oo Φsm.continuous (fun x hx => (K0U (Φsu hx)).1) pc
      (Fc.comp_continuousOn (continuousOn_id.mul (cc.comp pc.continuousOn fun _ h => h)))
  · have : p 1 = eA (k + 1) (ArchimedeanCompletionProduct K) := by
      simpa [p] using pe 1 1 UniT.one
    simp only [this, Φ1, c0, mul_one, F1]
  · simp only
    rw [show u * v * emb hk1 h = (u * v) * emb hk1 h from rfl, pe _ _ (hu.mul hv), pe _ _ hv]
    by_cases x : IsUnit (sS k (eA (k + 1) (ArchimedeanCompletionProduct K) ᵥ* h.val))
    · obtain ⟨g', u', e⟩ := key k h x
      rw [gv _ _ _ _ e, gv _ _ _ _ e, mul_assoc u v, Fe _ _ _ hu (hv.mul (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_uni _ (LocalHarmonicAnalysis.MirabolicRankinSelberg.uniT_xk _ _)))]
      ring
    · rw [Φ0 _ fun h => x (K0U h).1]; ring
  · simp only at h0
    rw [pe _ _ hv] at h0
    have x0 : Φ (eA (k + 1) (ArchimedeanCompletionProduct K) ᵥ* h.val) ≠ 0 := left_ne_zero_of_mul h0
    have xK : eA (k + 1) (ArchimedeanCompletionProduct K) ᵥ* h.val ∈ K0 := by by_contra z; exact x0 (Φ0 _ z)
    obtain ⟨x1, x2⟩ := K0U xK
    obtain ⟨g', u', e⟩ := key k h x1
    have v' := hv.mul (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_uni hk1 (LocalHarmonicAnalysis.MirabolicRankinSelberg.uniT_xk (Nat.lt_succ_self k) u'))
    rw [gv _ _ _ _ e] at h0
    obtain ⟨u, hu, ρ', hρ', e1, e2⟩ := Fs _ g' v' (right_ne_zero_of_mul h0)
    refine ⟨u, hu, ρ' * (c (eA (k + 1) (ArchimedeanCompletionProduct K) ᵥ* h.val))⁻¹, VV (Set.mul_mem_mul hρ' x2), ?_, ?_⟩
    · rw [← mul_assoc, ← e1, ← gv _ _ _ _ e, mul_inv_cancel_right]
    · have r : u⁻¹ * ιK K n (v * emb hk1 h) = ρ' * (c (eA (k + 1) (ArchimedeanCompletionProduct K) ᵥ* h.val))⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← e1, ← gv _ _ _ _ e, mul_inv_cancel_right]
      have pr : p (ρ' * (c (eA (k + 1) (ArchimedeanCompletionProduct K) ᵥ* h.val))⁻¹) = eA (k + 1) (ArchimedeanCompletionProduct K) ᵥ* h.val := by
        rw [← r, ← ιK_inv u⁻¹, ← map_mul, ← mul_assoc]
        exact pe _ _ ((uni_inv hu).inv.mul hv |> fun z => by simpa [map_inv] using z)
      simp only
      rw [pr, inv_mul_cancel_right]
      exact mul_nonneg (Φn _) e2
  · have ps := L2.ps_χb (K := K) b
    have sc := (hT.good t).sc φ s
    rw [op_comp (S t) (hT.eqv t), lift_comp]
    refine (Sw (χb K b) t (lift (op (eK K m) (T t)) φ) (1, a') ps sc (bs_finiteAdelic b a') h).trans ?_
    have pe1 : p (ιK K n (emb hk1 h)) = eA (k + 1) (ArchimedeanCompletionProduct K) ᵥ* h.val := by simpa using pe 1 h UniT.one
    simp only
    rw [pe1]
    by_cases x : IsUnit (sS k (eA (k + 1) (ArchimedeanCompletionProduct K) ᵥ* h.val))
    · obtain ⟨g', u', e⟩ := key k h x
      have xu := LocalHarmonicAnalysis.MirabolicRankinSelberg.uniT_xk (Nat.lt_succ_self k) u'
      rw [e, map_mul, map_mul, show ((eK K m).ι (emb hkm.le (xk (Nat.lt_succ_self k) u')) *
        (eK K m).ι (emb hkm.le (emb (Nat.le_succ k) g')), (1 : GF K m)) = ((eK K m).ι (emb hkm.le (xk (Nat.lt_succ_self k) u')), 1) *
        (ιK K m (emb (hk0.trans hnm) g'), 1) by rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_emb]; exact Prod.ext rfl (mul_one 1).symm, ← mul_assoc,
        bs_finiteAdelic b a' _ sc _ (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_uni _ xu), Fw t φ a' g' s]
      have gv1 := gv 1 h g' u' e
      simp only [one_mul] at gv1
      have fe := Fe (emb hk1 (xk (Nat.lt_succ_self k) u')) 1 g' (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_uni _ xu) UniT.one
      simp only [mul_one] at fe
      rw [gv1, fe, archimedeanAbsDet_emb_succ k h x e, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (LocalIntegrandEulerProduct.archimedeanAbsDet_pos _).le (Real.exp_pos _).le,
        cpow_exp, cH_emb_eq, cH_emb_eq, one_mul]
      have : (t : ℂ) * Complex.I * ((-Λ ((eA (k + 1) (ArchimedeanCompletionProduct K) ᵥ* h.val) (Fin.last k)) : ℝ) : ℂ) =
          (Λ ((eA (k + 1) (ArchimedeanCompletionProduct K) ᵥ* h.val) (Fin.last k)) : ℂ) * -(t * Complex.I) := by push_cast; ring
      rw [this]
      ring
    · rw [Φ0 _ fun h => x (K0U h).1]; ring
end RankinSelbergTheory.A1
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal ContDiff FourierTransform
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.A1
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
open SymplecticTransfer (UniT supA eA)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb xk)
theorem kirillovStep_all (hnm : n ≤ m) (b : Bool) : ∀ k (hk : k ≤ n), k < m → OperatorFamilyInductionStep K n m hnm b k hk := by
  intro k
  induction k with
  | zero => exact fun _ _ => kp0 hnm b
  | succ k ih => exact fun hk hkm => kirillovStep_succ hnm b k hk hkm (ih (by omega) (by omega))
end RankinSelbergTheory.A1
namespace RankinSelbergTheory
open A1
theorem kirillov_holds : KirillovTrick := by
  intro K _ _ n m hnm b Ω hΩ
  obtain ⟨F, T, hT, Fc, F1, Fe, Fs, Fw⟩ := kirillovStep_all (K := K) hnm.le b n le_rfl hnm Ω hΩ
  refine ⟨F, fun t => op (eK K m) (T t), Fc, F1, fun u hu h => ?_, fun h h0 => ?_, hT.good, fun t φ s h a => ?_,
    fun k => ?_⟩
  · have := Fe (ιinv K n u) 1 (ιinv K n h) (uni_inv hu) SymplecticTransfer.UniT.one
    simp only [mul_one, one_mul, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_self, map_mul, ιK_inv] at this
    rw [this, ← cb_iota_eq_cH, ιK_inv]
  · have := Fs 1 (ιinv K n h) SymplecticTransfer.UniT.one
    simp only [one_mul, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_self, ιK_inv] at this
    exact this h0
  · have := Fw t φ a (ιinv K n h) s
    simp only [LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_self, ιK_inv] at this
    rw [← this, ← archimedeanEmbedding_archimedeanInclusion, ιK_inv]
    congr 1
    exact Prod.ext (one_mul _).symm (mul_one _).symm
  · obtain ⟨k', N, C, -, h⟩ := hT.sem k
    exact ⟨k', N, C, h⟩
end RankinSelbergTheory
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal ContDiff FourierTransform
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.A1
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
open SymplecticTransfer (UniT supA eA)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb xk lw lM upperLeftEmbedMatrix)
section
variable {A : Type} [CommRing A] {j N : ℕ}
def blockExtensionMatrix (N : ℕ) (g : GL (Fin n) A) (x : Fin j → Fin n → A) : Matrix (Fin N) (Fin N) A := of fun a b =>
  if hb : b.val < n then (if ha : a.val < n then g.val ⟨a, ha⟩ ⟨b, hb⟩ else if hj : a.val - n < j then x ⟨a - n, hj⟩ ⟨b, hb⟩ else 0)
  else if a = b then 1 else 0
theorem block_val_eq_blockExtensionMatrix (h : n ≤ N) (g : GL (Fin n) A) (x : Fin j → Fin n → A) : (bl N g x).val = blockExtensionMatrix N g x := by
  have v : (emb h g * lw h (of x)).val = blockExtensionMatrix N g x := Matrix.ext fun a b => by
    rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.embed_mul_lowerUnipotent_val, Matrix.add_apply, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, LocalHarmonicAnalysis.MirabolicRankinSelberg.lowerBlockMatrix_apply]
    simp only [blockExtensionMatrix, of_apply, one_apply, Fin.ext_iff]
    split_ifs <;> first | omega | simp
  show (toGL _).val = _
  rw [show (of _ : Matrix (Fin N) (Fin N) A) = blockExtensionMatrix N g x from rfl, RootExchange₂.toGL_eq' v, v]
def paddedRowVector (i : ℕ) (z : Fin n → A) : Fin (n + i + 1) → A := fun l => if hl : l.val < n then z ⟨l, hl⟩ else if l.val = n + i then 1 else 0
theorem rowv_apply_zero (i : ℕ) : paddedRowVector (A := A) (n := n) i 0 = eA (n + i + 1) A := funext fun l => by
  simp only [paddedRowVector, eA, Pi.zero_apply]; split_ifs <;> first | omega | rfl
theorem lastRow_block_eq_paddedRowVector (i : ℕ) (h : GL (Fin n) A) (x : Fin (i + 1) → Fin n → A) :
    eA (n + i + 1) A ᵥ* (bl (n + i + 1) h x).val = paddedRowVector i (x (Fin.last i)) := funext fun b => by
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.lastBasisVector_vecMul₂, block_val_eq_blockExtensionMatrix (by omega)]
  simp only [blockExtensionMatrix, of_apply, paddedRowVector, Fin.last, Fin.val_last, Fin.ext_iff]
  split_ifs <;> first | omega | rfl | (congr 1; ext; simp)
theorem block_fin_zero (g : GL (Fin n) A) (x : Fin 0 → Fin n → A) : bl n g x = g := Units.ext (by
  rw [block_val_eq_blockExtensionMatrix le_rfl]; ext a b; simp [blockExtensionMatrix, a.2, b.2])
theorem bl_succ_eq_emb (j : ℕ) (g : GL (Fin n) A) (x : Fin j → Fin n → A) :
    bl (n + 1 + j) g x = emb (by omega) (bl (n + j) g x) := Units.ext (by
  rw [block_val_eq_blockExtensionMatrix (by omega), LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, block_val_eq_blockExtensionMatrix (by omega)]
  ext a b
  simp only [blockExtensionMatrix, of_apply, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, one_apply, Fin.ext_iff]
  split_ifs <;> first | omega | rfl | simp_all | omega)
end
theorem mul_last {R : Type} [CommRing R] (k : ℕ) (P : Matrix (Fin (k + 1)) (Fin (k + 1)) R)
    (hP : ∀ a, P a (Fin.last k) = if a = Fin.last k then 1 else 0) (d : Fin (k + 1) → R) :
    P * (1 + vecMulVec (Pi.single (Fin.last k) 1) d) = P + vecMulVec (Pi.single (Fin.last k) 1) d := by
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_vecMulVec, mulVec_single]
  congr 1
  ext a b
  simp [vecMulVec_apply, hP, Pi.single_apply]
theorem bl_succ_eq_emb_mul_sS (i : ℕ) (h : GL (Fin n) (ArchimedeanCompletionProduct K)) (x : Fin (i + 1) → Fin n → ArchimedeanCompletionProduct K) :
    bl (n + i + 1) h x = emb (Nat.le_succ _) (bl (n + i) h (Fin.init x)) * toGL (sS (n + i) (paddedRowVector i (x (Fin.last i)))) := by
  have u : IsUnit (sS (n + i) (paddedRowVector i (x (Fin.last i)))) := by
    rw [Matrix.isUnit_iff_isUnit_det, det_lastRowMatrix]; simp [paddedRowVector]
  refine Units.ext ?_
  rw [Units.val_mul, toGL_val u, sS, mul_last _ _ (fun a => by
    rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, dif_neg (by simp), one_apply]), LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, block_val_eq_blockExtensionMatrix (by omega),
    block_val_eq_blockExtensionMatrix (by omega)]
  refine Matrix.ext fun a b => ?_
  simp only [Matrix.add_apply, vecMulVec_apply, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, blockExtensionMatrix, of_apply, one_apply, Pi.sub_apply, paddedRowVector, eA,
    Pi.single_apply, Fin.init]
  have a2 := a.2
  have b2 := b.2
  simp only [Fin.ext_iff, Fin.val_last] at *
  split_ifs <;> first | omega | simp | skip
  all_goals (congr 1; exact Fin.ext (by simp only [Fin.val_last]; omega))
theorem archimedeanBlockElement_eq (h : n ≤ m) {j : ℕ} (g : ArchimedeanGL₃ K n) (x : Fin j → Fin n → ArchimedeanCompletionProduct K) : archimedeanBlockElement m g x = ιK K m (bl m (ιinv K n g) x) := by
  refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
  · show ((adelicBlockElement m ((g, 1) : G K n) fun a b => ((x a b, 0) : AdeleRingProduct K)).1.1 w) = RootExchange₂.gm (realPlaceAlgHom K w).toRingHom (bl m (ιinv K n g) x)
    rw [RootExchange₂.r1, adelicBlockElement, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self, RootExchange₂.map_blockElement _ h, RootExchange₂.map_blockElement _ h]
    rfl
  · show ((adelicBlockElement m ((g, 1) : G K n) fun a b => ((x a b, 0) : AdeleRingProduct K)).1.2 w) = RootExchange₂.gm (complexPlaceAlgHom K w).toRingHom (bl m (ιinv K n g) x)
    rw [RootExchange₂.r2, adelicBlockElement, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self, RootExchange₂.map_blockElement _ h, RootExchange₂.map_blockElement _ h]
    rfl
end RankinSelbergTheory.A1
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal ContDiff FourierTransform
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.A1
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
open SymplecticTransfer (UniT supA eA)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb xk)
theorem cpt_of_bdd {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {S : Set X} (hS : IsClosed S)
    {R : ℝ} (h : ∀ x ∈ S, ‖x‖ ≤ R) : IsCompact S :=
  Metric.isCompact_of_isClosed_isBounded hS ((Metric.isBounded_closedBall (x := 0) (r := R)).subset fun x hx => by
    simpa using h x hx)
theorem continuous_rowv (i : ℕ) : Continuous (paddedRowVector (A := ArchimedeanCompletionProduct K) (n := n) i) := continuous_pi fun l => by
  unfold paddedRowVector; split_ifs
  exacts [continuous_apply _, continuous_const, continuous_const]
theorem norm_le_norm_rowv (i : ℕ) (z : Fin n → ArchimedeanCompletionProduct K) : ‖z‖ ≤ ‖paddedRowVector i z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => by
    have := norm_le_pi_norm (paddedRowVector i z) (Fin.castLE (by omega) l)
    simpa [paddedRowVector, l.2] using this
theorem hasCompactSupport_comp_paddedRowVector (i : ℕ) {γ : (Fin (n + i + 1) → ArchimedeanCompletionProduct K) → ℝ} (hγ : Continuous γ) (h : HasCompactSupport γ) :
    HasCompactSupport fun z : Fin n → ArchimedeanCompletionProduct K => γ (paddedRowVector i z) := by
  obtain ⟨R, hR⟩ := h.isCompact.isBounded.subset_closedBall 0
  refine IsCompact.of_isClosed_subset (cpt_of_bdd (S := paddedRowVector i ⁻¹' tsupport γ) ((isClosed_tsupport _).preimage (continuous_rowv i))
    fun z hz => (norm_le_norm_rowv i z).trans (by simpa using hR hz)) (isClosed_tsupport _)
    (tsupport_comp_subset_preimage γ (continuous_rowv i))
theorem hasCompactSupport_init_mul_last {i : ℕ} {Θ : (Fin i → Fin n → ArchimedeanCompletionProduct K) → ℝ} {θ : (Fin n → ArchimedeanCompletionProduct K) → ℝ} (h1 : HasCompactSupport Θ)
    (h2 : HasCompactSupport θ) : HasCompactSupport fun x : Fin (i + 1) → Fin n → ArchimedeanCompletionProduct K => Θ (Fin.init x) * θ (x (Fin.last i)) := by
  obtain ⟨R1, hR1⟩ := h1.isCompact.isBounded.subset_closedBall 0
  obtain ⟨R2, hR2⟩ := h2.isCompact.isBounded.subset_closedBall 0
  have ci : Continuous (Fin.init : (Fin (i + 1) → Fin n → ArchimedeanCompletionProduct K) → _) := continuous_pi fun l => continuous_apply _
  refine IsCompact.of_isClosed_subset (cpt_of_bdd (S := {x : Fin (i + 1) → Fin n → ArchimedeanCompletionProduct K | Fin.init x ∈ tsupport Θ ∧ x (Fin.last i) ∈ tsupport θ})
    (((isClosed_tsupport _).preimage ci).inter ((isClosed_tsupport _).preimage (continuous_apply _)))
    (R := max R1 R2) fun x hx => ?_) (isClosed_tsupport _) ?_
  · refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans ((by simpa using hR1 hx.1 : ‖Fin.init x‖ ≤ R1).trans
      (le_max_left _ _)))).2 fun l => ?_
    induction l using Fin.lastCases with
    | last => exact (by simpa using hR2 hx.2 : ‖x (Fin.last i)‖ ≤ R2).trans (le_max_right _ _)
    | cast l => exact (norm_le_pi_norm (Fin.init x) l).trans ((by simpa using hR1 hx.1 : ‖Fin.init x‖ ≤ R1).trans (le_max_left _ _))
  · refine closure_minimal (fun x hx => ⟨subset_tsupport _ (left_ne_zero_of_mul hx), subset_tsupport _ (right_ne_zero_of_mul hx)⟩) ?_
    exact ((isClosed_tsupport _).preimage ci).inter ((isClosed_tsupport _).preimage (continuous_apply _))
end RankinSelbergTheory.A1
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal ContDiff FourierTransform
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.A1
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
open SymplecticTransfer (UniT supA eA)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb xk)
variable (K n) in
def KirillovDualStep (j : ℕ) (b : Bool) (F : ArchimedeanGL₃ K n → ℂ) (i : ℕ) (hi : i ≤ j) : Prop := ∃ (Θ : (Fin i → Fin n → ArchimedeanCompletionProduct K) → ℝ)
  (T : ℝ → HOp (ArchimedeanCompletionProduct K) (n + 1 + j)), Continuous Θ ∧ HasCompactSupport Θ ∧ (∀ x, 0 ≤ Θ x) ∧ Θ 0 = 1 ∧ GoodOperatorFamily (eK K (n + 1 + j)) T ∧
  ∀ φ a (h : GL (Fin n) (ArchimedeanCompletionProduct K)) x, IsSmoothBoundedCuspidal φ → PartialWhittakerCoefficient (χb K b) 1 (lift (op (eK K (n + 1 + j)) (T 0)) φ)
    ((1, a) * (ιK K (n + 1 + j) (emb (by omega) (bl (n + i) h x)), 1)) = F (ιK K n h) * Θ x * PartialWhittakerCoefficient (χb K b) 1 φ (1, a)
theorem kd0 (j : ℕ) (b : Bool) {F : ArchimedeanGL₃ K n → ℂ} {T : ℝ → HOp (ArchimedeanCompletionProduct K) (n + 1 + j)} (hT : GoodOperatorFamily (eK K (n + 1 + j)) T)
    (Fw : ∀ t φ a (h : GL (Fin n) (ArchimedeanCompletionProduct K)), IsSmoothBoundedCuspidal φ → PartialWhittakerCoefficient (χb K b) 1 (lift (op (eK K (n + 1 + j)) (T t)) φ)
      ((1, a) * (ιK K (n + 1 + j) (emb (by omega) h), 1)) =
      F (ιK K n (emb le_rfl h)) * (adI (ιK K n (emb le_rfl h)) : ℂ) ^ (-(t * Complex.I)) * PartialWhittakerCoefficient (χb K b) 1 φ (1, a)) :
    KirillovDualStep K n j b F 0 (Nat.zero_le _) := by
  refine ⟨fun _ => 1, T, continuous_const, ?_, fun _ => zero_le_one, rfl, hT, fun φ a h x s => ?_⟩
  · exact IsCompact.of_isClosed_subset isCompact_univ (isClosed_tsupport _) (subset_univ _)
  · have := Fw 0 φ a h s
    rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_self, Complex.ofReal_zero, zero_mul, neg_zero, Complex.cpow_zero, mul_one] at this
    have e : bl (n + 0) h x = h := block_fin_zero h x
    simp only [Complex.ofReal_one, mul_one]
    rw [e]; exact this
theorem kirillovDualStep_succ (j : ℕ) (b : Bool) (F : ArchimedeanGL₃ K n → ℂ) (i : ℕ) (hi : i + 1 ≤ j) (IH : KirillovDualStep K n j b F i (by omega)) :
    KirillovDualStep K n j b F (i + 1) hi := by
  obtain ⟨Θ, T, Θc, Θs, Θn, Θ0, hT, Tw⟩ := IH
  have hkm : n + i + 1 < n + 1 + j := by omega
  set O := {x : Fin (n + i + 1) → ArchimedeanCompletionProduct K | IsUnit (sS (n + i) x)}
  have Oo : IsOpen O := unit_open (contDiff_sS (n + i))
  have eO : eA (n + i + 1) (ArchimedeanCompletionProduct K) ∈ O := by simp [O, lastRowMatrix_lastBasis]
  set a := euclideanModelEquiv (ArchimedeanCompletionProduct K) (n + i + 1)
  obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 (Oo.preimage a.continuous) (a.symm (eA (n + i + 1) (ArchimedeanCompletionProduct K))) (by simpa using eO)
  let β : ContDiffBump (a.symm (eA (n + i + 1) (ArchimedeanCompletionProduct K))) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  set γ : (Fin (n + i + 1) → ArchimedeanCompletionProduct K) → ℝ := fun x => β (a.symm x)
  set Φ : (Fin (n + i + 1) → ArchimedeanCompletionProduct K) → ℂ := fun x => ((γ x : ℝ) : ℂ)
  set K0 := a '' Metric.closedBall (a.symm (eA (n + i + 1) (ArchimedeanCompletionProduct K))) (ε / 2)
  have hK0 : IsCompact K0 := (isCompact_closedBall _ _).image a.continuous
  have K0O : K0 ⊆ O := by
    rintro _ ⟨z, hz, rfl⟩
    exact hε (Metric.closedBall_subset_ball (by linarith) hz)
  have γc : Continuous γ := β.continuous.comp a.symm.continuous
  have γs : tsupport γ ⊆ K0 := fun x hx => by
    have h2 := tsupport_comp_subset_preimage (fun z => β z) a.symm.continuous hx
    rw [β.tsupport_eq] at h2
    exact ⟨a.symm x, h2, a.apply_symm_apply x⟩
  have Φsm : ContDiff ℝ ∞ Φ := Complex.ofRealCLM.contDiff.comp (β.contDiff.comp a.symm.contDiff)
  have Φsu : tsupport Φ ⊆ K0 := (tsupport_comp_subset (g := Complex.ofReal) Complex.ofReal_zero γ).trans γs
  have P := twist Oo hK0 K0O Φsm Φsu (L := fun _ => 0) contDiffOn_const
  obtain ⟨S, hS, Sw⟩ := step (eK K (n + 1 + j)) (trK_isND (K := K) b) hkm (contDiff_sS (n + i)) hK0 (fun x hx => K0O hx) P
  set θ : (Fin n → ArchimedeanCompletionProduct K) → ℝ := fun z => γ (paddedRowVector i z)
  refine ⟨fun x => Θ (Fin.init x) * θ (x (Fin.last i)), fun t => S t ∘ T t, ?_, hasCompactSupport_init_mul_last Θs
    (hasCompactSupport_comp_paddedRowVector i γc (hK0.of_isClosed_subset (isClosed_tsupport _) γs)), fun x => mul_nonneg (Θn _) β.nonneg, ?_,
    hS.comp hT, fun φ a' h x s => ?_⟩
  · exact (Θc.comp (continuous_pi fun l => continuous_apply _)).mul (γc.comp ((continuous_rowv i).comp (continuous_apply _)))
  · simp only [θ, γ]
    rw [show Fin.init (0 : Fin (i + 1) → Fin n → ArchimedeanCompletionProduct K) = 0 from rfl, Θ0, Pi.zero_apply, rowv_apply_zero,
      β.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity)), one_mul]
  · have ps := L2.ps_χb (K := K) b
    have sc := (hT.good 0).sc φ s
    rw [op_comp (S 0) (hT.eqv 0), lift_comp]
    refine (Sw (χb K b) 0 (lift (op (eK K (n + 1 + j)) (T 0)) φ) (1, a') ps sc (bs_finiteAdelic b a') (bl (n + i + 1) h x)).trans ?_
    rw [lastRow_block_eq_paddedRowVector, show bl (n + i + 1) h x * (toGL (sS (n + i) (paddedRowVector i (x (Fin.last i)))))⁻¹ =
      emb (Nat.le_succ _) (bl (n + i) h (Fin.init x)) by rw [bl_succ_eq_emb_mul_sS, mul_inv_cancel_right], LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_emb]
    have := Tw φ a' h (Fin.init x) s
    rw [show (eK K (n + 1 + j)).ι = ιK K (n + 1 + j) from rfl, this]
    simp only [Φ, θ, γ, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, Complex.ofReal_mul]
    ring
theorem kirillovDualStep_all (j : ℕ) (b : Bool) {F : ArchimedeanGL₃ K n → ℂ} {T : ℝ → HOp (ArchimedeanCompletionProduct K) (n + 1 + j)} (hT : GoodOperatorFamily (eK K (n + 1 + j)) T)
    (Fw : ∀ t φ a (h : GL (Fin n) (ArchimedeanCompletionProduct K)), IsSmoothBoundedCuspidal φ → PartialWhittakerCoefficient (χb K b) 1 (lift (op (eK K (n + 1 + j)) (T t)) φ)
      ((1, a) * (ιK K (n + 1 + j) (emb (by omega) h), 1)) =
      F (ιK K n (emb le_rfl h)) * (adI (ιK K n (emb le_rfl h)) : ℂ) ^ (-(t * Complex.I)) * PartialWhittakerCoefficient (χb K b) 1 φ (1, a)) :
    ∀ i (hi : i ≤ j), KirillovDualStep K n j b F i hi := by
  intro i
  induction i with
  | zero => exact fun _ => kd0 j b hT Fw
  | succ i ih => exact fun hi => kirillovDualStep_succ j b F i hi (ih (by omega))
theorem kirillovDualProductForm_holds : KirillovDualProductForm := by
  intro K _ _ n j b Ω hΩ
  have hnm : n < n + 1 + j := by omega
  obtain ⟨F, T, hT, Fc, F1, Fe, Fs, Fw⟩ := kirillovStep_all (K := K) hnm.le b n le_rfl hnm Ω hΩ
  obtain ⟨Θ, T', Θc, Θs, Θn, Θ0, hT', Tw⟩ := kirillovDualStep_all j b hT Fw j le_rfl
  refine ⟨F, Θ, op (eK K (n + 1 + j)) (T' 0), Fc, F1, fun u hu h => ?_, fun h h0 => ?_, Θc, Θs, Θn, Θ0, hT'.good 0,
    fun φ s h x a => ?_⟩
  · have := Fe (ιinv K n u) 1 (ιinv K n h) (uni_inv hu) SymplecticTransfer.UniT.one
    simp only [mul_one, one_mul, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_self, map_mul, ιK_inv] at this
    rw [this, ← cb_iota_eq_cH, ιK_inv]
  · have := Fs 1 (ιinv K n h) SymplecticTransfer.UniT.one
    simp only [one_mul, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_self, ιK_inv] at this
    exact this h0
  · have := Tw φ a (ιinv K n h) x s
    rw [ιK_inv, ← bl_succ_eq_emb, ← archimedeanBlockElement_eq hnm.le] at this
    rw [← this]
    congr 1
    exact Prod.ext (one_mul _).symm (mul_one _).symm
end RankinSelbergTheory.A1
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal ContDiff FourierTransform
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.WhittakerEstimates
open AutomorphicRepresentationsGL RankinSelbergTheory.A1
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
open SymplecticTransfer (UniT supA eA)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb xk)
variable (K m) in
def ιv (v : CP K) : GL (Fin m) ℂ →* ArchimedeanGL₃ K m :=
  (MonoidHom.inr _ _).comp (MonoidHom.mulSingle (fun _ => GL (Fin m) ℂ) v)
variable (K m) in
def lv (v : CP K) : Matrix (Fin m) (Fin m) ℂ →ₗ[ℝ] ArchimedeanMatrixAlgebra₂ K m :=
  (LinearMap.inr ℝ _ _).comp (LinearMap.single ℝ (fun _ : CP K => Matrix (Fin m) (Fin m) ℂ) v)
theorem ιv_snd (v : CP K) (g : GL (Fin m) ℂ) : (ιv K m v g).2 v = g := by simp [ιv]
theorem ιv_ne {v w : CP K} (h : w ≠ v) (g : GL (Fin m) ℂ) : (ιv K m v g).2 w = 1 := by simp [ιv, h]
theorem ιv_fst (v w) (g : GL (Fin m) ℂ) : (ιv K m v g).1 w = 1 := rfl
variable (K m) in
def eV (v : CP K) : ArchimedeanGLEmbedding K m ℂ := ⟨ιv K m v, lv K m v, fun g => by
  refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
  · show ((ιv K m v g).1 w).val = (1 : Matrix (Fin m) (Fin m) ℝ) + 0
    rw [ιv_fst]; simp
  · show ((ιv K m v g).2 w).val = (1 : Matrix (Fin m) (Fin m) ℂ) + (Pi.single v (g.val - 1) : CP K → Matrix (Fin m) (Fin m) ℂ) w
    by_cases h : w = v
    · subst h; rw [ιv_snd]; simp
    · rw [ιv_ne h]; simp [h]⟩
theorem complexPlaceInclusion_eq (v : CP K) (h : GL (Fin m) ℂ) : jC v h = (((eV K m v).ι h, 1) : G K m) := rfl
theorem mul_ι (v : CP K) (g : G K m) (y : GL (Fin m) ℂ) :
    g * ((eV K m v).ι y, 1) = (((g.1.1, Function.update g.1.2 v (g.1.2 v * y)), g.2) : G K m) := by
  refine Prod.ext (Prod.ext (mul_one _) (funext fun w => ?_)) (mul_one _)
  by_cases h : w = v
  · subst h
    show g.1.2 w * (ιv K m w y).2 w = _
    rw [ιv_snd]; simp
  · show g.1.2 w * (ιv K m v y).2 w = _
    rw [ιv_ne h]; simp [h]
theorem opAt_eq {T : HOp ℂ m} (h : Eqv T) (v : CP K) : opAt (K := K) v T = op (eV K m v) T := by
  funext F g
  have e : ∀ y, g * (eV K m v).ι y = (g.1, Function.update g.2 v (g.2 v * y)) := fun y => by
    refine Prod.ext (mul_one _) (funext fun w => ?_)
    by_cases c : w = v
    · subst c
      show g.2 w * (ιv K m w y).2 w = _
      rw [ιv_snd]; simp
    · show g.2 w * (ιv K m v y).2 w = _
      rw [ιv_ne c]; simp [c]
  simp only [opAt, op, e]
  have := h (fun y => F (g.1, Function.update g.2 v y)) (g.2 v) 1
  rw [mul_one] at this
  exact this.symm
def trV (b : Bool) : ℂ →ₗ[ℝ] ℝ := ((if b then 1 else -1 : ℝ) * 2) • Complex.reLm
theorem signedComplexTrace_apply (b : Bool) (z : ℂ) : trV b z = (if b then 1 else -1 : ℝ) * 2 * z.re := rfl
theorem trV_isND (b : Bool) : IsNondegenerateTraceForm (trV b) := fun x h => by
  have := h (conj x)
  rw [signedComplexTrace_apply, mul_comm (conj x), Complex.mul_conj, Complex.ofReal_re] at this
  have c : ((if b then 1 else -1 : ℝ) * 2) ≠ 0 := by split_ifs <;> norm_num
  simpa using (mul_eq_zero.1 this).resolve_left c
theorem c1_eq (b : Bool) (u : GL (Fin n) ℂ) : c1 b u = cH (trV b) u := by
  simp only [c1, cH, signedComplexTrace_apply, Real.fourierChar_apply]
  congr 1
  cases b <;> simp <;> ring
theorem character_complexPlaceInclusion (b : Bool) (v : CP K) (u : GL (Fin m) ℂ) : cb b (ιv K m v u) = cH (trV b) u := by
  have e : ∑ w, supA ((ιv K m v u).1 w).val + ∑ w, 2 * (supA ((ιv K m v u).2 w).val).re = 2 * (supA u.val).re := by
    have e1 : ∑ w, supA ((ιv K m v u).1 w).val = 0 := Finset.sum_eq_zero fun w _ => by rw [ιv_fst]; simp
    rw [e1, zero_add, Finset.sum_eq_single v (fun w _ c => by rw [ιv_ne c]; simp) (by simp), ιv_snd]
  rcases b
  · simp only [cb, genericUnipotentCharacter, cH, signedComplexTrace_apply, Bool.false_eq_true, if_false, e, Real.fourierChar_apply]
    rw [← Circle.coe_exp, ← Circle.coe_inv_eq_conj, ← Circle.exp_neg]
    congr 2; ring
  · simp only [cb, genericUnipotentCharacter, cH, signedComplexTrace_apply, if_true, e, Real.fourierChar_apply]
    rw [← Circle.coe_exp]
    congr 2; ring
theorem inN_complexPlaceInclusion (v : CP K) {u : GL (Fin m) ℂ} (h : UniT u) : IsArchimedeanUnitriangular (ιv K m v u) := ⟨fun w => UniT.one (A := ℝ), fun w => by
  by_cases c : w = v
  · subst c; rw [ιv_snd]; exact h
  · rw [ιv_ne c]; exact UniT.one⟩
theorem bs_complexPlace (b : Bool) {v : CP K} (g : G K m) (hg : g.1.2 v = 1) : IsWhittakerBasePoint (eV K m v) (χb K b) (trV b) g := fun φ h u hu z => by
  have c : g * ((eV K m v).ι u, 1) = ((eV K m v).ι u, 1) * g := by
    refine Prod.ext (Prod.ext ?_ (funext fun w => ?_)) (by simp)
    · show g.1.1 * 1 = 1 * g.1.1
      simp
    · by_cases e : w = v
      · subst e
        show g.1.2 w * (ιv K m w u).2 w = (ιv K m w u).2 w * g.1.2 w
        simp [hg]
      · show g.1.2 w * (ιv K m v u).2 w = (ιv K m v u).2 w * g.1.2 w
        simp [ιv_ne e]
  rw [c, mul_assoc]
  exact (LocalIntegrandEulerProduct.whittakerCoeff_archimedean_unipotent_mul b h (inN_complexPlaceInclusion v hu) (g * z)).trans (by rw [character_complexPlaceInclusion])
theorem stepW_holds : WhittakerColumnStepAtComplexPlace := by
  intro K _ _ k m hk b v Φ s Φc Φs sc hd
  have K0c : IsCompact (tsupport Φ) := Φs
  have Oo : IsOpen {x | IsUnit (s x)} := unit_open sc
  have KO : tsupport Φ ⊆ {x | IsUnit (s x)} := fun x hx =>
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (hd x hx))
  have P := twist Oo K0c KO Φc subset_rfl (L := fun _ => 0) contDiffOn_const
  obtain ⟨S, hS, Sw⟩ := step (eV K m v) (trV_isND b) hk sc K0c (fun x hx => KO hx) P
  refine ⟨S 0, by rw [opAt_eq (hS.eqv 0)]; exact hS.good 0, fun φ sφ g hg h => ?_⟩
  rw [opAt_eq (hS.eqv 0)]
  have := Sw (χb K b) 0 φ g (L2.ps_χb b) sφ (bs_complexPlace b g hg) h
  rw [complexPlaceInclusion_eq, complexPlaceInclusion_eq]
  simpa only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one] using this
end RankinSelbergTheory.WhittakerEstimates
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal ContDiff FourierTransform
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.WhittakerEstimates
open AutomorphicRepresentationsGL RankinSelbergTheory.A1
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
open SymplecticTransfer (UniT supA eA)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb xk)
def initialRowEntries (k : ℕ) (hk : k < n) (g : GL (Fin n) ℂ) : Fin (k + 1) → ℂ := fun j => g.val ⟨k, hk⟩ (Fin.castLE (by omega) j)
theorem initialRowEntries_mul_emb (k : ℕ) (hk : k < n) (v : GL (Fin n) ℂ) (hv : UniT v) (h : GL (Fin (k + 1)) ℂ) :
    initialRowEntries k hk (v * emb (by omega) h) = eA (k + 1) ℂ ᵥ* h.val := funext fun j => by
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.lastBasisVector_vecMul₂]
  simp only [initialRowEntries, Units.val_mul, Matrix.mul_apply, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply]
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · rw [hv _ _ le_rfl, Matrix.one_apply_eq, one_mul]
    simp only [Fin.castLE]
    rw [dif_pos ⟨Nat.lt_succ_self k, j.2⟩]
    rfl
  · intro l _ hl
    by_cases a : (l : ℕ) < k
    · rw [hv ⟨k, hk⟩ l (Fin.mk_le_mk.2 a.le), Matrix.one_apply_ne (by intro e; rw [← e] at a; exact lt_irrefl _ a), zero_mul]
    · have : k < (l : ℕ) := lt_of_le_of_ne (not_lt.1 a) (fun e => hl (Fin.ext e.symm))
      simp only [Fin.val_castLE]
      rw [dif_neg (by omega), Matrix.one_apply_ne (by intro e; rw [Fin.ext_iff] at e; simp at e; omega), mul_zero]
  · simp
def sV (k : ℕ) (x : Fin (k + 1) → ℂ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  1 + vecMulVec (Pi.single (Fin.last k) 1) (x - eA (k + 1) ℂ)
theorem sV_eA_eq_one (k : ℕ) : sV k (eA (k + 1) ℂ) = 1 := by simp [sV]
theorem eA_vecMul_sV (k : ℕ) (x : Fin (k + 1) → ℂ) : eA (k + 1) ℂ ᵥ* sV k x = x := by
  rw [sV, vecMul_add, vecMul_one, vecMul_vecMulVec]
  have : eA (k + 1) ℂ ⬝ᵥ Pi.single (Fin.last k) 1 = 1 := by
    rw [dotProduct_single, mul_one]; simp [eA, Fin.last]
  rw [this, one_smul, add_sub_cancel]
theorem det_lastRowMatrix_complex (k : ℕ) (x : Fin (k + 1) → ℂ) : (sV k x).det = x (Fin.last k) := by
  rw [sV, vecMulVec_eq (ι := Fin 1), det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct, Pi.single_apply, eA, Fin.last]
theorem contDiff_sV (k : ℕ) : ContDiff ℝ ∞ (sV k) := by
  let L : (Fin (k + 1) → ℂ) →ₗ[ℝ] Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
    { toFun := fun x => vecMulVec (Pi.single (Fin.last k) 1) x
      map_add' := fun a b => by simp [vecMulVec_add]
      map_smul' := fun a b => by rw [RingHom.id_apply, vecMulVec_smul] }
  have : sV k = fun x => 1 + (LinearMap.toContinuousLinearMap L) (x - eA (k + 1) ℂ) := funext fun x => rfl
  rw [this]; fun_prop
theorem toGL_one_complex : toGL (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := Units.ext (A1.toGL_val isUnit_one)
theorem keyV (k : ℕ) (h : GL (Fin (k + 1)) ℂ) (hu : IsUnit (sV k (eA (k + 1) ℂ ᵥ* h.val))) :
    ∃ g' u', h * (toGL (sV k (eA (k + 1) ℂ ᵥ* h.val)))⁻¹ = xk (Nat.lt_succ_self k) u' * emb (Nat.le_succ k) g' := by
  refine LocalHarmonicAnalysis.MirabolicRankinSelberg.mirabolic_decomposition₂ ?_
  set x := eA (k + 1) ℂ ᵥ* h.val
  rw [Units.val_mul, toGL_inv hu, ← vecMul_vecMul]
  have e : x = eA (k + 1) ℂ ᵥ* sV k x := (eA_vecMul_sV k x).symm
  calc x ᵥ* Ring.inverse (sV k x) = (eA (k + 1) ℂ ᵥ* sV k x) ᵥ* Ring.inverse (sV k x) := by rw [← e]
    _ = _ := by rw [vecMul_vecMul, Ring.mul_inverse_cancel _ hu, vecMul_one]
theorem cH_mul_of_uniT_complex (tr : ℂ →ₗ[ℝ] ℝ) {u v : GL (Fin n) ℂ} (hu : UniT u) (hv : UniT v) :
    cH tr (u * v) = cH tr u * cH tr v := by
  rw [cH, SymplecticTransfer.superdiagonalSum_mul hu hv, map_add, Real.fourierChar.map_add_eq_mul, Circle.coe_mul]; rfl
theorem cH_emb_complex (tr : ℂ →ₗ[ℝ] ℝ) (h : n ≤ m) (u : GL (Fin n) ℂ) : cH tr (emb h u) = cH tr u := by
  rw [cH, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_sup]; rfl
theorem cH_one_complex (tr : ℂ →ₗ[ℝ] ℝ) : cH tr (1 : GL (Fin n) ℂ) = 1 := by simp [cH]
theorem continuous_superdiagSum : Continuous fun u : GL (Fin n) ℂ => supA u.val := by
  unfold supA
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => by
    split_ifs
    exacts [SymplecticTransfer.gl_entry_cont (A := ℂ) i j, continuous_const]
theorem continuous_cH_trV (b : Bool) : Continuous (cH (trV b) : GL (Fin n) ℂ → ℂ) := by
  have e : (cH (trV b) : GL (Fin n) ℂ → ℂ) = c1 b := funext fun u => (c1_eq b u).symm
  rw [e]
  have c : Continuous fun u : GL (Fin n) ℂ => (((supA u.val).re : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Complex.continuous_re.comp continuous_superdiagSum)
  unfold c1
  fun_prop
theorem emb_fin_zero_complex (hk : 0 ≤ n) (h : GL (Fin 0) ℂ) : emb hk h = 1 := by
  rw [Subsingleton.elim h 1, map_one]
variable (K n m) in
def KirillovStepComplexPlace (hnm : n ≤ m) (b : Bool) (v : CP K) (k : ℕ) (hk : k ≤ n) : Prop := ∀ Ω ∈ 𝓝 (1 : GL (Fin n) ℂ),
  ∃ (F : GL (Fin n) ℂ → ℂ) (T : ℝ → HOp ℂ m), GoodOperatorFamily (eV K m v) T ∧ Continuous F ∧ F 1 = 1 ∧
  (∀ u w (h : GL (Fin k) ℂ), UniT u → UniT w → F (u * w * emb hk h) = cH (trV b) u * F (w * emb hk h)) ∧
  (∀ w (h : GL (Fin k) ℂ), UniT w → F (w * emb hk h) ≠ 0 → ∃ u, UniT u ∧ ∃ ρ ∈ Ω, w * emb hk h = u * ρ ∧ 0 ≤ F ρ) ∧
  ∀ φ (g : G K m) (h : GL (Fin k) ℂ), IsSmoothBoundedCuspidal φ → g.1.2 v = 1 →
    PartialWhittakerCoefficient (χb K b) 1 (lift (op (eV K m v) (T 0)) φ) (g * ((eV K m v).ι (emb (hk.trans hnm) h), 1)) =
      F (emb hk h) * PartialWhittakerCoefficient (χb K b) 1 φ g
theorem kirillovStepComplexPlace_zero (hnm : n ≤ m) (b : Bool) (v : CP K) : KirillovStepComplexPlace K n m hnm b v 0 n.zero_le := fun Ω hΩ => by
  refine ⟨cH (trV b), fun _ => id, GoodOperatorFamily.id, continuous_cH_trV b, cH_one_complex _, fun u w h hu hw => ?_, fun w h hw _ => ?_, fun φ g h s hg => ?_⟩
  · rw [emb_fin_zero_complex, mul_one, mul_one, cH_mul_of_uniT_complex _ hu hw]
  · refine ⟨_, hw.mul (by rw [emb_fin_zero_complex]; exact UniT.one), 1, mem_of_mem_nhds hΩ, (mul_one _).symm, ?_⟩
    rw [cH_one_complex]; exact zero_le_one
  · rw [emb_fin_zero_complex, emb_fin_zero_complex, map_one, Prod.mk_one_one, mul_one, cH_one_complex, one_mul, op_id]
    rfl
end RankinSelbergTheory.WhittakerEstimates
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal ContDiff FourierTransform
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.WhittakerEstimates
open AutomorphicRepresentationsGL RankinSelbergTheory.A1
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
open SymplecticTransfer (UniT supA eA)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb xk)
theorem kirillovStepComplexPlace_succ (hnm : n ≤ m) (b : Bool) (v : CP K) (k : ℕ) (hk1 : k + 1 ≤ n) (hkm : k + 1 < m)
    (IH : KirillovStepComplexPlace K n m hnm b v k (by omega)) : KirillovStepComplexPlace K n m hnm b v (k + 1) hk1 := by
  intro Ω hΩ
  have hk0 : k ≤ n := by omega
  have hk : k < n := by omega
  obtain ⟨V, Vo, V1, VV⟩ := exists_open_nhds_one_mul_subset hΩ
  obtain ⟨F, T, hT, Fc, F1, Fe, Fs, Fw⟩ := IH V (Vo.mem_nhds V1)
  set c : (Fin (k + 1) → ℂ) → GL (Fin n) ℂ := fun x => emb hk1 (toGL (sV k x))⁻¹ with hc
  set O := {x : Fin (k + 1) → ℂ | IsUnit (sV k x)}
  have Oo : IsOpen O := unit_open (contDiff_sV k)
  have cc : ContinuousOn c O := by
    have h1 : ContinuousOn (fun x => (eV K n v).ι (emb hk1 (toGL (sV k x))⁻¹)) O :=
      isEmbedding_rI.continuousOn_iff.2 (emb_smooth (eV K n v) hk1 (inv_smooth (contDiff_sV k))).continuousOn
    exact (((continuous_apply v).comp continuous_snd).comp_continuousOn h1).congr fun x _ => (ιv_snd v _).symm
  have c0 : c (eA (k + 1) ℂ) = 1 := by simp [c, sV_eA_eq_one, toGL_one_complex]
  set U' := O ∩ c ⁻¹' {z | z⁻¹ ∈ V}
  have U'o : IsOpen U' := cc.isOpen_inter_preimage Oo (Vo.preimage continuous_inv)
  have eU : eA (k + 1) ℂ ∈ U' := ⟨by simp [O, sV_eA_eq_one], by simp [c0, V1]⟩
  set a := euclideanModelEquiv ℂ (k + 1)
  obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 (U'o.preimage a.continuous) (a.symm (eA (k + 1) ℂ)) (by simpa using eU)
  let β : ContDiffBump (a.symm (eA (k + 1) ℂ)) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  set Φ : (Fin (k + 1) → ℂ) → ℂ := fun x => ((β (a.symm x) : ℝ) : ℂ)
  set K0 := a '' Metric.closedBall (a.symm (eA (k + 1) ℂ)) (ε / 2)
  have hK0 : IsCompact K0 := (isCompact_closedBall _ _).image a.continuous
  have K0U : K0 ⊆ U' := by
    rintro _ ⟨z, hz, rfl⟩
    exact hε (Metric.closedBall_subset_ball (by linarith) hz)
  have Φsm : ContDiff ℝ ∞ Φ := Complex.ofRealCLM.contDiff.comp (β.contDiff.comp a.symm.contDiff)
  have Φsu : tsupport Φ ⊆ K0 := fun x hx => by
    have h1 := tsupport_comp_subset (g := Complex.ofReal) Complex.ofReal_zero (fun x => β (a.symm x)) hx
    have h2 := tsupport_comp_subset_preimage (fun z => β z) a.symm.continuous h1
    rw [β.tsupport_eq] at h2
    exact ⟨a.symm x, h2, a.apply_symm_apply x⟩
  have Φ0 : ∀ x, x ∉ K0 → Φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (Φsu h)
  have Φ1 : Φ (eA (k + 1) ℂ) = 1 := by
    simp only [Φ]; rw [β.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))]; simp
  have Φn : ∀ x, 0 ≤ Φ x := fun x => Complex.zero_le_real.2 (β.nonneg)
  have P := twist Oo hK0 (fun x hx => (K0U hx).1) Φsm Φsu (L := fun _ => 0) contDiffOn_const
  obtain ⟨S, hS, Sw⟩ := step (eV K m v) (trV_isND b) hkm (contDiff_sV k) hK0 (fun x hx => (K0U hx).1) P
  have ps := L2.ps_χb (K := K) b
  have Sw0 : ∀ φ' (g : G K m), IsSmoothBoundedCuspidal φ' → g.1.2 v = 1 → ∀ h : GL (Fin (k + 1)) ℂ,
      PartialWhittakerCoefficient (χb K b) 1 (lift (op (eV K m v) (S 0)) φ') (g * ((eV K m v).ι (emb hkm.le h), 1)) = Φ (eA (k + 1) ℂ ᵥ* h.val) *
        PartialWhittakerCoefficient (χb K b) 1 φ' (g * ((eV K m v).ι (emb hkm.le (h * (toGL (sV k (eA (k + 1) ℂ ᵥ* h.val)))⁻¹)), 1)) :=
    fun φ' g s' hg h => by
      simpa only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one] using
        Sw (χb K b) 0 φ' g ps s' (bs_complexPlace b g hg) h
  set p : GL (Fin n) ℂ → Fin (k + 1) → ℂ := fun g => initialRowEntries k hk g
  have pc : Continuous p := continuous_pi fun j => SymplecticTransfer.gl_entry_cont (A := ℂ) _ _
  have pe : ∀ w (h : GL (Fin (k + 1)) ℂ), UniT w → p (w * emb hk1 h) = eA (k + 1) ℂ ᵥ* h.val :=
    fun w h hw => initialRowEntries_mul_emb k hk w hw h
  have gv : ∀ w (h : GL (Fin (k + 1)) ℂ) (g' : GL (Fin k) ℂ) u',
      h * (toGL (sV k (eA (k + 1) ℂ ᵥ* h.val)))⁻¹ = xk (Nat.lt_succ_self k) u' * emb (Nat.le_succ k) g' →
      (w * emb hk1 h) * c (eA (k + 1) ℂ ᵥ* h.val) = w * emb hk1 (xk (Nat.lt_succ_self k) u') * emb hk0 g' :=
    fun w h g' u' e => by
      simp only [c, mul_assoc, ← map_mul]
      rw [e, map_mul (emb hk1), LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_emb]
  refine ⟨fun g => Φ (p g) * F (g * c (p g)), fun t => S t ∘ T t, hS.comp hT, ?_, ?_, fun u w h hu hw => ?_,
    fun w h hw h0 => ?_, fun φ g h s hg => ?_⟩
  · exact continuous_mul_of_tsupport_subset Oo Φsm.continuous (fun x hx => (K0U (Φsu hx)).1) pc
      (Fc.comp_continuousOn (continuousOn_id.mul (cc.comp pc.continuousOn fun _ h => h)))
  · have : p 1 = eA (k + 1) ℂ := by
      simpa [p] using pe 1 1 UniT.one
    simp only [this, Φ1, c0, mul_one, F1]
  · simp only
    rw [show u * w * emb hk1 h = (u * w) * emb hk1 h from rfl, pe _ _ (hu.mul hw), pe _ _ hw]
    by_cases x : IsUnit (sV k (eA (k + 1) ℂ ᵥ* h.val))
    · obtain ⟨g', u', e⟩ := keyV k h x
      rw [gv _ _ _ _ e, gv _ _ _ _ e, mul_assoc u w, Fe _ _ _ hu (hw.mul (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_uni _ (LocalHarmonicAnalysis.MirabolicRankinSelberg.uniT_xk _ _)))]
      ring
    · rw [Φ0 _ fun h => x (K0U h).1]; ring
  · simp only at h0
    rw [pe _ _ hw] at h0
    have x0 : Φ (eA (k + 1) ℂ ᵥ* h.val) ≠ 0 := left_ne_zero_of_mul h0
    have xK : eA (k + 1) ℂ ᵥ* h.val ∈ K0 := by by_contra z; exact x0 (Φ0 _ z)
    obtain ⟨x1, x2⟩ := K0U xK
    obtain ⟨g', u', e⟩ := keyV k h x1
    have v' := hw.mul (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_uni hk1 (LocalHarmonicAnalysis.MirabolicRankinSelberg.uniT_xk (Nat.lt_succ_self k) u'))
    rw [gv _ _ _ _ e] at h0
    obtain ⟨u, hu, ρ', hρ', e1, e2⟩ := Fs _ g' v' (right_ne_zero_of_mul h0)
    refine ⟨u, hu, ρ' * (c (eA (k + 1) ℂ ᵥ* h.val))⁻¹, VV (Set.mul_mem_mul hρ' x2), ?_, ?_⟩
    · rw [← mul_assoc, ← e1, ← gv _ _ _ _ e, mul_inv_cancel_right]
    · have r : u⁻¹ * (w * emb hk1 h) = ρ' * (c (eA (k + 1) ℂ ᵥ* h.val))⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← e1, ← gv _ _ _ _ e, mul_inv_cancel_right]
      have pr : p (ρ' * (c (eA (k + 1) ℂ ᵥ* h.val))⁻¹) = eA (k + 1) ℂ ᵥ* h.val := by
        rw [← r, ← mul_assoc]
        exact pe _ _ (hu.inv.mul hw)
      simp only
      rw [pr, inv_mul_cancel_right]
      exact mul_nonneg (Φn _) e2
  · have sc := (hT.good 0).sc φ s
    rw [show (fun t => S t ∘ T t) 0 = S 0 ∘ T 0 from rfl, op_comp (S 0) (hT.eqv 0), lift_comp]
    refine (Sw0 (lift (op (eV K m v) (T 0)) φ) g sc hg h).trans ?_
    have pe1 : p (emb hk1 h) = eA (k + 1) ℂ ᵥ* h.val := by simpa using pe 1 h UniT.one
    simp only
    rw [pe1]
    by_cases x : IsUnit (sV k (eA (k + 1) ℂ ᵥ* h.val))
    · obtain ⟨g', u', e⟩ := keyV k h x
      have xu := LocalHarmonicAnalysis.MirabolicRankinSelberg.uniT_xk (Nat.lt_succ_self k) u'
      rw [e, map_mul, map_mul, show ((eV K m v).ι (emb hkm.le (xk (Nat.lt_succ_self k) u')) *
        (eV K m v).ι (emb hkm.le (emb (Nat.le_succ k) g')), (1 : GF K m)) = ((eV K m v).ι (emb hkm.le (xk (Nat.lt_succ_self k) u')), 1) *
        ((eV K m v).ι (emb (hk0.trans hnm) g'), 1) by rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_emb]; exact Prod.ext rfl (mul_one 1).symm, ← mul_assoc,
        bs_complexPlace b g hg _ sc _ (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_uni _ xu), Fw φ g g' s hg]
      have gv1 := gv 1 h g' u' e
      simp only [one_mul] at gv1
      have fe := Fe (emb hk1 (xk (Nat.lt_succ_self k) u')) 1 g' (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_uni _ xu) UniT.one
      simp only [mul_one, one_mul] at fe
      rw [gv1, fe, cH_emb_complex, cH_emb_complex]
      ring
    · rw [Φ0 _ fun h => x (K0U h).1]; ring
theorem kirillovStepComplexPlace_all (hnm : n ≤ m) (b : Bool) (v : CP K) : ∀ k (hk : k ≤ n), k < m → KirillovStepComplexPlace K n m hnm b v k hk := by
  intro k
  induction k with
  | zero => exact fun _ _ => kirillovStepComplexPlace_zero hnm b v
  | succ k ih => exact fun hk hkm => kirillovStepComplexPlace_succ hnm b v k hk hkm (ih (by omega) (by omega))
end RankinSelbergTheory.WhittakerEstimates
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal ContDiff FourierTransform
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.WhittakerEstimates
open AutomorphicRepresentationsGL RankinSelbergTheory.A1
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
open SymplecticTransfer (UniT supA eA)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb xk)
theorem bl_succ_eq_emb_mul_sV (i : ℕ) (h : GL (Fin n) ℂ) (x : Fin (i + 1) → Fin n → ℂ) :
    bl (n + i + 1) h x = emb (Nat.le_succ _) (bl (n + i) h (Fin.init x)) * toGL (sV (n + i) (paddedRowVector i (x (Fin.last i)))) := by
  have u : IsUnit (sV (n + i) (paddedRowVector i (x (Fin.last i)))) := by
    rw [Matrix.isUnit_iff_isUnit_det, det_lastRowMatrix_complex]; simp [paddedRowVector]
  refine Units.ext ?_
  rw [Units.val_mul, A1.toGL_val u, sV, mul_last _ _ (fun a => by
    rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, dif_neg (by simp), one_apply]), LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, block_val_eq_blockExtensionMatrix (by omega),
    block_val_eq_blockExtensionMatrix (by omega)]
  refine Matrix.ext fun a b => ?_
  simp only [Matrix.add_apply, vecMulVec_apply, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, blockExtensionMatrix, of_apply, one_apply, Pi.sub_apply, paddedRowVector, eA,
    Pi.single_apply, Fin.init]
  have a2 := a.2
  have b2 := b.2
  simp only [Fin.ext_iff, Fin.val_last] at *
  split_ifs <;> first | omega | simp
  all_goals (congr 1; exact Fin.ext (by simp only [Fin.val_last]; omega))
theorem continuous_rowv_complex (i : ℕ) : Continuous (paddedRowVector (A := ℂ) (n := n) i) := continuous_pi fun l => by
  unfold paddedRowVector; split_ifs
  exacts [continuous_apply _, continuous_const, continuous_const]
theorem norm_le_norm_paddedRow_complex (i : ℕ) (z : Fin n → ℂ) : ‖z‖ ≤ ‖paddedRowVector i z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => by
    have := norm_le_pi_norm (paddedRowVector i z) (Fin.castLE (by omega) l)
    simpa [paddedRowVector, l.2] using this
theorem hasCompactSupport_comp_paddedRow_complex (i : ℕ) {γ : (Fin (n + i + 1) → ℂ) → ℝ} (hγ : Continuous γ) (h : HasCompactSupport γ) :
    HasCompactSupport fun z : Fin n → ℂ => γ (paddedRowVector i z) := by
  obtain ⟨R, hR⟩ := h.isCompact.isBounded.subset_closedBall 0
  refine IsCompact.of_isClosed_subset (cpt_of_bdd (S := paddedRowVector i ⁻¹' tsupport γ) ((isClosed_tsupport _).preimage (continuous_rowv_complex i))
    fun z hz => (norm_le_norm_paddedRow_complex i z).trans (by simpa using hR hz)) (isClosed_tsupport _)
    (tsupport_comp_subset_preimage γ (continuous_rowv_complex i))
theorem hasCompactSupport_init_mul_last_complex {i : ℕ} {Θ : (Fin i → Fin n → ℂ) → ℝ} {θ : (Fin n → ℂ) → ℝ} (h1 : HasCompactSupport Θ)
    (h2 : HasCompactSupport θ) : HasCompactSupport fun x : Fin (i + 1) → Fin n → ℂ => Θ (Fin.init x) * θ (x (Fin.last i)) := by
  obtain ⟨R1, hR1⟩ := h1.isCompact.isBounded.subset_closedBall 0
  obtain ⟨R2, hR2⟩ := h2.isCompact.isBounded.subset_closedBall 0
  have ci : Continuous (Fin.init : (Fin (i + 1) → Fin n → ℂ) → _) := continuous_pi fun l => continuous_apply _
  refine IsCompact.of_isClosed_subset (cpt_of_bdd (S := {x : Fin (i + 1) → Fin n → ℂ | Fin.init x ∈ tsupport Θ ∧ x (Fin.last i) ∈ tsupport θ})
    (((isClosed_tsupport _).preimage ci).inter ((isClosed_tsupport _).preimage (continuous_apply _)))
    (R := max R1 R2) fun x hx => ?_) (isClosed_tsupport _) ?_
  · refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans ((by simpa using hR1 hx.1 : ‖Fin.init x‖ ≤ R1).trans
      (le_max_left _ _)))).2 fun l => ?_
    induction l using Fin.lastCases with
    | last => exact (by simpa using hR2 hx.2 : ‖x (Fin.last i)‖ ≤ R2).trans (le_max_right _ _)
    | cast l => exact (norm_le_pi_norm (Fin.init x) l).trans ((by simpa using hR1 hx.1 : ‖Fin.init x‖ ≤ R1).trans (le_max_left _ _))
  · refine closure_minimal (fun x hx => ⟨subset_tsupport _ (left_ne_zero_of_mul hx), subset_tsupport _ (right_ne_zero_of_mul hx)⟩) ?_
    exact ((isClosed_tsupport _).preimage ci).inter ((isClosed_tsupport _).preimage (continuous_apply _))
variable (K n) in
def DualKirillovStepComplexPlace (j : ℕ) (b : Bool) (v : CP K) (F : GL (Fin n) ℂ → ℂ) (i : ℕ) (hi : i ≤ j) : Prop :=
  ∃ (Θ : (Fin i → Fin n → ℂ) → ℝ) (T : ℝ → HOp ℂ (n + 1 + j)), Continuous Θ ∧ HasCompactSupport Θ ∧ (∀ x, 0 ≤ Θ x) ∧
    Θ 0 = 1 ∧ GoodOperatorFamily (eV K (n + 1 + j) v) T ∧ ∀ φ (g : G K (n + 1 + j)) (h : GL (Fin n) ℂ) x, IsSmoothBoundedCuspidal φ → g.1.2 v = 1 →
    PartialWhittakerCoefficient (χb K b) 1 (lift (op (eV K (n + 1 + j) v) (T 0)) φ) (g * ((eV K (n + 1 + j) v).ι (emb (by omega) (bl (n + i) h x)), 1)) =
      F h * Θ x * PartialWhittakerCoefficient (χb K b) 1 φ g
theorem dualKirillovStepComplexPlace_zero (j : ℕ) (b : Bool) (v : CP K) {F : GL (Fin n) ℂ → ℂ} {T : ℝ → HOp ℂ (n + 1 + j)} (hT : GoodOperatorFamily (eV K (n + 1 + j) v) T)
    (Fw : ∀ φ (g : G K (n + 1 + j)) (h : GL (Fin n) ℂ), IsSmoothBoundedCuspidal φ → g.1.2 v = 1 →
      PartialWhittakerCoefficient (χb K b) 1 (lift (op (eV K (n + 1 + j) v) (T 0)) φ) (g * ((eV K (n + 1 + j) v).ι (emb (by omega) h), 1)) =
      F (emb le_rfl h) * PartialWhittakerCoefficient (χb K b) 1 φ g) :
    DualKirillovStepComplexPlace K n j b v F 0 (Nat.zero_le _) := by
  refine ⟨fun _ => 1, T, continuous_const, ?_, fun _ => zero_le_one, rfl, hT, fun φ g h x s hg => ?_⟩
  · exact IsCompact.of_isClosed_subset isCompact_univ (isClosed_tsupport _) (subset_univ _)
  · have := Fw φ g h s hg
    rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_self] at this
    have e : bl (n + 0) h x = h := block_fin_zero h x
    simp only [Complex.ofReal_one, mul_one]
    rw [e]; exact this
theorem dualKirillovStepComplexPlace_succ (j : ℕ) (b : Bool) (v : CP K) (F : GL (Fin n) ℂ → ℂ) (i : ℕ) (hi : i + 1 ≤ j) (IH : DualKirillovStepComplexPlace K n j b v F i (by omega)) :
    DualKirillovStepComplexPlace K n j b v F (i + 1) hi := by
  obtain ⟨Θ, T, Θc, Θs, Θn, Θ0, hT, Tw⟩ := IH
  have hkm : n + i + 1 < n + 1 + j := by omega
  set O := {x : Fin (n + i + 1) → ℂ | IsUnit (sV (n + i) x)}
  have Oo : IsOpen O := unit_open (contDiff_sV (n + i))
  have eO : eA (n + i + 1) ℂ ∈ O := by simp [O, sV_eA_eq_one]
  set a := euclideanModelEquiv ℂ (n + i + 1)
  obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 (Oo.preimage a.continuous) (a.symm (eA (n + i + 1) ℂ)) (by simpa using eO)
  let β : ContDiffBump (a.symm (eA (n + i + 1) ℂ)) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  set γ : (Fin (n + i + 1) → ℂ) → ℝ := fun x => β (a.symm x)
  set Φ : (Fin (n + i + 1) → ℂ) → ℂ := fun x => ((γ x : ℝ) : ℂ)
  set K0 := a '' Metric.closedBall (a.symm (eA (n + i + 1) ℂ)) (ε / 2)
  have hK0 : IsCompact K0 := (isCompact_closedBall _ _).image a.continuous
  have K0O : K0 ⊆ O := by
    rintro _ ⟨z, hz, rfl⟩
    exact hε (Metric.closedBall_subset_ball (by linarith) hz)
  have γc : Continuous γ := β.continuous.comp a.symm.continuous
  have γs : tsupport γ ⊆ K0 := fun x hx => by
    have h2 := tsupport_comp_subset_preimage (fun z => β z) a.symm.continuous hx
    rw [β.tsupport_eq] at h2
    exact ⟨a.symm x, h2, a.apply_symm_apply x⟩
  have Φsm : ContDiff ℝ ∞ Φ := Complex.ofRealCLM.contDiff.comp (β.contDiff.comp a.symm.contDiff)
  have Φsu : tsupport Φ ⊆ K0 := (tsupport_comp_subset (g := Complex.ofReal) Complex.ofReal_zero γ).trans γs
  have P := twist Oo hK0 K0O Φsm Φsu (L := fun _ => 0) contDiffOn_const
  obtain ⟨S, hS, Sw⟩ := step (eV K (n + 1 + j) v) (trV_isND b) hkm (contDiff_sV (n + i)) hK0 (fun x hx => K0O hx) P
  set θ : (Fin n → ℂ) → ℝ := fun z => γ (paddedRowVector i z)
  refine ⟨fun x => Θ (Fin.init x) * θ (x (Fin.last i)), fun t => S t ∘ T t, ?_, hasCompactSupport_init_mul_last_complex Θs
    (hasCompactSupport_comp_paddedRow_complex i γc (hK0.of_isClosed_subset (isClosed_tsupport _) γs)), fun x => mul_nonneg (Θn _) β.nonneg, ?_,
    hS.comp hT, fun φ g h x s hg => ?_⟩
  · exact (Θc.comp (continuous_pi fun l => continuous_apply _)).mul (γc.comp ((continuous_rowv_complex i).comp (continuous_apply _)))
  · simp only [θ, γ]
    rw [show Fin.init (0 : Fin (i + 1) → Fin n → ℂ) = 0 from rfl, Θ0, Pi.zero_apply, rowv_apply_zero,
      β.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity)), one_mul]
  · have ps := L2.ps_χb (K := K) b
    have sc := (hT.good 0).sc φ s
    rw [show (fun t => S t ∘ T t) 0 = S 0 ∘ T 0 from rfl, op_comp (S 0) (hT.eqv 0), lift_comp]
    refine (Sw (χb K b) 0 (lift (op (eV K (n + 1 + j) v) (T 0)) φ) g ps sc (bs_complexPlace b g hg) (bl (n + i + 1) h x)).trans ?_
    rw [lastRow_block_eq_paddedRowVector, show bl (n + i + 1) h x * (toGL (sV (n + i) (paddedRowVector i (x (Fin.last i)))))⁻¹ =
      emb (Nat.le_succ _) (bl (n + i) h (Fin.init x)) by rw [bl_succ_eq_emb_mul_sV, mul_inv_cancel_right], LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_emb]
    have := Tw φ g h (Fin.init x) s hg
    rw [this]
    simp only [Φ, θ, γ, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, Complex.ofReal_mul]
    ring
theorem dualKirillovStepComplexPlace_all (j : ℕ) (b : Bool) (v : CP K) {F : GL (Fin n) ℂ → ℂ} {T : ℝ → HOp ℂ (n + 1 + j)} (hT : GoodOperatorFamily (eV K (n + 1 + j) v) T)
    (Fw : ∀ φ (g : G K (n + 1 + j)) (h : GL (Fin n) ℂ), IsSmoothBoundedCuspidal φ → g.1.2 v = 1 →
      PartialWhittakerCoefficient (χb K b) 1 (lift (op (eV K (n + 1 + j) v) (T 0)) φ) (g * ((eV K (n + 1 + j) v).ι (emb (by omega) h), 1)) =
      F (emb le_rfl h) * PartialWhittakerCoefficient (χb K b) 1 φ g) :
    ∀ i (hi : i ≤ j), DualKirillovStepComplexPlace K n j b v F i hi := by
  intro i
  induction i with
  | zero => exact fun _ => dualKirillovStepComplexPlace_zero j b v hT Fw
  | succ i ih => exact fun hi => dualKirillovStepComplexPlace_succ j b v F i hi (ih (by omega))
theorem kirillovOneComplexPlace_holds : KirillovOneComplexPlace := by
  intro K _ _ n j b v Ω hΩ
  have hnm : n < n + 1 + j := by omega
  obtain ⟨F, T, hT, Fc, F1, Fe, Fs, Fw⟩ := kirillovStepComplexPlace_all (K := K) hnm.le b v n le_rfl hnm Ω hΩ
  obtain ⟨Θ, T', Θc, Θs, Θn, Θ0, hT', Tw⟩ := dualKirillovStepComplexPlace_all j b v hT Fw j le_rfl
  refine ⟨F, Θ, T' 0, Fc, F1, fun u hu h => ?_, fun h h0 => ?_, Θc, Θs, Θn, Θ0, ?_, fun φ s g hg h x => ?_⟩
  · have := Fe u 1 h hu SymplecticTransfer.UniT.one
    simp only [mul_one, one_mul, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_self] at this
    rw [this, c1_eq]
  · have := Fs 1 h SymplecticTransfer.UniT.one
    simp only [one_mul, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_self] at this
    exact this h0
  · rw [opAt_eq (hT'.eqv 0)]; exact hT'.good 0
  · rw [opAt_eq (hT'.eqv 0), complexPlaceInclusion_eq, bl_succ_eq_emb]
    exact Tw φ g h x s hg
end RankinSelbergTheory.WhittakerEstimates
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal ContDiff FourierTransform
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.A1
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
def eB (B : V →L[ℝ] V →L[ℝ] ℝ) (y x : V) : ℂ := Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I * ((B x y : ℝ) : ℂ))
theorem eB_eq_exp_flip (B : V →L[ℝ] V →L[ℝ] ℝ) (y : V) : eB B y = fun x => Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I *
    ((B.flip y x + 0 : ℝ) : ℂ)) := funext fun x => by simp [eB]
theorem contDiff_eB (B : V →L[ℝ] V →L[ℝ] ℝ) (y : V) : ContDiff ℝ ∞ (eB B y) := by
  rw [eB_eq_exp_flip]
  exact Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ((B.flip y).contDiff.add contDiff_const)))
theorem norm_iteratedFDeriv_eB_le (B : V →L[ℝ] V →L[ℝ] ℝ) (y x : V) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (eB B y) x‖ ≤ (2 * Real.pi * ((‖B‖ + 1) * (1 + ‖y‖))) ^ i := by
  rw [eB_eq_exp_flip]
  have e : ContDiff ℝ ∞ fun u : ℝ => Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I * u) :=
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  refine (norm_aff isOpen_univ e.contDiffOn (B.flip y) 0 (x := x) trivial i).trans ?_
  rw [norm_iteratedFDeriv_cexp_mul_I, abs_of_pos (by positivity), ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ i
  have : ‖B.flip y‖ ≤ ‖B‖ * ‖y‖ := by
    exact (B.flip.le_opNorm y).trans_eq (by rw [ContinuousLinearMap.opNorm_flip])
  have := norm_nonneg B
  have := norm_nonneg y
  gcongr
  nlinarith
theorem norm_eB (B : V →L[ℝ] V →L[ℝ] ℝ) (y x : V) : ‖eB B y x‖ = 1 := by
  rw [eB, show ((2 * Real.pi : ℝ) : ℂ) * Complex.I * ((B x y : ℝ) : ℂ) = ((2 * Real.pi * B x y : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]
variable {Φ : V → ℂ}
theorem decay_of (hΦ : ContDiff ℝ ∞ Φ) (hs : HasCompactSupport Φ) (k n : ℕ) :
    ∃ C, ∀ x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n Φ x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hs.isCompact.exists_bound_of_continuousOn (f := fun x => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n Φ x‖)
    ((continuous_norm.pow k).mul (hΦ.continuous_iteratedFDeriv (le_inf n)).norm).continuousOn
  refine ⟨max C 0, fun x => ?_⟩
  by_cases hx : x ∈ tsupport Φ
  · exact ((le_abs_self _).trans (by simpa using hC x hx)).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_iteratedFDeriv_subset n h), norm_zero, mul_zero]
    exact le_max_right _ _
def ak (Φ : V → ℂ) (hΦ : ContDiff ℝ ∞ Φ) (hs : HasCompactSupport Φ) (B : V →L[ℝ] V →L[ℝ] ℝ) (y : V) : SchwartzMap V ℂ where
  toFun x := Φ x * eB B y x
  smooth' := hΦ.mul (contDiff_eB B y)
  decay' := decay_of (hΦ.mul (contDiff_eB B y)) hs.mul_right
theorem ak_apply₂ (hΦ : ContDiff ℝ ∞ Φ) (hs : HasCompactSupport Φ) (B : V →L[ℝ] V →L[ℝ] ℝ) (y x : V) :
    ak Φ hΦ hs B y x = Φ x * eB B y x := rfl
theorem continuous_ak (hΦ : ContDiff ℝ ∞ Φ) (hs : HasCompactSupport Φ) (B : V →L[ℝ] V →L[ℝ] ℝ) :
    Continuous fun p : V × V => ak Φ hΦ hs B p.1 p.2 := by
  simp only [ak_apply₂, eB]
  have : Continuous fun p : V × V => B p.2 p.1 := (B.isBoundedBilinearMap.continuous).comp (continuous_snd.prodMk continuous_fst)
  fun_prop
theorem seminorm_ak_le_poly (hΦ : ContDiff ℝ ∞ Φ) (hs : HasCompactSupport Φ) (B : V →L[ℝ] V →L[ℝ] ℝ) (k l : ℕ) :
    ∃ (C : ℝ) (N : ℕ), ∀ y, SchwartzMap.seminorm ℝ k l (ak Φ hΦ hs B y) ≤ C * (1 + ‖y‖) ^ N := by
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall 0
  obtain ⟨A, A1, hA⟩ := unif hs.isCompact continuous_id (fun x _ => hΦ.contDiffAt) l
  refine ⟨max R 0 ^ k * (2 ^ l * A * (2 * Real.pi * (‖B‖ + 1)) ^ l), l, fun y => SchwartzMap.seminorm_le_bound ℝ k l _
    (by positivity) fun x => ?_⟩
  have y1 : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
  by_cases hx : x ∈ tsupport Φ
  · have a := norm_iteratedFDeriv_smul_le_two_pow isOpen_univ hΦ.contDiffOn (contDiff_eB B y).contDiffOn (x := x) trivial (n := l)
      (a := A) (b := (2 * Real.pi * ((‖B‖ + 1) * (1 + ‖y‖))) ^ l) (fun i hi => hA i hi x hx)
      fun i hi => (norm_iteratedFDeriv_eB_le B y x i).trans (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (by nlinarith [Real.pi_gt_three])
        (one_le_mul_of_one_le_of_one_le (by linarith [norm_nonneg B]) y1)) hi)
    have xr : ‖x‖ ≤ max R 0 := (by simpa using hR hx : ‖x‖ ≤ R).trans (le_max_left _ _)
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ l (ak Φ hΦ hs B y) x‖ ≤ max R 0 ^ k * (2 ^ l * A * (2 * Real.pi * ((‖B‖ + 1) * (1 + ‖y‖))) ^ l) := by
          gcongr
          exact a
      _ = _ := by
          rw [show 2 * Real.pi * ((‖B‖ + 1) * (1 + ‖y‖)) = (2 * Real.pi * (‖B‖ + 1)) * (1 + ‖y‖) by ring, mul_pow]; ring
  · rw [show ⇑(ak Φ hΦ hs B y) = fun x => Φ x * eB B y x from rfl]
    have : iteratedFDeriv ℝ l (fun x => Φ x * eB B y x) x = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hx ((tsupport_iteratedFDeriv_subset l).trans (tsupport_mul_subset_left (f := Φ) (g := eB B y)) h))
    rw [this, norm_zero, mul_zero]
    positivity
end
end RankinSelbergTheory.A1
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal ContDiff FourierTransform
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.A1
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
open SymplecticTransfer (UniT supA eA)
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {R : Type} [NormedCommRing R] [NormedAlgebra ℝ R]
  [FiniteDimensional ℝ R] [CompleteSpace R]
  {e : ArchimedeanGLEmbedding K m R} {T : ℝ → HOp R m} {Φ : ℝ → W → ℂ} {q : W → ArchimedeanGL₃ K m} {O K0 : Set W} {A' : W ≃L[ℝ] V}
def FourierTwistedOperator (e : ArchimedeanGLEmbedding K m R) (T : ℝ → HOp R m) (Φ : ℝ → W → ℂ) (q : W → ArchimedeanGL₃ K m) (A' : W ≃L[ℝ] V) (t : ℝ) (y : V) : Op K m :=
  fun w g => 𝓕 (fun x => Φ t x * op e (T t) w (g * q x)) (A'.symm y)
theorem lift_fourierTwistedOperator (t y) (φ : G K m → ℂ) : lift (FourierTwistedOperator e T Φ q A' t y) φ = fo (Φ t) q (lift (op e (T t)) φ) (A'.symm y) := by
  funext g
  simp only [lift, FourierTwistedOperator, fo]
  have : (fun x => Φ t x * op e (T t) (fun z => φ (z, g.2)) (g.1 * q x)) =
      (fun x => Φ t x * op e (T t) (fun z => φ (z, (g * (q x, 1)).2)) (g * (q x, 1)).1) := funext fun x => by simp
  rw [this]
theorem goodOp_TE (Q : SmoothParametrisationData O K0 q) (P : PolynomialBumpFamily K0 Φ) (hT : GoodOperatorFamily e T) (t y) : GoodOp (FourierTwistedOperator e T Φ q A' t y) := by
  refine ⟨fun c w => funext fun g => ?_, fun φ h => ?_, fun π u φ h s => ?_, fun χ j φ p s => ?_⟩
  · simp only [FourierTwistedOperator, (hT.good t).hom, Pi.smul_apply, smul_eq_mul, Real.fourier_eq, Circle.smul_def]
    rw [← integral_const_mul]; congr 1; funext x; ring
  · rw [lift_fourierTwistedOperator]; exact Q.sc (P.bp t) ((hT.good t).sc φ h) _
  · rw [lift_fourierTwistedOperator]; exact Q.mem (P.bp t) ((hT.good t).sc φ s) _ π ((hT.good t).mem π u φ h s)
  · rw [lift_fourierTwistedOperator, lift_fourierTwistedOperator, Q.wk (P.bp t) ((hT.good t).sc φ s) _ p, (hT.good t).wk χ j φ p s]
theorem continuous_lift_TE (Q : SmoothParametrisationData O K0 q) (P : PolynomialBumpFamily K0 Φ) (hT : GoodOperatorFamily e T) (t) {φ : G K m → ℂ} (s : IsSmoothBoundedCuspidal φ) :
    Continuous fun p : V × G K m => lift (FourierTwistedOperator e T Φ q A' t p.1) φ p.2 := by
  simp only [lift_fourierTwistedOperator]
  have s' := (hT.good t).sc φ s
  obtain ⟨B, hB⟩ := s'.bd 0
  exact c2 (Q.continuous_fourierFamily (P.bp t) s'.cont (RightDerivativesBounded.norm hB)) (A'.symm.continuous.comp continuous_fst) continuous_snd
theorem exists_sem_lift_TE (Q : SmoothParametrisationData O K0 q) (P : PolynomialBumpFamily K0 Φ) (hT : GoodOperatorFamily e T) (k M : ℕ) : ∃ (k' N : ℕ) (C : ℝ), ∀ t y φ B, IsSmoothBoundedCuspidal φ → RightDerivativesBounded₂ k' B φ →
    RightDerivativesBounded₂ k (C * (1 + |t|) ^ N * (1 + ‖y‖) ^ (-(M : ℝ)) * B) (lift (FourierTwistedOperator e T Φ q A' t y) φ) := by
  obtain ⟨C0, C00, h0⟩ := Q.sem_fo_rapid_decay k M
  obtain ⟨C1, N1, C10, h1⟩ := P.bd M
  obtain ⟨k2, N2, C2, C20, h2⟩ := hT.sem (M + k)
  set D := max 1 ‖(A' : W →L[ℝ] V)‖
  refine ⟨k2, N1 + N2, C0 * C1 * C2 * D ^ M, fun t y φ B s hB => ?_⟩
  have B0 := RightDerivativesBounded.nn hB
  have t0 : (0 : ℝ) ≤ 1 + |t| := by positivity
  have := h0 (Φ t) (C1 * (1 + |t|) ^ N1) _ _ (P.bp t) (by positivity) (h1 t) ((sb0 ((hT.good t).sc φ s)))
    (h2 t φ B s hB) (A'.symm y)
  rw [lift_fourierTwistedOperator]
  refine RightDerivativesBounded.mono this le_rfl ?_
  have yb : 1 + ‖y‖ ≤ D * (1 + ‖A'.symm y‖) := by
    have := (A' : W →L[ℝ] V).le_opNorm (A'.symm y)
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at this
    have d1 : 1 ≤ D := le_max_left _ _
    have d2 : ‖(A' : W →L[ℝ] V)‖ ≤ D := le_max_right _ _
    nlinarith [norm_nonneg (A'.symm y)]
  have p1 : 0 < 1 + ‖y‖ := by positivity
  have p2 : 0 < 1 + ‖A'.symm y‖ := by positivity
  have e : (1 + ‖A'.symm y‖) ^ (-(M : ℝ)) ≤ D ^ M * (1 + ‖y‖) ^ (-(M : ℝ)) := by
    rw [Real.rpow_neg p1.le, Real.rpow_neg p2.le, Real.rpow_natCast, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
      ← inv_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by rw [inv_mul_le_iff₀ p2]; linarith [yb]) M
  calc C0 * (C1 * (1 + |t|) ^ N1) * (C2 * (1 + |t|) ^ N2 * B) * (1 + ‖A'.symm y‖) ^ (-(M : ℝ))
      ≤ C0 * (C1 * (1 + |t|) ^ N1) * (C2 * (1 + |t|) ^ N2 * B) * (D ^ M * (1 + ‖y‖) ^ (-(M : ℝ))) := by gcongr
    _ = _ := by ring
theorem exists_integral_haar_eq_mul_integral_euclidean [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure] (A' : W ≃L[ℝ] V) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : V → ℂ, ∫ y, f y ∂μ = c * ∫ w, f (A' w) := by
  have : (Measure.map A' (volume : Measure W)).IsAddHaarMeasure := A'.isAddHaarMeasure_map _
  have e := Measure.isAddLeftInvariant_eq_smul μ (Measure.map A' (volume : Measure W))
  refine ⟨Measure.addHaarScalarFactor μ (Measure.map A' volume), ?_, fun f => ?_⟩
  · exact_mod_cast Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  · conv_lhs => rw [e]
    have := A'.toHomeomorph.measurableEmbedding.integral_map (μ := (volume : Measure W)) f
    simp only [ContinuousLinearEquiv.coe_toHomeomorph] at this
    rw [integral_smul_nnreal_measure, this, NNReal.smul_def, Complex.real_smul]
end RankinSelbergTheory.A1
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal ContDiff FourierTransform
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.A1
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
open SymplecticTransfer (UniT supA eA)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb xk)
theorem vG_fst_eq_archimedean_entry (g0 : ArchimedeanGL₃ K n) (r : GF K n) (a b : Fin n) : (adelicMatrixHom₂ ((g0, r) : G K n) a b).1 = (ιinv K n g0).val a b := rfl
theorem lr_eq (k : ℕ) (g : G K (k + 1)) : lr g = fun i => adelicMatrixHom₂ g (Fin.last k) i := by
  rw [lr, act, show rv (SymplecticTransfer.eA (k + 1) K) = SymplecticTransfer.eA (k + 1) (AdeleRingProduct K) from funext fun i => by
    simp only [rv, SymplecticTransfer.eA]; split_ifs <;> simp]
  funext i
  exact LocalHarmonicAnalysis.MirabolicRankinSelberg.lastBasisVector_vecMul₂ _ i
theorem inf_lr (k : ℕ) (g0 : ArchimedeanGL₃ K (k + 1)) (r : GF K (k + 1)) :
    inf (lr ((g0, r) : G K (k + 1))) = fun i => (ιinv K (k + 1) g0).val (Fin.last k) i := by
  rw [lr_eq]; rfl
theorem lr_N (k : ℕ) (u : LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical (k + 1) K 1) (g : G K (k + 1)) : lr (u.1.1 * g) = lr g := by
  have U : UniT (LocalHarmonicAnalysis.FlathNumberField.jG u.1.1) := LocalHarmonicAnalysis.Four.unitriangular_of_columnUnipotent (LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_adelicColumnRadical.1 u.2)
  rw [lr_eq, lr_eq, map_mul]
  funext i
  simp only [Matrix.mul_apply]
  rw [Finset.sum_eq_single (Fin.last k)]
  · rw [show adelicMatrixHom₂ u.1.1 (Fin.last k) (Fin.last k) = 1 from U _ _ le_rfl |>.trans (by simp), one_mul]
  · intro l _ hl
    rw [show adelicMatrixHom₂ u.1.1 (Fin.last k) l = 0 from (U _ _ (Fin.le_last l)).trans (Matrix.one_apply_ne (Ne.symm hl)), zero_mul]
  · simp
theorem inf_lr_cont (k : ℕ) : Continuous fun g0 : ArchimedeanGL₃ K (k + 1) => inf (lr ((g0, 1) : G K (k + 1))) := by
  simp only [inf_lr]; exact continuous_pi fun i => ent_cont _ _
def ArchimedeanPairing (b : Bool) (k : ℕ) : (Fin k → ArchimedeanCompletionProduct K) →L[ℝ] (Fin k → ArchimedeanCompletionProduct K) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ LinearMap.mk₂ ℝ
    (fun x y => trK K b (x ⬝ᵥ y)) (fun x x' y => by rw [add_dotProduct, map_add])
    (fun c x y => by rw [smul_dotProduct, map_smul, smul_eq_mul]) (fun x y y' => by rw [dotProduct_add, map_add])
    (fun c x y => by rw [dotProduct_smul, map_smul, smul_eq_mul]))
theorem archimedeanPairing_ap (b : Bool) (k : ℕ) (x y : Fin k → ArchimedeanCompletionProduct K) : ArchimedeanPairing b k x y = trK K b (x ⬝ᵥ y) := rfl
theorem eB_pairing_eq_ee (b : Bool) (k : ℕ) (A' : EuclideanModel (Fin k → ArchimedeanCompletionProduct K) ≃L[ℝ] (Fin k → ArchimedeanCompletionProduct K))
    (hA : ∀ x y, trK K b (euclideanModelEquiv (ArchimedeanCompletionProduct K) k x ⬝ᵥ A' y) = inner ℝ x y) (x : Fin k → ArchimedeanCompletionProduct K) (w : EuclideanModel (Fin k → ArchimedeanCompletionProduct K)) :
    eB (ArchimedeanPairing b k) (A' w) x = ee (-(euclideanModelEquiv (ArchimedeanCompletionProduct K) k).symm x) w := by
  rw [eB, archimedeanPairing_ap, ← ContinuousLinearEquiv.apply_symm_apply (euclideanModelEquiv (ArchimedeanCompletionProduct K) k) x, hA, ee, inner_neg_left, neg_neg,
    Real.fourierChar_apply]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  congr 1; push_cast; ring
end RankinSelbergTheory.A1
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal ContDiff FourierTransform
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.A1
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
open SymplecticTransfer (UniT supA eA)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb xk)
set_option maxHeartbeats 1600000 in
theorem kirillovKernelEqualRank_holds : KirillovKernelEqualRank := by
  intro K _ _ n b hn Ω hΩ
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk1 : k + 1 ≤ k + 1 := le_rfl
  have hk0 : k ≤ k + 1 := by omega
  have hk : k < k + 1 := by omega
  obtain ⟨V, Vo, V1, VV⟩ := exists_open_nhds_one_mul_subset hΩ
  obtain ⟨F, T, hT, Fc, F1, Fe, Fs, Fw⟩ := kirillovStep_all (K := K) (n := k + 1) (m := k + 1) le_rfl b k hk0 hk V (Vo.mem_nhds V1)
  set c : (Fin (k + 1) → ArchimedeanCompletionProduct K) → ArchimedeanGL₃ K (k + 1) := fun x => ιK K (k + 1) (emb hk1 (toGL (sS k x))⁻¹) with hc
  set O := {x : Fin (k + 1) → ArchimedeanCompletionProduct K | IsUnit (sS k x)}
  have Oo : IsOpen O := unit_open (contDiff_sS k)
  have cc : ContinuousOn c O :=
    isEmbedding_rI.continuousOn_iff.2 (emb_smooth (eK K (k + 1)) hk1 (inv_smooth (contDiff_sS k))).continuousOn
  have c0 : c (eA (k + 1) (ArchimedeanCompletionProduct K)) = 1 := by simp [c, lastRowMatrix_lastBasis, toGL_one]
  set U' := O ∩ c ⁻¹' {z | z⁻¹ ∈ V}
  have U'o : IsOpen U' := cc.isOpen_inter_preimage Oo (Vo.preimage continuous_inv)
  have eU : eA (k + 1) (ArchimedeanCompletionProduct K) ∈ U' := ⟨by simp [O, lastRowMatrix_lastBasis], by simp [c0, V1]⟩
  set a := euclideanModelEquiv (ArchimedeanCompletionProduct K) (k + 1)
  obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 (U'o.preimage a.continuous) (a.symm (eA (k + 1) (ArchimedeanCompletionProduct K))) (by simpa using eU)
  let β : ContDiffBump (a.symm (eA (k + 1) (ArchimedeanCompletionProduct K))) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  let β1 : ContDiffBump (a.symm (eA (k + 1) (ArchimedeanCompletionProduct K))) := ⟨ε / 2, 3 * ε / 4, by positivity, by linarith⟩
  set Φ : (Fin (k + 1) → ArchimedeanCompletionProduct K) → ℂ := fun x => ((β (a.symm x) : ℝ) : ℂ)
  set K0 := a '' Metric.closedBall (a.symm (eA (k + 1) (ArchimedeanCompletionProduct K))) (ε / 2)
  have hK0 : IsCompact K0 := (isCompact_closedBall _ _).image a.continuous
  have K0U : K0 ⊆ U' := by
    rintro _ ⟨z, hz, rfl⟩
    exact hε (Metric.closedBall_subset_ball (by linarith) hz)
  have Φsm : ContDiff ℝ ∞ Φ := Complex.ofRealCLM.contDiff.comp (β.contDiff.comp a.symm.contDiff)
  have Φsu : tsupport Φ ⊆ K0 := fun x hx => by
    have h1 := tsupport_comp_subset (g := Complex.ofReal) Complex.ofReal_zero (fun x => β (a.symm x)) hx
    have h2 := tsupport_comp_subset_preimage (fun z => β z) a.symm.continuous h1
    rw [β.tsupport_eq] at h2
    exact ⟨a.symm x, h2, a.apply_symm_apply x⟩
  have Φ0 : ∀ x, x ∉ K0 → Φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (Φsu h)
  have Φn : ∀ x, 0 ≤ Φ x := fun x => Complex.zero_le_real.2 (β.nonneg)
  set Φ1 : (Fin (k + 1) → ArchimedeanCompletionProduct K) → ℂ := fun x => ((β1 (a.symm x) : ℝ) : ℂ)
  have Φ1sm : ContDiff ℝ ∞ Φ1 := Complex.ofRealCLM.contDiff.comp (β1.contDiff.comp a.symm.contDiff)
  set K1 := a '' Metric.closedBall (a.symm (eA (k + 1) (ArchimedeanCompletionProduct K))) (3 * ε / 4)
  have Φ1su : tsupport Φ1 ⊆ K1 := fun x hx => by
    have h1 := tsupport_comp_subset (g := Complex.ofReal) Complex.ofReal_zero (fun x => β1 (a.symm x)) hx
    have h2 := tsupport_comp_subset_preimage (fun z => β1 z) a.symm.continuous h1
    rw [β1.tsupport_eq] at h2
    exact ⟨a.symm x, h2, a.apply_symm_apply x⟩
  have K1O : K1 ⊆ O := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hε (Metric.closedBall_subset_ball (by linarith) hz)).1
  have Φ1cs : HasCompactSupport Φ1 := ((isCompact_closedBall _ _).image a.continuous).of_isClosed_subset (isClosed_tsupport _) Φ1su
  have Φ1K : ∀ x ∈ K0, Φ1 x = 1 := by
    rintro _ ⟨z, hz, rfl⟩
    simp only [Φ1, ContinuousLinearEquiv.symm_apply_apply]
    rw [β1.one_of_mem_closedBall hz]; simp
  have Φ10 : Φ1 0 = 0 := by
    by_contra h
    have := K1O (Φ1su (subset_tsupport _ h))
    simp only [O, Set.mem_setOf_eq] at this
    have u : IsUnit (sS k 0).det := this.map Matrix.detMonoidHom
    rw [det_lastRowMatrix] at u
    simp at u
  have hL : ContDiffOn ℝ ∞ (fun x : Fin (k + 1) → ArchimedeanCompletionProduct K => -Λ (x (Fin.last k))) O := fun x hx => by
    have u : IsUnit (x (Fin.last k)) := det_lastRowMatrix k x ▸ hx.map Matrix.detMonoidHom
    exact ((Λ_smooth u).comp x (contDiff_apply ℝ (ArchimedeanCompletionProduct K) (Fin.last k)).contDiffAt).neg.contDiffWithinAt
  have P := twist Oo hK0 (fun x hx => (K0U hx).1) Φsm Φsu hL
  have Q := qd (eK K (k + 1)) hk1 (contDiff_sS k) hK0 (fun x hx => (K0U hx).1)
  have P' := P.comp_euclideanModelEquiv
  obtain ⟨A', hA'⟩ := ex_dual (trK_isND (K := K) b) (k + 1)
  have : BorelSpace (ArchimedeanCompletionProduct K) := Prod.borelSpace
  have : BorelSpace (ArchimedeanRowVector K (Fin (k + 1))) := Pi.borelSpace
  obtain ⟨cμ, cμ0, hcμ⟩ := exists_integral_haar_eq_mul_integral_euclidean (μ := μI K (Fin (k + 1))) A'
  set p : ArchimedeanGL₃ K (k + 1) → Fin (k + 1) → ArchimedeanCompletionProduct K := fun g => xr k hk (ιinv K (k + 1) g)
  have pc : Continuous p := continuous_pi fun j => ent_cont _ _
  have pe : ∀ v (h : GL (Fin (k + 1)) (ArchimedeanCompletionProduct K)), UniT v → p (ιK K (k + 1) (v * emb hk1 h)) = eA (k + 1) (ArchimedeanCompletionProduct K) ᵥ* h.val :=
    fun v h hv => by simp only [p, inv_ιK]; exact xr_mul_emb_of_uniT k hk v hv h
  have pl : ∀ (g0 : ArchimedeanGL₃ K (k + 1)) r, inf (lr ((g0, r) : G K (k + 1))) = p g0 := fun g0 r => by
    rw [inf_lr]; funext j; simp only [p, xr]; congr 1
  have gv : ∀ v (h : GL (Fin (k + 1)) (ArchimedeanCompletionProduct K)) (g' : GL (Fin k) (ArchimedeanCompletionProduct K)) u',
      h * (toGL (sS k (eA (k + 1) (ArchimedeanCompletionProduct K) ᵥ* h.val)))⁻¹ = xk (Nat.lt_succ_self k) u' * emb (Nat.le_succ k) g' →
      ιK K (k + 1) (v * emb hk1 h) * c (eA (k + 1) (ArchimedeanCompletionProduct K) ᵥ* h.val) = ιK K (k + 1) (v * emb hk1 (xk (Nat.lt_succ_self k) u') * emb hk0 g') :=
    fun v h g' u' e => by
      simp only [c, ← map_mul, mul_assoc]
      rw [e, map_mul (emb hk1), LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_emb]
  set Φt : ℝ → (Fin (k + 1) → ArchimedeanCompletionProduct K) → ℂ := fun t x => Φ x * Complex.exp (t * Complex.I * ((-Λ (x (Fin.last k)) : ℝ) : ℂ))
  have Φ1cs' : HasCompactSupport fun x => ((cμ⁻¹ : ℝ) : ℂ) * Φ1 x := Φ1cs.mul_left
  have Φ1sm' : ContDiff ℝ ∞ fun x => ((cμ⁻¹ : ℝ) : ℂ) * Φ1 x := contDiff_const.mul Φ1sm
  refine ⟨fun g => Φ (p g) * F (g * c (p g)), FourierTwistedOperator (eK K (k + 1)) T (fun t x => Φt t (a x)) (euclideanGLParametrisation (eK K (k + 1)) hk1 (sS k)) A',
    ak _ Φ1sm' Φ1cs' (ArchimedeanPairing b (k + 1)), ?_, ?_, fun u hu h => ?_, fun h h0 => ?_, fun t y => goodOp_TE Q P' hT t y,
    fun y => by simp [ak_apply₂, Φ10], continuous_ak Φ1sm' Φ1cs' _, seminorm_ak_le_poly Φ1sm' Φ1cs' _, fun t φ s => ⟨continuous_lift_TE Q P' hT t s, fun h r => ?_⟩,
    exists_sem_lift_TE Q P' hT⟩
  · exact continuous_mul_of_tsupport_subset Oo Φsm.continuous (fun x hx => (K0U (Φsu hx)).1) pc
      (Fc.comp_continuousOn (continuousOn_id.mul (cc.comp pc.continuousOn fun _ h => h)))
  · have : p 1 = eA (k + 1) (ArchimedeanCompletionProduct K) := by simpa [p] using pe 1 1 UniT.one
    simp only [this, c0, mul_one, F1]
    simp only [Φ]; rw [β.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))]; simp
  · obtain ⟨u0, hu0, rfl⟩ : ∃ u0, UniT u0 ∧ u = ιK K (k + 1) u0 := ⟨ιinv K (k + 1) u, uni_inv hu, (ιK_inv u).symm⟩
    obtain ⟨h', rfl⟩ : ∃ h', h = ιK K (k + 1) (1 * emb hk1 h') := ⟨ιinv K (k + 1) h, by rw [one_mul, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_self, ιK_inv]⟩
    rw [cb_iota_eq_cH]
    simp only
    rw [← map_mul, ← mul_assoc, pe _ _ (hu0.mul UniT.one), pe _ _ UniT.one]
    by_cases x : IsUnit (sS k (eA (k + 1) (ArchimedeanCompletionProduct K) ᵥ* h'.val))
    · obtain ⟨g', u', e⟩ := key k h' x
      rw [gv _ _ _ _ e, gv _ _ _ _ e, mul_assoc u0 1, Fe _ _ _ hu0 (UniT.one.mul (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_uni _ (LocalHarmonicAnalysis.MirabolicRankinSelberg.uniT_xk _ _)))]
      ring
    · rw [Φ0 _ fun h => x (K0U h).1]; ring
  · obtain ⟨h', rfl⟩ : ∃ h', h = ιK K (k + 1) (1 * emb hk1 h') := ⟨ιinv K (k + 1) h, by rw [one_mul, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_self, ιK_inv]⟩
    simp only at h0
    rw [pe _ _ UniT.one] at h0
    have x0 : Φ (eA (k + 1) (ArchimedeanCompletionProduct K) ᵥ* h'.val) ≠ 0 := left_ne_zero_of_mul h0
    have xK : eA (k + 1) (ArchimedeanCompletionProduct K) ᵥ* h'.val ∈ K0 := by by_contra z; exact x0 (Φ0 _ z)
    obtain ⟨x1, x2⟩ := K0U xK
    obtain ⟨g', u', e⟩ := key k h' x1
    have v' := (UniT.one (A := ArchimedeanCompletionProduct K) (ι := Fin (k + 1))).mul (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_uni hk1 (LocalHarmonicAnalysis.MirabolicRankinSelberg.uniT_xk (Nat.lt_succ_self k) u'))
    rw [gv _ _ _ _ e] at h0
    obtain ⟨u, hu, ρ', hρ', e1, e2⟩ := Fs _ g' v' (right_ne_zero_of_mul h0)
    refine ⟨u, hu, ρ' * (c (eA (k + 1) (ArchimedeanCompletionProduct K) ᵥ* h'.val))⁻¹, VV (Set.mul_mem_mul hρ' x2), ?_, ?_⟩
    · rw [← mul_assoc, ← e1, ← gv _ _ _ _ e, mul_inv_cancel_right]
    · have r : u⁻¹ * ιK K (k + 1) (1 * emb hk1 h') = ρ' * (c (eA (k + 1) (ArchimedeanCompletionProduct K) ᵥ* h'.val))⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← e1, ← gv _ _ _ _ e, mul_inv_cancel_right]
      have pr : p (ρ' * (c (eA (k + 1) (ArchimedeanCompletionProduct K) ᵥ* h'.val))⁻¹) = eA (k + 1) (ArchimedeanCompletionProduct K) ᵥ* h'.val := by
        rw [← r, ← ιK_inv u⁻¹, ← map_mul, ← mul_assoc]
        exact pe _ _ ((uni_inv hu).inv.mul UniT.one |> fun z => by simpa [map_inv] using z)
      simp only
      rw [pr, inv_mul_cancel_right]
      exact mul_nonneg (Φn _) e2
  · have ps := L2.ps_χb (K := K) b
    have sc := (hT.good t).sc φ s
    set ψ := lift (op (eK K (k + 1)) (T t)) φ
    have inner : ∀ g : G K (k + 1), ∫ y, lift (FourierTwistedOperator (eK K (k + 1)) T (fun t x => Φt t (a x)) (euclideanGLParametrisation (eK K (k + 1)) hk1 (sS k)) A' t y) φ g *
        ak _ Φ1sm' Φ1cs' (ArchimedeanPairing b (k + 1)) y (inf (lr g)) ∂μI K (Fin (k + 1)) =
        Φ1 (inf (lr g)) * (Φt t (inf (lr g)) * ψ (g * (c (inf (lr g)), 1))) := fun g => by
      set x := inf (lr g)
      rw [hcμ]
      simp only [lift_fourierTwistedOperator, ak_apply₂, ContinuousLinearEquiv.symm_apply_apply, eB_pairing_eq_ee b (k + 1) A' hA']
      have e1 : (fun w => fo (fun x => Φt t (a x)) (euclideanGLParametrisation (eK K (k + 1)) hk1 (sS k)) ψ w g * ((((cμ⁻¹ : ℝ) : ℂ) * Φ1 x) *
          ee (-(a.symm x)) w)) = fun w => (((cμ⁻¹ : ℝ) : ℂ) * Φ1 x) * (ee (-(a.symm x)) w *
          fo (fun x => Φt t (a x)) (euclideanGLParametrisation (eK K (k + 1)) hk1 (sS k)) ψ w g) := funext fun w => by ring
      rw [e1, integral_const_mul, Q.inv (P'.bp t) (sb0 sc) g (a.symm x)]
      simp only [euclideanGLParametrisation]
      rw [show (euclideanModelEquiv (ArchimedeanCompletionProduct K) (k + 1)) (a.symm x) = x from a.apply_symm_apply x, show (eK K (k + 1)).ι = ιK K (k + 1) from rfl]
      have c1 : (cμ : ℂ) ≠ 0 := by exact_mod_cast cμ0.ne'
      simp only [Φ1, Φt, c]
      push_cast
      field_simp
    conv_lhs => arg 3; ext g; rw [inner g]
    have e2 : PartialWhittakerCoefficient (χb K b) 1 (fun g => Φ1 (inf (lr g)) * (Φt t (inf (lr g)) * ψ (g * (c (inf (lr g)), 1)))) (h, r) =
        Φ1 (inf (lr ((h, r) : G K (k + 1)))) * (Φt t (inf (lr ((h, r) : G K (k + 1)))) *
          PartialWhittakerCoefficient (χb K b) 1 ψ ((h, r) * (c (inf (lr ((h, r) : G K (k + 1)))), 1))) := by
      simp only [PartialWhittakerCoefficient]
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun u => ?_)
      simp only [lr_N, mul_assoc]
    rw [e2, pl]
    obtain ⟨h', rfl⟩ : ∃ h', h = ιK K (k + 1) (1 * emb hk1 h') := ⟨ιinv K (k + 1) h, by rw [one_mul, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_self, ιK_inv]⟩
    simp only
    rw [pe _ _ UniT.one]
    by_cases xK : eA (k + 1) (ArchimedeanCompletionProduct K) ᵥ* h'.val ∈ K0
    · obtain ⟨x, -⟩ := K0U xK
      obtain ⟨g', u', e⟩ := key k h' x
      have gv1 := gv 1 h' g' u' e
      have E1 : (((ιK K (k + 1) (1 * emb hk1 h'), r) : G K (k + 1)) * (c (eA (k + 1) (ArchimedeanCompletionProduct K) ᵥ* h'.val), 1)) =
          ((1, r) : G K (k + 1)) * (ιK K (k + 1) (1 * emb hk1 h') * c (eA (k + 1) (ArchimedeanCompletionProduct K) ᵥ* h'.val), 1) :=
        Prod.ext (one_mul _).symm rfl
      have fe := Fe (1 * emb hk1 (xk (Nat.lt_succ_self k) u')) 1 g' (UniT.one.mul (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_uni _ (LocalHarmonicAnalysis.MirabolicRankinSelberg.uniT_xk _ _))) UniT.one
      simp only [mul_one] at fe
      have ad := archimedeanAbsDet_emb_succ (K := K) (n := k + 1) (hk1 := hk1) k h' x e
      rw [Φ1K _ xK, one_mul, E1, gv1, fe, map_mul (ιK K (k + 1)) (1 * emb hk1 (xk (Nat.lt_succ_self k) u')) (emb hk0 g'),
        show ((ιK K (k + 1) (1 * emb hk1 (xk (Nat.lt_succ_self k) u')) *
          ιK K (k + 1) (emb hk0 g'), (1 : GF K (k + 1))) : G K (k + 1)) =
          ((eK K (k + 1)).ι (1 * emb hk1 (xk (Nat.lt_succ_self k) u')), 1) * (ιK K (k + 1) (emb (hk0.trans le_rfl) g'), 1) from
          Prod.ext rfl (mul_one 1).symm, ← mul_assoc,
        bs_finiteAdelic b r _ sc _ (UniT.one.mul (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_uni _ (LocalHarmonicAnalysis.MirabolicRankinSelberg.uniT_xk _ _))), Fw t φ r g' s]
      rw [show (1 : GL (Fin (k + 1)) (ArchimedeanCompletionProduct K)) * emb hk1 h' = emb hk1 h' from one_mul _,
        show (1 : GL (Fin (k + 1)) (ArchimedeanCompletionProduct K)) * emb hk0 g' = emb hk0 g' from one_mul _, ad, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg (LocalIntegrandEulerProduct.archimedeanAbsDet_pos _).le (Real.exp_pos _).le, cpow_exp, one_mul]
      simp only [Φt]
      have : (t : ℂ) * Complex.I * ((-Λ ((eA (k + 1) (ArchimedeanCompletionProduct K) ᵥ* h'.val) (Fin.last k)) : ℝ) : ℂ) =
          (Λ ((eA (k + 1) (ArchimedeanCompletionProduct K) ᵥ* h'.val) (Fin.last k)) : ℂ) * -(t * Complex.I) := by push_cast; ring
      rw [this]
      ring
    · simp only [Φt]
      rw [Φ0 _ xK]; ring
end RankinSelbergTheory.A1
end
end
