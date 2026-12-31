import Gln.Functoriality.SmallRank.LFunctions.GodementJacquet.GlobalFunctionalEquation
import Gln.Functoriality.SmallRank.LFunctions.GodementJacquet.ArchimedeanFunctionalEquation
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.OneDimensionalAlgebra
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.VanishingMoments
import Gln.Functoriality.SmallRank.LFunctions.GodementJacquet.GaussianFourierTransform
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Statements
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.PureTensors
import Gln.Functoriality.SmallRank.LFunctions.GodementJacquet.ArchimedeanOperators
import Gln.Functoriality.SmallRank.LFunctions.HeckeCharacters.UnitaryCharacters
section

open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.E5
open AutomorphicRepresentationsGL SymplecticTransfer
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
abbrev LocalMatrix₄ (K : Type) [Field K] [NumberField K] (v : Pl K) (n : ℕ) := Fin n → Fin n → Fv K v
def additiveConductorExponent (v : Pl K) : ℤ := Classical.epsilon fun d : ℤ =>
  (∀ x : Fv K v, ‖x‖ ≤ qv v ^ d → psi v x = 1) ∧ ∃ x : Fv K v, ‖x‖ ≤ qv v ^ (d + 1) ∧ psi v x ≠ 1
abbrev localCharacterConductorExponent (v : Pl K) (ω : (Fv K v)ˣ →* ℂˣ) : ℕ := sInf {m : ℕ | ∀ u : (Fv K v)ˣ, ‖(u : Fv K v)‖ = 1 →
  ‖(u : Fv K v) - 1‖ ≤ (qv v)⁻¹ ^ m → ω u = 1}
def localMatrixHaarMeasure (v : Pl K) (n : ℕ) : Measure (LocalMatrix₄ K v n) := SymplecticTransfer.normalizedAddHaar (LocalMatrix₄ K v n) {x | ∀ a b, ‖x a b‖ ≤ 1}
def localMatrixFourierTransform (v : Pl K) (Φ : LocalMatrix₄ K v n → ℂ) (y : LocalMatrix₄ K v n) : ℂ := ∫ x, Φ x * (psi v (∑ a, ∑ b, x a b * y a b) : ℂ) ∂localMatrixHaarMeasure v n
def dU (x : LocalMatrix₄ K v n) : (Fv K v)ˣ := if h : (of x).det ≠ 0 then Units.mk0 _ h else 1
def IsCongruentOneMatrix (v : Pl K) (m : ℕ) (x : LocalMatrix₄ K v n) : Prop := ∀ a b, ‖x a b - (1 : Matrix (Fin n) (Fin n) (Fv K v)) a b‖ ≤ (qv v)⁻¹ ^ m
def DetCharCongruenceIndicator (v : Pl K) (ω : (Fv K v)ˣ →* ℂˣ) (m : ℕ) (x : LocalMatrix₄ K v n) : ℂ := if IsCongruentOneMatrix v m x then ((ω (dU x))⁻¹ : ℂˣ) else 0
def ExEta : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (S : Finset (Pl k)) (N : Pl k → ℕ), ∃ (S' : Finset (Pl k)) (η : Hecke k),
  S ⊆ S' ∧ (∃ m : ℕ, 0 < m ∧ ∀ a, η.χ a ^ m = 1) ∧ (∀ x, η.χ (x, 1) = 1) ∧
  (∀ v ∉ S', ∀ u : (Fv k v)ˣ, ‖(u : Fv k v)‖ = 1 → η.loc v u = 1) ∧ ∀ v ∈ S', N v ≤ localCharacterConductorExponent v (η.loc v)
def DeepGodementJacquetFourierSupport : Prop := ∀ (K : Type) [Field K] [NumberField K] (v : Pl K) (n : ℕ) (ω : (Fv K v)ˣ →* ℂˣ) (m : ℕ), 0 < n → 1 ≤ m →
  Continuous ω → m < localCharacterConductorExponent v ω → localCharacterConductorExponent v ω ≤ 2 * m → ∀ y : LocalMatrix₄ K v n, localMatrixFourierTransform v (DetCharCongruenceIndicator v ω m) y ≠ 0 →
    (of y).det ≠ 0 ∧ ‖(of y).det‖ = qv v ^ ((n : ℤ) * (localCharacterConductorExponent v ω + additiveConductorExponent v))
def GammaFactorStability : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (v : Pl k) (n : ℕ) (ρ : Rp (GLv (Fin n) v)), 0 < n → ρ.Good →
  Generic ρ (psi v) → ∃ N₀ : ℕ, ∀ (ω : (Fv k v)ˣ →* ℂˣ) (ρ' : Rp (GLv (Fin 1) v)) P Pd ε, Continuous ω → N₀ ≤ localCharacterConductorExponent v ω →
    IsIsomorphicRep ρ' (twC (triv _) (ω.comp GeneralLinearGroup.det)) → HasPairLAndEpsilonFactors ρ ρ' (psi v) P Pd ε →
    P = 1 ∧ Pd = 1 ∧ ∃ c : ℂ, ∀ s, ε s = c * (qv v : ℂ) ^ (-(((n : ℤ) * (localCharacterConductorExponent v ω + additiveConductorExponent v) : ℤ) * s))
def aP (P : AutomorphicRepresentationsGL.RP K → LocalHarmonicAnalysis.Lr.Z.PP Unit n) (Q : CP K → LocalHarmonicAnalysis.Lr.Z.PP Bool n) (x : ArchimedeanRowVector K (Fin n × Fin n)) : ℂ :=
  (∏ w, RankinSelbergTheory.E1.PolynomialGaussian LocalHarmonicAnalysis.Lr.Z.τR (P w) (fun a b => (x (a, b)).1 w)) * ∏ w, RankinSelbergTheory.E1.PolynomialGaussian LocalHarmonicAnalysis.Lr.Z.τC (Q w) (fun a b => (x (a, b)).2 w)
def fP (S : Finset (Pl K)) (Φ : ∀ v : Pl K, LocalMatrix₄ K v n → ℂ) (x : Fin n × Fin n → FiniteAdeles₄ K) : ℂ :=
  (∏ v ∈ S, Φ v (fun a b => ev v (x (a, b)))) * if ∀ v ∉ S, ∀ a b, ‖ev v (x (a, b))‖ ≤ 1 then 1 else 0
def GlobPhi : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (P : AutomorphicRepresentationsGL.RP K → LocalHarmonicAnalysis.Lr.Z.PP Unit n) (Q : CP K → LocalHarmonicAnalysis.Lr.Z.PP Bool n)
  (S : Finset (Pl K)) (Φ : ∀ v : Pl K, LocalMatrix₄ K v n → ℂ), (∀ v ∈ S, IsLocallyConstant (Φ v) ∧ HasCompactSupport (Φ v)) →
  (∀ v ∉ S, SymplecticTransfer.Unram v (psi v)) →
  RapidDecayWithFourier (pureTensor₃ (aP P Q) (fP S Φ)) ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ y, FT (pureTensor₃ (aP P Q) (fP S Φ)) y =
    c * ((∏ w, RankinSelbergTheory.E1.hat volume (RankinSelbergTheory.E1.PolynomialGaussian LocalHarmonicAnalysis.Lr.Z.τR (P w)) (fun a b => (y (a.rev, b.rev)).1.1 w)) *
      ∏ w, RankinSelbergTheory.E1.hat volume (RankinSelbergTheory.E1.PolynomialGaussian LocalHarmonicAnalysis.Lr.Z.τC (Q w)) (fun a b => (y (a.rev, b.rev)).1.2 w)) *
      fP S (fun v => localMatrixFourierTransform v (Φ v)) (fin y)
def GlobPhi' : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), ∃ c : ℂ, c ≠ 0 ∧ ∀ (P : AutomorphicRepresentationsGL.RP K → LocalHarmonicAnalysis.Lr.Z.PP Unit n)
  (Q : CP K → LocalHarmonicAnalysis.Lr.Z.PP Bool n) (S : Finset (Pl K)) (Φ : ∀ v : Pl K, LocalMatrix₄ K v n → ℂ),
  (∀ v ∈ S, IsLocallyConstant (Φ v) ∧ HasCompactSupport (Φ v)) → (∀ v ∉ S, SymplecticTransfer.Unram v (psi v)) →
  RapidDecayWithFourier (pureTensor₃ (aP P Q) (fP S Φ)) ∧ ∀ y, FT (pureTensor₃ (aP P Q) (fP S Φ)) y =
    c * ((∏ w, RankinSelbergTheory.E1.hat volume (RankinSelbergTheory.E1.PolynomialGaussian LocalHarmonicAnalysis.Lr.Z.τR (P w)) (fun a b => (y (a.rev, b.rev)).1.1 w)) *
      ∏ w, RankinSelbergTheory.E1.hat volume (RankinSelbergTheory.E1.PolynomialGaussian LocalHarmonicAnalysis.Lr.Z.τC (Q w)) (fun a b => (y (a.rev, b.rev)).1.2 w)) *
      fP S (fun v => localMatrixFourierTransform v (Φ v)) (fin y)
def eX (p : ((AutomorphicRepresentationsGL.RP K → LocalHarmonicAnalysis.Lr.Z.Mt ℝ n) × (CP K → LocalHarmonicAnalysis.Lr.Z.Mt ℂ n)) × GF K n) : G K n :=
  ((fun w => LocalHarmonicAnalysis.Lr.Z.un (p.1.1 w), fun w => LocalHarmonicAnalysis.Lr.Z.un (p.1.2 w)), p.2)
def dX (p : ((AutomorphicRepresentationsGL.RP K → LocalHarmonicAnalysis.Lr.Z.Mt ℝ n) × (CP K → LocalHarmonicAnalysis.Lr.Z.Mt ℂ n)) × GF K n) : ℂ :=
  (∏ w, (‖(of (p.1.1 w)).det‖ : ℂ) ^ (-(n : ℂ))) * ∏ w, (‖(of (p.1.2 w)).det‖ : ℂ) ^ (-(2 * n : ℂ))
def HaarDec : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) [MeasurableSpace (GF K n)] [BorelSpace (GF K n)]
  (μ : Measure (G K n)) (μf : Measure (GF K n)), μ.IsHaarMeasure → μf.IsHaarMeasure → ∃ c : ℝ, 0 < c ∧
  ∀ F : G K n → ℂ, (Integrable F μ ↔ Integrable (fun p => F (eX p) * dX p)
    (((Measure.pi fun _ => volume).prod (Measure.pi fun _ => volume)).prod μf)) ∧
    ∫ g, F g ∂μ = c * ∫ p, F (eX p) * dX p ∂(((Measure.pi fun _ => volume).prod (Measure.pi fun _ => volume)).prod μf)
end RankinSelbergTheory.E5
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set Complex
open scoped Classical ComplexConjugate Real
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.E5
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.Lr.Z (Mt PP Pos qq gs ev τR τC IsSubexponentialIn qq_nonneg)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
abbrev ArchimedeanMatrixSpace (K : Type) [Field K] [NumberField K] (n : ℕ) := (AutomorphicRepresentationsGL.RP K → Mt ℝ n) × (CP K → Mt ℂ n)
instance isAddHaarMeasure_volume_matrix (𝕜 : Type) [RCLike 𝕜] [MeasureSpace 𝕜] [BorelSpace 𝕜] [(volume : Measure 𝕜).IsAddHaarMeasure] :
    (volume : Measure (Mt 𝕜 n)).IsAddHaarMeasure := by
  have : (volume : Measure (Fin n → 𝕜)).IsAddHaarMeasure := by
    rw [MeasureTheory.volume_pi]; exact Measure.pi.isAddHaarMeasure _
  rw [MeasureTheory.volume_pi]; exact Measure.pi.isAddHaarMeasure _
def μI : Measure (ArchimedeanMatrixSpace K n) := (Measure.pi fun _ => volume).prod (Measure.pi fun _ => volume)
instance : (μI (K := K) (n := n)).IsAddHaarMeasure := by
  have : (Measure.pi fun _ : AutomorphicRepresentationsGL.RP K => (volume : Measure (Mt ℝ n))).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have : (Measure.pi fun _ : CP K => (volume : Measure (Mt ℂ n))).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  unfold μI; exact Measure.prod.instIsAddHaarMeasure _ _
def QI (x : ArchimedeanMatrixSpace K n) : ℝ := (∑ w, qq (x.1 w)) + ∑ w, qq (x.2 w)
def GI' (x : ArchimedeanMatrixSpace K n) : ℂ := (∏ w, gs π (x.1 w)) * ∏ w, gs π (x.2 w)
def ArchimedeanPolynomialEval (P : AutomorphicRepresentationsGL.RP K → PP Unit n) (Q : CP K → PP Bool n) (x : ArchimedeanMatrixSpace K n) : ℂ := (∏ w, ev τR (x.1 w) (P w)) * ∏ w, ev τC (x.2 w) (Q w)
theorem QI_nonneg (x : ArchimedeanMatrixSpace K n) : 0 ≤ QI x := add_nonneg (Finset.sum_nonneg fun _ _ => qq_nonneg _) (Finset.sum_nonneg fun _ _ => qq_nonneg _)
theorem norm_GI_eq_exp_neg_pi_mul_QI (x : ArchimedeanMatrixSpace K n) : ‖GI' x‖ = Real.exp (-π * QI x) := by
  simp only [GI', QI, norm_mul, norm_prod, LocalHarmonicAnalysis.Lr.Z.norm_gs_eq_exp, mul_add, Finset.mul_sum, Real.exp_add, Real.exp_sum]
theorem int_exp {c : ℝ} (hc : 0 < c) : Integrable (fun x : ArchimedeanMatrixSpace K n => Real.exp (-c * QI x)) μI := by
  have e (x : ArchimedeanMatrixSpace K n) : Real.exp (-c * QI x) = (∏ w, ‖gs c (x.1 w)‖) * ∏ w, ‖gs c (x.2 w)‖ := by
    simp only [QI, LocalHarmonicAnalysis.Lr.Z.norm_gs_eq_exp, mul_add, Finset.mul_sum, Real.exp_add, Real.exp_sum]
  simp only [e]
  have s0 : SigmaFinite (volume : Measure (Mt ℂ n)) := inferInstance
  have s1 : SigmaFinite (Measure.pi fun _ : CP K => (volume : Measure (Mt ℂ n))) := Measure.pi.sigmaFinite _
  have s2 : SFinite (Measure.pi fun _ : CP K => (volume : Measure (Mt ℂ n))) := @instSFiniteOfSigmaFinite _ _ _ s1
  unfold μI
  exact @Integrable.mul_prod _ _ (_) (_) _ _ s2 _ _ _ _ (Integrable.fintype_prod (f := fun (_ : AutomorphicRepresentationsGL.RP K) (x : Mt ℝ n) => ‖gs c x‖)
      fun _ => (RankinSelbergTheory.E1.integrable_gs (𝕜 := ℝ) volume hc).norm)
    (Integrable.fintype_prod (f := fun (_ : CP K) (x : Mt ℂ n) => ‖gs c x‖) fun _ => (RankinSelbergTheory.E1.integrable_gs (𝕜 := ℂ) volume hc).norm)
theorem qq_fst_le_QI (x : ArchimedeanMatrixSpace K n) (w) : qq (x.1 w) ≤ QI x :=
  le_add_of_le_of_nonneg (Finset.single_le_sum (f := fun w => qq (x.1 w)) (fun _ _ => qq_nonneg _) (Finset.mem_univ w))
    (Finset.sum_nonneg fun _ _ => qq_nonneg _)
theorem qq_snd_le_QI (x : ArchimedeanMatrixSpace K n) (w) : qq (x.2 w) ≤ QI x :=
  le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => qq_nonneg _)
    (Finset.single_le_sum (f := fun w => qq (x.2 w)) (fun _ _ => qq_nonneg _) (Finset.mem_univ w))
theorem continuous_EV_and_SG (P : AutomorphicRepresentationsGL.RP K → PP Unit n) (Q : CP K → PP Bool n) : Continuous (ArchimedeanPolynomialEval P Q) ∧ IsSubexponentialIn QI (ArchimedeanPolynomialEval P Q) := by
  have hR (w) := LocalHarmonicAnalysis.Lr.Z.continuous_ev_and_SG (τ := τR) (𝕜 := ℝ) (fun _ t => by simp [τR]) (P w)
  have hC (w) := LocalHarmonicAnalysis.Lr.Z.continuous_ev_and_SG (τ := τC) (𝕜 := ℂ) (fun i t => by cases i <;> simp [τC]) (Q w)
  refine ⟨(continuous_finset_prod _ fun w _ => (hR w).1.comp ((continuous_apply w).comp continuous_fst)).mul
    (continuous_finset_prod _ fun w _ => (hC w).1.comp ((continuous_apply w).comp continuous_snd)), ?_⟩
  exact (LocalHarmonicAnalysis.Lr.Z.IsSubexponentialIn.prod QI_nonneg Finset.univ fun w => ((hR w).2.comp (fun x : ArchimedeanMatrixSpace K n => x.1 w) fun x => qq_fst_le_QI x w)).mul
    (LocalHarmonicAnalysis.Lr.Z.IsSubexponentialIn.prod QI_nonneg Finset.univ fun w => ((hC w).2.comp (fun x : ArchimedeanMatrixSpace K n => x.2 w) fun x => qq_snd_le_QI x w))
theorem integrable_mul_GI_of_SG {f : ArchimedeanMatrixSpace K n → ℂ} (hm : AEStronglyMeasurable f μI) (h : IsSubexponentialIn QI f) : Integrable (fun x => f x * GI' x) μI := by
  obtain ⟨C, C0, hC⟩ := h 1 one_pos
  refine ((int_exp (c := π - 1) (by linarith [Real.pi_gt_three])).const_mul C).mono' (hm.mul ?_) (.of_forall fun x => ?_)
  · exact (((continuous_finset_prod _ fun w _ => (LocalHarmonicAnalysis.Lr.Z.gs_cont π).comp ((continuous_apply w).comp continuous_fst)).mul
      (continuous_finset_prod _ fun w _ => (LocalHarmonicAnalysis.Lr.Z.gs_cont π).comp ((continuous_apply w).comp continuous_snd)))).aestronglyMeasurable
  · rw [norm_mul, norm_GI_eq_exp_neg_pi_mul_QI]
    calc ‖f x‖ * Real.exp (-π * QI x) ≤ C * Real.exp (1 * QI x) * Real.exp (-π * QI x) := by gcongr; exact hC x
      _ = C * Real.exp (-(π - 1) * QI x) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
theorem norm_sq_le_QI (x : ArchimedeanMatrixSpace K n) : ‖x‖ ^ 2 ≤ QI x := by
  have h1 : ‖x.1‖ ≤ Real.sqrt (QI x) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun w =>
    Real.le_sqrt_of_sq_le ((LocalHarmonicAnalysis.Lr.Z.norm_sq_le_qq _).trans (qq_fst_le_QI x w))
  have h2 : ‖x.2‖ ≤ Real.sqrt (QI x) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun w =>
    Real.le_sqrt_of_sq_le ((LocalHarmonicAnalysis.Lr.Z.norm_sq_le_qq _).trans (qq_snd_le_QI x w))
  rw [Prod.norm_def, ← Real.sq_sqrt (QI_nonneg x)]
  exact pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) (max_le h1 h2) 2
theorem exists_poly_eval_eq_realLinear_real (l : Mt ℝ n →L[ℝ] ℝ) : ∃ P : PP Unit n, ∀ t, (l t : ℂ) = ev τR t P := by
  refine ⟨∑ p : Pos n, MvPolynomial.C (l (Pi.single p.1 (Pi.single p.2 1)) : ℂ) * MvPolynomial.X ((), p), fun t => ?_⟩
  have e : t = ∑ p : Pos n, t p.1 p.2 • (Pi.single p.1 (Pi.single p.2 (1 : ℝ)) : Mt ℝ n) := by
    ext a b
    rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single (a, b) (fun p _ hp => ?_) (by simp)]
    · simp
    · rcases p with ⟨c, d⟩
      by_cases h1 : c = a
      · subst h1; have : d ≠ b := fun e => hp (by rw [e]); simp [Pi.single_apply, this.symm]
      · simp [Pi.single_apply, Ne.symm h1]
  conv_lhs => rw [e]
  simp [map_sum, LocalHarmonicAnalysis.Lr.Z.ev, τR, mul_comm]
theorem exists_poly_eval_eq_realLinear_complex (l : Mt ℂ n →L[ℝ] ℝ) : ∃ P : PP Bool n, ∀ t, (l t : ℂ) = ev τC t P := by
  refine ⟨∑ p : Pos n, (MvPolynomial.C ((l (Pi.single p.1 (Pi.single p.2 1)) - I * l (Pi.single p.1 (Pi.single p.2 I))) / 2 : ℂ) *
    MvPolynomial.X (true, p) + MvPolynomial.C ((l (Pi.single p.1 (Pi.single p.2 1)) + I * l (Pi.single p.1 (Pi.single p.2 I))) / 2 : ℂ) *
    MvPolynomial.X (false, p)), fun t => ?_⟩
  have e : t = ∑ p : Pos n, ((t p.1 p.2).re • (Pi.single p.1 (Pi.single p.2 (1 : ℂ)) : Mt ℂ n) +
      (t p.1 p.2).im • (Pi.single p.1 (Pi.single p.2 I) : Mt ℂ n)) := by
    ext a b
    rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single (a, b) (fun p _ hp => ?_) (by simp)]
    · simp [Complex.ext_iff]
    · rcases p with ⟨c, d⟩
      by_cases h1 : c = a
      · subst h1; have : d ≠ b := fun e => hp (by rw [e]); simp [Pi.single_apply, this.symm]
      · simp [Pi.single_apply, Ne.symm h1]
  conv_lhs => rw [e]
  simp only [map_sum, map_add, map_smul, smul_eq_mul, ofReal_sum, ofReal_add, ofReal_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [LocalHarmonicAnalysis.Lr.Z.ev, τC, MvPolynomial.aeval_C, MvPolynomial.aeval_X, map_add, map_mul, if_true, Bool.false_eq_true, if_false,
    RingHom.id_apply]
  rw [← Complex.re_add_im (t p.1 p.2)]
  simp only [map_add, map_mul, conj_ofReal, conj_I, re_add_im]
  apply Complex.ext <;> simp <;> ring
theorem sep {h : ArchimedeanMatrixSpace K n → ℂ} (hm : Measurable h) (hs : IsSubexponentialIn QI h) (hz : ∀ P Q, ∫ x, ArchimedeanPolynomialEval P Q x * (GI' x * h x) ∂μI = 0)
    {v : ArchimedeanMatrixSpace K n} (hv : ContinuousAt h v) : h v = 0 := by
  have gc : Continuous (GI' : ArchimedeanMatrixSpace K n → ℂ) := (continuous_finset_prod _ fun w _ => (LocalHarmonicAnalysis.Lr.Z.gs_cont π).comp
    ((continuous_apply w).comp continuous_fst)).mul (continuous_finset_prod _ fun w _ => (LocalHarmonicAnalysis.Lr.Z.gs_cont π).comp
      ((continuous_apply w).comp continuous_snd))
  have int (g : ArchimedeanMatrixSpace K n → ℂ) (mg : Measurable g) (sg : IsSubexponentialIn QI g) : Integrable (fun x => g x * (GI' x * h x)) μI := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using integrable_mul_GI_of_SG (mg.mul hm).aestronglyMeasurable (sg.mul hs)
  have := LocalHarmonicAnalysis.Lr.Z.eq_zero_of_moments_eq_zero μI (fun x => GI' x * h x) (by simpa using int 1 measurable_const (LocalHarmonicAnalysis.Lr.Z.IsSubexponentialIn.const QI_nonneg 1))
    (fun l => ?_) (fun l m => ?_) (gc.continuousAt.mul hv)
  · rw [mul_eq_zero] at this
    refine this.resolve_left fun e => ?_
    have := congrArg (‖·‖) e
    simp only [norm_GI_eq_exp_neg_pi_mul_QI, norm_zero] at this
    exact (Real.exp_pos _).ne' this
  · have := int (fun x => (Real.exp (‖l‖ * ‖x‖) : ℂ)) (by fun_prop) ((LocalHarmonicAnalysis.Lr.Z.IsSubexponentialIn.exp (fun x => ‖x‖) norm_sq_le_QI ‖l‖).mono
      fun x => by simp)
    refine this.norm.mono' (by fun_prop) (.of_forall fun x => ?_)
    have a : |l x| ≤ ‖l‖ * ‖x‖ := (Real.norm_eq_abs (l x)).symm ▸ l.le_opNorm x
    rw [Real.norm_of_nonneg (by positivity), norm_mul ((Real.exp _ : ℝ) : ℂ), norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    gcongr
  · choose PR hPR using fun w : AutomorphicRepresentationsGL.RP K => exists_poly_eval_eq_realLinear_real (l.comp ((ContinuousLinearMap.inl ℝ _ _).comp (ContinuousLinearMap.single ℝ (fun _ : AutomorphicRepresentationsGL.RP K => Mt ℝ n) w)))
    choose PC hPC using fun w : CP K => exists_poly_eval_eq_realLinear_complex (l.comp ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.single ℝ (fun _ : CP K => Mt ℂ n) w)))
    have lx (x : ArchimedeanMatrixSpace K n) : (l x : ℂ) = ∑ i : AutomorphicRepresentationsGL.RP K ⊕ CP K, Sum.elim (fun w => ev τR (x.1 w) (PR w)) (fun w => ev τC (x.2 w) (PC w)) i := by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, ← hPR, ← hPC]
      have e : x = ∑ w, ((Pi.single w (x.1 w) : AutomorphicRepresentationsGL.RP K → Mt ℝ n), (0 : CP K → Mt ℂ n)) +
          ∑ w, ((0 : AutomorphicRepresentationsGL.RP K → Mt ℝ n), (Pi.single w (x.2 w) : CP K → Mt ℂ n)) := by
        ext w : 2 <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [e]
      simp [map_sum]
    simp only [lx, Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_mul]
    rw [integral_finset_sum]
    · refine Finset.sum_eq_zero fun k _ => ?_
      have e (x : ArchimedeanMatrixSpace K n) : (↑(Nat.multinomial Finset.univ k) * ∏ i, Sum.elim (fun w => ev τR (x.1 w) (PR w))
          (fun w => ev τC (x.2 w) (PC w)) i ^ k i) * (GI' x * h x) =
          (Nat.multinomial Finset.univ k : ℂ) * (ArchimedeanPolynomialEval (fun w => PR w ^ k (Sum.inl w)) (fun w => PC w ^ k (Sum.inr w)) x * (GI' x * h x)) := by
        rw [Fintype.prod_sum_type]; simp [ArchimedeanPolynomialEval, map_pow, mul_assoc]
      rw [integral_congr_ae (.of_forall e), integral_const_mul, hz, mul_zero]
    · intro k _
      refine ((int _ (continuous_EV_and_SG (fun w => PR w ^ k (Sum.inl w)) (fun w => PC w ^ k (Sum.inr w))).1.measurable
        (continuous_EV_and_SG _ _).2).const_mul (Nat.multinomial Finset.univ k : ℂ)).congr (.of_forall fun x => ?_)
      simp only
      rw [Fintype.prod_sum_type]; simp [ArchimedeanPolynomialEval, map_pow, mul_assoc]
end RankinSelbergTheory.E5
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.E5
open AutomorphicRepresentationsGL SymplecticTransfer
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.Lr.Z (Mt PP τR τC un)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def Level : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (U : Subgroup (GF K n)), IsOpen (U : Set (GF K n)) →
  ∃ (S : Finset (Pl K)) (m : ℕ), ∀ y : GF K n, (∀ v ∈ S, IsCongruentOneMatrix v m (fun a b => (Loc.cp v y).val a b)) →
    (∀ v ∉ S, Loc.cp v y ∈ IntegralGLSubgroup v (Fin n)) → y ∈ U
def SatAE : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)), 0 < n → π.Unitary →
  (∀ᶠ v in cofinite, ∃ α, HeckeM (π.loc v) α) ∧ ∀ (ω : Hecke K) (v : Pl K),
    (∀ u : (Fv K v)ˣ, ‖(u : Fv K v)‖ = 1 → ω.loc v u = 1) → HeckeM (ω.cusp.loc v) fun _ => (ω.loc v (unif v) : ℂ)
def CondMul : Prop := ∀ (K : Type) [Field K] [NumberField K] (v : Pl K) (ω ω' : (Fv K v)ˣ →* ℂˣ), Continuous ω →
  localCharacterConductorExponent v ω < localCharacterConductorExponent v ω' → localCharacterConductorExponent v (ω * ω') = localCharacterConductorExponent v ω'
def ArchimedeanPrincipalSeriesGammaFactor (e : AutomorphicRepresentationsGL.RP K → Fin n → ℕ) (u : AutomorphicRepresentationsGL.RP K → Fin n → ℂ) (l : CP K → Fin n → ℤ) (z : CP K → Fin n → ℂ) (s : ℂ) : ℂ :=
  (∏ w, ∏ i, Complex.Gammaℝ (s + u w i + (e w i % 2 : ℕ))) * ∏ w, ∏ i, Complex.Gammaℂ (s + z w i + ((l w i).natAbs : ℂ) / 2)
def ArchimedeanPrimalKernel (P : AutomorphicRepresentationsGL.RP K → PP Unit n) (Q : CP K → PP Bool n) (s : ℂ) (x : ArchimedeanMatrixSpace K n) : ℂ :=
  (∏ w, RankinSelbergTheory.E1.zk (RankinSelbergTheory.E1.PolynomialGaussian τR (P w)) s (x.1 w)) * ∏ w, RankinSelbergTheory.E1.zk (RankinSelbergTheory.E1.PolynomialGaussian τC (Q w)) s (x.2 w)
def ZPd (P : AutomorphicRepresentationsGL.RP K → PP Unit n) (Q : CP K → PP Bool n) (s : ℂ) (x : ArchimedeanMatrixSpace K n) : ℂ :=
  (∏ w, RankinSelbergTheory.E1.zk (RankinSelbergTheory.E1.hat volume (RankinSelbergTheory.E1.PolynomialGaussian τR (P w))) (1 - s) (x.1 w)) *
    ∏ w, RankinSelbergTheory.E1.zk (RankinSelbergTheory.E1.hat volume (RankinSelbergTheory.E1.PolynomialGaussian τC (Q w))) (1 - s) (x.2 w)
def eI (x : ArchimedeanMatrixSpace K n) (y : GF K n) : G K n := ((fun w => un (x.1 w), fun w => un (x.2 w)), y)
def eId (x : ArchimedeanMatrixSpace K n) (y : GF K n) : G K n :=
  ((fun w => SymplecticTransfer.starGL (un (x.1 w)), fun w => SymplecticTransfer.starGL (un (x.2 w))), y)
def ArchRep : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)) e u l z, 0 < n → π.Unitary →
  Ind π e u l z → ∃ (ε : ℂ) (σ : ℝ), ε ≠ 0 ∧ ∀ (P : AutomorphicRepresentationsGL.RP K → PP Unit n) (Q : CP K → PP Bool n), ∃ A : ℂ → ArchimedeanMatrixSpace K n → ℂ,
    (∀ x, Differentiable ℂ fun s => A s x) ∧ (∀ s, Integrable (A s) μI) ∧
    (∀ s₀ : ℂ, ∃ B : ArchimedeanMatrixSpace K n → ℝ, Integrable B μI ∧ ∀ᶠ s in 𝓝 s₀, ∀ x, ‖A s x‖ ≤ B x) ∧
    (∀ s : ℂ, σ < s.re → Integrable (ArchimedeanPrimalKernel P Q s) μI) ∧ (∀ s : ℂ, s.re < -σ → Integrable (ZPd P Q s) μI) ∧
    ∀ φ ∈ π.1, ∀ C : ℝ, (∀ g, ‖φ g‖ ≤ C) → ∀ y : GF K n,
      (∀ s : ℂ, σ < s.re → ∫ x, ArchimedeanPrimalKernel P Q s x * φ (eI x y) ∂μI = ArchimedeanPrincipalSeriesGammaFactor e u l z s * ∫ x, A s x * φ (eI x y) ∂μI) ∧
      ∀ s : ℂ, s.re < -σ → ∫ x, ZPd P Q s x * φ (eId x y) ∂μI =
        ε * ArchimedeanPrincipalSeriesGammaFactor e (fun w i => -u w i) l (fun w i => -z w i) (1 - s) * ∫ x, A s x * φ (eI x y) ∂μI
end RankinSelbergTheory.E5
end
end
section
open Matrix MeasureTheory Complex
open scoped Real NNReal ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GodementJacquetTestFunction₂
open LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.Z
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct)
variable {R C : Type} [Fintype R] [Fintype C] {n : ℕ}
abbrev WW (R C : Type) (n : ℕ) := (R → Mt ℝ n) × (C → Mt ℂ n)
def AA (P : R → PP Unit n) (Q : C → PP Bool n) (p : WW R C n) : ℂ :=
  (∏ w, E1.PolynomialGaussian τR (P w) (p.1 w)) * ∏ w, E1.PolynomialGaussian τC (Q w) (p.2 w)
theorem hasTemperateGrowth_finset_prod {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) (f : ι → E → ℂ)
    (hf : ∀ i, (f i).HasTemperateGrowth) : (fun x => ∏ i ∈ s, f i x).HasTemperateGrowth := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp only [Finset.prod_insert ha]; exact (hf a).fun_mul ih
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem ev_tg {𝕜 ι : Type} [RCLike 𝕜] {τ : ι → 𝕜 →+* ℂ} (L : E → Mt 𝕜 n)
    (key : ∀ v : ι × Pos n, (fun x => τ v.1 (L x v.2.1 v.2.2)).HasTemperateGrowth)
    (P : PP ι n) : (fun x => ev τ (L x) P).HasTemperateGrowth := by
  have h := hasTemperateGrowth_aeval (σ := ι × Pos n) (fun v x => τ v.1 (L x v.2.1 v.2.2)) key P
  exact h
theorem hτR (i : Unit) : ∃ c : ℝ →L[ℝ] ℂ, ∀ t, τR i t = c t := ⟨Complex.ofRealCLM, fun t => rfl⟩
theorem hτC (i : Bool) : ∃ c : ℂ →L[ℝ] ℂ, ∀ t, τC i t = c t := by
  cases i
  · exact ⟨Complex.conjCLE.toContinuousLinearMap, fun t => by simp [τC]⟩
  · exact ⟨ContinuousLinearMap.id ℝ ℂ, fun t => by simp [τC]⟩
theorem hasTemperateGrowth_qq_comp {𝕜 : Type} [RCLike 𝕜] (L : E → Mt 𝕜 n) (h : ∀ p : Pos n, (fun x => ‖L x p.1 p.2‖ ^ 2).HasTemperateGrowth) :
    (fun x => qq (L x)).HasTemperateGrowth :=
  Function.HasTemperateGrowth.sum fun p _ => h p
def fR (w : R) : WW R C n →L[ℝ] Mt ℝ n := (ContinuousLinearMap.proj w).comp (ContinuousLinearMap.fst ℝ _ _)
def fC (w : C) : WW R C n →L[ℝ] Mt ℂ n := (ContinuousLinearMap.proj w).comp (ContinuousLinearMap.snd ℝ _ _)
def cR (w : R) (a b : Fin n) : WW R C n →L[ℝ] ℝ := (ContinuousLinearMap.proj b).comp ((ContinuousLinearMap.proj a).comp (fR w))
def cC (w : C) (a b : Fin n) : WW R C n →L[ℝ] ℂ := (ContinuousLinearMap.proj b).comp ((ContinuousLinearMap.proj a).comp (fC w))
theorem hasTemperateGrowth_fst_entry (w : R) (a b : Fin n) : (fun p : WW R C n => p.1 w a b).HasTemperateGrowth := by
  have h := ContinuousLinearMap.hasTemperateGrowth (cR (R := R) (C := C) (n := n) w a b)
  exact h
theorem hasTemperateGrowth_complex_entry (w : C) (a b : Fin n) : (fun p : WW R C n => p.2 w a b).HasTemperateGrowth := by
  have h := ContinuousLinearMap.hasTemperateGrowth (cC (R := R) (C := C) (n := n) w a b)
  exact h
def GaussianQuadraticForm (p : WW R C n) : ℝ := π * (∑ w, qq (p.1 w) + ∑ w, qq (p.2 w))
theorem hasTemperateGrowth_Qf : (GaussianQuadraticForm : WW R C n → ℝ).HasTemperateGrowth := by
  have h1 : (fun p : WW R C n => ∑ w, qq (p.1 w)).HasTemperateGrowth :=
    Function.HasTemperateGrowth.sum fun w _ => hasTemperateGrowth_qq_comp _ fun p => (Function.hasTemperateGrowth_norm_sq ℝ).comp (hasTemperateGrowth_fst_entry w p.1 p.2)
  have h2 : (fun p : WW R C n => ∑ w, qq (p.2 w)).HasTemperateGrowth :=
    Function.HasTemperateGrowth.sum fun w _ => hasTemperateGrowth_qq_comp _ fun p => (Function.hasTemperateGrowth_norm_sq ℂ).comp (hasTemperateGrowth_complex_entry w p.1 p.2)
  exact (Function.HasTemperateGrowth.const π).fun_mul (h1.fun_add h2)
theorem norm_le_sqrt_qq {𝕜 : Type} [RCLike 𝕜] (x : Mt 𝕜 n) : ‖x‖ ≤ √(qq x) :=
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun a => (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun b =>
    Real.le_sqrt_of_sq_le (norm_entry_sq_le_qq x a b)
theorem norm_sq_le_Qf (p : WW R C n) : 1 * ‖p‖ ^ 2 ≤ GaussianQuadraticForm p := by
  have n1 : ∀ w, 0 ≤ qq (p.1 w) := fun w => qq_nonneg _
  have n2 : ∀ w, 0 ≤ qq (p.2 w) := fun w => qq_nonneg _
  set S := ∑ w, qq (p.1 w) + ∑ w, qq (p.2 w) with hS
  have s1 : ∑ w, qq (p.1 w) ≥ 0 := Finset.sum_nonneg fun w _ => n1 w
  have s2 : ∑ w, qq (p.2 w) ≥ 0 := Finset.sum_nonneg fun w _ => n2 w
  have a : ‖p‖ ≤ √S := by
    refine max_le ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun w => (norm_le_sqrt_qq _).trans (Real.sqrt_le_sqrt ?_))
      ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun w => (norm_le_sqrt_qq _).trans (Real.sqrt_le_sqrt ?_))
    · have := Finset.single_le_sum (fun w _ => n1 w) (Finset.mem_univ w); linarith
    · have := Finset.single_le_sum (fun w _ => n2 w) (Finset.mem_univ w); linarith
  have S0 : 0 ≤ S := by linarith
  have b : ‖p‖ ^ 2 ≤ S := by
    calc _ ≤ √S ^ 2 := pow_le_pow_left₀ (norm_nonneg _) a 2
      _ = S := Real.sq_sqrt S0
  rw [one_mul, GaussianQuadraticForm]; nlinarith [Real.pi_gt_three]
def pol (P : R → PP Unit n) (Q : C → PP Bool n) (p : WW R C n) : ℂ :=
  (∏ w, ev τR (p.1 w) (P w)) * ∏ w, ev τC (p.2 w) (Q w)
theorem hasTemperateGrowth_pol (P : R → PP Unit n) (Q : C → PP Bool n) : (pol P Q).HasTemperateGrowth :=
  (hasTemperateGrowth_finset_prod _ _ fun w => ev_tg (τ := τR) (fun p : WW R C n => p.1 w) (fun v => by
      obtain ⟨c, hc⟩ := hτR v.1
      have : (fun p : WW R C n => τR v.1 (p.1 w v.2.1 v.2.2)) = ⇑(c.comp (cR w v.2.1 v.2.2)) := funext fun x => hc _
      rw [this]; exact ContinuousLinearMap.hasTemperateGrowth _) (P w)).fun_mul
    (hasTemperateGrowth_finset_prod _ _ fun w => ev_tg (τ := τC) (fun p : WW R C n => p.2 w) (fun v => by
      obtain ⟨c, hc⟩ := hτC v.1
      have : (fun p : WW R C n => τC v.1 (p.2 w v.2.1 v.2.2)) = ⇑(c.comp (cC w v.2.1 v.2.2)) := funext fun x => hc _
      rw [this]; exact ContinuousLinearMap.hasTemperateGrowth _) (Q w))
theorem AA_eq_pol_mul_cexp_neg_gaussianQuadraticForm (P : R → PP Unit n) (Q : C → PP Bool n) (p : WW R C n) : AA P Q p = pol P Q p * cexp (-(GaussianQuadraticForm p : ℂ)) := by
  simp only [AA, pol, E1.PolynomialGaussian, gs, Finset.prod_mul_distrib, GaussianQuadraticForm, ← Complex.exp_sum]
  rw [mul_mul_mul_comm, ← Complex.exp_add]
  congr 2
  push_cast
  rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
theorem exists_schwartzMap_eq_AA (P : R → PP Unit n) (Q : C → PP Bool n) : ∃ s : SchwartzMap (WW R C n) ℂ, ⇑s = AA P Q := by
  obtain ⟨g, hg⟩ := gauss_exists_schwartzMap_eq_exp_neg (hasTemperateGrowth_Qf (R := R) (C := C) (n := n)) one_pos norm_sq_le_Qf
  refine ⟨SchwartzMap.smulLeftCLM ℂ (pol P Q) g, funext fun p => ?_⟩
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_pol P Q), hg, AA_eq_pol_mul_cexp_neg_gaussianQuadraticForm, smul_eq_mul]
end RankinSelbergTheory.GodementJacquetTestFunction₂
end
end
section
open NumberField Filter Topology Finset
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.E5
open AutomorphicRepresentationsGL
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def iGam (e : AutomorphicRepresentationsGL.RP K → Fin n → ℕ) (u : AutomorphicRepresentationsGL.RP K → Fin n → ℂ) (l : CP K → Fin n → ℤ) (z : CP K → Fin n → ℂ) (s : ℂ) : ℂ :=
  (∏ w, ∏ i, RankinSelbergTheory.iR (e w i) (s + u w i)) * ∏ w, ∏ i, RankinSelbergTheory.iC (l w i) (s + z w i)
theorem differentiable_iC (l : ℤ) : Differentiable ℂ (RankinSelbergTheory.iC l) := by
  have e (s : ℂ) : RankinSelbergTheory.iC l s = (2 * Real.pi : ℂ) ^ (s + (l.natAbs : ℂ) / 2) / 2 *
      (Complex.Gamma (s + (l.natAbs : ℂ) / 2))⁻¹ := by
    rw [RankinSelbergTheory.iC, Complex.Gammaℂ_def, Complex.cpow_neg, mul_inv, mul_inv, inv_inv]; ring
  rw [funext e]
  refine Differentiable.mul (Differentiable.div_const (fun s => ?_) _)
    (Complex.differentiable_one_div_Gamma.comp (differentiable_id.add_const _))
  exact (differentiableAt_id.add_const _).const_cpow (Or.inl (by
    have := Real.pi_pos; exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)))
theorem diff_iGam (e u l z) : Differentiable ℂ (iGam (K := K) (n := n) e u l z) := by
  unfold iGam
  refine Differentiable.mul (Differentiable.fun_finset_prod fun w _ => Differentiable.fun_finset_prod fun i _ => ?_)
    (Differentiable.fun_finset_prod fun w _ => Differentiable.fun_finset_prod fun i _ => ?_)
  · exact (Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add_const _)).comp (differentiable_id.add_const _)
  · exact (differentiable_iC _).comp (differentiable_id.add_const _)
theorem GamI_iGam (e u l z) (s : ℂ) (h1 : ∀ w i, 0 < (s + u w i).re) (h2 : ∀ w i, 0 < (s + z w i).re) :
    ArchimedeanPrincipalSeriesGammaFactor (K := K) (n := n) e u l z s * iGam e u l z s = 1 := by
  unfold ArchimedeanPrincipalSeriesGammaFactor iGam
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have A (w : AutomorphicRepresentationsGL.RP K) : (∏ i, Complex.Gammaℝ (s + u w i + (e w i % 2 : ℕ))) * ∏ i, RankinSelbergTheory.iR (e w i) (s + u w i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [RankinSelbergTheory.iR]
    exact mul_inv_cancel₀ (Complex.Gammaℝ_ne_zero_of_re_pos (by
      have := h1 w i; simp only [Complex.add_re, Complex.natCast_re] at this ⊢; positivity))
  have B (w : CP K) : (∏ i, Complex.Gammaℂ (s + z w i + ((l w i).natAbs : ℂ) / 2)) * ∏ i, RankinSelbergTheory.iC (l w i) (s + z w i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [RankinSelbergTheory.iC]
    refine mul_inv_cancel₀ ?_
    rw [Complex.Gammaℂ_def]
    have p : (2 * (Real.pi : ℂ)) ≠ 0 := by have := Real.pi_pos; exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    refine mul_ne_zero (mul_ne_zero two_ne_zero (Complex.cpow_ne_zero_iff.2 (Or.inl p))) (Complex.Gamma_ne_zero_of_re_pos ?_)
    · have := h2 w i
      have h3 : (0 : ℝ) ≤ (((l w i).natAbs : ℂ) / 2).re := by simp [Complex.div_re]; positivity
      simp only [Complex.add_re] at this ⊢; linarith
  rw [Finset.prod_eq_one fun w _ => A w, Finset.prod_eq_one fun w _ => B w, one_mul]
theorem tend_part {S : Finset (Pl K)} {f L : Pl K → ℂ} {a : ℂ} (hp : HasProd f a) (h1 : ∀ v ∈ S, f v = 1)
    (hL : ∀ v ∉ S, L v = f v) : Tendsto (fun T => ∏ v ∈ T \ S, L v) atTop (𝓝 a) := by
  refine hp.congr' ?_
  filter_upwards [eventually_ge_atTop S] with T hT
  rw [← Finset.prod_sdiff hT, Finset.prod_eq_one fun v hv => h1 v hv, mul_one]
  exact Finset.prod_congr rfl fun v hv => (hL v (Finset.mem_sdiff.1 hv).2).symm
theorem eq_zero_of_mul {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (f0 : f ≠ 0)
    (h : ∀ s, f s * g s = 0) : g = 0 := by
  obtain ⟨s₀, hs₀⟩ := Function.ne_iff.1 f0
  have ev : ∀ᶠ s in 𝓝 s₀, g s = 0 := by
    filter_upwards [hf.continuous.continuousAt.eventually_ne hs₀] with s hs
    exact (mul_eq_zero.1 (h s)).resolve_left hs
  exact funext fun s => ((hg.differentiableOn).analyticOnNhd isOpen_univ |>.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ s₀) ev) (Set.mem_univ s)
theorem eq_of_real {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (x₀ : ℝ)
    (h : ∀ x : ℝ, x₀ < x → f x = g x) : f = g := by
  have := ((hf.sub hg).differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ ((x₀ + 1 : ℝ) : ℂ)) ?_
  · exact funext fun s => sub_eq_zero.1 (this (Set.mem_univ s))
  · refine (Filter.frequently_iff.2 fun {U} hU => ?_)
    obtain ⟨ε, ε0, hε⟩ := Metric.mem_nhdsWithin_iff.1 hU
    refine ⟨((x₀ + 1 + ε / 2 : ℝ) : ℂ), hε ⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [show x₀ + 1 + ε / 2 - (x₀ + 1) = ε / 2 by ring, abs_of_pos (by positivity)]; linarith
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro e; have := congrArg Complex.re e; simp at this; linarith
    · show f _ - g _ = 0; rw [h _ (by linarith), sub_self]
end RankinSelbergTheory.E5
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.LocalMatrixFourier
open AutomorphicRepresentationsGL SymplecticTransfer RankinSelbergTheory.E5
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
open AdelicSymplecticBasics (Fv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K}
theorem inv_residueCard_pow_eq_zpow (v : Pl K) (m : ℕ) : (qv v)⁻¹ ^ m = qv v ^ (-(m : ℤ)) := by
  rw [inv_pow, _root_.zpow_neg, zpow_natCast]
theorem nonarch_norm_add_le_of_le {a b : Fv K v} {r : ℝ} (h : ‖a‖ ≤ r) (k : ‖b‖ ≤ r) : ‖a + b‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le h k)
theorem nonarch_norm_sub_le_of_le {a b : Fv K v} {r : ℝ} (h : ‖a‖ ≤ r) (k : ‖b‖ ≤ r) : ‖a - b‖ ≤ r := by
  rw [sub_eq_add_neg]; exact nonarch_norm_add_le_of_le h (by simpa using k)
theorem nonarch_norm_sum_le_of_le {ι : Type} (s : Finset ι) (f : ι → Fv K v) {r : ℝ} (r0 : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) : ‖∑ i ∈ s, f i‖ ≤ r := by
  induction s using Finset.induction_on with
  | empty => simpa using r0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact nonarch_norm_add_le_of_le (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem ex_d (v : Pl K) : ∃ d : ℤ, (∀ x : Fv K v, ‖x‖ ≤ qv v ^ d → psi v x = 1) ∧
    ∃ x : Fv K v, ‖x‖ ≤ qv v ^ (d + 1) ∧ psi v x ≠ 1 := by
  obtain ⟨x0, h0⟩ : ∃ x0, psi v x0 ≠ 1 := by
    by_contra! h
    exact LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne v (DFunLike.ext _ _ fun x => by simpa using h x)
  have x00 : x0 ≠ 0 := by rintro rfl; simp at h0
  obtain ⟨e, he⟩ := exists_norm_zpow x00
  obtain ⟨d, hd, hb⟩ := Int.exists_greatest_of_bdd
    (P := fun d : ℤ => ∀ x : Fv K v, ‖x‖ ≤ qv v ^ d → psi v x = 1)
    ⟨e, fun d hd => by
      by_contra! l
      exact h0 (hd x0 (by rw [he]; exact zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le l.le))⟩
    ⟨0, fun x hx => LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_triv v x (by simpa using hx)⟩
  refine ⟨d, hd, ?_⟩
  by_contra! h
  have := hb (d + 1) h
  omega
theorem psi_eq_one_of_norm_le_dpsi_and_exists_ne_one (v : Pl K) : (∀ x : Fv K v, ‖x‖ ≤ qv v ^ additiveConductorExponent v → psi v x = 1) ∧
    ∃ x : Fv K v, ‖x‖ ≤ qv v ^ (additiveConductorExponent v + 1) ∧ psi v x ≠ 1 :=
  Classical.epsilon_spec (ex_d v)
theorem up_le (y : Fv K v) (m : ℤ) (h : ∀ t : Fv K v, ‖t‖ ≤ qv v ^ (-m) → psi v (t * y) = 1) :
    ‖y‖ ≤ qv v ^ (additiveConductorExponent v + m) := by
  by_contra! l
  have y0 : y ≠ 0 := by
    rintro rfl
    exact absurd (norm_zero (E := Fv K v) ▸ l) (not_lt.2 (zpow_pos (residueCard_pos₃ v) _).le)
  obtain ⟨e, he⟩ := exists_norm_zpow y0
  rw [he] at l
  have l' := (zpow_lt_zpow_iff_right₀ (one_lt_residueCard₇ v)).1 l
  obtain ⟨x0, h1, h2⟩ := (psi_eq_one_of_norm_le_dpsi_and_exists_ne_one v).2
  refine h2 ?_
  have := h (x0 / y) (by
    rw [norm_div, he, div_le_iff₀ (zpow_pos (residueCard_pos₃ v) _), ← zpow_add₀ (residueCard_ne_zero₄ v)]
    exact h1.trans (zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le (by omega)))
  rwa [div_mul_cancel₀ _ y0] at this
theorem lo_le {t y : Fv K v} {m : ℤ} (h : ‖t‖ ≤ qv v ^ (-m)) (k : psi v (t * y) ≠ 1) :
    qv v ^ (additiveConductorExponent v + m + 1) ≤ ‖y‖ := by
  have y0 : y ≠ 0 := by rintro rfl; simp at k
  obtain ⟨e, he⟩ := exists_norm_zpow y0
  rw [he]
  refine zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le ?_
  by_contra! l
  refine k ((psi_eq_one_of_norm_le_dpsi_and_exists_ne_one v).1 _ ?_)
  rw [norm_mul, he]
  calc ‖t‖ * qv v ^ e ≤ qv v ^ (-m) * qv v ^ (additiveConductorExponent v + m) :=
        mul_le_mul h (zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le (by omega)) (zpow_pos (residueCard_pos₃ v) _).le (zpow_pos (residueCard_pos₃ v) _).le
    _ = qv v ^ additiveConductorExponent v := by rw [← zpow_add₀ (residueCard_ne_zero₄ v)]; congr 1; ring
def LocalIntegerSubring₄ (v : Pl K) : Subring (Fv K v) where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} h k := by
    change ‖a * b‖ ≤ 1
    rw [norm_mul]; exact mul_le_one₀ h (norm_nonneg _) k
  one_mem' := by simp
  add_mem' h k := nonarch_norm_add_le_of_le h k
  zero_mem' := by simp
  neg_mem' h := by simpa using h
theorem exists_det_one_add_eq_one_add_trace_add (m : ℕ) (z : Matrix (Fin n) (Fin n) (Fv K v)) (h : ∀ a b, ‖z a b‖ ≤ (qv v)⁻¹ ^ m) :
    ∃ e, (1 + z).det = 1 + z.trace + e ∧ ‖e‖ ≤ (qv v)⁻¹ ^ (2 * m) := by
  let t : Fv K v := ((unif v) ^ (m : ℤ)).val
  have ht : ‖t‖ = (qv v)⁻¹ ^ m := by rw [norm_unif_zpow, inv_residueCard_pow_eq_zpow]
  have t0 : t ≠ 0 := Units.ne_zero _
  have ht1 : ‖t‖ ≤ 1 := by rw [ht]; exact pow_le_one₀ (inv_nonneg.2 (residueCard_pos₃ v).le) (inv_residueCard_lt_one₂ v).le
  let M : Matrix (Fin n) (Fin n) (LocalIntegerSubring₄ v) := fun a b => ⟨t⁻¹ * z a b, by
    change ‖_‖ ≤ 1
    rw [norm_mul, norm_inv, ht]
    exact inv_mul_le_one_of_le₀ (h a b) (pow_pos (inv_pos.2 (residueCard_pos₃ v)) _).le⟩
  let tR : LocalIntegerSubring₄ v := ⟨t, ht1⟩
  have e := congrArg (LocalIntegerSubring₄ v).subtype (Matrix.det_one_add_smul tR M)
  have e1 : (1 + tR • M).map (LocalIntegerSubring₄ v).subtype = 1 + z := by
    refine Matrix.ext fun a b => ?_
    have : (LocalIntegerSubring₄ v).subtype ((1 : Matrix (Fin n) (Fin n) (LocalIntegerSubring₄ v)) a b) = (1 : Matrix (Fin n) (Fin n) (Fv K v)) a b := by
      by_cases ab : a = b <;> simp [Matrix.one_apply, ab]
    rw [Matrix.map_apply, Matrix.add_apply, map_add, Matrix.add_apply, Matrix.smul_apply, this]
    congr 1
    change t * (t⁻¹ * z a b) = z a b
    field_simp
  have e2 : ((LocalIntegerSubring₄ v).subtype (M.trace)) * t = z.trace := by
    simp only [Matrix.trace, Matrix.diag, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by simp [M]; field_simp
  rw [RingHom.map_det, show ((LocalIntegerSubring₄ v).subtype).mapMatrix (1 + tR • M) = (1 + tR • M).map (LocalIntegerSubring₄ v).subtype from rfl, e1] at e
  obtain ⟨c, hc⟩ : ∃ c : LocalIntegerSubring₄ v, (1 + z).det = (LocalIntegerSubring₄ v).subtype (1 + M.trace * tR + c * tR ^ 2) := ⟨_, e⟩
  refine ⟨(c : Fv K v) * t ^ 2, ?_, ?_⟩
  · rw [hc, map_add, map_add, map_one, map_mul, map_mul, map_pow]
    change 1 + (LocalIntegerSubring₄ v).subtype M.trace * t + (c : Fv K v) * t ^ 2 = _
    rw [e2]
  · rw [norm_mul, norm_pow, ht, ← pow_mul, mul_comm m 2]
    exact mul_le_of_le_one_left (pow_pos (inv_pos.2 (residueCard_pos₃ v)) _).le (c.2 : ‖(c : Fv K v)‖ ≤ 1)
theorem ne_zero_and_norm_eq_one_of_norm_sub_one_lt_one {w : Fv K v} (h : ‖w - 1‖ < 1) : w ≠ 0 ∧ ‖w‖ = 1 := by
  have : ‖w‖ = 1 := by
    have e : w = 1 + (w - 1) := by ring
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simpa using h.ne')]
    simpa using h.le
  exact ⟨fun e => by simp [e] at this, this⟩
theorem tr_le (m : ℕ) (z : Matrix (Fin n) (Fin n) (Fv K v)) (h : ∀ a b, ‖z a b‖ ≤ (qv v)⁻¹ ^ m) :
    ‖z.trace‖ ≤ (qv v)⁻¹ ^ m :=
  nonarch_norm_sum_le_of_le _ _ (pow_pos (inv_pos.2 (residueCard_pos₃ v)) _).le fun a _ => h a a
end RankinSelbergTheory.LocalMatrixFourier
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.LocalMatrixFourier
open AutomorphicRepresentationsGL SymplecticTransfer RankinSelbergTheory.E5
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
open AdelicSymplecticBasics (Fv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K}
def un (t : Fv K v) : (Fv K v)ˣ := if h : 1 + t ≠ 0 then Units.mk0 _ h else 1
theorem inv_qv_pow_lt_one (v : Pl K) {m : ℕ} (hm : 1 ≤ m) : (qv v)⁻¹ ^ m < 1 :=
  pow_lt_one₀ (inv_nonneg.2 (residueCard_pos₃ v).le) (inv_residueCard_lt_one₂ v) (by omega)
theorem q0 (v : Pl K) (m : ℕ) : 0 ≤ (qv v)⁻¹ ^ m := (pow_pos (inv_pos.2 (residueCard_pos₃ v)) _).le
theorem inv_qv_pow_le_inv_qv_pow_of_le (v : Pl K) {a b : ℕ} (h : a ≤ b) : (qv v)⁻¹ ^ b ≤ (qv v)⁻¹ ^ a :=
  pow_le_pow_of_le_one (inv_nonneg.2 (residueCard_pos₃ v).le) (inv_residueCard_lt_one₂ v).le h
theorem coe_un_eq_one_add {t : Fv K v} (h : ‖t‖ < 1) : (un t : Fv K v) = 1 + t := by
  have : 1 + t ≠ 0 := (ne_zero_and_norm_eq_one_of_norm_sub_one_lt_one (w := 1 + t) (by simpa using h)).1
  simp [un, this]
theorem shift_det {m : ℕ} (hm : 1 ≤ m) (ω : (Fv K v)ˣ →* ℂˣ)
    (hω : ∀ u : (Fv K v)ˣ, ‖(u : Fv K v)‖ = 1 → ‖(u : Fv K v) - 1‖ ≤ (qv v)⁻¹ ^ (2 * m) → ω u = 1)
    {x z0 : LocalMatrix₄ K v n} (hx : IsCongruentOneMatrix v m x) (hz : ∀ a b, ‖z0 a b‖ ≤ (qv v)⁻¹ ^ m) :
    ω (dU (x + z0)) = ω (dU x) * ω (un (of z0).trace) := by
  let z : Matrix (Fin n) (Fin n) (Fv K v) := of x - 1
  have hz1 : ∀ a b, ‖z a b‖ ≤ (qv v)⁻¹ ^ m := hx
  have hz2 : ∀ a b, ‖(z + of z0) a b‖ ≤ (qv v)⁻¹ ^ m := fun a b => nonarch_norm_add_le_of_le (hz1 a b) (hz a b)
  obtain ⟨e2, b1, b2⟩ := exists_det_one_add_eq_one_add_trace_add m z hz1
  obtain ⟨e1, a1, a2⟩ := exists_det_one_add_eq_one_add_trace_add m (z + of z0) hz2
  have T := tr_le m z hz1
  have T0 := tr_le m (of z0) hz
  have lt := inv_qv_pow_lt_one v hm
  have le2 : (qv v)⁻¹ ^ (2 * m) ≤ (qv v)⁻¹ ^ m := inv_qv_pow_le_inv_qv_pow_of_le v (by omega)
  have eb : of x = 1 + z := by simp [z]
  have ea : of (x + z0) = 1 + (z + of z0) := by
    have e0 : of (x + z0) = of x + of z0 := rfl
    rw [e0, eb]; abel
  set T1 := z.trace
  set T2 := (of z0).trace
  have tr_add : (z + of z0).trace = T1 + T2 := Matrix.trace_add _ _
  have db : (of x).det = 1 + T1 + e2 := by rw [eb, b1]
  have da : (of (x + z0)).det = 1 + T1 + T2 + e1 := by rw [ea, a1, tr_add]; ring
  have nb : ‖(of x).det - 1‖ < 1 := by
    rw [db, show 1 + T1 + e2 - 1 = T1 + e2 by ring]
    exact (nonarch_norm_add_le_of_le T (a := T1) (b := e2) (b2.trans le2)).trans_lt lt
  have na : ‖(of (x + z0)).det - 1‖ < 1 := by
    rw [da, show 1 + T1 + T2 + e1 - 1 = T1 + T2 + e1 by ring]
    exact (nonarch_norm_add_le_of_le (nonarch_norm_add_le_of_le T T0) (a2.trans le2)).trans_lt lt
  obtain ⟨b0, bn⟩ := ne_zero_and_norm_eq_one_of_norm_sub_one_lt_one nb
  obtain ⟨a0, an⟩ := ne_zero_and_norm_eq_one_of_norm_sub_one_lt_one na
  have hnormTwoLtOne : ‖T2‖ < 1 := T0.trans_lt lt
  obtain ⟨c0, cn⟩ := ne_zero_and_norm_eq_one_of_norm_sub_one_lt_one (w := 1 + T2) (by simpa using hnormTwoLtOne)
  let w : (Fv K v)ˣ := dU (x + z0) * (dU x * un T2)⁻¹
  have dUx : (dU x : Fv K v) = (of x).det := by simp [dU, b0]
  have dUa : (dU (x + z0) : Fv K v) = (of (x + z0)).det := by simp [dU, a0]
  have hw : ω w = 1 := by
    have wv : (w : Fv K v) = (of (x + z0)).det / ((of x).det * (1 + T2)) := by
      simp only [w, Units.val_mul, Units.val_inv_eq_inv_val, dUx, dUa, coe_un_eq_one_add hnormTwoLtOne]; rfl
    have d0 : (of x).det * (1 + T2) ≠ 0 := mul_ne_zero b0 c0
    have nd : ‖(of x).det * (1 + T2)‖ = 1 := by rw [norm_mul, bn, cn, one_mul]
    have e : (w : Fv K v) - 1 = ((of (x + z0)).det - (of x).det * (1 + T2)) / ((of x).det * (1 + T2)) := by
      rw [wv, div_sub_one d0]
    have s : ‖(w : Fv K v) - 1‖ ≤ (qv v)⁻¹ ^ (2 * m) := by
      rw [e, norm_div, nd, div_one, da, db,
        show 1 + T1 + T2 + e1 - (1 + T1 + e2) * (1 + T2) = e1 - e2 - T1 * T2 - e2 * T2 by ring]
      have p1 : ‖T1 * T2‖ ≤ (qv v)⁻¹ ^ (2 * m) := by
        rw [norm_mul, two_mul, pow_add]; exact mul_le_mul T T0 (norm_nonneg _) (q0 v m)
      have p2 : ‖e2 * T2‖ ≤ (qv v)⁻¹ ^ (2 * m) := by
        rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hnormTwoLtOne.le).trans b2
      exact nonarch_norm_sub_le_of_le (nonarch_norm_sub_le_of_le (nonarch_norm_sub_le_of_le a2 b2) p1) p2
    exact hω w (ne_zero_and_norm_eq_one_of_norm_sub_one_lt_one (s.trans_lt (inv_qv_pow_lt_one v (by omega)))).2 s
  have : dU (x + z0) = w * (dU x * un T2) := (inv_mul_cancel_right _ _).symm
  rw [this, map_mul, hw, one_mul, map_mul]
def pr (x y : LocalMatrix₄ K v n) : Fv K v := ∑ a, ∑ b, x a b * y a b
theorem pr_add_left₂ (x z y : LocalMatrix₄ K v n) : pr (x + z) y = pr x y + pr z y := by
  simp [pr, add_mul, Finset.sum_add_distrib]
theorem isCongruentOneMatrix_add_iff {m : ℕ} {x z0 : LocalMatrix₄ K v n} (hz : ∀ a b, ‖z0 a b‖ ≤ (qv v)⁻¹ ^ m) :
    IsCongruentOneMatrix v m (x + z0) ↔ IsCongruentOneMatrix v m x := by
  refine ⟨fun h a b => ?_, fun h a b => ?_⟩
  · have := nonarch_norm_sub_le_of_le (h a b) (hz a b)
    rwa [show (x + z0) a b - (1 : Matrix (Fin n) (Fin n) (Fv K v)) a b - z0 a b = x a b - (1 : Matrix (Fin n) (Fin n) (Fv K v)) a b by
      simp only [Pi.add_apply]; ring] at this
  · have := nonarch_norm_add_le_of_le (h a b) (hz a b)
    rwa [show x a b - (1 : Matrix (Fin n) (Fin n) (Fv K v)) a b + z0 a b = (x + z0) a b - (1 : Matrix (Fin n) (Fin n) (Fv K v)) a b by
      simp only [Pi.add_apply]; ring] at this
theorem isAddHaarMeasure_localMatrixHaarMeasure (v : Pl K) (n : ℕ) : (localMatrixHaarMeasure v n).IsAddHaarMeasure := by
  haveI : BorelSpace (LocalMatrix₄ K v n) := ⟨rfl⟩
  have e : {x : LocalMatrix₄ K v n | ∀ a b, ‖x a b‖ ≤ 1} = Metric.closedBall 0 1 := by
    ext x
    simp only [Set.mem_setOf_eq, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  refine (normalizedAddHaar_spec (H := LocalMatrix₄ K v n) (B := {x | ∀ a b, ‖x a b‖ ≤ 1}) (K := Metric.closedBall 0 1)
    (isCompact_closedBall _ _) e.le ?_).1
  rw [e]
  exact ⟨0, mem_interior_iff_mem_nhds.2 (Metric.closedBall_mem_nhds _ one_pos)⟩
theorem hat_shift {m : ℕ} (hm : 1 ≤ m) (ω : (Fv K v)ˣ →* ℂˣ)
    (hω : ∀ u : (Fv K v)ˣ, ‖(u : Fv K v)‖ = 1 → ‖(u : Fv K v) - 1‖ ≤ (qv v)⁻¹ ^ (2 * m) → ω u = 1)
    {y : LocalMatrix₄ K v n} (hy : localMatrixFourierTransform v (DetCharCongruenceIndicator v ω m) y ≠ 0) {z0 : LocalMatrix₄ K v n} (hz : ∀ a b, ‖z0 a b‖ ≤ (qv v)⁻¹ ^ m) :
    (psi v (pr z0 y) : ℂ) = (ω (un (of z0).trace) : ℂ) := by
  haveI : BorelSpace (LocalMatrix₄ K v n) := ⟨rfl⟩
  haveI := isAddHaarMeasure_localMatrixHaarMeasure v n
  let F : LocalMatrix₄ K v n → ℂ := fun x => DetCharCongruenceIndicator v ω m x * (psi v (pr x y) : ℂ)
  let g : ℂ := ((ω (un (of z0).trace) : ℂˣ) : ℂ)⁻¹ * (psi v (pr z0 y) : ℂ)
  have sh : ∀ x, F (x + z0) = g * F x := fun x => by
    by_cases hx : IsCongruentOneMatrix v m x
    · have := shift_det hm ω hω hx hz
      simp only [F, g, DetCharCongruenceIndicator, if_pos hx, if_pos ((isCongruentOneMatrix_add_iff hz).2 hx), pr_add_left₂, this,
        AddChar.map_add_eq_mul, Circle.coe_mul, mul_inv, Units.val_mul, Units.val_inv_eq_inv_val]
      ring
    · simp [F, DetCharCongruenceIndicator, if_neg hx, if_neg (fun h => hx ((isCongruentOneMatrix_add_iff hz).1 h))]
  have I : ∫ x, F (x + z0) ∂localMatrixHaarMeasure v n = ∫ x, F x ∂localMatrixHaarMeasure v n := integral_add_right_eq_self F z0
  simp only [sh, integral_const_mul] at I
  have hy' : ∫ x, F x ∂localMatrixHaarMeasure v n ≠ 0 := hy
  have g1 : g = 1 := mul_right_cancel₀ hy' (by rw [I, one_mul])
  have c0 : ((ω (un (of z0).trace) : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  simp only [g] at g1
  field_simp at g1
  exact g1
end RankinSelbergTheory.LocalMatrixFourier
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.LocalMatrixFourier
open AutomorphicRepresentationsGL SymplecticTransfer RankinSelbergTheory.E5
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
open AdelicSymplecticBasics (Fv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K}
def sg (a b : Fin n) (t : Fv K v) : LocalMatrix₄ K v n := fun a' b' => if a' = a ∧ b' = b then t else 0
theorem norm_sg_apply_le (a b : Fin n) {t : Fv K v} {r : ℝ} (r0 : 0 ≤ r) (h : ‖t‖ ≤ r) (a' b') : ‖sg a b t a' b'‖ ≤ r := by
  unfold sg; split_ifs
  exacts [h, by simpa using r0]
theorem pr_sg_eq_mul_apply (a b : Fin n) (t : Fv K v) (y : LocalMatrix₄ K v n) : pr (sg a b t) y = t * y a b := by
  simp only [pr, sg, ite_mul, zero_mul]
  rw [Finset.sum_eq_single a (fun c _ e => Finset.sum_eq_zero fun d _ => by simp [e]) (by simp),
    Finset.sum_eq_single b (fun d _ e => by simp [e]) (by simp)]
  simp
theorem trace_sg_self (a : Fin n) (t : Fv K v) : (of (sg a a t)).trace = t := by
  simp only [Matrix.trace, Matrix.diag, of_apply, sg]
  rw [Finset.sum_eq_single a (fun c _ e => by simp [e]) (by simp)]
  simp
theorem tr_sg' {a b : Fin n} (h : a ≠ b) (t : Fv K v) : (of (sg a b t)).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag, of_apply, sg]
  exact Finset.sum_eq_zero fun c _ => by
    rw [if_neg]
    rintro ⟨rfl, e⟩; exact h e
theorem un_zero_eq_one : un (0 : Fv K v) = 1 := by simp [un]
end RankinSelbergTheory.LocalMatrixFourier
namespace RankinSelbergTheory.LocalMatrixFourier
open AutomorphicRepresentationsGL SymplecticTransfer RankinSelbergTheory.E5
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
open AdelicSymplecticBasics (Fv)
theorem deepCharacterFourierSupport_holds : DeepGodementJacquetFourierSupport := by
  intro K _ _ v n ω m hn hm cω h1 h2 y hy
  set N := localCharacterConductorExponent v ω with hN
  set d := additiveConductorExponent v with hd
  have q1 := one_lt_residueCard₇ v
  have qp := residueCard_pos₃ v
  have mem : ∀ u : (Fv K v)ˣ, ‖(u : Fv K v)‖ = 1 → ‖(u : Fv K v) - 1‖ ≤ (qv v)⁻¹ ^ N → ω u = 1 :=
    Nat.sInf_mem (s := {m : ℕ | ∀ u : (Fv K v)ˣ, ‖(u : Fv K v)‖ = 1 → ‖(u : Fv K v) - 1‖ ≤ (qv v)⁻¹ ^ m → ω u = 1})
      (by
        by_contra e
        rw [Set.not_nonempty_iff_eq_empty] at e
        have : N = 0 := by rw [hN, localCharacterConductorExponent, e, Nat.sInf_empty]
        omega)
  have notmem : ¬ ∀ u : (Fv K v)ˣ, ‖(u : Fv K v)‖ = 1 → ‖(u : Fv K v) - 1‖ ≤ (qv v)⁻¹ ^ (N - 1) → ω u = 1 :=
    Nat.notMem_of_lt_sInf (s := {m : ℕ | ∀ u : (Fv K v)ˣ, ‖(u : Fv K v)‖ = 1 → ‖(u : Fv K v) - 1‖ ≤ (qv v)⁻¹ ^ m → ω u = 1})
      (show N - 1 < N by omega)
  have h2m : ∀ u : (Fv K v)ˣ, ‖(u : Fv K v)‖ = 1 → ‖(u : Fv K v) - 1‖ ≤ (qv v)⁻¹ ^ (2 * m) → ω u = 1 :=
    fun u a b => mem u a (b.trans (inv_qv_pow_le_inv_qv_pow_of_le v h2))
  have S := fun (z0 : LocalMatrix₄ K v n) (hz : ∀ a b, ‖z0 a b‖ ≤ (qv v)⁻¹ ^ m) => hat_shift hm ω h2m hy hz
  have diag : ∀ a (t : Fv K v), ‖t‖ ≤ (qv v)⁻¹ ^ m → (psi v (t * y a a) : ℂ) = (ω (un t) : ℂ) := fun a t ht => by
    have := S (sg a a t) (norm_sg_apply_le a a (q0 v m) ht)
    rwa [pr_sg_eq_mul_apply, trace_sg_self] at this
  have off : ∀ a b, a ≠ b → ∀ t : Fv K v, ‖t‖ ≤ (qv v)⁻¹ ^ m → psi v (t * y a b) = 1 := fun a b e t ht => by
    have := S (sg a b t) (norm_sg_apply_le a b (q0 v m) ht)
    rw [pr_sg_eq_mul_apply, tr_sg' e, un_zero_eq_one, map_one] at this
    exact Circle.ext (by simpa using this)
  let a0 : Fin n := ⟨0, hn⟩
  set c := y a0 a0 with hc
  have c_lo : qv v ^ (d + N) ≤ ‖c‖ := by
    by_contra! l
    refine notmem fun u a b => ?_
    have hb : ‖(u : Fv K v) - 1‖ ≤ (qv v)⁻¹ ^ m := b.trans (inv_qv_pow_le_inv_qv_pow_of_le v (by omega))
    have eu : un ((u : Fv K v) - 1) = u := by
      refine Units.ext ?_
      rw [coe_un_eq_one_add (hb.trans_lt (inv_qv_pow_lt_one v hm))]; ring
    have := diag a0 _ hb
    rw [eu] at this
    have e1 : psi v (((u : Fv K v) - 1) * c) = 1 := by
      by_contra k
      have := lo_le (m := ((N - 1 : ℕ) : ℤ)) (by rw [← inv_residueCard_pow_eq_zpow]; exact b) k
      have e : d + ((N - 1 : ℕ) : ℤ) + 1 = d + N := by omega
      rw [e] at this
      linarith
    rw [← hc, e1] at this
    exact Units.ext (by simpa using this.symm)
  have c_hi : ‖c‖ ≤ qv v ^ (d + N) := up_le c N fun t ht => by
    rw [← inv_residueCard_pow_eq_zpow] at ht
    have t1 : ‖t‖ < 1 := ht.trans_lt (inv_qv_pow_lt_one v (by omega))
    have hm' : ‖t‖ ≤ (qv v)⁻¹ ^ m := ht.trans (inv_qv_pow_le_inv_qv_pow_of_le v (by omega))
    have := diag a0 t hm'
    have w : ω (un t) = 1 := mem _ (by rw [coe_un_eq_one_add t1]; exact (ne_zero_and_norm_eq_one_of_norm_sub_one_lt_one (w := 1 + t) (by simpa using t1)).2) (by
      rw [coe_un_eq_one_add t1]; simpa using ht)
    rw [w] at this
    exact Circle.ext (by simpa using this)
  have c_eq : ‖c‖ = qv v ^ (d + N) := le_antisymm c_hi c_lo
  have c0 : c ≠ 0 := fun e => by
    rw [e, norm_zero] at c_eq
    exact (zpow_pos qp _).ne c_eq
  have close : ∀ a b, ‖y a b - (if a = b then c else 0)‖ ≤ qv v ^ (d + m) := fun a b => by
    split_ifs with e
    · subst e
      refine up_le _ m fun t ht => ?_
      rw [← inv_residueCard_pow_eq_zpow] at ht
      have e1 := diag a t ht
      have e2 := diag a0 t ht
      rw [mul_sub, AddChar.map_sub_eq_div]
      have : psi v (t * y a a) = psi v (t * c) := Circle.ext (e1.trans e2.symm)
      rw [this, div_self']
    · rw [sub_zero]
      exact up_le _ m fun t ht => off a b e t (by rw [inv_residueCard_pow_eq_zpow]; exact ht)
  let z : Matrix (Fin n) (Fin n) (Fv K v) := fun a b => c⁻¹ * (y a b - if a = b then c else 0)
  have hz : ∀ a b, ‖z a b‖ ≤ (qv v)⁻¹ ^ 1 := fun a b => by
    simp only [z]
    rw [norm_mul, norm_inv, c_eq, inv_mul_le_iff₀ (zpow_pos qp _)]
    refine (close a b).trans ?_
    rw [inv_residueCard_pow_eq_zpow, ← zpow_add₀ (residueCard_ne_zero₄ v)]
    exact zpow_le_zpow_right₀ q1.le (by push_cast; omega)
  have ey : of y = c • (1 + z) := Matrix.ext fun a b => by
    have ez : z a b = c⁻¹ * (y a b - if a = b then c else 0) := rfl
    change y a b = c * ((1 : Matrix (Fin n) (Fin n) (Fv K v)) a b + z a b)
    rw [ez, Matrix.one_apply]
    by_cases e : a = b
    · rw [if_pos e, if_pos e, mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ c0, one_mul]; ring
    · rw [if_neg e, if_neg e, zero_add, sub_zero, ← mul_assoc, mul_inv_cancel₀ c0, one_mul]
  obtain ⟨e, e1, e2⟩ := exists_det_one_add_eq_one_add_trace_add 1 z hz
  have T := tr_le 1 z hz
  have nd : ‖(1 + z).det - 1‖ < 1 := by
    rw [e1, show 1 + z.trace + e - 1 = z.trace + e by ring]
    exact (nonarch_norm_add_le_of_le T (e2.trans (inv_qv_pow_le_inv_qv_pow_of_le v (by omega)))).trans_lt (inv_qv_pow_lt_one v le_rfl)
  obtain ⟨d0, dn⟩ := ne_zero_and_norm_eq_one_of_norm_sub_one_lt_one nd
  rw [ey, Matrix.det_smul, Fintype.card_fin]
  refine ⟨mul_ne_zero (pow_ne_zero _ c0) d0, ?_⟩
  rw [norm_mul, dn, mul_one, norm_pow, c_eq, ← zpow_natCast, ← _root_.zpow_mul]
  congr 1
  ring
end RankinSelbergTheory.LocalMatrixFourier
end
end
section
open Matrix MeasureTheory Complex
open scoped Real NNReal ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GodementJacquetTestFunction₂
open LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.Z
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (trI)
open AutomorphicRepresentationsGL
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
abbrev InfinitePlaceMatrixSpace (K : Type) [Field K] [NumberField K] (n : ℕ) := WW (AutomorphicRepresentationsGL.RP K) (CP K) n
def VectorMatrixEquiv : ArchimedeanRowVector K (Fin n × Fin n) ≃ₗ[ℝ] InfinitePlaceMatrixSpace K n where
  toFun x := (fun w a b => (x (a, b)).1 w, fun w a b => (x (a, b)).2 w)
  invFun p := fun ab => (fun w => p.1 w ab.1 ab.2, fun w => p.2 w ab.1 ab.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
def T : ArchimedeanRowVector K (Fin n × Fin n) ≃L[ℝ] InfinitePlaceMatrixSpace K n := VectorMatrixEquiv.toContinuousLinearEquiv
theorem T_ap (x : ArchimedeanRowVector K (Fin n × Fin n)) : T x = (fun w a b => (x (a, b)).1 w, fun w a b => (x (a, b)).2 w) := rfl
theorem T_symm_ap (p : InfinitePlaceMatrixSpace K n) (ab : Fin n × Fin n) : T.symm p ab = (fun w => p.1 w ab.1 ab.2, fun w => p.2 w ab.1 ab.2) := rfl
theorem aP_eq_AA (P : AutomorphicRepresentationsGL.RP K → PP Unit n) (Q : CP K → PP Bool n) (x) : E5.aP P Q x = AA P Q (T x) := rfl
theorem exists_schwartzMap_eq_aP (P : AutomorphicRepresentationsGL.RP K → PP Unit n) (Q : CP K → PP Bool n) : ∃ s : SchwartzMap (ArchimedeanRowVector K (Fin n × Fin n)) ℂ, ⇑s = E5.aP P Q := by
  obtain ⟨s, hs⟩ := exists_schwartzMap_eq_AA P Q
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ T s, funext fun x => ?_⟩
  rw [aP_eq_AA, ← hs]; rfl
instance wB {R C : Type} [Fintype R] [Fintype C] : BorelSpace (WW R C n) := Prod.borelSpace
instance mtR : (volume : Measure (Mt ℝ n)).IsAddHaarMeasure := by
  have : (volume : Measure (Fin n → ℝ)).IsAddHaarMeasure := by rw [volume_pi]; exact Measure.pi.isAddHaarMeasure _
  rw [volume_pi]; exact Measure.pi.isAddHaarMeasure _
instance mtC : (volume : Measure (Mt ℂ n)).IsAddHaarMeasure := by
  have : (volume : Measure (Fin n → ℂ)).IsAddHaarMeasure := by rw [volume_pi]; exact Measure.pi.isAddHaarMeasure _
  rw [volume_pi]; exact Measure.pi.isAddHaarMeasure _
instance prR {R : Type} [Fintype R] : (Measure.pi fun _ : R => (volume : Measure (Mt ℝ n))).IsAddHaarMeasure :=
  Measure.pi.isAddHaarMeasure _
instance prC {R : Type} [Fintype R] : (Measure.pi fun _ : R => (volume : Measure (Mt ℂ n))).IsAddHaarMeasure :=
  Measure.pi.isAddHaarMeasure _
variable (K n) in
def mW : Measure (InfinitePlaceMatrixSpace K n) := (Measure.pi fun _ => volume).prod (Measure.pi fun _ => volume)
instance : (mW K n).IsAddHaarMeasure := by
  have : (Measure.pi fun _ : AutomorphicRepresentationsGL.RP K => (volume : Measure (Mt ℝ n))).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have : (Measure.pi fun _ : CP K => (volume : Measure (Mt ℂ n))).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have : MeasurableAdd (AutomorphicRepresentationsGL.RP K → Mt ℝ n) := inferInstance
  have : MeasurableAdd (CP K → Mt ℂ n) := inferInstance
  have : SigmaFinite (Measure.pi fun _ : AutomorphicRepresentationsGL.RP K => (volume : Measure (Mt ℝ n))) := inferInstance
  have : SigmaFinite (Measure.pi fun _ : CP K => (volume : Measure (Mt ℂ n))) := inferInstance
  unfold mW; exact Measure.prod.instIsAddHaarMeasure _ _
theorem int_T : ∃ c : ℝ, 0 < c ∧ ∀ f : InfinitePlaceMatrixSpace K n → ℂ, ∫ x, f (T x) ∂μI K (Fin n × Fin n) = c * ∫ p, f p ∂mW K n := by
  have : ((μI K (Fin n × Fin n)).map (T (K := K) (n := n))).IsAddHaarMeasure :=
    (T (K := K) (n := n)).isAddHaarMeasure_map _
  have e := Measure.isAddLeftInvariant_eq_smul ((μI K (Fin n × Fin n)).map (T (K := K) (n := n))) (mW K n)
  refine ⟨Measure.addHaarScalarFactor ((μI K (Fin n × Fin n)).map (T (K := K) (n := n))) (mW K n),
    by exact_mod_cast Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _, fun f => ?_⟩
  have h : ∫ x, f (T x) ∂μI K (Fin n × Fin n) = ∫ y, f y ∂(μI K (Fin n × Fin n)).map (T (K := K) (n := n)) :=
    ((T (K := K) (n := n)).toHomeomorph.measurableEmbedding.integral_map f).symm
  rw [h]
  conv_lhs => rw [e]
  rw [integral_smul_nnreal_measure]; simp [NNReal.smul_def]
end RankinSelbergTheory.GodementJacquetTestFunction₂
end
end
section
open Matrix MeasureTheory Complex
open scoped Real NNReal ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GodementJacquetTestFunction₂
open LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.Z
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (trI)
open AutomorphicRepresentationsGL
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def y1 (y : ArchimedeanRowVector K (Fin n × Fin n)) (w : AutomorphicRepresentationsGL.RP K) : Mt ℝ n := fun a b => (y (a.rev, b.rev)).1 w
def y2 (y : ArchimedeanRowVector K (Fin n × Fin n)) (w : CP K) : Mt ℂ n := fun a b => (y (a.rev, b.rev)).2 w
theorem tr_eq (p : InfinitePlaceMatrixSpace K n) (y : ArchimedeanRowVector K (Fin n × Fin n)) : trI (T.symm p ⬝ᵥ y) =
    ∑ w, E1.br (p.1 w) ((dk ℝ : ℝ) • y1 y w) + ∑ w, E1.br (p.2 w) ((dk ℂ : ℝ) • y2 y w) := by
  simp only [trI, dotProduct, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply,
    T_symm_ap]
  congr 1
  · refine Finset.sum_congr rfl fun w _ => ?_
    simp [E1.br, y1, dk]
  · refine Finset.sum_congr rfl fun w _ => ?_
    simp only [E1.br, y2, dk, Complex.finrank_real_complex, Pi.smul_apply, Fin.rev_rev, RCLike.re_to_complex, Complex.re_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun ab _ => ?_
    simp [Complex.mul_re]; ring
theorem circleExp_trI_eq_prod_ep_mul_prod_ep (p : InfinitePlaceMatrixSpace K n) (y : ArchimedeanRowVector K (Fin n × Fin n)) : (Circle.exp (2 * π * trI (T.symm p ⬝ᵥ y)) : ℂ) =
    (∏ w, E1.ep (p.1 w) ((dk ℝ : ℝ) • y1 y w)) * ∏ w, E1.ep (p.2 w) ((dk ℂ : ℝ) • y2 y w) := by
  rw [Circle.coe_exp, tr_eq]
  simp only [E1.ep, ← Complex.exp_sum, ← Complex.exp_add, ← Finset.mul_sum]
  congr 1; push_cast; ring
theorem exists_FI_aP_eq_mul_prod_hat (P : AutomorphicRepresentationsGL.RP K → PP Unit n) (Q : CP K → PP Bool n) : ∃ c : ℂ, c ≠ 0 ∧ ∀ y, ArchimedeanFourierTransform₂ (E5.aP P Q) y =
    c * ((∏ w, E1.hat volume (E1.PolynomialGaussian τR (P w)) (y1 y w)) * ∏ w, E1.hat volume (E1.PolynomialGaussian τC (Q w)) (y2 y w)) := by
  obtain ⟨c, c0, h⟩ := int_T (K := K) (n := n)
  refine ⟨c, ofReal_ne_zero.2 c0.ne', fun y => ?_⟩
  let G1 : AutomorphicRepresentationsGL.RP K → Mt ℝ n → ℂ := fun w x => E1.PolynomialGaussian τR (P w) x * E1.ep x ((dk ℝ : ℝ) • y1 y w)
  let G2 : CP K → Mt ℂ n → ℂ := fun w x => E1.PolynomialGaussian τC (Q w) x * E1.ep x ((dk ℂ : ℝ) • y2 y w)
  let F : InfinitePlaceMatrixSpace K n → ℂ := fun p => (∏ w, G1 w (p.1 w)) * ∏ w, G2 w (p.2 w)
  have e : ∀ x, E5.aP P Q x * Circle.exp (2 * π * trI (x ⬝ᵥ y)) = F (T x) := fun x => by
    have := circleExp_trI_eq_prod_ep_mul_prod_ep (T x) y
    rw [T.symm_apply_apply] at this
    rw [this, aP_eq_AA]
    simp only [F, G1, G2, Finset.prod_mul_distrib, AA]
    ring
  rw [ArchimedeanFourierTransform₂]
  simp_rw [e]
  have s1 : SigmaFinite (Measure.pi fun _ : AutomorphicRepresentationsGL.RP K => (volume : Measure (Mt ℝ n))) := inferInstance
  have s2 : SigmaFinite (Measure.pi fun _ : CP K => (volume : Measure (Mt ℂ n))) := inferInstance
  rw [h F, mW]
  congr 1
  refine (integral_prod_mul (fun x : AutomorphicRepresentationsGL.RP K → Mt ℝ n => ∏ w, G1 w (x w)) (fun z : CP K → Mt ℂ n => ∏ w, G2 w (z w))).trans ?_
  rw [integral_fintype_prod_eq_prod, integral_fintype_prod_eq_prod]
  rfl
end RankinSelbergTheory.GodementJacquetTestFunction₂
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GodementJacquetArchimedean
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification WhittakerModels E5
open LocalHarmonicAnalysis.Lr.Z (Mt PP τR τC un measurable_un)
open RankinSelbergTheory.E1 (zk hat PolynomialGaussian GodementJacquetEntireKernel)
section abs
variable {ι X G0 H : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace X] {m : Measure X} [SigmaFinite m] [Group G0] [Group H]
  [MeasurableSpace G0]
def sp (i : ι) (p : ({j // j ≠ i} → X) × X) (j : ι) : X := if h : j = i then p.2 else p.1 ⟨j, h⟩
theorem measurePreserving_sp (i : ι) : MeasurePreserving (sp i) ((Measure.pi fun _ => m).prod m) (Measure.pi fun _ : ι => m) := by
  have ms : Measurable (sp (X := X) i) := Measurable.of_eval fun j => by unfold sp; split_ifs <;> fun_prop
  refine ⟨ms, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply ms (MeasurableSet.univ_pi hs), show sp i ⁻¹' univ.pi s = (univ.pi fun j : {j // j ≠ i} => s j) ×ˢ s i from
    Set.ext fun p => ⟨fun h => ⟨fun j _ => by simpa [sp, j.2] using h j trivial, by simpa [sp] using h i trivial⟩,
      fun h j _ => by unfold sp; split_ifs with e; exacts [e ▸ h.2, h.1 ⟨j, e⟩ trivial]⟩,
    Measure.prod_prod, Measure.pi_pi, Fintype.prod_eq_mul_prod_subtype_ne _ i, mul_comm]
variable (E : (ι → G0) →* H) {φ : H → ℂ} {C : ℝ} (hC : ∀ g, ‖φ g‖ ≤ C) (mφ : ∀ h, Measurable fun y => φ (h * E y))
include hC mφ
theorem pi_int {k : ι → X → ℂ} {q : ι → X → G0} (hk : ∀ i, Integrable (k i) m) (hq : ∀ i, Measurable (q i)) (h) :
    Integrable (fun x : ι → X => (∏ i, k i (x i)) * φ (h * E fun i => q i (x i))) (Measure.pi fun _ => m) :=
  (Integrable.fintype_prod hk).mul_bdd ((mφ h).comp (Measurable.of_eval fun i =>
    (hq i).comp (measurable_pi_apply i))).aestronglyMeasurable (.of_forall fun _ => hC _)
theorem pi_split {k : ι → X → ℂ} {q : ι → X → G0} (hk : ∀ i, Integrable (k i) m) (hq : ∀ i, Measurable (q i)) (h) (i : ι) :
    ∫ x : ι → X, (∏ i, k i (x i)) * φ (h * E fun i => q i (x i)) ∂(Measure.pi fun _ => m) =
      ∫ y : {j // j ≠ i} → X, (∏ j, k j.1 (y j)) * ∫ t, k i t * φ (h * E (fun j => if e : j = i then 1 else q j (y ⟨j, e⟩)) *
        E (Pi.mulSingle i (q i t))) ∂m ∂(Measure.pi fun _ => m) := by
  have a := pi_int E hC mφ hk hq h
  have b := (measurePreserving_sp (m := m) i).integrable_comp_of_integrable a
  rw [← (measurePreserving_sp (m := m) i).map_eq] at a ⊢
  rw [integral_map (measurePreserving_sp (m := m) i).aemeasurable a.1, integral_prod (fun x => (∏ j, k j (sp i x j)) * φ (h * E fun j => q j (sp i x j))) b]
  refine integral_congr_ae (.of_forall fun y => ?_)
  beta_reduce
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  beta_reduce
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, mul_assoc h, ← map_mul, mul_comm (k i _), mul_assoc]
  congr 2
  · exact funext fun j => by simp [sp, j.2]
  · simp [sp]
  · congr 3; funext j
    by_cases e : j = i
    · subst e; simp [sp]
    · simp [sp, e]
theorem pi_swap {k k' : ι → X → ℂ} {q q' : ι → X → G0} (hk : ∀ i, Integrable (k i) m) (hq : ∀ i, Measurable (q i))
    (hk' : ∀ i, Integrable (k' i) m) (hq' : ∀ i, Measurable (q' i))
    (L : ∀ i h, ∫ t, k i t * φ (h * E (Pi.mulSingle i (q i t))) ∂m = ∫ t, k' i t * φ (h * E (Pi.mulSingle i (q' i t))) ∂m) (h) :
    ∫ x : ι → X, (∏ i, k i (x i)) * φ (h * E fun i => q i (x i)) ∂(Measure.pi fun _ => m) =
      ∫ x : ι → X, (∏ i, k' i (x i)) * φ (h * E fun i => q' i (x i)) ∂(Measure.pi fun _ => m) := by
  suffices ∀ S : Finset ι, ∫ x : ι → X, (∏ i, k i (x i)) * φ (h * E fun i => q i (x i)) ∂(Measure.pi fun _ => m) =
      ∫ x : ι → X, (∏ i, (if i ∈ S then k' i else k i) (x i)) * φ (h * E fun i => (if i ∈ S then q' i else q i) (x i))
        ∂(Measure.pi fun _ => m) by simpa using this Finset.univ
  have a : ∀ (S : Finset ι) i, Integrable (if i ∈ S then k' i else k i) m := fun S i => by split_ifs; exacts [hk' i, hk i]
  have b : ∀ (S : Finset ι) i, Measurable (if i ∈ S then q' i else q i) := fun S i => by split_ifs; exacts [hq' i, hq i]
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [ih, pi_split E hC mφ (a S) (b S) h i, pi_split E hC mφ (a _) (b _) h i]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [if_neg hi, Finset.mem_insert, true_or, if_true, L]
    congr 1
    · exact Finset.prod_congr rfl fun j _ => by simp [j.2]
    · congr 1; funext t; congr 5; funext j; split_ifs <;> simp_all
end abs
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {π : Cusp K (Fin n)}
open scoped LocalHarmonicAnalysis.Lr
def LocalKernelIdentities (π : Cusp K (Fin n)) {𝕜 : Type} [RCLike 𝕜] (μ : Measure (Mt 𝕜 n)) (j0 : GL (Fin n) 𝕜 →* ArchimedeanGL₃ K n) (Φ : Mt 𝕜 n → ℂ)
    (Γ Γ' : ℂ → ℂ) (σ : ℝ) (a : ℂ → Mt 𝕜 n → ℂ) : Prop := (∀ x, Differentiable ℂ fun s => a s x) ∧ (∀ s, Integrable (a s) μ) ∧
  (∀ s₀ : ℂ, ∃ b : Mt 𝕜 n → ℝ, Integrable b μ ∧ ∀ᶠ s in 𝓝 s₀, ∀ x, ‖a s x‖ ≤ b x) ∧
  (∀ s : ℂ, σ < s.re → Integrable (zk Φ s) μ ∧ ∀ φ ∈ π.1, ∀ C : ℝ, (∀ g, ‖φ g‖ ≤ C) → ∀ h,
    ∫ x, zk Φ s x * φ (h * (j0 (un x), 1)) ∂μ = ∫ x, Γ s * a s x * φ (h * (j0 (un x), 1)) ∂μ) ∧
  ∀ s : ℂ, s.re < -σ → Integrable (zk (hat μ Φ) (1 - s)) μ ∧ ∀ φ ∈ π.1, ∀ C : ℝ, (∀ g, ‖φ g‖ ≤ C) → ∀ h,
    ∫ x, zk (hat μ Φ) (1 - s) x * φ (h * (j0 (starGL (un x)), 1)) ∂μ = ∫ x, Γ' s * a s x * φ (h * (j0 (un x), 1)) ∂μ
theorem measurable_starGL_un {𝕜 : Type} [RCLike 𝕜] : Measurable fun x : Mt 𝕜 n => (starGL (un x) : LocalHarmonicAnalysis.Lr.G 𝕜 n) :=
  starGL_cont.measurable.comp measurable_un
theorem exists_localKernelIdentities {𝕜 : Type} [RCLike 𝕜] {j0 : GL (Fin n) 𝕜 →* ArchimedeanGL₃ K n} {p : ArchimedeanGL₃ K n →* GL (Fin n) 𝕜} (pl : InfinitePlaceEmbedding₂ j0 p)
    (hu : π.Unitary) {χ : Fin n → 𝕜 → ℂ} (qc : ∀ i, LocalHarmonicAnalysis.Lr.IsQuasiCharacter₂ (χ i))
    (hI : ∃ M ≤ Submodule.span ℂ (principalSeriesKFinite χ), IsGK M ∧ Maps ((MonoidHom.inl _ _).comp j0) M π.1)
    {μ : Measure (Mt 𝕜 n)} [SFinite μ] {Φ Γ Γ' σ} (g : GJs σ μ χ Φ Γ Γ') : ∃ a, LocalKernelIdentities π μ j0 Φ Γ Γ' σ a := by
  obtain ⟨m, κ, l, a, b, c, d, e⟩ := g
  have i : ∀ s, Integrable (fun x => ∑ j, l j s * κ j x) μ := fun s => integrable_finsetSum _ fun j _ => (a j).const_mul _
  have r : ∀ (z s : ℂ) F, LocalHarmonicAnalysis.Lr.Coef χ F → z * ∑ j, l j s * ∫ x, κ j x * F (un x) ∂μ =
      ∫ x, z * (∑ j, l j s * κ j x) * F (un x) ∂μ := fun z s F hF => by
    simp only [mul_assoc z, integral_const_mul, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum _ fun j _ => ((e F hF).1 j).const_mul _]
    simp only [integral_const_mul]
  refine ⟨fun s x => ∑ j, l j s * κ j x, fun x => Differentiable.fun_sum fun j _ => (b j).mul_const _, i, fun s₀ =>
    ⟨fun x => ∑ j, (‖l j s₀‖ + 1) * ‖κ j x‖, integrable_finsetSum _ fun j _ => (a j).norm.const_mul _, ?_⟩,
    fun s hs => ⟨c s hs, fun φ hφ C hC h => link pl hu qc hI (c s hs) ((i s).const_mul _) measurable_un measurable_un
      (fun F hF => ((e F hF).2.1 s hs).trans (r _ s F hF)) hφ hC h⟩,
    fun s hs => ⟨d s hs, fun φ hφ C hC h => link pl hu qc hI (d s hs) ((i s).const_mul _) measurable_starGL_un measurable_un
      (fun F hF => ((e F hF).2.2 s hs).trans (r _ s F hF)) hφ hC h⟩⟩
  filter_upwards [eventually_all.2 fun j => (b j).continuous.norm.continuousAt.eventually (gt_mem_nhds (lt_add_one ‖l j s₀‖))]
    with s hs x
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hs j).le (norm_nonneg _))
def RealPlacesEmbedding : (AutomorphicRepresentationsGL.RP K → GL (Fin n) ℝ) →* G K n := (MonoidHom.inl _ _).comp (MonoidHom.inl _ _)
def ComplexPlacesInclusion : (CP K → GL (Fin n) ℂ) →* G K n := (MonoidHom.inl _ _).comp (MonoidHom.inr _ _)
theorem two {φ : G K n → ℂ} (c : Continuous φ) {C} (hC : ∀ g, ‖φ g‖ ≤ C) {k k' : AutomorphicRepresentationsGL.RP K → Mt ℝ n → ℂ}
    {q q' : AutomorphicRepresentationsGL.RP K → Mt ℝ n → LocalHarmonicAnalysis.Lr.G ℝ n} {r r' : CP K → Mt ℂ n → ℂ} {t t' : CP K → Mt ℂ n → LocalHarmonicAnalysis.Lr.G ℂ n}
    (hk : ∀ i, Integrable (k i)) (hq : ∀ i, Measurable (q i)) (hk' : ∀ i, Integrable (k' i)) (hq' : ∀ i, Measurable (q' i))
    (hr : ∀ i, Integrable (r i)) (ht : ∀ i, Measurable (t i)) (hr' : ∀ i, Integrable (r' i)) (ht' : ∀ i, Measurable (t' i))
    (L : ∀ i h, ∫ x, k i x * φ (h * RealPlacesEmbedding (Pi.mulSingle i (q i x))) = ∫ x, k' i x * φ (h * RealPlacesEmbedding (Pi.mulSingle i (q' i x))))
    (L' : ∀ i h, ∫ x, r i x * φ (h * ComplexPlacesInclusion (Pi.mulSingle i (t i x))) = ∫ x, r' i x * φ (h * ComplexPlacesInclusion (Pi.mulSingle i (t' i x)))) (y) :
    ∫ x : ArchimedeanMatrixSpace K n, (∏ w, k w (x.1 w)) * (∏ w, r w (x.2 w)) * φ ((fun w => q w (x.1 w), fun w => t w (x.2 w)), y) ∂E5.μI =
      ∫ x : ArchimedeanMatrixSpace K n, (∏ w, k' w (x.1 w)) * (∏ w, r' w (x.2 w)) * φ ((fun w => q' w (x.1 w), fun w => t' w (x.2 w)), y) ∂E5.μI := by
  have mR : ∀ h, Measurable fun z => φ (h * RealPlacesEmbedding z) := fun h => (c.comp (continuous_const.mul
    ((continuous_id.prodMk continuous_const).prodMk continuous_const))).measurable
  have mC : ∀ h, Measurable fun z => φ (h * ComplexPlacesInclusion z) := fun h => (c.comp (continuous_const.mul
    ((continuous_const.prodMk continuous_id).prodMk continuous_const))).measurable
  have I : ∀ {k : AutomorphicRepresentationsGL.RP K → Mt ℝ n → ℂ} {q : AutomorphicRepresentationsGL.RP K → Mt ℝ n → LocalHarmonicAnalysis.Lr.G ℝ n} {r : CP K → Mt ℂ n → ℂ}
      {t : CP K → Mt ℂ n → LocalHarmonicAnalysis.Lr.G ℂ n}, (∀ i, Integrable (k i)) → (∀ i, Measurable (q i)) → (∀ i, Integrable (r i)) →
      (∀ i, Measurable (t i)) → Integrable (fun x : ArchimedeanMatrixSpace K n => (∏ w, k w (x.1 w)) * (∏ w, r w (x.2 w)) *
        φ ((fun w => q w (x.1 w), fun w => t w (x.2 w)), y)) ((Measure.pi fun _ => volume).prod (Measure.pi fun _ => volume)) :=
    fun a b d e => ((Integrable.fintype_prod a).mul_prod (Integrable.fintype_prod d)).mul_bdd
      (Measurable.comp (g := fun z : (AutomorphicRepresentationsGL.RP K → LocalHarmonicAnalysis.Lr.G ℝ n) × (CP K → LocalHarmonicAnalysis.Lr.G ℂ n) => φ (z, y))
        (@Continuous.measurable _ _ _ Prod.instMeasurableSpace _ _ _ _ _ (c.comp (Continuous.prodMk_left y))) ((Measurable.of_eval fun i => (b i).comp
        (measurable_pi_apply i)).prodMap (Measurable.of_eval fun i => (e i).comp (measurable_pi_apply i)))).aestronglyMeasurable
      (.of_forall fun _ => hC _)
  have : SigmaFinite (volume : Measure (Mt ℝ n)) := inferInstance
  have : SigmaFinite (volume : Measure (Mt ℂ n)) := inferInstance
  have : SigmaFinite (Measure.pi fun _ : AutomorphicRepresentationsGL.RP K => (volume : Measure (Mt ℝ n))) := Measure.pi.sigmaFinite _
  have : SigmaFinite (Measure.pi fun _ : CP K => (volume : Measure (Mt ℂ n))) := Measure.pi.sigmaFinite _
  unfold E5.μI
  refine (integral_prod_symm _ (I hk hq hr ht)).trans (.trans ?_ (integral_prod _ (I hk' hq' hr' ht')).symm)
  refine .trans (.trans ?_ ((integral_prod_symm _ (I hk' hq' hr ht)).symm.trans (integral_prod _ (I hk' hq' hr ht)))) ?_
  · refine integral_congr_ae (.of_forall fun z => ?_)
    have := pi_swap RealPlacesEmbedding hC mR hk hq hk' hq' L ((1, fun w => t w (z w)), y)
    simp only [RealPlacesEmbedding, MonoidHom.comp_apply, MonoidHom.inl_apply, Prod.mk_mul_mk, one_mul, mul_one] at this
    simp only [mul_comm _ (∏ w, r w (z w)), mul_assoc, integral_const_mul, this]
  · refine integral_congr_ae (.of_forall fun z => ?_)
    have := pi_swap ComplexPlacesInclusion hC mC hr ht hr' ht' L' ((fun w => q' w (z w), 1), y)
    simp only [ComplexPlacesInclusion, MonoidHom.comp_apply, MonoidHom.inl_apply, MonoidHom.inr_apply, Prod.mk_mul_mk, one_mul, mul_one] at this
    simp only [mul_assoc, integral_const_mul, this]
theorem archRep : ArchRep := by
  intro K _ _ n π e u l z hn hu hI
  choose εR σR ε1 gR using fun w => godementJacquet_real (volume : Measure (Mt ℝ n)) (e w) (u w)
  choose εC σC ε2 gC using fun w => godementJacquet_complex (volume : Measure (Mt ℂ n)) (l w) (z w)
  obtain ⟨σ1, s1⟩ := (finite_range σR).bddAbove
  obtain ⟨σ2, s2⟩ := (finite_range σC).bddAbove
  refine ⟨(∏ w, εR w) * ∏ w, εC w, max σ1 σ2, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun w _ => ε1 w)
    (Finset.prod_ne_zero_iff.2 fun w _ => ε2 w), fun P Q => ?_⟩
  choose aR a1 a2 a3 a4 a5 using fun w => exists_localKernelIdentities (plR w) hu (fun i => LocalHarmonicAnalysis.Lr.C.qcR _ _) (hI.1 w) (gR w (P w))
  choose aC b1 b2 b3 b4 b5 using fun w => exists_localKernelIdentities (plC w) hu (fun i => LocalHarmonicAnalysis.Lr.C.qcC _ _) (hI.2 w) (gC w (Q w))
  have t1 : ∀ w, σR w ≤ max σ1 σ2 := fun w => (s1 ⟨w, rfl⟩).trans (le_max_left _ _)
  have t2 : ∀ w, σC w ≤ max σ1 σ2 := fun w => (s2 ⟨w, rfl⟩).trans (le_max_right _ _)
  refine ⟨fun s x => (∏ w, aR w s (x.1 w)) * ∏ w, aC w s (x.2 w), fun x =>
    (Differentiable.fun_finsetProd fun w _ => a1 w _).mul (Differentiable.fun_finsetProd fun w _ => b1 w _),
    fun s => (Integrable.fintype_prod fun w => a2 w s).mul_prod (Integrable.fintype_prod fun w => b2 w s), fun s₀ => ?_,
    fun s hs => (Integrable.fintype_prod fun w => (a4 w s ((t1 w).trans_lt hs)).1).mul_prod
      (Integrable.fintype_prod fun w => (b4 w s ((t2 w).trans_lt hs)).1),
    fun s hs => (Integrable.fintype_prod fun w => (a5 w s (by linarith [t1 w])).1).mul_prod
      (Integrable.fintype_prod fun w => (b5 w s (by linarith [t2 w])).1), fun φ hφ C hC y => ⟨fun s hs => ?_, fun s hs => ?_⟩⟩
  · choose c1 c2 c3 using fun w => a3 w s₀
    choose d1 d2 d3 using fun w => b3 w s₀
    refine ⟨fun x => (∏ w, c1 w (x.1 w)) * ∏ w, d1 w (x.2 w),
      (Integrable.fintype_prod c2).mul_prod (Integrable.fintype_prod d2), ?_⟩
    filter_upwards [eventually_all.2 c3, eventually_all.2 d3] with s p q x
    rw [norm_mul, norm_prod, norm_prod]
    exact mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun w _ => p w _)
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun w _ => q w _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (Finset.prod_nonneg fun w _ => (norm_nonneg _).trans (p w _))
  · have p := fun w => a4 w s ((t1 w).trans_lt hs)
    have q := fun w => b4 w s ((t2 w).trans_lt hs)
    refine (two (π.cont hφ) hC (fun w => (p w).1) (fun _ => measurable_un) (fun w => (a2 w s).const_mul _) (fun _ => measurable_un)
      (fun w => (q w).1) (fun _ => measurable_un) (fun w => (b2 w s).const_mul _) (fun _ => measurable_un)
      (fun w => (p w).2 φ hφ C hC) (fun w => (q w).2 φ hφ C hC) y).trans ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [ArchimedeanPrincipalSeriesGammaFactor, eI, Finset.prod_mul_distrib]; ring
  · have p := fun w => a5 w s (by linarith [t1 w])
    have q := fun w => b5 w s (by linarith [t2 w])
    refine (two (π.cont hφ) hC (fun w => (p w).1) (fun _ => measurable_starGL_un) (fun w => (a2 w s).const_mul _) (fun _ => measurable_un)
      (fun w => (q w).1) (fun _ => measurable_starGL_un) (fun w => (b2 w s).const_mul _) (fun _ => measurable_un)
      (fun w => (p w).2 φ hφ C hC) (fun w => (q w).2 φ hφ C hC) y).trans ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [ArchimedeanPrincipalSeriesGammaFactor, eI, Finset.prod_mul_distrib, ← sub_eq_add_neg]; ring
end RankinSelbergTheory.GodementJacquetArchimedean
end
end
section
open scoped NumberField Classical Topology WithZeroTopology
open WeilDeligneTheory hiding ind dg
open Matrix hiding zpow_neg zpow_neg_one zpow_mul zpow_add
open WeilDeligneTheory.F ClassFieldsTheory.H IsDedekindDomain NumberField Filter MeasureTheory WithZero SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis LocalHarmonicAnalysis.MirabolicRankinSelberg LocalHarmonicAnalysis.Ja LocalCoefficients.Loc LocalCoefficients.Stab LocalCoefficients
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RankinSelbergTheory.LocalMatrixFourier
open AutomorphicComparison (Rp GLv)
open RankinSelbergTheory.E5 (additiveConductorExponent localCharacterConductorExponent GammaFactorStability)
theorem norm_le_qv_zpow_iff_valued_le_exp {k : Type} [Field k] [NumberField k] {v : Pl k} (y : AdelicSymplecticBasics.Fv k v) (e : ℤ) :
    ‖y‖ ≤ qv v ^ e ↔ Valued.v y ≤ WithZero.exp e := by
  by_cases y0 : y = 0
  · subst y0; simp [(zpow_pos (residueCard_pos₃ v) e).le]
  have h0 : Valued.v y ≠ 0 := (Valuation.ne_zero_iff _).2 y0
  have e1 := exp_log h0
  rw [norm_of_val v e1.symm, zpow_le_zpow_iff_right₀ (one_lt_residueCard₇ v)]
  conv_rhs => rw [← e1]
  rw [exp_le_exp]
theorem norm_eq_one_iff_valued_eq_one {k : Type} [Field k] [NumberField k] {v : Pl k} (y : AdelicSymplecticBasics.Fv k v) :
    ‖y‖ = 1 ↔ Valued.v y = 1 := by
  by_cases y0 : y = 0
  · subst y0; simp
  have h0 : Valued.v y ≠ 0 := (Valuation.ne_zero_iff _).2 y0
  have e1 := exp_log h0
  rw [norm_of_val v e1.symm, zpow_eq_one_iff_right₀ (residueCard_pos₃ v).le (one_lt_residueCard₇ v).ne']
  conv_rhs => rw [← e1]
  rw [← exp_zero, WithZero.exp_inj]
theorem cond_eq (x : Pt) (χ : x.Kˣ →* ℂˣ) : cond x χ = localCharacterConductorExponent x.v χ := by
  unfold WeilDeligneTheory.cond localCharacterConductorExponent
  congr 1
  ext m
  refine forall_congr' fun u => ?_
  rw [norm_eq_one_iff_valued_eq_one, RankinSelbergTheory.LocalMatrixFourier.inv_residueCard_pow_eq_zpow, norm_le_qv_zpow_iff_valued_le_exp]
theorem dpsi_eq_nPsi (x : Pt) : additiveConductorExponent x.v = nPsi x (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi x.v) := by
  have g : GoodPsi x (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi x.v) := ⟨LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont _, LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne _⟩
  obtain ⟨h1, y, h2, h3⟩ := RankinSelbergTheory.LocalMatrixFourier.psi_eq_one_of_norm_le_dpsi_and_exists_ne_one x.v
  have a := (WeilGroupRankOne.psi.additiveCharacterLevel x _ g (additiveConductorExponent x.v)).1 fun y hy => h1 y ((norm_le_qv_zpow_iff_valued_le_exp y _).2 hy)
  have b : ¬ (additiveConductorExponent x.v + 1 ≤ nPsi x (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi x.v)) := fun h =>
    h3 ((WeilGroupRankOne.psi.additiveCharacterLevel x _ g (additiveConductorExponent x.v + 1)).2 h y ((norm_le_qv_zpow_iff_valued_le_exp y _).1 h2))
  omega
theorem cp (x : Pt) (e : ℤ) (s : ℂ) : ((qv x.v : ℂ) ^ (-s)) ^ e = (qv x.v : ℂ) ^ (-((e : ℂ) * s)) := by
  rw [← Complex.cpow_int_mul]; congr 1; ring
theorem tate_sh {x : Pt} {ψ : AddChar x.K Circle} {ω : x.Kˣ →* ℂˣ} (h : Continuous ω) (g : GoodPsi x ψ) (s : ℂ) :
    tate x (ω * E.om x s) ψ (sd x ψ) = tate x ω ψ (sd x ψ) * (qv x.v : ℂ) ^ (-(((cond x ω + nPsi x ψ : ℤ) : ℂ) * s)) := by
  rw [← LocalCoefficients.GlobalHeckeLFunctions.eps_tate h g, LocalCoefficients.Loc.eps ClassFieldsTheory.deligne41 h g, cp]
theorem deepPt2 (x : Pt) (j : ℕ) (ρ : Rp (GLv (Fin (j + 2)) x.v)) (g : ρ.Good) (gn : Generic ρ (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi x.v)) :
    ∃ N₀ : ℕ, ∀ (ω : x.Kˣ →* ℂˣ) (ρ' : Rp (GLv (Fin 1) x.v)) P Pd ε, Continuous ω → N₀ ≤ localCharacterConductorExponent x.v ω →
    IsIsomorphicRep ρ' (twC (triv _) (ω.comp GeneralLinearGroup.det)) → HasPairLAndEpsilonFactors ρ ρ' (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi x.v) P Pd ε →
    P = 1 ∧ Pd = 1 ∧ ∃ c : ℂ, ∀ s, ε s = c * (qv x.v : ℂ) ^ (-((((j + 2 : ℕ) : ℤ) * (localCharacterConductorExponent x.v ω + additiveConductorExponent x.v) : ℤ) * s)) := by
  have G : GoodPsi x (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi x.v) := ⟨LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont _, LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne _⟩
  set ψ := LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi x.v with hψ
  obtain ⟨ω₀, c⟩ := Lt.exists_isLocalCentralCharacter g
  obtain ⟨Λ, S⟩ := exists_whittakerFunctionalData_of_generic G.1 G.2 g gn
  obtain ⟨m, hm, m0⟩ := ((eps_lt S c).and (eventually_gt_atTop 0)).exists
  obtain ⟨N, h1, h2, h5, h6⟩ := ((eventually_exists_zeta_quotient_of_conductor S (by omega)).and ((eventually_exists_zeta_quotient_of_conductor S.tilde_whittakerData (by omega)).and
    ((eventually_ge_atTop (2 * m)).and (eventually_ge_atTop (m - nPsi x ψ).toNat)))).exists
  refine ⟨N, fun χ ρ' P Pd ε cχ l0 i L => ?_⟩
  have l : N ≤ cond x χ := by rw [cond_eq]; exact l0
  have A : ∀ P, GeneratesLFactorIdeal x.v {Ψ | ∃ W ∈ Wh ρ ψ, ∃ W' ∈ Wh ρ' ψ⁻¹, Ψ = PsiJ ψ 0 W W'} P → P = 1 := fun P a => P_one a (by
    rintro _ ⟨W, b, W', d, rfl⟩
    obtain ⟨y, rfl⟩ := S.wh.1 b
    obtain ⟨z, rfl⟩ := (mem_whittaker_iff_eq_wf i).1 d
    rw [psi_eq_quotientZetaIntegral_lowerUnipotentIntegral ψ (by omega : 1 ≤ j + 2)]
    simpa only [IJ_zero_eq_Wf, zero_mul, pow_zero, Complex.ofReal_one, one_mul] using h1 χ cχ l y z _)
  rcases L with ⟨-, a⟩ | ⟨l', -⟩ | ⟨l', -⟩
  rotate_left; omega; omega
  obtain rfl := A P a.1
  obtain rfl : Pd = 1 := P_one a.2.1 (by
    rintro _ ⟨W, b, W', d, rfl⟩
    obtain ⟨y, rfl⟩ := S.wh.1 b
    obtain ⟨z, rfl⟩ := (mem_whittaker_iff_eq_wf i).1 d
    rw [tilde_Wf, tilde_whittaker_eq_inv, psi_eq_quotientZetaIntegral_lowerUnipotentIntegral ψ (by omega : 1 ≤ j + 2)]
    simpa only [IJ_zero_eq_Wf, zero_mul, pow_zero, Complex.ofReal_one, one_mul] using
      h2 χ⁻¹ cχ.inv (cond_inv.symm ▸ l) y z _)
  obtain ⟨γ, hγ⟩ := (ClassFieldsTheory.stab x ψ _ χ G (WeilGroupRankOne.psi.sd x ψ G).1 cχ (by omega)).1
  have D : Dat ψ χ m γ := ⟨G, cχ, m0, by omega, hγ⟩
  refine ⟨rfl, rfl, ω₀ γ * tate x χ ψ (sd x ψ) ^ (j + 2), fun s => ?_⟩
  have e : ((localCharacterConductorExponent x.v χ : ℤ) + additiveConductorExponent x.v) = cond x χ + nPsi x ψ := by rw [cond_eq, dpsi_eq_nPsi]
  rw [hm χ γ ρ' ε D (by rw [D.od]; omega) i a s, tate_sh cχ G s, mul_pow, ← Complex.cpow_nat_mul, mul_assoc, e]
  congr 3
  push_cast; ring
theorem deepPt1 (x : Pt) (ρ : Rp (GLv (Fin 1) x.v)) (g : ρ.Good) :
    ∃ N₀ : ℕ, ∀ (ω : x.Kˣ →* ℂˣ) (ρ' : Rp (GLv (Fin 1) x.v)) P Pd ε, Continuous ω → N₀ ≤ localCharacterConductorExponent x.v ω →
    IsIsomorphicRep ρ' (twC (triv _) (ω.comp GeneralLinearGroup.det)) → HasPairLAndEpsilonFactors ρ ρ' (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi x.v) P Pd ε →
    P = 1 ∧ Pd = 1 ∧ ∃ c : ℂ, ∀ s, ε s = c * (qv x.v : ℂ) ^ (-((((1 : ℕ) : ℤ) * (localCharacterConductorExponent x.v ω + additiveConductorExponent x.v) : ℤ) * s)) := by
  have G : GoodPsi x (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi x.v) := ⟨LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont _, LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne _⟩
  set ψ := LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi x.v with hψ
  obtain ⟨cω, i⟩ := ch1_spec g
  refine ⟨cond x (ch1 ρ) + 2, fun χ ρ' P Pd ε cχ l0 i' L => ?_⟩
  have l : cond x (ch1 ρ) + 2 ≤ cond x χ := by rw [cond_eq x χ]; exact l0
  have e0 : cond x (ch1 ρ * χ) = cond x χ := ClassFieldsTheory.H.cond_mul cχ cω (by omega)
  have c0 : cond x (ch1 ρ * χ) ≠ 0 := by omega
  have cc : Continuous ⇑(ch1 ρ * χ) := cω.mul cχ
  have L1 := linv (ω := ch1 ρ * χ) cc
  have L2 := linv (ω := (ch1 ρ * χ)⁻¹) cc.inv
  simp only [Loc.al, cond_inv, if_neg c0, zero_mul, sub_zero] at L1 L2
  obtain ⟨a, b⟩ := LocalCoefficients.tate11 x _ _ ρ ρ' ψ cω cχ (Lc.RIso.symm i) i' G
  refine ⟨ev_one fun s => (b P Pd ε L s).1.trans (L1 s), ev_one fun s => (b P Pd ε L s).2.1.trans (L2 s),
    tate x (ch1 ρ * χ) ψ (sd x ψ), fun s => ?_⟩
  have e : ((localCharacterConductorExponent x.v χ : ℤ) + additiveConductorExponent x.v) = cond x χ + nPsi x ψ := by rw [cond_eq, dpsi_eq_nPsi]
  rw [(b P Pd ε L s).2.2, LocalCoefficients.Loc.eps ClassFieldsTheory.deligne41 cc G, cp, e0, e]
  congr 3
  push_cast; ring
theorem gammaFactorStability_holds : GammaFactorStability := by
  intro k _ v n ρ hn g G
  match n, ρ, hn, g, G with
  | 1, ρ, _, g, G => exact deepPt1 (ptV k v) ρ g
  | j + 2, ρ, _, g, G => exact deepPt2 (ptV k v) j ρ g G
end RankinSelbergTheory.LocalMatrixFourier
end
end
section
open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField Filter Topology WithZero WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.B ClassFieldsTheory.B
noncomputable section
namespace RankinSelbergTheory.LocalMatrixFourier
open SymplecticTransfer
variable {F : Type} [Field F] [NumberField F]
def HigherUnitSubgroup (l : Pl F) (c : ℕ) : Subgroup (AdelicSymplecticBasics.Fv F l)ˣ where
  carrier := {u | ‖(u : AdelicSymplecticBasics.Fv F l) - 1‖ ≤ (qv l)⁻¹ ^ (c + 1)}
  one_mem' := by
    change ‖((1 : (AdelicSymplecticBasics.Fv F l)ˣ) : AdelicSymplecticBasics.Fv F l) - 1‖ ≤ _
    rw [Units.val_one, sub_self, norm_zero]; exact q0 l _
  mul_mem' {a b} ha hb := by
    have a1 := (ne_zero_and_norm_eq_one_of_norm_sub_one_lt_one (ha.trans_lt (inv_qv_pow_lt_one l (by omega)))).2
    have b1 := (ne_zero_and_norm_eq_one_of_norm_sub_one_lt_one (hb.trans_lt (inv_qv_pow_lt_one l (by omega)))).2
    change ‖((a * b : (AdelicSymplecticBasics.Fv F l)ˣ) : AdelicSymplecticBasics.Fv F l) - 1‖ ≤ _
    rw [Units.val_mul, show (a : AdelicSymplecticBasics.Fv F l) * b - 1 = a * (b - 1) + (a - 1) by ring]
    exact nonarch_norm_add_le_of_le (by rw [norm_mul, a1, one_mul]; exact hb) ha
  inv_mem' {a} ha := by
    have a1 := (ne_zero_and_norm_eq_one_of_norm_sub_one_lt_one (ha.trans_lt (inv_qv_pow_lt_one l (by omega)))).2
    change ‖((a⁻¹ : (AdelicSymplecticBasics.Fv F l)ˣ) : AdelicSymplecticBasics.Fv F l) - 1‖ ≤ _
    have e : ((a⁻¹ : (AdelicSymplecticBasics.Fv F l)ˣ) : AdelicSymplecticBasics.Fv F l) - 1 = -(((a⁻¹ : (AdelicSymplecticBasics.Fv F l)ˣ) : AdelicSymplecticBasics.Fv F l) * (a - 1)) := by
      rw [mul_sub, Units.inv_mul]; ring
    rw [e, norm_neg, norm_mul, Units.val_inv_eq_inv_val, norm_inv, a1, inv_one, one_mul]
    exact ha
theorem norm_eq_one_of_mem_Wc {l : Pl F} {c : ℕ} {u : (AdelicSymplecticBasics.Fv F l)ˣ} (h : u ∈ HigherUnitSubgroup l c) : ‖(u : AdelicSymplecticBasics.Fv F l)‖ = 1 :=
  (ne_zero_and_norm_eq_one_of_norm_sub_one_lt_one ((show ‖(u : AdelicSymplecticBasics.Fv F l) - 1‖ ≤ _ from h).trans_lt (inv_qv_pow_lt_one l (by omega)))).2
theorem isOpen_Wc (l : Pl F) (c : ℕ) : IsOpen (HigherUnitSubgroup l c : Set (AdelicSymplecticBasics.Fv F l)ˣ) := by
  have : (HigherUnitSubgroup l c : Set (AdelicSymplecticBasics.Fv F l)ˣ) = Units.val ⁻¹' Metric.closedBall (1 : AdelicSymplecticBasics.Fv F l) ((qv l)⁻¹ ^ (c + 1)) := by
    ext u
    simp only [Metric.mem_closedBall, dist_eq_norm, Set.mem_preimage]
    rfl
  rw [this]
  exact (IsUltrametricDist.isOpen_closedBall _ (pow_pos (inv_pos.2 (residueCard_pos₃ l)) _).ne').preimage Units.continuous_val
def CongruenceUnitIdeles (l : Pl F) (c : ℕ) : Subgroup (IdeleGroup₄ F) := IdelesUnitOutside₂ {l} ⊓ (HigherUnitSubgroup l c).comap (evI l)
theorem isOpen_Zc (l : Pl F) (c : ℕ) : IsOpen (CongruenceUnitIdeles l c : Set (IdeleGroup₄ F)) :=
  (isOpen_idelesUnitOutside _).inter ((isOpen_Wc l c).preimage (continuous_ideleComponent₄ l))
def Gd (μ : IdeleGroup₄ F →* ℂˣ) : Prop := IsOpen (μ.ker : Set (IdeleGroup₄ F)) ∧ (∀ u, μ (principalIdele₄ F u) = 1) ∧
  (∃ N, 0 < N ∧ ∀ a, μ a ^ N = 1) ∧ ∀ a, (∀ p, evI p a = 1) → μ a = 1
theorem Gd.one : Gd (1 : IdeleGroup₄ F →* ℂˣ) :=
  ⟨by rw [MonoidHom.ker_one]; exact isOpen_univ, fun _ => rfl, ⟨1, one_pos, fun _ => by simp⟩, fun _ _ => rfl⟩
theorem Gd.mul {μ ν : IdeleGroup₄ F →* ℂˣ} (h : Gd μ) (k : Gd ν) : Gd (μ * ν) := by
  obtain ⟨h1, h2, ⟨N, N0, h3⟩, h4⟩ := h
  obtain ⟨k1, k2, ⟨M, M0, k3⟩, k4⟩ := k
  refine ⟨Subgroup.isOpen_mono (H₁ := μ.ker ⊓ ν.ker) (fun a ha => ?_) (h1.inter k1), fun u => ?_,
    ⟨N * M, Nat.mul_pos N0 M0, fun a => ?_⟩, fun a ha => ?_⟩
  · rw [MonoidHom.mem_ker, MonoidHom.mul_apply, MonoidHom.mem_ker.1 ha.1, MonoidHom.mem_ker.1 ha.2, one_mul]
  · rw [MonoidHom.mul_apply, h2, k2, one_mul]
  · rw [MonoidHom.mul_apply, mul_pow, pow_mul, h3, one_pow, mul_comm N, pow_mul, k3, one_pow, one_mul]
  · rw [MonoidHom.mul_apply, h4 a ha, k4 a ha, one_mul]
theorem ex_mu (hU : ∀ x : Fˣ, (∀ p : Pl F, Valued.v ((evI p (principalIdele₄ F x) : (AdelicSymplecticBasics.Fv F p)ˣ) : AdelicSymplecticBasics.Fv F p) = 1) → x = 1 ∨ x = -1)
    (l : Pl F) (g : (AdelicSymplecticBasics.Fv F l)ˣ) (hg : ‖(g : AdelicSymplecticBasics.Fv F l)‖ = 1) (g1 : g ≠ 1) (g2 : g ≠ -1) :
    ∃ μ : IdeleGroup₄ F →* ℂˣ, Gd μ ∧ (∀ p, p ≠ l → ∀ u : (AdelicSymplecticBasics.Fv F p)ˣ, Valued.v (u : AdelicSymplecticBasics.Fv F p) = 1 → μ (atI p u) = 1) ∧
      μ (atI l g) ≠ 1 := by
  have n1 : 0 < ‖(g : AdelicSymplecticBasics.Fv F l) - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 fun e => g1 (Units.ext e))
  have n2 : 0 < ‖(g : AdelicSymplecticBasics.Fv F l) + 1‖ := norm_pos_iff.2 fun e => g2 (Units.ext (by simpa using eq_neg_of_add_eq_zero_left e))
  obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one (lt_min n1 n2) (inv_residueCard_lt_one₂ l)
  have hc' : (qv l)⁻¹ ^ (c + 1) < min ‖(g : AdelicSymplecticBasics.Fv F l) - 1‖ ‖(g : AdelicSymplecticBasics.Fv F l) + 1‖ := (inv_qv_pow_le_inv_qv_pow_of_le l (by omega)).trans_lt hc
  let H : Subgroup (IdeleGroup₄ F) := CongruenceUnitIdeles l c ⊔ (principalIdele₄ F).range
  have ho : IsOpen (H : Set (IdeleGroup₄ F)) := Subgroup.isOpen_mono le_sup_left (isOpen_Zc l c)
  have hf : H.FiniteIndex := (ClassFieldsTheory.openSub F H ho).2.2.1 le_sup_right
  have hn : atI l g ∉ H := fun hm => by
    obtain ⟨y, hy, _, ⟨x, rfl⟩, e⟩ := Subgroup.mem_sup.1 hm
    have e' := fun p => congrArg (evI p) e
    simp only [map_mul] at e'
    have hx : ∀ p : Pl F, Valued.v ((evI p (principalIdele₄ F x) : (AdelicSymplecticBasics.Fv F p)ˣ) : AdelicSymplecticBasics.Fv F p) = 1 := fun p => by
      have a := congrArg (fun t : (AdelicSymplecticBasics.Fv F p)ˣ => Valued.v (t : AdelicSymplecticBasics.Fv F p)) (e' p)
      simp only [Units.val_mul, map_mul] at a
      by_cases pl : p = l
      · subst pl
        have y1 : Valued.v ((evI p y : (AdelicSymplecticBasics.Fv F p)ˣ) : AdelicSymplecticBasics.Fv F p) = 1 := (norm_eq_one_iff_valued_eq_one _).1 (norm_eq_one_of_mem_Wc hy.2)
        rw [y1, one_mul, finiteComponent_localIdele] at a
        exact a.trans ((norm_eq_one_iff_valued_eq_one _).1 hg)
      · have y1 : Valued.v ((evI p y : (AdelicSymplecticBasics.Fv F p)ˣ) : AdelicSymplecticBasics.Fv F p) = 1 := mem_idelesUnitOutside₂.1 hy.1 p (by simpa using pl)
        rw [y1, one_mul, finiteComponent_localIdele_of_ne pl] at a
        simpa using a
    have yW : evI l y ∈ HigherUnitSubgroup l c := hy.2
    have yW' : ‖((evI l y : (AdelicSymplecticBasics.Fv F l)ˣ) : AdelicSymplecticBasics.Fv F l) - 1‖ ≤ (qv l)⁻¹ ^ (c + 1) := yW
    have el := e' l
    rw [finiteComponent_localIdele] at el
    rcases hU x hx with rfl | rfl
    · rw [map_one, map_one, mul_one] at el
      rw [el] at yW'
      exact absurd (yW'.trans_lt (hc'.trans_le (min_le_left _ _))) (lt_irrefl _)
    · have m1 : evI l (principalIdele₄ F (-1)) = -1 := Units.ext (by rw [ideleComponent_principalIdele₂]; simp)
      rw [m1] at el
      have : ((evI l y : (AdelicSymplecticBasics.Fv F l)ˣ) : AdelicSymplecticBasics.Fv F l) = -g := by rw [← el]; simp
      rw [this, show -(g : AdelicSymplecticBasics.Fv F l) - 1 = -(g + 1) by ring, norm_neg] at yW'
      exact absurd (yW'.trans_lt (hc'.trans_le (min_le_right _ _))) (lt_irrefl _)
  haveI : Finite (IdeleGroup₄ F ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  haveI : NeZero (Monoid.exponent (IdeleGroup₄ F ⧸ H)) := ⟨Monoid.exponent_ne_zero_of_finite (G := IdeleGroup₄ F ⧸ H)⟩
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (IdeleGroup₄ F ⧸ H) ℂ
    (a := QuotientGroup.mk (atI l g)) (fun e => hn ((QuotientGroup.eq_one_iff _).1 e))
  let μ : IdeleGroup₄ F →* ℂˣ := φ.comp (QuotientGroup.mk' H)
  have hH : ∀ a ∈ H, μ a = 1 := fun a ha => by
    change φ (QuotientGroup.mk a) = 1
    rw [(QuotientGroup.eq_one_iff a).2 ha, map_one]
  have hz : ∀ a, (∀ p ≠ l, Valued.v ((evI p a : (AdelicSymplecticBasics.Fv F p)ˣ) : AdelicSymplecticBasics.Fv F p) = 1) → evI l a ∈ HigherUnitSubgroup l c → μ a = 1 :=
    fun a h1 h2 => hH a (Subgroup.mem_sup_left ⟨mem_idelesUnitOutside₂.2 fun p hp => h1 p (by simpa using hp), h2⟩)
  refine ⟨μ, ⟨Subgroup.isOpen_mono (H₁ := H) (fun a ha => hH a ha) ho, fun u => hH _ (Subgroup.mem_sup_right ⟨u, rfl⟩),
    ⟨Nat.card (IdeleGroup₄ F ⧸ H), Nat.card_pos, fun a => ?_⟩, fun a ha => hz a (fun p _ => by rw [ha p]; simp) (by rw [ha l]; exact one_mem _)⟩,
    fun p pl u hu => hz _ (fun p' hp' => ?_) ?_, hφ⟩
  · have : ((QuotientGroup.mk a : IdeleGroup₄ F ⧸ H)) ^ Nat.card (IdeleGroup₄ F ⧸ H) = 1 := pow_card_eq_one'
    change φ (QuotientGroup.mk a) ^ _ = 1
    rw [← map_pow, this, map_one]
  · by_cases e : p' = p
    · subst e; rw [finiteComponent_localIdele]; exact hu
    · rw [finiteComponent_localIdele_of_ne e]; simp
  · rw [finiteComponent_localIdele_of_ne pl.symm]; exact one_mem _
end RankinSelbergTheory.LocalMatrixFourier
end
end
section
open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField Filter Topology WithZero WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.B ClassFieldsTheory.B
noncomputable section
namespace RankinSelbergTheory.LocalMatrixFourier
open SymplecticTransfer
open RankinSelbergTheory.E5 (ExEta localCharacterConductorExponent)
theorem bot_int [NumberField (⊥ : Fld)] (y : (⊥ : Fld)) (h : IsIntegral ℤ y) : ∃ z : ℤ, y = (z : (⊥ : Fld)) := by
  obtain ⟨r, hr⟩ := IntermediateField.mem_bot.1 y.2
  have h1 : IsIntegral ℤ (y : Qb) := h.map (algebraMap (⊥ : Fld) Qb).toIntAlgHom
  rw [← hr] at h1
  have h2 : IsIntegral ℤ r := (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ Qb) (algebraMap ℚ Qb).injective).1 h1
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
  refine ⟨z, Subtype.ext ?_⟩
  rw [← hr, ← hz]; simp
theorem bot_units [NumberField (⊥ : Fld)] (x : (⊥ : Fld)ˣ)
    (hx : ∀ p : Pl (⊥ : Fld), Valued.v ((evI p (principalIdele₄ (⊥ : Fld) x) : (AdelicSymplecticBasics.Fv (⊥ : Fld) p)ˣ) : AdelicSymplecticBasics.Fv (⊥ : Fld) p) = 1) :
    x = 1 ∨ x = -1 := by
  have n : ∀ p : Pl (⊥ : Fld), ‖AdelicSymplecticBasics.toV p (x : (⊥ : Fld))‖ = 1 := fun p => (norm_eq_one_iff_valued_eq_one _).2 (hx p)
  obtain ⟨a, ha⟩ := LocalHarmonicAnalysis.WeilRepresentationPresentation.int_of (F := (⊥ : Fld)) (q := x) fun p => (n p).le
  obtain ⟨b, hb⟩ := LocalHarmonicAnalysis.WeilRepresentationPresentation.int_of (F := (⊥ : Fld)) (q := (x : (⊥ : Fld))⁻¹) fun p => by
    rw [map_inv₀, norm_inv, n, inv_one]
  obtain ⟨y, hy⟩ := bot_int (x : (⊥ : Fld)) (ha ▸ a.2)
  obtain ⟨z, hz⟩ := bot_int ((x : (⊥ : Fld))⁻¹) (hb ▸ b.2)
  have e : y * z = 1 := by
    have : ((y * z : ℤ) : (⊥ : Fld)) = ((1 : ℤ) : (⊥ : Fld)) := by
      push_cast; rw [← hy, ← hz]; exact mul_inv_cancel₀ x.ne_zero
    exact_mod_cast this
  rcases Int.eq_one_or_neg_one_of_mul_eq_one e with rfl | rfl
  · exact .inl (Units.ext (by simpa using hy))
  · exact .inr (Units.ext (by simpa using hy))
variable {K : Type} [Field K] [NumberField K]
theorem nat_le (w : Pl K) (M : ℕ) (h : (M : 𝓞 K) ∈ w.asIdeal) : ‖(M : AdelicSymplecticBasics.Fv K w)‖ ≤ (qv w)⁻¹ := by
  have a := (HeightOneSpectrum.valuation_lt_one_iff_mem (K := K) w (M : 𝓞 K)).2 h
  have e : Valued.v (M : AdelicSymplecticBasics.Fv K w) = w.valuation K (algebraMap (𝓞 K) K (M : 𝓞 K)) := by
    rw [← val_alg w]
    congr 1
    simp
  have := (norm_le_qv_zpow_iff_valued_le_exp (M : AdelicSymplecticBasics.Fv K w) (-1))
  rw [zpow_neg_one] at this
  refine this.2 ?_
  rw [e]
  by_cases z : w.valuation K (algebraMap (𝓞 K) K (M : 𝓞 K)) = 0
  · rw [z]; exact zero_le'
  rw [← exp_log z] at a ⊢
  rw [← exp_zero, exp_lt_exp] at a
  exact exp_le_exp.2 (by omega)
def nU (v : Pl K) (A : ℕ) : (AdelicSymplecticBasics.Fv K v)ˣ := if h : (A : AdelicSymplecticBasics.Fv K v) ≠ 0 then Units.mk0 _ h else 1
theorem coe_nU_eq_natCast (v : Pl K) {A : ℕ} (h : A ≠ 0) : (nU v A : AdelicSymplecticBasics.Fv K v) = A := by
  have : (A : AdelicSymplecticBasics.Fv K v) ≠ 0 := Nat.cast_ne_zero.2 h
  simp [nU, this]
theorem exists_nW_nU_eq_pow {k L : Fld} [NumberField k] [NumberField L] (h : k ≤ L) {v : Pl k} {w : Pl L} (hw : w ∈ placesOver₅ h v) :
    ∃ d, 0 < d ∧ ∀ A : ℕ, A ≠ 0 → localNormAtPlace h v w (nU w A) = nU v A ^ d := by
  let _ := (exT ⟨w, hw⟩).toAlgebra
  have := (isContinuousExtension_placesOverHom ⟨w, hw⟩).fin
  refine ⟨Module.finrank (FinitePlaceCompletion v) (FinitePlaceCompletion w), Module.finrank_pos, fun A hA => Units.ext ?_⟩
  rw [localNormAtPlace, dif_pos hw, Units.coe_map, Units.val_pow_eq_pow_val, coe_nU_eq_natCast w hA, coe_nU_eq_natCast v hA]
  change Algebra.norm (FinitePlaceCompletion v) (A : FinitePlaceCompletion w) = _
  rw [show (A : FinitePlaceCompletion w) = algebraMap (FinitePlaceCompletion v) (FinitePlaceCompletion w) (A : FinitePlaceCompletion v) from (map_natCast _ _).symm, Algebra.norm_algebraMap]
theorem loc_at (η : AutomorphicRepresentationsGL.Hecke K) (v : Pl K) (u) : η.loc v u = η.χ (atI v u) := by
  rw [AutomorphicRepresentationsGL.Hecke.loc_apply, R.eq_of_isLocalIdeleAtFinitePlace (AutomorphicRepresentationsGL.isConcentratedAt_localIdeleInclusion v u) (isLocalIdeleAtFinitePlace_localIdele v u)]
end RankinSelbergTheory.LocalMatrixFourier
end
end
section
open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField Filter Topology WithZero WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.B ClassFieldsTheory.B
noncomputable section
namespace RankinSelbergTheory.LocalMatrixFourier
open SymplecticTransfer
open RankinSelbergTheory.E5 (ExEta localCharacterConductorExponent)
theorem exEta : ExEta := by
  intro k _ S N
  haveI : NumberField (⊥ : Fld) := CharactersWithLocalConditions.nf ⊥
  have h : (⊥ : Fld) ≤ k := bot_le
  let b : Pl k → Pl (⊥ : Fld) := fun w => (ClassFieldsTheory.A.bel ⊥ w).v
  have hb : ∀ w, w ∈ placesOver₅ h (b w) := fun w => (ClassFieldsTheory.A.mem_placesOver_iff_below_eq h _ w).2 rfl
  let P : Finset (Pl (⊥ : Fld)) := S.image b
  let S' : Finset (Pl k) := P.biUnion (placesOver₅ h)
  have memS : ∀ w, w ∈ S' ↔ b w ∈ P := fun w => by
    refine ⟨fun e => ?_, fun e => Finset.mem_biUnion.2 ⟨_, e, hb w⟩⟩
    obtain ⟨l, hl, e⟩ := Finset.mem_biUnion.1 e
    rwa [show b w = l from (ClassFieldsTheory.A.mem_placesOver_iff_below_eq h _ w).1 e]
  choose d d0 hd using fun w : Pl k => exists_nW_nU_eq_pow h (hb w)
  let E : ℕ := (∑ v ∈ S', N v) + 1
  have hE : ∀ v ∈ S', N v ≤ E := fun v hv => (Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) hv).trans (Nat.le_succ _)
  let M : ℕ := (∏ l ∈ P, Ideal.absNorm l.asIdeal) * ∏ w ∈ S', Ideal.absNorm w.asIdeal
  have M0 : M ≠ 0 := mul_ne_zero
    (Finset.prod_ne_zero_iff.2 fun l _ => Ideal.absNorm_eq_zero_iff.not.2 l.ne_bot)
    (Finset.prod_ne_zero_iff.2 fun l _ => Ideal.absNorm_eq_zero_iff.not.2 l.ne_bot)
  have ML : ∀ l ∈ P, ((M : ℕ) : 𝓞 (⊥ : Fld)) ∈ l.asIdeal := fun l hl => by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun l : Pl (⊥ : Fld) => Ideal.absNorm l.asIdeal) hl
    simp only [M, hc]
    push_cast
    rw [mul_assoc]
    exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
  have MW : ∀ w ∈ S', ((M : ℕ) : 𝓞 k) ∈ w.asIdeal := fun w hw => by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun l : Pl k => Ideal.absNorm l.asIdeal) hw
    simp only [M, hc]
    push_cast
    rw [mul_comm, mul_assoc]
    exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
  let A : ℕ := 1 + M ^ E
  have A0 : A ≠ 0 := by simp [A]
  have A2 : 2 ≤ A := by
    have : 0 < M ^ E := pow_pos (Nat.pos_of_ne_zero M0) _
    simp only [A]; omega
  let D : ℕ := ∏ w ∈ S', d w
  have D0 : 0 < D := Finset.prod_pos fun w _ => d0 w
  have near : ∀ {K : Type} [Field K] [NumberField K] (w : Pl K), ‖(M : AdelicSymplecticBasics.Fv K w)‖ ≤ (qv w)⁻¹ →
      ‖((nU w A : (AdelicSymplecticBasics.Fv K w)ˣ) : AdelicSymplecticBasics.Fv K w) - 1‖ ≤ (qv w)⁻¹ ^ E := fun w hM => by
    rw [coe_nU_eq_natCast w A0]
    simp only [A]
    push_cast
    rw [add_sub_cancel_left, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hM _
  have key : ∀ l ∈ P, ∃ μ : IdeleGroup₄ (⊥ : Fld) →* ℂˣ, Gd μ ∧
      (∀ p, p ≠ l → ∀ u : (AdelicSymplecticBasics.Fv (⊥ : Fld) p)ˣ, Valued.v (u : AdelicSymplecticBasics.Fv (⊥ : Fld) p) = 1 → μ (atI p u) = 1) ∧
      μ (atI l (nU l A ^ D)) ≠ 1 := fun l hl => by
    have n1 := near l (nat_le l M (ML l hl))
    have n2 : ‖((nU l A : (AdelicSymplecticBasics.Fv (⊥ : Fld) l)ˣ) : AdelicSymplecticBasics.Fv (⊥ : Fld) l)‖ = 1 :=
      (ne_zero_and_norm_eq_one_of_norm_sub_one_lt_one (n1.trans_lt (inv_qv_pow_lt_one l (by simp [E])))).2
    have v1 : ((nU l A ^ D : (AdelicSymplecticBasics.Fv (⊥ : Fld) l)ˣ) : AdelicSymplecticBasics.Fv (⊥ : Fld) l) = ((A ^ D : ℕ) : AdelicSymplecticBasics.Fv (⊥ : Fld) l) := by
      rw [Units.val_pow_eq_pow_val, coe_nU_eq_natCast l A0]; push_cast; rfl
    have A1 : 1 < A ^ D := Nat.one_lt_pow D0.ne' (by omega)
    refine ex_mu bot_units l _ ?_ (fun e => ?_) (fun e => ?_)
    · rw [Units.val_pow_eq_pow_val, norm_pow, n2, one_pow]
    · have := congrArg (Units.val) e
      rw [v1, Units.val_one] at this
      have : A ^ D = 1 := by exact_mod_cast this
      omega
    · have := congrArg (Units.val) e
      rw [v1, Units.val_neg, Units.val_one] at this
      have : ((A ^ D + 1 : ℕ) : AdelicSymplecticBasics.Fv (⊥ : Fld) l) = 0 := by push_cast; push_cast at this; rw [this]; ring
      have : A ^ D + 1 = 0 := by exact_mod_cast this
      omega
  choose! μ h1 h2 h3 using key
  let Mu : IdeleGroup₄ (⊥ : Fld) →* ℂˣ := ∏ l ∈ P, μ l
  have hG : Gd Mu := Finset.prod_induction _ Gd (fun _ _ => Gd.mul) Gd.one h1
  have ev1 : ∀ p, p ∉ P → ∀ u : (AdelicSymplecticBasics.Fv (⊥ : Fld) p)ˣ, Valued.v (u : AdelicSymplecticBasics.Fv (⊥ : Fld) p) = 1 → Mu (atI p u) = 1 := fun p hp u hu => by
    simp only [Mu, MonoidHom.finsetProd_apply]
    exact Finset.prod_eq_one fun l hl => h2 l hl p (by rintro rfl; exact hp hl) u hu
  have ev2 : ∀ p, p ∈ P → ∀ u : (AdelicSymplecticBasics.Fv (⊥ : Fld) p)ˣ, Valued.v (u : AdelicSymplecticBasics.Fv (⊥ : Fld) p) = 1 → Mu (atI p u) = μ p (atI p u) := fun p hp u hu => by
    simp only [Mu, MonoidHom.finsetProd_apply]
    exact Finset.prod_eq_single_of_mem p hp fun l hl e => h2 l hl p e.symm u hu
  obtain ⟨g1, g2, ⟨n, n0, g3⟩, g4⟩ := hG
  have hc : Continuous Mu := by
    refine continuous_of_continuousAt_one Mu (tendsto_const_nhds.congr' ?_)
    filter_upwards [g1.mem_nhds (one_mem _)] with x hx
    rw [map_one]; exact (MonoidHom.mem_ker.1 hx).symm
  let f : IdeleGroup₄ k →* ℂˣ := Mu.comp (nI h)
  have fc : Continuous f := hc.comp continuous_ideleNormMap
  have ft : ∀ a : kˣ, f (principalIdele₄ k a) = 1 := fun a => by
    let _ := (IntermediateField.inclusion h).toRingHom.toAlgebra
    have e := ideleNormMap_principal (h := h) a (Units.map (Algebra.norm (⊥ : Fld) : k →* (⊥ : Fld)) a) rfl
    have c0 : ∀ c ∈ ClassFieldsTheory.C0 (⊥ : Fld), Mu c = 1 := fun c hc => by
      refine g4 c fun p => ?_
      obtain ⟨c1, c2⟩ := c
      obtain rfl : c2 = 1 := hc.1
      exact ideleComponent_infinite_eq_one₂ p c1
    have := c0 _ e
    rw [map_mul, map_inv, g2, inv_one, mul_one] at this
    exact this
  let η : AutomorphicRepresentationsGL.Hecke k := ⟨f, fc, ft⟩
  have fat : ∀ (w : Pl k) (u : (AdelicSymplecticBasics.Fv k w)ˣ), η.loc w u = Mu (atI (b w) (localNormAtPlace h (b w) w u)) := fun w u => by
    rw [loc_at]
    change Mu (nI h (atI w u)) = _
    rw [ideleNormMap_localIdele (hb w)]
  refine ⟨S', η, fun v hv => (memS v).2 (Finset.mem_image_of_mem _ hv), ⟨n, n0, fun a => g3 _⟩, fun x => ?_, fun v hv u hu => ?_, fun v hv => ?_⟩
  · refine g4 _ fun p => ?_
    rw [finiteComponent_ideleNormMap]
    exact Finset.prod_eq_one fun w _ => by rw [ideleComponent_infinite_eq_one₂, map_one]
  · rw [fat]
    exact ev1 _ (fun e => hv ((memS v).2 e)) _ (mem_completionUnits_iff_valued.1 (localUnitNorm_mem_integerUnits (mem_completionUnits_iff_valued.2 ((norm_eq_one_iff_valued_eq_one _).1 hu))))
  · by_contra lt
    push Not at lt
    have hl := (memS v).1 hv
    have hcont : Continuous (η.loc v) := by
      rw [AutomorphicRepresentationsGL.Hecke.loc_eq]
      exact fc.comp (AutomorphicRepresentationsGL.continuous_localIdeleInclusion v)
    have hs := ClassFieldsTheory.D.cond_spec (x := ptV k v) (χ := η.loc v) hcont
    rw [cond_eq (ptV k v) (η.loc v)] at hs
    have u1 := near v (nat_le v M (MW v hv))
    have un1 : ‖((nU v A : (AdelicSymplecticBasics.Fv k v)ˣ) : AdelicSymplecticBasics.Fv k v)‖ = 1 := (ne_zero_and_norm_eq_one_of_norm_sub_one_lt_one (u1.trans_lt (inv_qv_pow_lt_one v (by simp [E])))).2
    have hE' : localCharacterConductorExponent v (η.loc v) ≤ E := (lt.trans_le (hE v hv)).le
    have loc1 : η.loc v (nU v A) = 1 := hs _ ⟨(norm_eq_one_iff_valued_eq_one _).1 un1, (norm_le_qv_zpow_iff_valued_le_exp _ _).1 (by
      rw [← inv_residueCard_pow_eq_zpow]; exact u1.trans (inv_qv_pow_le_inv_qv_pow_of_le v hE'))⟩
    have w1 := near (b v) (nat_le (b v) M (ML _ hl))
    have wn1 : ‖((nU (b v) A : (AdelicSymplecticBasics.Fv (⊥ : Fld) (b v))ˣ) : AdelicSymplecticBasics.Fv (⊥ : Fld) (b v))‖ = 1 :=
      (ne_zero_and_norm_eq_one_of_norm_sub_one_lt_one (w1.trans_lt (inv_qv_pow_lt_one (b v) (by simp [E])))).2
    rw [fat, hd v A A0, ev2 _ hl _ ((norm_eq_one_iff_valued_eq_one _).1 (by rw [Units.val_pow_eq_pow_val, norm_pow, wn1, one_pow]))] at loc1
    obtain ⟨c', hc'⟩ := Finset.dvd_prod_of_mem d hv
    refine h3 (b v) hl ?_
    change μ (b v) (atI (b v) (nU (b v) A ^ (∏ w ∈ S', d w))) = 1
    rw [hc', pow_mul, map_pow, map_pow, loc1, one_pow]
end RankinSelbergTheory.LocalMatrixFourier
end
end
