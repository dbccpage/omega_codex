import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.AdditiveEulerProduct
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.EqualRankStatements
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.MirabolicUnfolding
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.InverseTranspose
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.SchwartzBruhatPoisson
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ComplexOrder Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.EqualRankIntegral
open AutomorphicRepresentationsGL
open AutomorphicRepresentationsGL.Loc (cp eventually_localComponent_mem_integral₂)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open SymplecticTransfer (IntegralGLSubgroup UniT)
open RankinSelbergTheory.LocalIntegrandEulerProduct (finite_mulSupport_cp_of_aeS DetNormPower₂ localFactor_aestronglyMeasurable IsEulerConstant pW_eq_zero_of_local_eq_zero)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def LocalRankinSelbergIntegrand (W W' : ∀ v : Pl K, GLv (Fin n) v → ℂ) (Φ : ∀ v : Pl K, (Fin n → Fv K v) → ℂ) (s : ℂ) (v : Pl K) (g : GLv (Fin n) v) : ℂ :=
  W v g * W' v g * Φ v (SymplecticTransfer.eA n _ ᵥ* g.val) * ((‖g.val.det‖ : ℝ) : ℂ) ^ s
structure EulerProductLocalData (ψ : ∀ v : Pl K, AddChar (Fv K v) Circle) (W W' : ∀ v : Pl K, GLv (Fin n) v → ℂ)
    (Φ : ∀ v : Pl K, (Fin n → Fv K v) → ℂ) : Prop where
  hn : 0 < n
  cw : ∀ v, Continuous (W v)
  cw' : ∀ v, Continuous (W' v)
  cΦ : ∀ v, Continuous (Φ v)
  nw : ∀ v u, UniT u → ∀ g, W v (u * g) = (ψ v (SymplecticTransfer.supA u.val) : ℂ) * W v g
  nw' : ∀ v u, UniT u → ∀ g, W' v (u * g) = ((ψ v)⁻¹ (SymplecticTransfer.supA u.val) : ℂ) * W' v g
  ae : AeS W
  ae' : AeS W'
  aΦ : ∀ᶠ v in cofinite, Φ v = SymplecticTransfer.integralVectorIndicator n v
variable {ψ : ∀ v : Pl K, AddChar (Fv K v) Circle} {W W' : ∀ v : Pl K, GLv (Fin n) v → ℂ}
  {Φ : ∀ v : Pl K, (Fin n → Fv K v) → ℂ}
def LastRowEvaluation₂ (Φ : ∀ v : Pl K, (Fin n → Fv K v) → ℂ) (v : Pl K) (g : GLv (Fin n) v) : ℂ := Φ v (SymplecticTransfer.eA n _ ᵥ* g.val)
theorem EulerProductLocalData.aeS_PE (D : EulerProductLocalData ψ W W' Φ) : AeS (LastRowEvaluation₂ Φ) := by
  filter_upwards [D.aΦ] with v a
  have hn := D.hn
  refine ⟨?_, fun k hk g => ?_⟩
  · simp only [LastRowEvaluation₂, a, SymplecticTransfer.integralVectorIndicator, Units.val_one, vecMul_one]
    rw [if_pos]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    simp only [SymplecticTransfer.eA]; split_ifs <;> simp
  · simp only [LastRowEvaluation₂, a, SymplecticTransfer.integralVectorIndicator, Units.val_mul, ← vecMul_vecMul]
    rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.norm_vecMul_K hk]
theorem EulerProductLocalData.FF_almostEverywhereSpherical (D : EulerProductLocalData ψ W W' Φ) (s : ℂ) : AeS (LocalRankinSelbergIntegrand W W' Φ s) := by
  filter_upwards [D.ae, D.ae', D.aeS_PE, localFactor_aestronglyMeasurable (K := K) (n := n) s] with v a b c d
  refine ⟨?_, fun k hk g => ?_⟩
  · show W v 1 * W' v 1 * LastRowEvaluation₂ Φ v 1 * DetNormPower₂ s v 1 = 1
    rw [a.1, b.1, c.1, d.1]; simp
  · show W v (g * k) * W' v (g * k) * LastRowEvaluation₂ Φ v (g * k) * DetNormPower₂ s v (g * k) = W v g * W' v g * LastRowEvaluation₂ Φ v g * DetNormPower₂ s v g
    rw [a.2 k hk, b.2 k hk, c.2 k hk, d.2 k hk]
theorem EulerProductLocalData.continuous_localRankinSelbergIntegrand (D : EulerProductLocalData ψ W W' Φ) (s v) : Continuous (LocalRankinSelbergIntegrand W W' Φ s v) :=
  (((D.cw v).mul (D.cw' v)).mul ((D.cΦ v).comp (continuous_const.matrix_vecMul Units.continuous_val))).mul (LocalIntegrandEulerProduct.pow_cont v s)
theorem lastBasisVector_vecMul_unitriangular (hn : 0 < n) {A : Type} [CommRing A] {u : GL (Fin n) A} (hu : SymplecticTransfer.UniT u) : SymplecticTransfer.eA n A ᵥ* u.val = SymplecticTransfer.eA n A := funext fun j => by
  rw [C2.eA_vecMul_eq_last_row hn, hu _ _ (Fin.le_def.2 (by have := j.2; simp only; omega)), Matrix.one_apply, SymplecticTransfer.eA]
  congr 1
  simp only [Fin.ext_iff, eq_iff_iff]; omega
theorem EulerProductLocalData.localRankinSelbergIntegrand_unipotent_mul (D : EulerProductLocalData ψ W W' Φ) (s v) {u : GLv (Fin n) v} (hu : UniT u) (g : GLv (Fin n) v) : LocalRankinSelbergIntegrand W W' Φ s v (u * g) = LocalRankinSelbergIntegrand W W' Φ s v g := by
  simp only [LocalRankinSelbergIntegrand]
  rw [D.nw v u hu, D.nw' v u hu, Units.val_mul, Matrix.det_mul, hu.det, one_mul, ← vecMul_vecMul, lastBasisVector_vecMul_unitriangular D.hn hu, AddChar.inv_apply']
  have : (ψ v (SymplecticTransfer.supA u.val) : ℂ) * ((ψ v (SymplecticTransfer.supA u.val))⁻¹ : Circle) = 1 := by
    rw [Circle.coe_inv_eq_conj, Complex.mul_conj, Circle.normSq_coe]; simp
  linear_combination (W v g * W' v g * Φ v (SymplecticTransfer.eA n _ ᵥ* g.val) * ((‖g.val.det‖ : ℝ) : ℂ) ^ s) * this
theorem fin_lr (hn : 0 < n) (g : G K n) (v : Pl K) : (fun i => ev v (fin (lr g) i)) = SymplecticTransfer.eA n _ ᵥ* (cp v g.2).val := funext fun i => by
  rw [C2.eA_vecMul_eq_last_row hn]
  have : (lr g) i = adelicMatrixHom₂ g ⟨n - 1, by omega⟩ i := by
    rw [lr, act, C2.rationalVector_lastBasisVector, C2.eA_vecMul_eq_last_row hn]
  simp only [fin, this]
  rfl
theorem EulerProductLocalData.finprod_localRankinSelbergIntegrand (D : EulerProductLocalData ψ W W' Φ) (s : ℂ) (a : GF K n) : ∏ᶠ v, LocalRankinSelbergIntegrand W W' Φ s v (cp v a) =
    (∏ᶠ v, W v (cp v a)) * (∏ᶠ v, W' v (cp v a)) * (∏ᶠ v, LastRowEvaluation₂ Φ v (cp v a)) * ∏ᶠ v, DetNormPower₂ s v (cp v a) := by
  have h1 := finite_mulSupport_cp_of_aeS D.ae a
  have h2 := finite_mulSupport_cp_of_aeS D.ae' a
  have h3 := finite_mulSupport_cp_of_aeS D.aeS_PE a
  have h4 := finite_mulSupport_cp_of_aeS (localFactor_aestronglyMeasurable s) a
  rw [← finprod_mul_distrib h1 h2, ← finprod_mul_distrib ((h1.union h2).subset (Function.mulSupport_mul _ _)) h3,
    ← finprod_mul_distrib (((h1.union h2).union h3).subset ((Function.mulSupport_mul _ _).trans
      (Set.union_subset_union_left _ (Function.mulSupport_mul _ _)))) h4]
  rfl
theorem EulerProductLocalData.global_integrand_eq_pureTensor_equalRank (D : EulerProductLocalData ψ W W' Φ) (a b c : ArchimedeanGL₃ K n → ℂ) (s : ℂ) (g : G K n) :
    (a g.1 * ∏ᶠ v, W v (cp v g.2)) * (b g.1 * ∏ᶠ v, W' v (cp v g.2)) * (c g.1 * PhF Φ (fin (lr g)) * ((ad g : ℝ) : ℂ) ^ s) =
    pW (fun x => a x * b x * c x * ((adI x : ℝ) : ℂ) ^ s) (LocalRankinSelbergIntegrand W W' Φ s) g := by
  have e : PhF Φ (fin (lr g)) = ∏ᶠ v, LastRowEvaluation₂ Φ v (cp v g.2) := finprod_congr fun v => by
    rw [fin_lr D.hn]; rfl
  rw [pW, D.finprod_localRankinSelbergIntegrand, LocalIntegrandEulerProduct.ad_cpow, e]; ring
theorem EulerProductLocalData.euler (D : EulerProductLocalData ψ W W' Φ) {μ : Measure (G K n)} {DN ν c} (E : IsEulerConstant μ DN ν c) (s : ℂ) {f : ArchimedeanGL₃ K n → ℂ}
    (hc : (∀ v, LocalRankinSelbergIntegrand W W' Φ s v ≠ 0) → Continuous f ∧ ∀ u, IsArchimedeanUnitriangular u → ∀ g, f (u * g) = f g)
    (hi : IntegrableOn (pW f (LocalRankinSelbergIntegrand W W' Φ s)) DN μ) (h0 : f ≠ 0) :
    ∃ a, HasProd (fun v => PsiE (W v) (W' v) (Φ v) s) a ∧ ∫ g in DN, pW f (LocalRankinSelbergIntegrand W W' Φ s) g ∂μ = c * (∫ x, f x ∂ν) * a := by
  by_cases e : ∀ v, LocalRankinSelbergIntegrand W W' Φ s v ≠ 0
  · obtain ⟨c1, c2⟩ := hc e
    obtain ⟨-, -, a, x, y⟩ := (E f (LocalRankinSelbergIntegrand W W' Φ s) c1 c2 (D.continuous_localRankinSelbergIntegrand s) (fun v u hu g => D.localRankinSelbergIntegrand_unipotent_mul s v hu g) (D.FF_almostEverywhereSpherical s)).1 hi h0 e
    exact ⟨a, x, y⟩
  · obtain ⟨v, hv⟩ := not_forall_not.1 e
    refine ⟨0, hasProd_zero_of_exists_eq_zero ⟨v, ?_⟩, ?_⟩
    · show intN (LocalRankinSelbergIntegrand W W' Φ s v) = 0
      rw [hv]; simp [intN]
    · simp [pW_eq_zero_of_local_eq_zero (D.FF_almostEverywhereSpherical s) f hv]
theorem EulerProductLocalData.euler' (D : EulerProductLocalData ψ W W' Φ) {μ : Measure (G K n)} {DN ν c} (E : IsEulerConstant μ DN ν c) (s : ℂ) {f : ArchimedeanGL₃ K n → ℂ}
    (hc : (∀ v, LocalRankinSelbergIntegrand W W' Φ s v ≠ 0) → Continuous f ∧ ∀ u, IsArchimedeanUnitriangular u → ∀ g, f (u * g) = f g)
    (hi : IntegrableOn (pW f (LocalRankinSelbergIntegrand W W' Φ s)) DN μ) (a : ℂ) (ha : HasProd (fun v => PsiE (W v) (W' v) (Φ v) s) a) :
    ∫ g in DN, pW f (LocalRankinSelbergIntegrand W W' Φ s) g ∂μ = c * (∫ x, f x ∂ν) * a := by
  by_cases h0 : f = 0
  · subst h0; simp [pW]
  · obtain ⟨a', x, y⟩ := D.euler E s hc hi h0
    rw [y, x.unique ha]
end RankinSelbergTheory.EqualRankIntegral
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ComplexOrder Matrix.Norms.Operator ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.EqualRankIntegral
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem norm_le_of_rightDerivativesBounded_zero {φ : G K n → ℂ} {B : ℝ} (h : RightDerivativesBounded₂ 0 B φ) (g) : ‖φ g‖ ≤ B := by
  have := h 0 le_rfl g
  rw [norm_iteratedFDeriv_zero, show (1 : ArchimedeanMatrixAlgebra₂ K n) = rI 1 from (map_one _).symm, L2.localChart_archimedeanMatrix, show ((1, 1) : G K n) = 1 from rfl, mul_one] at this
  exact this
theorem seminormZero_of_norm_le {φ : G K n → ℂ} {B : ℝ} (h : ∀ g, ‖φ g‖ ≤ B) : RightDerivativesBounded₂ 0 B φ := fun i hi g => by
  obtain rfl : i = 0 := by omega
  rw [norm_iteratedFDeriv_zero, show (1 : ArchimedeanMatrixAlgebra₂ K n) = rI 1 from (map_one _).symm, L2.localChart_archimedeanMatrix]
  exact h _
theorem sem_of_le {φ : G K n → ℂ} {B : ℝ} {k k' : ℕ} (h : RightDerivativesBounded₂ k B φ) (e : k' ≤ k) : RightDerivativesBounded₂ k' B φ := fun i hi g => h i (hi.trans e) g
theorem bd_of {b : (Fin n → FiniteAdeles₄ K) → ℂ} {L : ℕ} {M : ℝ} (hb : IsBoundedLatticeSupported b L M) {a : ArchimedeanRowVector K (Fin n) → ℂ} {k A : ℝ} (hk : 0 ≤ k)
    (ha : ∀ x, ‖a x‖ * (1 + ‖x‖) ^ k ≤ A) : Bd L k (A * M) (pureTensor₃ a b) := fun x => by
  have p : 0 < (1 + ‖inf x‖) := by positivity
  refine ⟨?_, fun h => ?_⟩
  · have e1 := ha (inf x)
    have e2 := hb.bd (fin x)
    have M0 : 0 ≤ M := (norm_nonneg _).trans e2
    have q : 0 < (1 + ‖inf x‖) ^ k := Real.rpow_pos_of_pos p _
    rw [pureTensor₃, norm_mul, Real.rpow_neg p.le, ← div_eq_mul_inv, le_div_iff₀ q]
    calc _ = ‖a (inf x)‖ * (1 + ‖inf x‖) ^ k * ‖b (fin x)‖ := by ring
      _ ≤ A * M := mul_le_mul e1 e2 (norm_nonneg _) ((mul_nonneg (norm_nonneg _) (by positivity)).trans e1)
  · exact hb.lev _ (right_ne_zero_of_mul h)
theorem cs_y {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {p v : Y → ℝ≥0∞} (hp : Measurable p) (hv : Measurable v)
    (v0 : ∀ y, v y ≠ 0) (v1 : ∀ y, v y ≠ ∞) : (∫⁻ y, p y ∂ν) ^ 2 ≤ (∫⁻ y, (p y * v y) ^ 2 ∂ν) * ∫⁻ y, ((v y)⁻¹) ^ 2 ∂ν := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν (p := 2) (q := 2) (Real.HolderConjugate.two_two) (f := fun y => p y * v y)
    (g := fun y => (v y)⁻¹) (hp.mul hv).aemeasurable hv.inv.aemeasurable
  have e : (∫⁻ y, ((fun y => p y * v y) * fun y => (v y)⁻¹) y ∂ν) = ∫⁻ y, p y ∂ν := lintegral_congr fun y => by
    simp only [Pi.mul_apply, mul_assoc, ENNReal.mul_inv_cancel (v0 y) (v1 y), mul_one]
  rw [e] at h
  simp only [ENNReal.rpow_two] at h
  calc _ ≤ _ := pow_le_pow_left' h 2
    _ = _ := by
      rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast (_ ^ _), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      norm_num
def LocalIntegrandEqualRank (μ : Measure (G K n)) (DP : Set (G K n)) (U : Subgroup (GF K n)) (L : ℕ) (σ : ℝ) (k : ℕ) (C : ℝ) : Prop :=
  ∀ φ φ' B B' (Φ : AdelicRowVector K (Fin n) → ℂ) A (z : ℂ), IsSmoothBoundedCuspidal φ → Fix U φ → RightDerivativesBounded₂ k B φ → IsSmoothBoundedCuspidal φ' → RightDerivativesBounded₂ 0 B' φ' → Bd L k A Φ → z.re = 0 →
    (∀ (τ : ℝ) g, φ (scA (aI τ) * g) * φ' (scA (aI τ) * g) = Complex.exp (z * τ) * (φ g * φ' g)) →
    ∫⁻ g in DP, ‖φ g * φ' g‖ₑ * ‖Φ (lr g)‖ₑ * ENNReal.ofReal (ad g ^ σ) ∂μ ≤ ENNReal.ofReal (C * B * B' * A)
theorem auxiliary_statement_holds₂ (hJ : EqualRankIntegrandBound) {μ : Measure (G K n)} {DP} {U : Subgroup (GF K n)} {L : ℕ} {σ : ℝ} (hn : 0 < n) (hμ : μ.IsHaarMeasure)
    (hP : IsRationalFundamentalDomain (n - 1) μ DP) (hU : IsOpen (U : Set (GF K n))) (hL : 0 < L) (hσ : 1 < σ) : ∃ k C, LocalIntegrandEqualRank μ DP U L σ k C := by
  obtain ⟨k, C, h⟩ := hJ K n μ DP U L σ σ hn hμ hP hU hL hσ
  exact ⟨k, C, fun φ φ' B B' Φ A z a b c d e f g i => h φ φ' B B' Φ A z a b c d e f g i σ le_rfl le_rfl⟩
theorem exp_mod {z : ℂ} (z0 : z.re = 0) (τ : ℝ) : Complex.exp (z * τ) * conj (Complex.exp (z * τ)) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp]
  simp [z0]
theorem LocalIntegrandEqualRank.sq {μ : Measure (G K n)} {DP} {U : Subgroup (GF K n)} {L : ℕ} {σ : ℝ} {k : ℕ} {C : ℝ} (h : LocalIntegrandEqualRank μ DP U L σ k C)
    {ψ : G K n → ℂ} {B : ℝ} {z : ℂ} (hs : IsSmoothBoundedCuspidal ψ) (hf : Fix U ψ) (hB : RightDerivativesBounded₂ k B ψ) (z0 : z.re = 0)
    (hc : ∀ (τ : ℝ) g, ψ (scA (aI τ) * g) = Complex.exp (z * τ) * ψ g) {Φ : AdelicRowVector K (Fin n) → ℂ} {A} (hA : Bd L k A Φ) :
    ∫⁻ g in DP, ‖ψ g‖ₑ ^ 2 * ‖Φ (lr g)‖ₑ * ENNReal.ofReal (ad g ^ σ) ∂μ ≤ ENNReal.ofReal (C * B * B * A) := by
  have i := (L2.inv K n ψ hs).2.1
  have b0 := norm_le_of_rightDerivativesBounded_zero (sem_of_le hB (Nat.zero_le k))
  have := h ψ (star ψ) B B Φ A 0 hs hf hB i (seminormZero_of_norm_le fun g => by simpa using b0 g) hA (by simp) fun τ g => by
    simp only [Pi.star_apply, hc τ g, zero_mul, Complex.exp_zero, one_mul, star_mul', RCLike.star_def]
    linear_combination (ψ g * conj (ψ g)) * exp_mod z0 τ
  refine le_trans (le_of_eq (lintegral_congr fun g => ?_)) this
  congr 2
  rw [enorm_mul, _root_.sq]
  congr 1
  simp [enorm_eq_nnnorm, nnnorm_star]
end RankinSelbergTheory.EqualRankIntegral
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ComplexOrder Matrix.Norms.Operator ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.EqualRankIntegral
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
structure Ker (U : Subgroup (GF K n)) (φy : ArchimedeanRowVector K (Fin n) → G K n → ℂ) (a : ArchimedeanRowVector K (Fin n) → ArchimedeanRowVector K (Fin n) → ℂ) (z : ℂ) : Prop where
  joint : Continuous fun p : ArchimedeanRowVector K (Fin n) × G K n => φy p.1 p.2
  sc : ∀ y, IsSmoothBoundedCuspidal (φy y)
  fix : ∀ y, Fix U (φy y)
  sem : ∀ k M : ℕ, ∃ β : ℝ, ∀ y, RightDerivativesBounded₂ k (β * (1 + ‖y‖) ^ (-(M : ℝ))) (φy y)
  z0 : z.re = 0
  cen : ∀ y (τ : ℝ) g, φy y (scA (aI τ) * g) = Complex.exp (z * τ) * φy y g
  ja : Continuous fun p : ArchimedeanRowVector K (Fin n) × ArchimedeanRowVector K (Fin n) => a p.1 p.2
  ab : ∀ k : ℕ, ∃ (α : ℝ) (N : ℕ), ∀ y x, ‖a y x‖ * (1 + ‖x‖) ^ (k : ℝ) ≤ α * (1 + ‖y‖) ^ (N : ℝ)
variable {U : Subgroup (GF K n)} {φy : ArchimedeanRowVector K (Fin n) → G K n → ℂ} {a : ArchimedeanRowVector K (Fin n) → ArchimedeanRowVector K (Fin n) → ℂ} {z z₂ : ℂ}
  {μ : Measure (G K n)} {DP DN : Set (G K n)} {L : ℕ} {σ : ℝ} {k₀ : ℕ} {C : ℝ} {b : (Fin n → FiniteAdeles₄ K) → ℂ} {M : ℝ} {φ₂ : G K n → ℂ}
theorem rp (y : ArchimedeanRowVector K (Fin n)) : 0 < 1 + ‖y‖ := by positivity
theorem enorm_ofReal_of_nonneg₃ (x : ℝ) (h : 0 ≤ x) : ‖(x : ℂ)‖ₑ = ENNReal.ofReal x := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg h]
theorem Ker.l1 (k : Ker U φy a z) (hb : IsBoundedLatticeSupported b L M) (h : LocalIntegrandEqualRank μ DP U L σ k₀ C) (s2 : IsSmoothBoundedCuspidal φ₂) {B'} (hB' : RightDerivativesBounded₂ 0 B' φ₂)
    (z2 : z₂.re = 0) (c2 : ∀ (τ : ℝ) g, φ₂ (scA (aI τ) * g) = Complex.exp (z₂ * τ) * φ₂ g) (r : ℕ) :
    ∃ C' : ℝ, ∀ y, ∫⁻ g in DP, ‖φy y g * φ₂ g‖ₑ * ‖pureTensor₃ (a y) b (lr g)‖ₑ * ENNReal.ofReal (ad g ^ σ) ∂μ ≤
      ENNReal.ofReal (C' * (1 + ‖y‖) ^ (-(r : ℝ))) := by
  obtain ⟨α, N, hα⟩ := k.ab k₀
  obtain ⟨β, hβ⟩ := k.sem k₀ (N + r)
  refine ⟨C * β * B' * (α * M), fun y => ?_⟩
  have := h (φy y) φ₂ _ B' (pureTensor₃ (a y) b) _ (z + z₂) (k.sc y) (k.fix y) (hβ y) s2 hB'
    (bd_of hb (by positivity) (hα y)) (by simp [k.z0, z2]) fun τ g => by
      rw [k.cen, c2, add_mul, Complex.exp_add]; ring
  refine this.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  have e : (1 + ‖y‖) ^ (-((N + r : ℕ) : ℝ)) * (1 + ‖y‖) ^ (N : ℝ) = (1 + ‖y‖) ^ (-(r : ℝ)) := by
    rw [← Real.rpow_add (rp y)]; congr 1; push_cast; ring
  linear_combination (C * β * B' * α * M) * e
def Φ₁ (a : ArchimedeanRowVector K (Fin n) → ℂ) (b : (Fin n → FiniteAdeles₄ K) → ℂ) (k : ℕ) : AdelicRowVector K (Fin n) → ℂ :=
  pureTensor₃ (fun x => a x ^ 2 * (((1 + ‖x‖) ^ (k : ℝ) : ℝ) : ℂ)) (fun x => (‖b x‖ : ℂ))
theorem IsBoundedLatticeSupported.norm (hb : IsBoundedLatticeSupported b L M) : IsBoundedLatticeSupported (fun x => (‖b x‖ : ℂ)) L M :=
  ⟨Complex.continuous_ofReal.comp hb.cont.norm, fun x => by simpa using hb.bd x, fun x e => hb.lev x (by simpa using e)⟩
theorem Ker.l2 (k : Ker U φy a z) (hb : IsBoundedLatticeSupported b L M) (h : LocalIntegrandEqualRank μ DP U L σ k₀ C) (r : ℕ) :
    ∃ C' : ℝ, ∀ y, ∫⁻ g in DP, ‖φy y g‖ₑ ^ 2 * ‖Φ₁ (a y) b k₀ (lr g)‖ₑ * ENNReal.ofReal (ad g ^ σ) ∂μ ≤
      ENNReal.ofReal (C' * (1 + ‖y‖) ^ (-(2 * r : ℝ))) := by
  obtain ⟨α, N, hα⟩ := k.ab k₀
  obtain ⟨β, hβ⟩ := k.sem k₀ (N + r)
  refine ⟨C * β ^ 2 * (α ^ 2 * M), fun y => ?_⟩
  have bd : Bd L k₀ ((α * (1 + ‖y‖) ^ (N : ℝ)) ^ 2 * M) (Φ₁ (a y) b k₀) := bd_of hb.norm (by positivity) fun x => by
    have q := hα y x
    have p : 0 < (1 + ‖x‖) ^ (k₀ : ℝ) := Real.rpow_pos_of_pos (rp x) _
    have e : ‖a y x ^ 2 * (((1 + ‖x‖) ^ (k₀ : ℝ) : ℝ) : ℂ)‖ * (1 + ‖x‖) ^ (k₀ : ℝ) = (‖a y x‖ * (1 + ‖x‖) ^ (k₀ : ℝ)) ^ 2 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos p]; ring
    rw [e]
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) p.le) q 2
  refine (h.sq (k.sc y) (k.fix y) (hβ y) k.z0 (k.cen y) bd).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  have e : (1 + ‖y‖) ^ (-((N + r : ℕ) : ℝ)) * (1 + ‖y‖) ^ (N : ℝ) = (1 + ‖y‖) ^ (-(r : ℝ)) := by
    rw [← Real.rpow_add (rp y)]; congr 1; push_cast; ring
  have e2 : (1 + ‖y‖) ^ (-(2 * r : ℝ)) = (1 + ‖y‖) ^ (-(r : ℝ)) * (1 + ‖y‖) ^ (-(r : ℝ)) := by
    rw [← Real.rpow_add (rp y)]; congr 1; ring
  rw [e2, ← e]; ring
def wP (b : (Fin n → FiniteAdeles₄ K) → ℂ) (σ e : ℝ) (g : G K n) : ℝ≥0∞ :=
  ENNReal.ofReal (‖b (fin (lr g))‖ * (1 + ‖inf (lr g)‖) ^ e * ad g ^ σ)
def AK' (φy : ArchimedeanRowVector K (Fin n) → G K n → ℂ) (a : ArchimedeanRowVector K (Fin n) → ArchimedeanRowVector K (Fin n) → ℂ) (g : G K n) : ℂ :=
  ∫ y, φy y g * a y (inf (lr g)) ∂μI K (Fin n)
theorem inf_cont : Continuous (inf : AdelicRowVector K (Fin n) → ArchimedeanRowVector K (Fin n)) :=
  continuous_pi fun i => continuous_fst.comp (continuous_apply i)
theorem fin_cont : Continuous (fin : AdelicRowVector K (Fin n) → Fin n → FiniteAdeles₄ K) :=
  continuous_pi fun i => continuous_snd.comp (continuous_apply i)
theorem continuous_lastRowWeight (hb : IsBoundedLatticeSupported b L M) (σ e : ℝ) : Continuous fun g : G K n => ‖b (fin (lr g))‖ * (1 + ‖inf (lr g)‖) ^ e * ad g ^ σ := by
  have l : Continuous (lr : G K n → _) := C2.lr_cont
  have p : Continuous (ad : G K n → ℝ) := RankinSelbergTheory.ad_cont
  refine ((hb.cont.comp (fin_cont.comp l)).norm.mul ?_).mul (p.rpow_const fun g => .inl (RankinSelbergTheory.ad_pos g).ne')
  exact ((continuous_const.add (inf_cont.comp l).norm).rpow_const fun g => .inl (rp _).ne')
theorem measurable_lastRowWeight (hb : IsBoundedLatticeSupported b L M) (σ e : ℝ) : Measurable (wP b σ e : G K n → ℝ≥0∞) :=
  (continuous_lastRowWeight hb σ e).measurable.ennreal_ofReal
theorem Ker.cont_g (k : Ker U φy a z) : Continuous fun p : ArchimedeanRowVector K (Fin n) × G K n => φy p.1 p.2 * a p.1 (inf (lr p.2)) :=
  k.joint.mul (k.ja.comp (continuous_fst.prodMk ((inf_cont.comp C2.lr_cont).comp continuous_snd)))
theorem y_int (r : ℕ) (h : Module.finrank ℝ (ArchimedeanRowVector K (Fin n)) < r) : Integrable (fun y : ArchimedeanRowVector K (Fin n) => (1 + ‖y‖) ^ (-(r : ℝ))) (μI K (Fin n)) :=
  integrable_one_add_norm (by exact_mod_cast h)
theorem Ker.A2 [SFinite μ] (k : Ker U φy a z) (hb : IsBoundedLatticeSupported b L M) (h : LocalIntegrandEqualRank μ DP U L σ k₀ C) :
    ∫⁻ g in DP, ‖AK' φy a g‖ₑ ^ 2 * wP b σ k₀ g ∂μ ≠ ∞ := by
  set r : ℕ := Module.finrank ℝ (ArchimedeanRowVector K (Fin n)) + 1 with hr
  obtain ⟨C', hC'⟩ := k.l2 hb h (2 * r)
  let v : ArchimedeanRowVector K (Fin n) → ℝ≥0∞ := fun y => ENNReal.ofReal ((1 + ‖y‖) ^ (r : ℝ))
  have vm : Measurable v := ((continuous_const.add continuous_norm).rpow_const fun y => .inl (rp y).ne').measurable.ennreal_ofReal
  have v0 : ∀ y, v y ≠ 0 := fun y => by simpa [v] using Real.rpow_pos_of_pos (rp y) (r : ℝ)
  have v1 : ∀ y, v y ≠ ∞ := fun y => ENNReal.ofReal_ne_top
  set c := ∫⁻ y, ((v y)⁻¹) ^ 2 ∂μI K (Fin n) with hc
  have c1 : c ≠ ∞ := by
    refine ne_top_of_le_ne_top ((y_int r (by omega)).lintegral_lt_top).ne (lintegral_mono fun y => ?_)
    have p : 1 ≤ (1 + ‖y‖) ^ (r : ℝ) := Real.one_le_rpow (by simp) (by positivity)
    have e : ((v y)⁻¹) ^ 2 = ENNReal.ofReal (((1 + ‖y‖) ^ (r : ℝ))⁻¹ ^ 2) := by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
    rw [e, Real.rpow_neg (rp y).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have q : ((1 + ‖y‖) ^ (r : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ p
    have q0 : 0 ≤ ((1 + ‖y‖) ^ (r : ℝ))⁻¹ := by positivity
    nlinarith
  have pt : ∀ g, ‖AK' φy a g‖ₑ ^ 2 ≤ c * ∫⁻ y, (‖φy y g * a y (inf (lr g))‖ₑ * v y) ^ 2 ∂μI K (Fin n) := fun g => by
    have hm : Measurable fun y => ‖φy y g * a y (inf (lr g))‖ₑ :=
      ((k.cont_g.comp (continuous_id.prodMk continuous_const)).enorm).measurable
    calc _ ≤ (∫⁻ y, ‖φy y g * a y (inf (lr g))‖ₑ ∂μI K (Fin n)) ^ 2 := pow_le_pow_left' (enorm_integral_le_lintegral_enorm _) 2
      _ ≤ _ := (cs_y hm vm v0 v1).trans_eq (mul_comm _ _)
  have lr' : Continuous fun p : G K n × ArchimedeanRowVector K (Fin n) => φy p.2 p.1 * a p.2 (inf (lr p.1)) := k.cont_g.comp continuous_swap
  have inner : ∀ y g, (‖φy y g * a y (inf (lr g))‖ₑ * v y) ^ 2 * wP b σ k₀ g =
      v y ^ 2 * (‖φy y g‖ₑ ^ 2 * ‖Φ₁ (a y) b k₀ (lr g)‖ₑ * ENNReal.ofReal (ad g ^ σ)) := fun y g => by
    have p1 : 0 ≤ (1 + ‖inf (lr g)‖) ^ (k₀ : ℝ) := (Real.rpow_pos_of_pos (rp _) _).le
    have p2 : 0 ≤ ad g ^ σ := (Real.rpow_pos_of_pos (RankinSelbergTheory.ad_pos g) _).le
    have e : ‖Φ₁ (a y) b k₀ (lr g)‖ₑ = ‖a y (inf (lr g))‖ₑ ^ 2 * ENNReal.ofReal ((1 + ‖inf (lr g)‖) ^ (k₀ : ℝ)) * ENNReal.ofReal ‖b (fin (lr g))‖ := by
      rw [Φ₁, pureTensor₃, enorm_mul, enorm_mul, enorm_pow, enorm_ofReal_of_nonneg₃ _ p1, enorm_ofReal_of_nonneg₃ _ (norm_nonneg _)]
    rw [e, wP, ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) p1), ENNReal.ofReal_mul (norm_nonneg _), enorm_mul]
    ring
  refine ne_top_of_le_ne_top ?_ (lintegral_mono fun g => mul_le_mul_left (pt g) _)
  have e1 : ∫⁻ g in DP, c * (∫⁻ y, (‖φy y g * a y (inf (lr g))‖ₑ * v y) ^ 2 ∂μI K (Fin n)) * wP b σ k₀ g ∂μ =
      c * ∫⁻ y, ∫⁻ g in DP, (‖φy y g * a y (inf (lr g))‖ₑ * v y) ^ 2 * wP b σ k₀ g ∂μ ∂μI K (Fin n) := by
    simp only [mul_assoc]
    rw [lintegral_const_mul' _ _ c1]
    congr 1
    have hm : AEMeasurable (Function.uncurry fun g y => (‖φy y g * a y (inf (lr g))‖ₑ * v y) ^ 2 * wP b σ k₀ g)
        ((μ.restrict DP).prod (μI K (Fin n))) :=
      (((lr'.enorm.measurable.mul (vm.comp measurable_snd)).pow_const 2).mul ((measurable_lastRowWeight hb σ k₀).comp measurable_fst)).aemeasurable
    rw [← lintegral_lintegral_swap hm]
    exact lintegral_congr fun g => (lintegral_mul_const' _ _ ENNReal.ofReal_ne_top).symm
  rw [e1]
  refine ENNReal.mul_ne_top c1 (ne_top_of_le_ne_top (((y_int (2 * r) (by omega)).const_mul C').lintegral_lt_top).ne (lintegral_mono fun y => ?_))
  simp only [inner]
  rw [lintegral_const_mul' _ _ (by simp [v])]
  refine (mul_le_mul_right (hC' y) _).trans ?_
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have q : ((1 + ‖y‖) ^ (r : ℝ)) ^ 2 * (1 + ‖y‖) ^ (-(2 * ((2 * r : ℕ) : ℝ))) = (1 + ‖y‖) ^ (-((2 * r : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (rp y).le, ← Real.rpow_add (rp y)]; congr 1; push_cast; ring
  linear_combination C' * q
end RankinSelbergTheory.EqualRankIntegral
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ComplexOrder Matrix.Norms.Operator ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.EqualRankIntegral
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable {U : Subgroup (GF K n)} {φy : ArchimedeanRowVector K (Fin n) → G K n → ℂ} {a : ArchimedeanRowVector K (Fin n) → ArchimedeanRowVector K (Fin n) → ℂ} {z z₂ : ℂ}
  {μ : Measure (G K n)} {DP DN : Set (G K n)} {L : ℕ} {σ : ℝ} {k₀ : ℕ} {C : ℝ} {b : (Fin n → FiniteAdeles₄ K) → ℂ} {M : ℝ} {φ₂ : G K n → ℂ}
instance gSC : SecondCountableTopology (G K n) := AutomorphicRepresentationsGL.secondCountable_adelic_group
instance gFC : FirstCountableTopology (G K n) := @TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _ _ gSC
instance gLC' : LocallyCompactSpace (G K n) := AutomorphicRepresentationsGL.locallyCompactSpace_adelic_group
instance gSig : SigmaCompactSpace (G K n) := @sigmaCompactSpace_of_locallyCompact_secondCountable _ _ gLC' gSC
theorem pInv_of_SC {φ : G K n → ℂ} (h : IsSmoothBoundedCuspidal φ) : IsMirabolicRationalInvariant φ := by
  rintro _ ⟨δ, -, rfl⟩ g; exact h.inv δ g
theorem norm_cpow_ad (g : G K n) (s : ℂ) : ‖((ad g : ℝ) : ℂ) ^ s‖ = ad g ^ s.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos (RankinSelbergTheory.ad_pos g) s
theorem ad_cpow_cont (s : ℂ) : Continuous fun g : G K n => ((ad g : ℝ) : ℂ) ^ s :=
  (Complex.continuous_ofReal.comp RankinSelbergTheory.ad_cont).cpow continuous_const fun g => Or.inl (by simpa using RankinSelbergTheory.ad_pos g)
theorem Ker.A_cont (k : Ker U φy a z) : Continuous (AK' φy a) := by
  obtain ⟨α, N, hα⟩ := k.ab 0
  set r : ℕ := Module.finrank ℝ (ArchimedeanRowVector K (Fin n)) + 1
  obtain ⟨β, hβ⟩ := k.sem 0 (N + r)
  refine continuous_of_dominated (bound := fun y => β * α * (1 + ‖y‖) ^ (-(r : ℝ))) (fun g => ?_) (fun g => .of_forall fun y => ?_)
    ((y_int r (by omega)).const_mul _) (.of_forall fun y => ?_)
  · exact (k.cont_g.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  · have e1 := norm_le_of_rightDerivativesBounded_zero (hβ y) g
    have e2 := hα y (inf (lr g))
    simp only [CharP.cast_eq_zero, Real.rpow_zero, mul_one] at e2
    rw [norm_mul]
    have p := rp y
    have e : (1 + ‖y‖) ^ (-((N + r : ℕ) : ℝ)) * (1 + ‖y‖) ^ (N : ℝ) = (1 + ‖y‖) ^ (-(r : ℝ)) := by
      rw [← Real.rpow_add p]; congr 1; push_cast; ring
    have b0 : 0 ≤ β * (1 + ‖y‖) ^ (-((N + r : ℕ) : ℝ)) := (norm_nonneg _).trans e1
    calc _ ≤ β * (1 + ‖y‖) ^ (-((N + r : ℕ) : ℝ)) * (α * (1 + ‖y‖) ^ (N : ℝ)) := mul_le_mul e1 e2 (norm_nonneg _) b0
      _ = _ := by rw [← e]; ring
  · exact k.cont_g.comp (continuous_const.prodMk continuous_id)
theorem Ker.A_P (k : Ker U φy a z) (hn : 0 < n) : IsMirabolicRationalInvariant (AK' φy a) := fun γ hγ g => by
  simp only [AK', C2.lr_P hn γ hγ g, pInv_of_SC (k.sc _) γ hγ g]
def ρE (b : (Fin n → FiniteAdeles₄ K) → ℂ) (s : ℂ) (g : G K n) : ℂ := b (fin (lr g)) * ((ad g : ℝ) : ℂ) ^ s
theorem lastRowWeight_mirabolic_invariant (hn : 0 < n) (σ e : ℝ) : IsMirabolicRationalInvariant (wP (K := K) (n := n) b σ e) := fun γ hγ g => by
  simp only [wP, C2.lr_P hn γ hγ g, C2.ad_P γ hγ g]
theorem lastRowWeight_unipotent_invariant (hn : 0 < n) (σ e : ℝ) : IsAdelicUnipotentInvariant (wP (K := K) (n := n) b σ e) := fun u hu g => by
  simp only [wP, C2.lr_N hn u hu g, C2.ad_N u hu g]
theorem ρE_P (hn : 0 < n) (s : ℂ) : IsMirabolicRationalInvariant (ρE (K := K) (n := n) b s) := fun γ hγ g => by
  simp only [ρE, C2.lr_P hn γ hγ g, C2.ad_P γ hγ g]
theorem ρE_N (hn : 0 < n) (s : ℂ) : IsAdelicUnipotentInvariant (ρE (K := K) (n := n) b s) := fun u hu g => by
  simp only [ρE, C2.lr_N hn u hu g, C2.ad_N u hu g]
theorem ρE_cont (hb : IsBoundedLatticeSupported b L M) (s : ℂ) : Continuous (ρE (K := K) (n := n) b s) :=
  (hb.cont.comp (fin_cont.comp C2.lr_cont)).mul (ad_cpow_cont s)
theorem ρE_sq (s : ℂ) (k : ℝ) (g : G K n) : ‖ρE b s g‖ₑ ^ 2 ≤ wP b s.re k g * wP b s.re (-k) g := by
  have p := rp (inf (lr g))
  have q : 0 ≤ ad g ^ s.re := (Real.rpow_pos_of_pos (RankinSelbergTheory.ad_pos g) _).le
  have e : ‖ρE b s g‖ₑ = ENNReal.ofReal (‖b (fin (lr g))‖ * ad g ^ s.re) := by
    rw [ρE, enorm_mul, ← ofReal_norm (((ad g : ℝ) : ℂ) ^ s), norm_cpow_ad, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  rw [e, wP, wP, ← ENNReal.ofReal_pow (mul_nonneg (norm_nonneg _) q), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have : (1 + ‖inf (lr g)‖) ^ k * (1 + ‖inf (lr g)‖) ^ (-k) = 1 := by rw [← Real.rpow_add p]; simp
  linear_combination (-(‖b (fin (lr g))‖ * ad g ^ s.re) ^ 2) * this
theorem B2 (h : LocalIntegrandEqualRank μ DP U L σ k₀ C) (hb : IsBoundedLatticeSupported b L M) {B₂ : ℝ} (s2 : IsSmoothBoundedCuspidal φ₂) (f2 : Fix U φ₂) (hB : RightDerivativesBounded₂ k₀ B₂ φ₂) (z2 : z₂.re = 0)
    (c2 : ∀ (τ : ℝ) g, φ₂ (scA (aI τ) * g) = Complex.exp (z₂ * τ) * φ₂ g) :
    ∫⁻ g in DP, ‖φ₂ g‖ₑ ^ 2 * wP b σ (-k₀) g ∂μ ≠ ∞ := by
  have bd : Bd L k₀ (1 * M) (pureTensor₃ (fun x => (((1 + ‖x‖) ^ (-(k₀ : ℝ)) : ℝ) : ℂ)) (fun x => (‖b x‖ : ℂ))) :=
    bd_of hb.norm (by positivity) fun x => by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos (rp x) _).le, ← Real.rpow_add (rp x)]; simp
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((le_of_eq (lintegral_congr fun g => ?_)).trans (h.sq s2 f2 hB z2 c2 bd))
  have p : 0 ≤ (1 + ‖inf (lr g)‖) ^ (-(k₀ : ℝ)) := (Real.rpow_pos_of_pos (rp _) _).le
  have q : 0 ≤ ad g ^ σ := (Real.rpow_pos_of_pos (RankinSelbergTheory.ad_pos g) _).le
  rw [wP, pureTensor₃, enorm_mul, enorm_ofReal_of_nonneg₃ _ p, enorm_ofReal_of_nonneg₃ _ (norm_nonneg _), ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) p),
    ENNReal.ofReal_mul (norm_nonneg _)]
  ring
theorem Ker.kernel_unfolding_whittaker_integral [μ.IsHaarMeasure] (hC : Chain) (hn : 0 < n) (hP : IsRationalFundamentalDomain (n - 1) μ DP) (hN : IsRationalFundamentalDomain 0 μ DN)
    (k : Ker U φy a z) (hb : IsBoundedLatticeSupported b L M) (h : LocalIntegrandEqualRank μ DP U L σ k₀ C) (s2 : IsSmoothBoundedCuspidal φ₂) (f2 : Fix U φ₂) (z2 : z₂.re = 0)
    (c2 : ∀ (τ : ℝ) g, φ₂ (scA (aI τ) * g) = Complex.exp (z₂ * τ) * φ₂ g) (β : Bool) (s : ℂ) (hs : s.re = σ) :
    Integrable (fun y => EqualRankIntegral₂ μ DP (φy y) φ₂ (pureTensor₃ (a y) b) s) (μI K (Fin n)) ∧
    IntegrableOn (fun g => PartialWhittakerCoefficient (χb K β) 1 (AK' φy a) g * PartialWhittakerCoefficient (χb K !β) 1 φ₂ g * ρE b s g) DN μ ∧
    ∫ y, EqualRankIntegral₂ μ DP (φy y) φ₂ (pureTensor₃ (a y) b) s ∂μI K (Fin n) =
      ∫ g in DN, PartialWhittakerCoefficient (χb K β) 1 (AK' φy a) g * PartialWhittakerCoefficient (χb K !β) 1 φ₂ g * ρE b s g ∂μ := by
  subst hs
  have : SigmaFinite μ := @MeasureTheory.Measure.IsHaarMeasure.sigmaFinite _ _ _ _ μ _ gSig
  obtain ⟨B₂, hB₂⟩ := s2.bd k₀
  have hB' : RightDerivativesBounded₂ 0 B₂ φ₂ := sem_of_le hB₂ (Nat.zero_le _)
  set r : ℕ := Module.finrank ℝ (ArchimedeanRowVector K (Fin n)) + 1 with hr
  obtain ⟨C', hC'⟩ := k.l1 hb h s2 hB' z2 c2 r
  let F : ArchimedeanRowVector K (Fin n) × G K n → ℂ := fun p => φy p.1 p.2 * φ₂ p.2 * (pureTensor₃ (a p.1) b (lr p.2) * ((ad p.2 : ℝ) : ℂ) ^ s)
  have Fc : Continuous F := (k.joint.mul (s2.cont.comp continuous_snd)).mul
    (((k.ja.comp (continuous_fst.prodMk ((inf_cont.comp C2.lr_cont).comp continuous_snd))).mul
      ((hb.cont.comp (fin_cont.comp C2.lr_cont)).comp continuous_snd)).mul ((ad_cpow_cont s).comp continuous_snd))
  have Fi : Integrable F ((μI K (Fin n)).prod (μ.restrict DP)) := by
    refine ⟨Fc.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ Fc.enorm.aemeasurable]
    refine lt_of_le_of_lt (lintegral_mono fun y => ?_) ((y_int r (by omega)).const_mul C').lintegral_lt_top
    refine le_trans (le_of_eq (lintegral_congr fun g => ?_)) (hC' y)
    simp only [F]
    rw [enorm_mul, enorm_mul, enorm_mul, ← ofReal_norm (((ad g : ℝ) : ℂ) ^ s), norm_cpow_ad]
    simp only [mul_assoc]
  have pc : IsMirabolicCuspidal (χb K β)⁻¹ φ₂ := by rw [← L2.χb_not]; exact C2.mirabolicCuspidal_of_cusp (L2.ps_χb _) s2.toCu
  obtain ⟨-, hI, heq⟩ := hC K n (χb K β) μ DP DN (AK' φy a) φ₂ (wP b s.re k₀) (wP b s.re (-k₀)) (ρE b s) hn (L2.ps_χb β)
    inferInstance hP hN k.A_cont s2.cont (k.A_P hn) (pInv_of_SC s2) (Or.inr pc) (measurable_lastRowWeight hb _ _) (measurable_lastRowWeight hb _ _)
    (ρE_cont hb s).measurable (lastRowWeight_mirabolic_invariant hn _ _) (lastRowWeight_mirabolic_invariant hn _ _) (ρE_P hn s) (lastRowWeight_unipotent_invariant hn _ _) (lastRowWeight_unipotent_invariant hn _ _) (ρE_N hn s)
    (fun g => ρE_sq s k₀ g) (k.A2 hb h) (B2 h hb s2 f2 hB₂ z2 c2)
  rw [L2.χb_not]
  refine ⟨Fi.integral_prod_left, hI, ?_⟩
  have sw := integral_integral_swap (f := fun y g => F (y, g)) Fi
  refine sw.trans ((setIntegral_congr_fun₀ ?_ fun g _ => ?_).trans heq)
  · exact hP.nullMeasurableSet
  · have e : ∀ y, F (y, g) = (φy y g * a y (inf (lr g))) * (φ₂ g * ρE b s g) := fun y => by
      simp only [F, pureTensor₃, ρE]; ring
    simp only [e]
    rw [integral_mul_const, AK']; ring
end RankinSelbergTheory.EqualRankIntegral
end
end
