import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanBounds.KernelBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanBounds.Bootstrap
import Gln.AutomorphicForms.GeneralLinear.GlobalArchimedeanVectors.Statement
import Gln.AutomorphicForms.GeneralLinear.HarishChandraFunction.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_endI
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.ArchimedeanWhittaker

open GeneralLinearForms.Proofs₂.ArchimedeanConvolutionBound
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem iter_le (ν : Measure (GL (Fin n) 𝕜)) [ν.IsHaarMeasure] (α) (hα : IsContinuousCompactSupport₅ α) (i : ℕ) (Ω : Set (GL (Fin n) 𝕜)) (hΩ : IsCompact Ω) :
    ∃ (Ω' : Set (GL (Fin n) 𝕜)) (A : ℝ≥0∞), IsCompact Ω' ∧ A ≠ ⊤ ∧ ∀ v, ∀ g ∈ Ω, ‖(cj ν (MonoidHom.id _) α)^[i + 1] v g‖ₑ ≤ A * ∫⁻ z in Ω', ‖v z‖ₑ ∂ν := by
  obtain ⟨A, hA, h⟩ := enorm_convolution_le_lintegral ν α hα
  induction i generalizing Ω with
  | zero =>
    have c := hΩ.mul hα.2.isCompact
    exact ⟨_, A, c, hA, fun v g hg => by simpa using h v 1 g _ c.measurableSet fun x hx => Set.mul_mem_mul hg hx⟩
  | succ i ih =>
    have c := hΩ.mul hα.2.isCompact
    obtain ⟨Ω', B, h1, h2, h3⟩ := ih _ c
    refine ⟨Ω', A * (B * ν _), h1, ENNReal.mul_ne_top hA (ENNReal.mul_ne_top h2 c.measure_ne_top), fun v g hg => ?_⟩
    have := h ((cj ν (MonoidHom.id _) α)^[i + 1] v) 1 g _ c.measurableSet fun x hx => Set.mul_mem_mul hg hx
    simp only [one_mul] at this
    rw [Function.iterate_succ_apply']
    refine this.trans ((mul_le_mul_right (setLIntegral_mono' c.measurableSet (h3 v)) _).trans (le_of_eq ?_))
    simp; ring

theorem iter_j {H : Type} [Group H] (ν : Measure (GL (Fin n) 𝕜)) (j : GL (Fin n) 𝕜 →* H) (α) (w : H → ℂ) (y : H) (hy : ∀ x, y * j x = j x * y) (i : ℕ) :
    (fun x => (cj ν j α)^[i] w (j x * y)) = (cj ν (MonoidHom.id _) α)^[i] fun x => w (j x * y) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    ext g; simp only [AdaptedFunctions.cj, MonoidHom.id_apply, map_mul, mul_assoc, hy]

variable {k : Type} [Field k] [NumberField k]

theorem cuspForm_exists_boundedContinuous {w : G k n → ℂ} (h : IsCuspForm w) : ∃ w' : AdelicBoundedContinuous k n, ⇑w' = w := by
  obtain ⟨C, hC⟩ := h.bdd
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup w h.cont C hC, rfl⟩

theorem norm_eq_one_of_cuspForm_eigen {w : G k n → ℂ} (h : IsCuspForm w) (z : G k n) (e : ℂ) (he : ∀ g, w (z * g) = e * w g) : ‖e‖ = 1 := by
  obtain ⟨w', rfl⟩ := cuspForm_exists_boundedContinuous h
  have p : 0 < ‖w'‖ := norm_pos_iff.2 (by rintro rfl; exact h.ne rfl)
  have a : ‖w'‖ ≤ ‖e‖ * ‖w'‖ := (BoundedContinuousFunction.norm_le (by positivity)).2 fun g => by
    have := he (z⁻¹ * g)
    rw [mul_inv_cancel_left] at this
    rw [this, norm_mul]; gcongr; exact w'.norm_coe_le_norm _
  have a1 : 1 ≤ ‖e‖ := by nlinarith
  have b : ‖w'‖ ≤ ‖w'‖ / ‖e‖ := (BoundedContinuousFunction.norm_le (by positivity)).2 fun g => by
    rw [le_div_iff₀' (by linarith), ← norm_mul, ← he]; exact w'.norm_coe_le_norm _
  rw [le_div_iff₀ (by linarith)] at b
  nlinarith

variable [AdeleTopologyProperties k]

theorem exists_boundedContinuous_iterate_convolution (cjC : GlobalArchimedeanVectors.ArchimedeanConvolutionPreservesLevel) (P : AdelicFactorPlace k 𝕜) (ν : Measure (GL (Fin n) 𝕜)) (α) (hP : P.Inf) (hν : IsBiInvariantHaarMeasure ν) (hα : IsContinuousCompactSupport₅ α) (w : AdelicBoundedContinuous k n) (i : ℕ) :
    ∃ w' : AdelicBoundedContinuous k n, ⇑w' = (cj ν P.j α)^[i] w ∧ (∀ M, Lev Set.univ M w → Lev Set.univ M w') ∧ co 1 0 w' = (cj ν P.j α)^[i] (co 1 0 w) := by
  induction i with
  | zero => exact ⟨w, rfl, fun _ h => h, rfl⟩
  | succ i ih =>
    obtain ⟨w₁, a1, a2, a3⟩ := ih
    obtain ⟨w₂, b1, b2, -, b3⟩ := (cjC k 𝕜 P n ν α hP hν hα).1 w₁
    exact ⟨w₂, by rw [b1, a1, Function.iterate_succ_apply'], fun M h => b2 M (a2 M h), by rw [b3, a3, Function.iterate_succ_apply']⟩

theorem iter_cl (cjC : GlobalArchimedeanVectors.ArchimedeanConvolutionPreservesLevel) (ipT : ClassAdmissibility.ClassInnerProductProperties) (P : AdelicFactorPlace k 𝕜) (ν : Measure (GL (Fin n) 𝕜)) (α) (hP : P.Inf) (hν : IsBiInvariantHaarMeasure ν) (hα : IsContinuousCompactSupport₅ α) (hs : (fun x => conj (α x⁻¹)) = α)
    (h φ hφ) (p : G k n → ℂ) (hp : InCuspidalClass ⟨n, h, φ, hφ⟩ p) (h0 : cj ν P.j α p ≠ 0) : (∀ i, InCuspidalClass ⟨n, h, φ, hφ⟩ ((cj ν P.j α)^[i] p)) ∧
    ∀ i w, InCuspidalClass ⟨n, h, φ, hφ⟩ w ∨ w = 0 → ip w ((cj ν P.j α)^[i] p) = ip ((cj ν P.j α)^[i] w) p ∧ (InCuspidalClass ⟨n, h, φ, hφ⟩ ((cj ν P.j α)^[i] w) ∨ (cj ν P.j α)^[i] w = 0) := by
  have c := (cjC k 𝕜 P n ν α hP hν hα).2 h φ hφ
  rw [hs] at c
  have z : ∀ w : G k n → ℂ, ip w 0 = 0 ∧ ip 0 w = 0 := fun w => by simp [ip]
  have z' : cj ν P.j α (0 : G k n → ℂ) = 0 := by ext; simp [AdaptedFunctions.cj]
  have a : ∀ i, InCuspidalClass ⟨n, h, φ, hφ⟩ ((cj ν P.j α)^[i] p) ∧ cj ν P.j α ((cj ν P.j α)^[i] p) ≠ 0 := by
    intro i
    induction i with
    | zero => exact ⟨hp, h0⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      have b := (c _ ih.1).1 ih.2
      refine ⟨b, fun e => (ipT k _ _ _ b b).2.2 ?_⟩
      exact ((c _ ih.1).2 _ b).trans (by rw [e]; exact (z _).1)
  refine ⟨fun i => (a i).1, fun i => ?_⟩
  induction i with
  | zero => exact fun w hw => ⟨rfl, hw⟩
  | succ i ih =>
    rintro w (hw | rfl)
    · have := ih (cj ν P.j α w) (or_iff_not_imp_right.2 (c w hw).1)
      refine ⟨?_, this.2⟩
      rw [Function.iterate_succ_apply', ← (c w hw).2 _ (a i).1]; exact this.1
    · rw [Function.iterate_fixed z']; exact ⟨(z _).2.trans (z _).2.symm, .inr rfl⟩

theorem whittakerCoefficient_bound_of_cuspForm (hm : ReductionTheory.St_mat) (pc : PoincareParseval.AllPlaceFactorProperties) (cusp : AdelicAnalysis.St_cusp) (coC : EisensteinSums.MirabolicCoefficientProperties) (cjC : GlobalArchimedeanVectors.ArchimedeanConvolutionPreservesLevel) (P : AdelicFactorPlace k 𝕜) (ν : Measure (GL (Fin n) 𝕜)) (hP : P.Inf) (hν : IsBiInvariantHaarMeasure ν) (l)
    (p : G k n → ℂ) (hp : IsCuspForm p) (hw : WkI ν P.j l p) (y : G k n) (hy : P.π y = 1) : IsWeakWhittakerFunction ν l fun g => co 1 0 p (P.j g * y) := by
  have A := pc k 𝕜 P n
  obtain ⟨c1, -, c2, -⟩ := coC k n 1 p n hp.cont ((cusp k n p).1 hp).1 0 (Nat.zero_le _)
  refine ⟨c1.comp (A.cont.1.mul continuous_const), fun x g hx => ?_, hw.1, fun F hF g => ?_⟩
  · simp only [map_mul, mul_assoc]
    rw [c2 _ _ (((hm _ n).z0 _).2.2.1.1 (A.uni.1 x hx).1), (A.uni.1 x hx).2, map_one, one_mul, hP.psi]
  · obtain ⟨w, rfl⟩ := cuspForm_exists_boundedContinuous hp
    obtain ⟨w', b1, -, -, b3⟩ := (cjC k 𝕜 P n ν F hP hν hF.1).1 w
    have e : ⇑w' = fun _ => 0 := by rw [b1]; exact funext (hw.2 F hF)
    have := congrFun (iter_j ν P.j F (co 1 0 w) y (fun x => A.commuteOfProjEqOne y x hy) 1) g
    simp only [Function.iterate_one] at this
    rw [← this, ← b3]
    obtain ⟨w₀, d1, -, -, d3⟩ := (cjC k 𝕜 P n ν 0 hP hν ⟨continuous_const, HasCompactSupport.zero⟩).1 w
    have : ⇑w₀ = fun _ => 0 := by rw [d1]; ext; simp [AdaptedFunctions.cj]
    rw [e, ← this, d3]; simp [AdaptedFunctions.cj]

end GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_endI
