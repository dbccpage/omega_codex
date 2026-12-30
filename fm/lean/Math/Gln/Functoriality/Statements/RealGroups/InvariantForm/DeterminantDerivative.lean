import Gln.Functoriality.Statements.RealGroups.InvariantForm.ProductForm
import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.LieAction
import Gln.Functoriality.Statements.AutomorphicForms.CentralCharacter.DeterminantTwistGrowth
import Gln.Functoriality.Statements.AutomorphicRepresentations.CapelliCasimir
import Gln.Functoriality.Statements.AutomorphicForms.FiniteVectors.InvariantPairing
import Gln.Functoriality.Statements.AutomorphicForms.Growth.PeterssonPairing
import Gln.Functoriality.Statements.AutomorphicForms.Growth.SiegelSet
import Gln.Functoriality.Statements.AutomorphicForms.FiniteVectors.StableMain
import Gln.Functoriality.Statements.AutomorphicForms.FiniteVectors.TestFunctions
import Gln.Functoriality.Statements.AutomorphicForms.FiniteVectors.Irreducible
import Gln.Functoriality.Statements.AutomorphicRepresentations.KFiniteVectors
section
open NumberField Matrix Finset
open scoped Classical ComplexConjugate Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace InducedModule.TensorHermitianForm
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepComparison (Fa)
open AutomorphicRepComparison.DeterminantTwist₂ (cx)
open RamanujanSelberg (GK GLFin)
section det
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem expG_val₂ (Y : Matrix (Fin n) (Fin n) 𝕜) (t : ℝ) : (matrixExpGL Y t).val = NormedSpace.exp (t • Y) := by
  change NormedSpace.exp ((t : 𝕜) • Y) = _
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
def ent (a b : Fin n) : Matrix (Fin n) (Fin n) 𝕜 →L[ℝ] 𝕜 :=
  ⟨⟨⟨fun M => M a b, fun _ _ => rfl⟩, fun _ _ => rfl⟩, continuous_id.matrix_elem a b⟩
theorem ent_d (Y : Matrix (Fin n) (Fin n) 𝕜) (a b : Fin n) :
    HasDerivAt (fun t : ℝ => (matrixExpGL Y t).val a b) (Y a b) 0 := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) Y (0 : ℝ)
  have := (ent a b).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at this
  have e : (fun t : ℝ => (matrixExpGL Y t).val a b) = (ent a b) ∘ fun u : ℝ => NormedSpace.exp (u • Y) :=
    funext fun t => by simp only [expG_val₂]; rfl
  rw [e]; exact this
theorem det_d (Y : Matrix (Fin n) (Fin n) 𝕜) : HasDerivAt (fun t : ℝ => (matrixExpGL Y t).val.det) Y.trace 0 := by
  have e0 : ∀ a b, (matrixExpGL Y 0).val a b = if a = b then 1 else 0 := fun a b => by
    rw [expG_val₂]; simp [Matrix.one_apply]
  have hp (σ : Equiv.Perm (Fin n)) : HasDerivAt (fun t : ℝ => ∏ i, (matrixExpGL Y t).val (σ i) i)
      (∑ k, (∏ i ∈ univ.erase k, (matrixExpGL Y 0).val (σ i) i) • Y (σ k) k) 0 :=
    HasDerivAt.fun_finsetProd fun i _ => ent_d Y (σ i) i
  have hs := HasDerivAt.fun_sum (u := univ) fun (σ : Equiv.Perm (Fin n)) _ => (hp σ).const_mul (((Equiv.Perm.sign σ : ℤ) : 𝕜))
  simp only [e0] at hs
  have e : (fun t : ℝ => (matrixExpGL Y t).val.det) = fun y => ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ i, (matrixExpGL Y y).val (σ i) i :=
    funext fun t => Matrix.det_apply' _
  rw [e]
  refine hs.congr_deriv ?_
  rw [Finset.sum_eq_single 1]
  · simp [Matrix.trace]
  · intro σ _ ne
    rw [Finset.sum_eq_zero, mul_zero]
    intro k _
    obtain ⟨i, hi, hk⟩ : ∃ i ∈ univ.erase k, σ i ≠ i := by
      by_contra hc
      have hc' : ∀ i, i ≠ k → σ i = i := fun i h => by_contra fun h' => hc ⟨i, by simp [h], h'⟩
      refine ne (Equiv.ext fun i => ?_)
      by_cases q : i = k
      · subst q
        by_contra h'
        exact h' (σ.injective (hc' _ h'))
      · exact hc' i q
    rw [Finset.prod_eq_zero hi (if_neg hk), zero_smul]
  · simp
theorem nrm_d (Y : Matrix (Fin n) (Fin n) 𝕜) :
    HasDerivAt (fun t : ℝ => ‖(matrixExpGL Y t).val.det‖) (RCLike.re Y.trace) 0 := by
  have d := det_d Y
  have e1 : (matrixExpGL Y 0).val.det = 1 := by rw [expG_val₂]; simp
  have r := (RCLike.reCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) d
  have m := (RCLike.imCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) d
  have q := ((r.mul r).add (m.mul m)).sqrt (by simp [e1])
  have e : (fun t : ℝ => ‖(matrixExpGL Y t).val.det‖) = fun t => √(((RCLike.reCLM (K := 𝕜)) ∘ fun t : ℝ => (matrixExpGL Y t).val.det) t * ((RCLike.reCLM (K := 𝕜)) ∘ fun t : ℝ => (matrixExpGL Y t).val.det) t + ((RCLike.imCLM (K := 𝕜)) ∘ fun t : ℝ => (matrixExpGL Y t).val.det) t * ((RCLike.imCLM (K := 𝕜)) ∘ fun t : ℝ => (matrixExpGL Y t).val.det) t) :=
    funext fun t => by
      simp only [Function.comp, RCLike.reCLM_apply, RCLike.imCLM_apply]
      rw [← RCLike.normSq_apply, RCLike.normSq_eq_def', Real.sqrt_sq (norm_nonneg _)]
  rw [e]
  refine q.congr_deriv ?_
  simp [e1]
end det
section cx
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {𝕜 : Type} [RCLike 𝕜] {j : GLFin n 𝕜 →* GK K n}
theorem hasDerivAt_cx_expG (A : AutomorphicRepComparison.CapelliCasimir₂.RestrictsAbsDet j) (x : ℝ) (Y : Matrix (Fin n) (Fin n) 𝕜) :
    HasDerivAt (fun t : ℝ => cx x (j (matrixExpGL Y t)))
      (((x * Module.finrank ℝ 𝕜 * RCLike.re Y.trace : ℝ)) : ℂ) 0 := by
  have e1 : ‖(matrixExpGL Y 0).val.det‖ = 1 := by rw [expG_val₂]; simp
  have d := ((nrm_d Y).pow (Module.finrank ℝ 𝕜)).rpow_const (p := x) (Or.inl (by simp [e1]))
  have e : (fun t : ℝ => cx x (j (matrixExpGL Y t))) = fun t => (((‖(matrixExpGL Y t).val.det‖ ^ Module.finrank ℝ 𝕜) ^ x : ℝ) : ℂ) :=
    funext fun t => by
      rw [cx, A, Complex.ofReal_cpow (by positivity)]
  rw [e]
  refine d.ofReal_comp.congr_deriv ?_
  simp [e1]
  ring
end cx
end InducedModule.TensorHermitianForm
end
end
section
open NumberField Matrix MeasureTheory
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace InducedModule.TensorHermitianForm
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SymplecticTransfer (rt)
open AutomorphicRepComparison (Fa fin IsModerateCuspFunction IsAdelicLieCompactSubmodule)
open RamanujanSelberg (GK GLFin ipK PairsWithCuspidal)
section ip
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {μ : Measure (G1 K (Fin n))} {D : Set (G1 K (Fin n))}
structure PeterssonProductData (μ : Measure (G1 K (Fin n))) (D : Set (G1 K (Fin n))) (F : Submodule ℂ (Fa K n)) : Prop where
  int : ∀ f ∈ F, ∀ g ∈ F, IntegrableOn (fun y : G1 K (Fin n) => f y.1 * conj (g y.1)) D μ
  inv : ∀ k, ∀ f ∈ F, ∀ g ∈ F, ipK μ D (rt k f) (rt k g) = ipK μ D f g
  pos : ∀ f ∈ F, ipK μ D f f = 0 → f = 0
  skR : ∀ w X, ∀ f ∈ F, ∀ g ∈ F, ipK μ D (lieDerivativeAlong (jR w) X f) g + ipK μ D f (lieDerivativeAlong (jR w) X g) = 0
  skC : ∀ w X, ∀ f ∈ F, ∀ g ∈ F, ipK μ D (lieDerivativeAlong (jC w) X f) g + ipK μ D f (lieDerivativeAlong (jC w) X g) = 0
theorem exists_un_of_unitary (hn : 0 < n) (ρ : Cusp K (Fin n)) (hu : ρ.Unitary) : ∃ μ D, PeterssonProductData μ D (fin ρ) := by
  obtain ⟨-, μ, D, hμ, hD, hc⟩ := ρ.2
  obtain ⟨s, sr, sc⟩ := hu
  have p : PairsWithCuspidal (0 : Fa K n) ρ μ D := ⟨hμ, hD, hc, s, sr, sc, AutomorphicRepComparison.InvariantPairing.cen_le sc ((Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.zero_mem _))⟩
  have hu' : ρ.Unitary := ⟨s, sr, sc⟩
  obtain ⟨e, st, -⟩ := AutomorphicRepComparison.u1 K n hn ρ
  have m : ∀ {f}, f ∈ fin ρ → f ∈ ρ.fin := fun {f} h => e ▸ h
  have sC : ∀ {f}, f ∈ fin ρ → RankinSelbergTheory.IsSmoothBoundedCuspidal f := fun h => AutomorphicRepComparison.u2 K n hn ρ hu' _ (m h)
  have cC : ∀ {f}, f ∈ fin ρ → IsModerateCuspFunction f := fun h => AutomorphicRepComparison.InvariantPairing.cm_fin hn p (m h) (sC h)
  have P : ∀ {f g}, f ∈ fin ρ → g ∈ fin ρ → _ := fun {f g} a c => AutomorphicRepComparison.pair AutomorphicRepComparison.mgB K n hn μ D ⟨hμ, hD⟩ f g (cC a) (sC c)
    (AutomorphicRepComparison.InvariantPairing.sameSplitCentreAction_of_pairable (AutomorphicRepComparison.InvariantPairing.pairable_of_mem p (m a).1) (m c).1)
  refine ⟨μ, D, ⟨fun f a g c => (P a c).1, fun k f a g c => (P a c).2.1 k, fun f a z => AutomorphicRepComparison.InvariantPairing.pos_fin hn p (m a) z, ?_, ?_⟩⟩
  · intro w X f a g c
    exact (P a c).2.2.1.1 w X (sC a).sm (cC ((st f a).1.1 w X)) (sC ((st g c).1.1 w X))
  · intro w X f a g c
    exact ((P a c).2.2.1.2 w).1 X (sC a).sm (cC ((st f a).1.2 w |>.1 X)) (sC ((st g c).1.2 w |>.1 X))
variable {F : Submodule ℂ (Fa K n)}
theorem un_ipK_add_left (u : PeterssonProductData μ D F) {a a' c} (ha : a ∈ F) (ha' : a' ∈ F) (hc : c ∈ F) :
    ipK μ D (a + a') c = ipK μ D a c + ipK μ D a' c := by
  simp only [ipK, Pi.add_apply, add_mul]
  exact integral_add (u.int a ha c hc) (u.int a' ha' c hc)
theorem conj_ipK_eq_swap (a c : Fa K n) : conj (ipK μ D a c) = ipK μ D c a := by
  simp only [ipK]
  rw [← integral_conj]
  simp [mul_comm]
theorem un_ipK_add_right (u : PeterssonProductData μ D F) {a c c'} (ha : a ∈ F) (hc : c ∈ F) (hc' : c' ∈ F) :
    ipK μ D a (c + c') = ipK μ D a c + ipK μ D a c' := by
  rw [← conj_ipK_eq_swap, un_ipK_add_left u hc hc' ha, map_add, conj_ipK_eq_swap, conj_ipK_eq_swap]
theorem ipK_smul_left (z : ℂ) (a c : Fa K n) : ipK μ D (z • a) c = z * ipK μ D a c := by
  simp only [ipK, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul _ _
theorem ipK_smul_right_conj (z : ℂ) (a c : Fa K n) : ipK μ D a (z • c) = conj z * ipK μ D a c := by
  rw [← conj_ipK_eq_swap, ipK_smul_left, map_mul, conj_ipK_eq_swap]
theorem un_ipK_self_re_pos (u : PeterssonProductData μ D F) {f} (hf : f ∈ F) (h0 : f ≠ 0) : 0 < (ipK μ D f f).re := by
  have e : ipK μ D f f = ((∫ y in D, Complex.normSq (f y.1) ∂μ : ℝ) : ℂ) := by
    rw [ipK, ← integral_complex_ofReal]
    exact integral_congr_ae (.of_forall fun y => by simp [Complex.normSq_eq_conj_mul_self, mul_comm])
  have nn : 0 ≤ ∫ y in D, Complex.normSq (f y.1) ∂μ := integral_nonneg fun y => Complex.normSq_nonneg _
  rw [e, Complex.ofReal_re]
  refine lt_of_le_of_ne nn fun h => h0 (u.pos f hf ?_)
  rw [e, ← h]; simp
def fm (u : PeterssonProductData μ D F) (p : Fa K n →ₗ[ℂ] Fa K n) (hp : ∀ a, p a ∈ F) : Fa K n →ₗ⋆[ℂ] Fa K n →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun a c => ipK μ D (p c) (p a))
    (fun a a' c => by rw [map_add, un_ipK_add_right u (hp _) (hp _) (hp _)])
    (fun z a c => by rw [map_smul, ipK_smul_right_conj]; rfl)
    (fun a c c' => by rw [map_add, un_ipK_add_left u (hp _) (hp _) (hp _)])
    (fun z a c => by rw [map_smul, ipK_smul_left]; rfl)
theorem fm_apply₂ (u : PeterssonProductData μ D F) (p : Fa K n →ₗ[ℂ] Fa K n) (hp : ∀ a, p a ∈ F) (a c) : fm u p hp a c = ipK μ D (p c) (p a) := rfl
end ip
end InducedModule.TensorHermitianForm
end
end
section
open NumberField Matrix MeasureTheory
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace InducedModule.TensorHermitianForm
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SymplecticTransfer (rt)
open AutomorphicRepComparison (Fa fin IsModerateCuspFunction IsAdelicLieCompactSubmodule HasDeterminantExponent)
open AutomorphicRepComparison.DeterminantTwist₂ (cx)
open InducedModule.Stab (IsLinearOneParameterFlow)
open RamanujanSelberg (GK GLFin ipK PairsWithCuspidal)
section one
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {𝕜 : Type} [RCLike 𝕜] {j : GLFin n 𝕜 →* GK K n}
  {μ : Measure (G1 K (Fin n))} {D : Set (G1 K (Fin n))}
theorem ex0 (Y : Matrix (Fin n) (Fin n) 𝕜) : matrixExpGL Y 0 = 1 := Units.ext (by
  rw [expG_val₂]; simp)
theorem lie_u (hj : IsLinearOneParameterFlow j) (A : AutomorphicRepComparison.CapelliCasimir₂.RestrictsAbsDet j) (y : ℝ) (Y : Matrix (Fin n) (Fin n) 𝕜) {φ : Fa K n} (hs : RankinSelbergTheory.Sm φ) :
    lieDerivativeAlong j Y (mulFn (cx y) φ) = mulFn (cx y) (lieDerivativeAlong j Y φ) +
      (((y * Module.finrank ℝ 𝕜 * RCLike.re Y.trace : ℝ)) : ℂ) • mulFn (cx y) φ := funext fun g => by
  have a := InducedModule.Stab.hd hj hs Y g
  have b := hasDerivAt_cx_expG A y Y
  have c : HasDerivAt (fun t : ℝ => cx y g * (cx y (j (matrixExpGL Y t)) * φ (g * j (matrixExpGL Y t)))) _ 0 := (b.mul a).const_mul (cx y g)
  have e : (fun t : ℝ => mulFn (cx y) φ (g * j (matrixExpGL Y t))) =
      fun t => cx y g * (cx y (j (matrixExpGL Y t)) * φ (g * j (matrixExpGL Y t))) := funext fun t => by
    rw [AutomorphicRepComparison.DeterminantTwist₂.mulFn_absDetPow_apply, AutomorphicRepComparison.DeterminantTwist₂.absDetPow_mul, mul_assoc]
  have c1 : cx y (1 : GK K n) = 1 := AutomorphicRepComparison.DeterminantTwist₂.absDetPow_eq_one (by rw [adelicDet_one, ideleNorm_one₂])
  change deriv (fun t : ℝ => mulFn (cx y) φ (g * j (matrixExpGL Y t))) 0 = _
  rw [e, c.deriv]
  simp only [ex0, map_one, mul_one, c1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, AutomorphicRepComparison.DeterminantTwist₂.mulFn_absDetPow_apply, one_mul]
  ring
variable {F V : Submodule ℂ (Fa K n)}
theorem dv (u : PeterssonProductData μ D F) (hj : IsLinearOneParameterFlow j) (A : AutomorphicRepComparison.CapelliCasimir₂.RestrictsAbsDet j) (y : ℝ) (Y : Matrix (Fin n) (Fin n) 𝕜)
    (hF : ∀ φ ∈ V, mulFn (cx y) φ ∈ F) (hV : ∀ φ ∈ V, lieDerivativeAlong j Y φ ∈ V) (hs : ∀ φ ∈ V, RankinSelbergTheory.Sm φ)
    (sk : ∀ f ∈ F, ∀ g ∈ F, ipK μ D (lieDerivativeAlong j Y f) g + ipK μ D f (lieDerivativeAlong j Y g) = 0) {φ ψ : Fa K n} (h1 : φ ∈ V) (h2 : ψ ∈ V) :
    ipK μ D (mulFn (cx y) ψ) (mulFn (cx y) (lieDerivativeAlong j Y φ)) + ipK μ D (mulFn (cx y) (lieDerivativeAlong j Y ψ)) (mulFn (cx y) φ) =
      ((-2 * y * Module.finrank ℝ 𝕜 * RCLike.re Y.trace : ℝ) : ℂ) * ipK μ D (mulFn (cx y) ψ) (mulFn (cx y) φ) := by
  have s := sk _ (hF φ h1) _ (hF ψ h2)
  rw [lie_u hj A y Y (hs φ h1), lie_u hj A y Y (hs ψ h2),
    un_ipK_add_left u (hF _ (hV φ h1)) (F.smul_mem _ (hF φ h1)) (hF ψ h2),
    un_ipK_add_right u (hF φ h1) (hF _ (hV ψ h2)) (F.smul_mem _ (hF ψ h2)), ipK_smul_left, ipK_smul_right_conj, Complex.conj_ofReal] at s
  have s' := congrArg (starRingEnd ℂ) s
  simp only [map_add, map_mul, conj_ipK_eq_swap, Complex.conj_ofReal, map_zero] at s'
  push_cast at s' ⊢
  linear_combination s'
def IsFormInvariantUpToExponent (V : Submodule ℂ (Fa K n)) (b : Fa K n →ₗ⋆[ℂ] Fa K n →ₗ[ℂ] ℂ) (x : ℝ) (j : GLFin n 𝕜 →* GK K n) : Prop :=
  ∀ (Y : Matrix (Fin n) (Fin n) 𝕜), ∀ φ ∈ V, ∀ ψ ∈ V, b (lieDerivativeAlong j Y φ) ψ + b φ (lieDerivativeAlong j Y ψ) =
    ((2 * x * Module.finrank ℝ 𝕜 * RCLike.re Y.trace : ℝ) : ℂ) * b φ ψ
theorem abR (w : RP K) : AutomorphicRepComparison.CapelliCasimir₂.RestrictsAbsDet (𝕜 := ℝ) (jR w : GLFin n ℝ →* GK K n) := fun h => by
  rw [AutomorphicRepComparison.CapelliCasimir₂.ab_R, Module.finrank_self]
theorem abC (w : CP K) : AutomorphicRepComparison.CapelliCasimir₂.RestrictsAbsDet (𝕜 := ℂ) (jC w : GLFin n ℂ →* GK K n) := fun h => by
  rw [AutomorphicRepComparison.CapelliCasimir₂.ab_C, Complex.finrank_real_complex]
theorem sm_of_mem_fin (hn : 0 < n) (π : Cusp K (Fin n)) {φ} (h : φ ∈ fin π) : RankinSelbergTheory.Sm φ :=
  ((AutomorphicRepComparison.u5 AutomorphicRepComparison.u1 AutomorphicRepComparison.u2 AutomorphicRepComparison.u4 AutomorphicRepComparison.twP K n hn π).1.2 φ h).1.sm
theorem factor (hn : 0 < n) (π : Cusp K (Fin n)) (x : ℝ) (h : HasDeterminantExponent π x) :
    ∃ b : Fa K n →ₗ⋆[ℂ] Fa K n →ₗ[ℂ] ℂ, PosOn (fin π) b ∧
      (∀ k ∈ StandardMaximalCompactAdelic K n, ∀ φ ∈ fin π, ∀ ψ ∈ fin π, b (rt k φ) (rt k ψ) = b φ ψ) ∧
      (∀ w, IsFormInvariantUpToExponent (fin π) b x (jR w)) ∧ ∀ w, IsFormInvariantUpToExponent (fin π) b x (jC w) := by
  obtain ⟨μ, D, u⟩ := exists_un_of_unitary hn _ h
  obtain ⟨-, st, -, -, tw⟩ := AutomorphicRepComparison.u1 K n hn π
  have hF : ∀ φ ∈ fin π, mulFn (cx (-x)) φ ∈ fin (π.twAbs (-x : ℝ)) := fun φ hφ => by
    rw [tw]; exact Submodule.mem_map_of_mem hφ
  obtain ⟨q, hq⟩ := LinearMap.exists_leftInverse_of_injective (fin π).subtype (by simp)
  let p : Fa K n →ₗ[ℂ] Fa K n := mulFn (cx (-x)) ∘ₗ (fin π).subtype ∘ₗ q
  have hp : ∀ a, p a ∈ fin (π.twAbs (-x : ℝ)) := fun a => hF _ (q a).2
  have pe : ∀ φ ∈ fin π, p φ = mulFn (cx (-x)) φ := fun φ hφ => by
    have : q φ = ⟨φ, hφ⟩ := LinearMap.congr_fun hq ⟨φ, hφ⟩
    simp only [p, LinearMap.comp_apply, this, Submodule.subtype_apply]
  have bv : ∀ φ ∈ fin π, ∀ ψ ∈ fin π, fm u p hp φ ψ = ipK μ D (mulFn (cx (-x)) ψ) (mulFn (cx (-x)) φ) := fun φ h1 ψ h2 => by
    rw [fm_apply₂, pe φ h1, pe ψ h2]
  have re : ∀ {k}, k ∈ StandardMaximalCompactAdelic K n → ∀ φ : Fa K n, rt k (mulFn (cx (-x)) φ) = mulFn (cx (-x)) (rt k φ) := fun hk φ => by
    rw [AutomorphicRepComparison.DeterminantTwist₂.rt_mulFn_cx, AutomorphicRepComparison.DeterminantTwist₂.cx_eq_one_of_mem_KA _ hk, one_smul]
  have lR : ∀ w X, ∀ φ ∈ fin π, lieDerivativeAlong (jR w) X φ ∈ fin π := fun w X φ hφ => (st φ hφ).1.1 w X
  have lC : ∀ w X, ∀ φ ∈ fin π, lieDerivativeAlong (jC w) X φ ∈ fin π := fun w X φ hφ => ((st φ hφ).1.2 w).1 X
  refine ⟨fm u p hp, ⟨fun a ha c hc => ?_, fun a ha a0 => ?_⟩, fun k hk φ h1 ψ h2 => ?_, fun w Y φ h1 ψ h2 => ?_, fun w Y φ h1 ψ h2 => ?_⟩
  · rw [bv a ha c hc, bv c hc a ha, conj_ipK_eq_swap]
  · rw [bv a ha a ha]
    refine un_ipK_self_re_pos u (hF a ha) fun z => a0 ?_
    have := AutomorphicRepComparison.DeterminantTwist₂.mulFn_cx_neg_mulFn_cx (-x) a
    rw [z, map_zero] at this
    exact this.symm
  · have s := AutomorphicRepComparison.InvariantPairing.isCompactStable_of_adelicSubmodule st k hk
    rw [bv _ (s φ h1) _ (s ψ h2), ← re hk, ← re hk, u.inv k _ (hF ψ h2) _ (hF φ h1), bv φ h1 ψ h2]
  · rw [bv _ (lR w Y φ h1) _ h2, bv _ h1 _ (lR w Y ψ h2), bv _ h1 _ h2,
      dv u (InducedModule.Stab.isLinearOneParameterFlow_real w) (abR w) (-x) Y hF (lR w Y) (fun _ h => sm_of_mem_fin hn π h) (u.skR w Y) h1 h2]
    congr 2
    ring
  · rw [bv _ (lC w Y φ h1) _ h2, bv _ h1 _ (lC w Y ψ h2), bv _ h1 _ h2,
      dv u (InducedModule.Stab.isLinearOneParameterFlow_complex w) (abC w) (-x) Y hF (lC w Y) (fun _ h => sm_of_mem_fin hn π h) (u.skC w Y) h1 h2]
    congr 2
    ring
end one
end InducedModule.TensorHermitianForm
end
end
section
open Matrix
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.TensorHermitianForm
open AutomorphicRepresentation (prods)
section der
variable {r : ℕ} {H : Fin r → Type} [∀ i, Group (H i)] {S : ∀ i, Submodule ℂ (H i → ℂ)}
  {b : ∀ i, (H i → ℂ) →ₗ⋆[ℂ] (H i → ℂ) →ₗ[ℂ] ℂ} {B : ((∀ i, H i) → ℂ) →ₗ⋆[ℂ] ((∀ i, H i) → ℂ) →ₗ[ℂ] ℂ}
  (i : Fin r) {g : ℝ → H i} {L : (H i → ℂ) → (H i → ℂ)}
omit [∀ i, Group (H i)] in
theorem pu (f : ∀ j, (H j → ℂ) → ℂ) (φ : ∀ j, H j → ℂ) (u : H i → ℂ) :
    ∏ j, f j (Function.update φ i u j) = f i u * ∏ j ∈ Finset.univ.erase i, f j (φ j) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
variable (S L) in
def gens : Set (((∀ i, H i) → ℂ) × ((∀ i, H i) → ℂ)) :=
  {p | ∃ φ : ∀ j, H j → ℂ, (∀ j, φ j ∈ S j) ∧ p = (productFunction φ, productFunction (Function.update φ i (L (φ i))))}
theorem gam_d (hL : ∀ φ ∈ S i, ∀ l, HasDerivAt (fun t => φ (l * g t)) (L φ l) 0) :
    ∀ p ∈ Submodule.span ℂ (gens S i L), ∀ l : ∀ j, H j,
      HasDerivAt (fun t => p.1 (l * Pi.mulSingle i (g t))) (p.2 l) 0 := by
  intro p hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨φ, h1, rfl⟩ := hp
    intro l
    have e : (fun t => productFunction φ (l * Pi.mulSingle i (g t))) =
        fun t => (∏ j ∈ Finset.univ.erase i, φ j (l j)) * φ i (l i * g t) := funext fun t => by
      simp only [productFunction]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_comm]
      congr 1
      · exact Finset.prod_congr rfl fun j hj => by
          rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hj), mul_one]
      · rw [Pi.mul_apply, Pi.mulSingle_eq_same]
    have e' : productFunction (Function.update φ i (L (φ i))) l = (∏ j ∈ Finset.univ.erase i, φ j (l j)) * L (φ i) (l i) := by
      have := pu i (fun j v => v (l j)) φ (L (φ i))
      simp only [productFunction]
      rw [this, mul_comm]
    simp only
    rw [e, e']
    exact (hL _ (h1 i) (l i)).const_mul _
  | zero => intro l; exact hasDerivAt_const _ _
  | add x y _ _ hx hy => intro l; exact (hx l).add (hy l)
  | smul c x _ hx => intro l; exact (hx l).const_mul c
omit [∀ i, Group (H i)] in
theorem gam_ex : ∀ a ∈ PS S, ∃ a₀, (a, a₀) ∈ Submodule.span ℂ (gens S i L) := by
  intro a ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨φ, h1, rfl⟩ := ha
    exact ⟨_, Submodule.subset_span ⟨φ, h1, rfl⟩⟩
  | zero => exact ⟨0, Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨x', hx⟩ := hx
    obtain ⟨y', hy⟩ := hy
    exact ⟨x' + y', Submodule.add_mem _ hx hy⟩
  | smul c x _ hx =>
    obtain ⟨x', hx⟩ := hx
    exact ⟨c • x', Submodule.smul_mem _ c hx⟩
omit [∀ i, Group (H i)] in
theorem gam_f (c : ℝ) (hLS : ∀ φ ∈ S i, L φ ∈ S i)
    (hb : ∀ φ ∈ S i, ∀ ψ ∈ S i, b i (L φ) ψ + b i φ (L ψ) = c * b i φ ψ)
    (hB : ∀ φ ψ : ∀ j, H j → ℂ, (∀ j, φ j ∈ S j) → (∀ j, ψ j ∈ S j) → B (productFunction φ) (productFunction ψ) = ∏ j, b j (φ j) (ψ j)) :
    ∀ p ∈ Submodule.span ℂ (gens S i L), ∀ q ∈ Submodule.span ℂ (gens S i L),
      B p.2 q.1 + B p.1 q.2 = c * B p.1 q.1 := fun p hp q hq =>
  sub_eq_zero.1 (sesquilinear_eq_zero_on_span (fun p q : ((∀ i, H i) → ℂ) × ((∀ i, H i) → ℂ) => B p.2 q.1 + B p.1 q.2 - c * B p.1 q.1)
    (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring) (by
      rintro _ ⟨φ, h1, rfl⟩ _ ⟨ψ, h2, rfl⟩
      have m1 : ∀ j, Function.update φ i (L (φ i)) j ∈ S j := fun j => by
        by_cases e : j = i
        · subst e; simpa using hLS _ (h1 j)
        · rw [Function.update_of_ne e]; exact h1 j
      have m2 : ∀ j, Function.update ψ i (L (ψ i)) j ∈ S j := fun j => by
        by_cases e : j = i
        · subst e; simpa using hLS _ (h2 j)
        · rw [Function.update_of_ne e]; exact h2 j
      simp only
      rw [hB _ _ m1 h2, hB _ _ h1 m2, hB _ _ h1 h2, pu i (fun j v => b j v (ψ j)), pu i (fun j v => b j (φ j) v),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have := hb _ (h1 i) _ (h2 i)
      linear_combination (∏ j ∈ Finset.univ.erase i, b j (φ j) (ψ j)) * this) p hp q hq)
theorem der_all (c : ℝ) (hL : ∀ φ ∈ S i, ∀ l, HasDerivAt (fun t => φ (l * g t)) (L φ l) 0) (hLS : ∀ φ ∈ S i, L φ ∈ S i)
    (hb : ∀ φ ∈ S i, ∀ ψ ∈ S i, b i (L φ) ψ + b i φ (L ψ) = c * b i φ ψ)
    (hB : ∀ φ ψ : ∀ j, H j → ℂ, (∀ j, φ j ∈ S j) → (∀ j, ψ j ∈ S j) → B (productFunction φ) (productFunction ψ) = ∏ j, b j (φ j) (ψ j))
    (a) (ha : a ∈ PS S) (e) (he : e ∈ PS S) (a' e' : (∀ i, H i) → ℂ)
    (h1 : ∀ l, HasDerivAt (fun t => a (l * Pi.mulSingle i (g t))) (a' l) 0)
    (h2 : ∀ l, HasDerivAt (fun t => e (l * Pi.mulSingle i (g t))) (e' l) 0) :
    B a' e + B a e' = c * B a e := by
  obtain ⟨a₀, m1⟩ := gam_ex (L := L) i a ha
  obtain ⟨e₀, m2⟩ := gam_ex (L := L) i e he
  have k1 : a' = a₀ := funext fun l => (h1 l).unique (gam_d i hL _ m1 l)
  have k2 : e' = e₀ := funext fun l => (h2 l).unique (gam_d i hL _ m2 l)
  rw [k1, k2]
  exact gam_f i c hLS hb hB _ m1 _ m2
end der
section inv
variable {r : ℕ} {H : Fin r → Type} [∀ i, Group (H i)] {S : ∀ i, Submodule ℂ (H i → ℂ)}
  {b : ∀ i, (H i → ℂ) →ₗ⋆[ℂ] (H i → ℂ) →ₗ[ℂ] ℂ} {B : ((∀ i, H i) → ℂ) →ₗ⋆[ℂ] ((∀ i, H i) → ℂ) →ₗ[ℂ] ℂ}
theorem inv_all (y : ∀ i, H i) (hS : ∀ i, ∀ f ∈ S i, SymplecticTransfer.rt (y i) f ∈ S i)
    (hk : ∀ i, ∀ φ ∈ S i, ∀ ψ ∈ S i, b i (SymplecticTransfer.rt (y i) φ) (SymplecticTransfer.rt (y i) ψ) = b i φ ψ)
    (hB : ∀ φ ψ : ∀ j, H j → ℂ, (∀ j, φ j ∈ S j) → (∀ j, ψ j ∈ S j) → B (productFunction φ) (productFunction ψ) = ∏ j, b j (φ j) (ψ j)) :
    ∀ a ∈ PS S, ∀ c ∈ PS S, B (SymplecticTransfer.rt y a) (SymplecticTransfer.rt y c) = B a c := fun a ha c hc =>
  sub_eq_zero.1 (sesquilinear_eq_zero_on_span (fun a c => B (SymplecticTransfer.rt y a) (SymplecticTransfer.rt y c) - B a c)
    (fun a a' c => by
      have : SymplecticTransfer.rt y (a + a') = SymplecticTransfer.rt y a + SymplecticTransfer.rt y a' := rfl
      simp only [this, map_add, LinearMap.add_apply]; ring)
    (fun z a c => by
      have : SymplecticTransfer.rt y (z • a) = z • SymplecticTransfer.rt y a := rfl
      simp only [this, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun a c c' => by
      have : SymplecticTransfer.rt y (c + c') = SymplecticTransfer.rt y c + SymplecticTransfer.rt y c' := rfl
      simp only [this, map_add]; ring)
    (fun z a c => by
      have : SymplecticTransfer.rt y (z • c) = z • SymplecticTransfer.rt y c := rfl
      simp only [this, map_smul, smul_eq_mul]; ring)
    (by
      rintro _ ⟨φ, h1, rfl⟩ _ ⟨ψ, h2, rfl⟩
      have e : ∀ φ : ∀ i, H i → ℂ, SymplecticTransfer.rt y (fun l => ∏ i, φ i (l i)) = productFunction fun i => SymplecticTransfer.rt (y i) (φ i) := fun φ => rfl
      change B (SymplecticTransfer.rt y (fun l => ∏ i, φ i (l i))) (SymplecticTransfer.rt y (fun l => ∏ i, ψ i (l i))) - B (productFunction φ) (productFunction ψ) = 0
      rw [e, e, hB _ _ (fun i => hS i _ (h1 i)) (fun i => hS i _ (h2 i)), hB _ _ h1 h2, sub_eq_zero]
      exact Finset.prod_congr rfl fun i _ => hk i _ (h1 i) _ (h2 i)) a ha c hc)
end inv
end InducedModule.TensorHermitianForm
end
end
section
open NumberField Matrix
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepComparison (fin HasDeterminantExponent)
open RamanujanSelberg (GK)
open InducedModule.TensorHermitianForm (productFunction)
theorem tensorPeterssonFormExists_holds : TensorPeterssonFormExists := by
  intro K _ _ r m h π x hx
  choose b hb hk hR hC using fun i => TensorHermitianForm.factor (h i) (π i) x (hx i)
  have eS : ∀ i, (fin (π i) : Set _) = (π i).fin := fun i => (AutomorphicRepComparison.u1 K _ (h i) (π i)).1
  have tS : finiteVectorTensor π = TensorHermitianForm.PS fun i => fin (π i) := by
    simp only [finiteVectorTensor, TensorHermitianForm.PS, eS]
  obtain ⟨B, hB⟩ := TensorHermitianForm.ex_form hb
  have st := fun i => (AutomorphicRepComparison.u1 K _ (h i) (π i)).2.1
  rw [tS]
  refine ⟨B, ⟨TensorHermitianForm.herm hb hB, TensorHermitianForm.pos hb hB⟩, ?_, fun w i Y => ?_, fun w i Y => ?_⟩
  · intro y hy a ha c hc
    exact TensorHermitianForm.inv_all (H := fun i => GK K (m i)) (S := fun i => fin (π i)) (b := b) (B := B) y
      (fun i f hf => AutomorphicRepComparison.InvariantPairing.isCompactStable_of_adelicSubmodule (st i) _ (hy i) f hf) (fun i φ h1 ψ h2 => hk i _ (hy i) _ h1 _ h2) hB a ha c hc
  · intro a ha c hc a' c' h1 h2
    exact TensorHermitianForm.der_all (H := fun i => GK K (m i)) (S := fun i => fin (π i)) (b := b) (B := B) i
      (g := fun t => jR w (matrixExpGL Y t)) (L := lieDerivativeAlong (jR w) Y) (2 * x * Module.finrank ℝ ℝ * RCLike.re Y.trace)
      (fun φ hφ l => InducedModule.Stab.hd (InducedModule.Stab.isLinearOneParameterFlow_real w) (TensorHermitianForm.sm_of_mem_fin (h i) _ hφ) Y l)
      (fun φ hφ => (st i φ hφ).1.1 w Y) (hR i w Y) hB a ha c hc a' c' h1 h2
  · intro a ha c hc a' c' h1 h2
    exact TensorHermitianForm.der_all (H := fun i => GK K (m i)) (S := fun i => fin (π i)) (b := b) (B := B) i
      (g := fun t => jC w (matrixExpGL Y t)) (L := lieDerivativeAlong (jC w) Y) (2 * x * Module.finrank ℝ ℂ * RCLike.re Y.trace)
      (fun φ hφ l => InducedModule.Stab.hd (InducedModule.Stab.isLinearOneParameterFlow_complex w) (TensorHermitianForm.sm_of_mem_fin (h i) _ hφ) Y l)
      (fun φ hφ => ((st i φ hφ).1.2 w).1 Y) (hC i w Y) hB a ha c hc a' c' h1 h2
end InducedModule
end
end
