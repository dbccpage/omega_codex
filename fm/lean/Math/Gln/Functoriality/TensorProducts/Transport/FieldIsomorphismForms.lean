import Gln.Functoriality.TensorProducts.Transport.FieldIsomorphismModules
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.InverseTranspose
open NumberField Matrix Set
open scoped Classical Matrix.Norms.Operator ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FontaineMazurTheory.FieldIsomorphismModules
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open SymplecticTransfer (rt)
open AutomorphicRepComparison (Fa AtI Pre IsCapelliFinite Fin' Mod IsRep)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI uI)
variable {K : Type} [Field K] [NumberField K] {L : Type} [Field L] [NumberField L] (σ : K ≃+* L) {n : ℕ}

def thI (h : ArchimedeanGL₃ L n) : ArchimedeanGL₃ K n := (cjG σ.symm ((h, 1) : GA L (Fin n))).1

theorem th_inf' (h : ArchimedeanGL₃ L n) : cjG σ.symm ((h, 1) : GA L (Fin n)) = (thI σ h, 1) := th_inf σ h

theorem archTransport_inv (h : ArchimedeanGL₃ L n) : thI σ h⁻¹ = (thI σ h)⁻¹ := by
  have e : ((h⁻¹, 1) : GA L (Fin n)) = (h, 1)⁻¹ := Prod.ext rfl inv_one.symm
  rw [thI, e, ← th_apply, map_inv, Prod.fst_inv]; rfl

def ArchimedeanMatrixTransport (σ : K ≃+* L) (n : ℕ) : ArchimedeanMatrixAlgebra₂ L n →ₗ[ℝ] ArchimedeanMatrixAlgebra₂ K n where
  toFun M := (fun w => M.1 (rpE σ.symm w), fun w => (M.2 (cpE σ.symm w)).map (tau σ.symm w))
  map_add' M N := Prod.ext (funext fun w => rfl) (funext fun w => Matrix.ext fun a b => map_add (tau σ.symm w) _ _)
  map_smul' r M := Prod.ext (funext fun w => rfl) (funext fun w => Matrix.ext fun a b => by
    show tau σ.symm w (r • M.2 (cpE σ.symm w) a b) = r • tau σ.symm w (M.2 (cpE σ.symm w) a b)
    rw [Complex.real_smul, Complex.real_smul, map_mul, tau_real])

def A (σ : K ≃+* L) (n : ℕ) : ArchimedeanMatrixAlgebra₂ L n →L[ℝ] ArchimedeanMatrixAlgebra₂ K n := LinearMap.toContinuousLinearMap (ArchimedeanMatrixTransport σ n)

theorem rI_thI_eq (h : ArchimedeanGL₃ L n) : rI (thI σ h) = A σ n (rI h) := rfl

theorem A_range {M : ArchimedeanMatrixAlgebra₂ L n} (hM : M ∈ range (rI : ArchimedeanGL₃ L n → ArchimedeanMatrixAlgebra₂ L n)) : A σ n M ∈ range (rI : ArchimedeanGL₃ K n → ArchimedeanMatrixAlgebra₂ K n) := by
  obtain ⟨h, rfl⟩ := hM
  exact ⟨thI σ h, rI_thI_eq σ h⟩

theorem archTransport_unit {M : ArchimedeanMatrixAlgebra₂ L n} (hM : M ∈ range (rI : ArchimedeanGL₃ L n → ArchimedeanMatrixAlgebra₂ L n)) : thI σ (uI M) = uI (A σ n M) := by
  obtain ⟨h, rfl⟩ := hM
  rw [RankinSelbergTheory.L2.unitOf_archimedeanMatrix, ← rI_thI_eq, RankinSelbergTheory.L2.unitOf_archimedeanMatrix]

theorem ht_pos (h : ArchimedeanGL₃ K n) : 0 < ArchimedeanWhittakerTheory.ht h := by
  unfold ArchimedeanWhittakerTheory.ht; positivity

theorem height_archTransport_le (h : ArchimedeanGL₃ L n) : ArchimedeanWhittakerTheory.ht (thI σ h) ≤ max 1 ‖A σ n‖ * ArchimedeanWhittakerTheory.ht h := by
  unfold ArchimedeanWhittakerTheory.ht
  rw [← archTransport_inv, rI_thI_eq, rI_thI_eq]
  have h1 := (A σ n).le_opNorm (rI h)
  have h2 := (A σ n).le_opNorm (rI h⁻¹)
  have m1 : (1 : ℝ) ≤ max 1 ‖A σ n‖ := le_max_left _ _
  have m2 : ‖A σ n‖ ≤ max 1 ‖A σ n‖ := le_max_right _ _
  have n1 := norm_nonneg (rI h)
  have n2 := norm_nonneg (rI h⁻¹)
  nlinarith [mul_le_mul_of_nonneg_right m2 n1, mul_le_mul_of_nonneg_right m2 n2]

theorem mod_tr {φ : Fa K n} (h : Mod φ) : Mod (φ ∘ cjG σ.symm) := by
  intro g
  obtain ⟨C, N, hC⟩ := h (cjG σ.symm g)
  refine ⟨max C 0 * max 1 ‖A σ n‖ ^ N, N, fun x => ?_⟩
  have e : (φ ∘ cjG σ.symm) (g * (x, 1)) = φ (cjG σ.symm g * (thI σ x, 1)) := by
    simp only [Function.comp_apply, adelicTransport_mul, th_inf']
  rw [e]
  have p0 : 0 ≤ ArchimedeanWhittakerTheory.ht (thI σ x) := (ht_pos _).le
  calc _ ≤ C * ArchimedeanWhittakerTheory.ht (thI σ x) ^ N := hC (thI σ x)
    _ ≤ max C 0 * ArchimedeanWhittakerTheory.ht (thI σ x) ^ N := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg p0 _)
    _ ≤ max C 0 * (max 1 ‖A σ n‖ * ArchimedeanWhittakerTheory.ht x) ^ N :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p0 (height_archTransport_le σ x) _) (le_max_right _ _)
    _ = _ := by rw [mul_pow, mul_assoc]

theorem derivativeClosedSmoothness_comp_conjugate {φ : Fa K n} (h : RankinSelbergTheory.Sm φ) : RankinSelbergTheory.Sm (φ ∘ cjG σ.symm) := by
  intro g
  refine (((h (cjG σ.symm g)).comp_continuousLinearMap (A σ n)).mono fun M hM => A_range σ hM).congr fun M hM => ?_
  show φ (cjG σ.symm (g * (uI M, 1))) = RankinSelbergTheory.lc φ (cjG σ.symm g) (A σ n M)
  rw [adelicTransport_mul, th_inf', archTransport_unit σ hM]; rfl

theorem lev_tr {φ : Fa K n} (h : ∃ U : Subgroup (GF K n), IsOpen (U : Set (GF K n)) ∧ RankinSelbergTheory.Fix U φ) :
    ∃ U : Subgroup (GF L n), IsOpen (U : Set (GF L n)) ∧ RankinSelbergTheory.Fix U (φ ∘ cjG σ.symm) := by
  obtain ⟨U, hU, hF⟩ := h
  refine ⟨U.comap (GeneralLinearGroup.map (afH σ.symm)), hU.preimage (glmap_cont (continuous_finiteAdeleTransport (σ := σ.symm))),
    fun u hu g => ?_⟩
  show φ (cjG σ.symm (g * (1, u))) = φ (cjG σ.symm g)
  rw [adelicTransport_mul, th_fin]; exact hF _ hu _

theorem kf_tr {φ : Fa K n} (h : IsRightTranslationFinite ((fun k => ((k, 1) : RamanujanSelberg.GK K n)) '' LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanMaximalCompactGL K n) φ) :
    IsRightTranslationFinite ((fun k => ((k, 1) : RamanujanSelberg.GK L n)) '' LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanMaximalCompactGL L n) (φ ∘ cjG σ.symm) := by
  unfold IsRightTranslationFinite at h ⊢
  refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ ((fun k => rt k φ) ''
    ((fun k => ((k, 1) : RamanujanSelberg.GK K n)) '' LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanMaximalCompactGL K n))).map (LinearMap.funLeft ℂ ℂ (cjG σ.symm)))
    (Submodule.span_le.2 ?_)
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  refine ⟨_, Submodule.subset_span ⟨_, ⟨_, conjugate_symm_mem_maximalCompact σ hx, rfl⟩, rfl⟩, ?_⟩
  show rt _ φ ∘ cjG σ.symm = rt _ (φ ∘ cjG σ.symm)
  rw [rightTranslate_comp_conjugate, th_inf']

theorem inv_tr {φ : Fa K n} (h : ∀ γ g, φ (rationalToAdelicGL₄ K _ γ * g) = φ g) (γ : GL (Fin n) L) (g : GA L (Fin n)) :
    (φ ∘ cjG σ.symm) (rationalToAdelicGL₄ L _ γ * g) = (φ ∘ cjG σ.symm) g := by
  simp only [Function.comp_apply, adelicTransport_mul, adelicTransport_rational]; exact h _ _

theorem pre_tr {φ : Fa K n} (h : Pre φ) : Pre (φ ∘ cjG σ.symm) :=
  { sm := derivativeClosedSmoothness_comp_conjugate σ h.sm, lev := lev_tr σ h.lev, kf := kf_tr σ h.kf, inv := inv_tr σ h.inv, mod := mod_tr σ h.mod }

theorem atInfinitePlaces_imp₃ {P R : ∀ (𝕜 : Type) [RCLike 𝕜], (RamanujanSelberg.GLFin n 𝕜 →* RamanujanSelberg.GK L n) → Prop} (h : AtI P)
    (f : ∀ (𝕜 : Type) [RCLike 𝕜] j, P 𝕜 j → R 𝕜 j) : AtI R :=
  ⟨fun w => f _ _ (h.1 w), fun w => ⟨f _ _ (h.2 w).1, f _ _ (h.2 w).2⟩⟩

theorem zf_comp_cjG_symm {φ : Fa K n} (h : IsCapelliFinite φ) : IsCapelliFinite (φ ∘ cjG σ.symm) := by
  obtain ⟨U, hU, hφ, hc⟩ := h
  have := hU
  refine ⟨FontaineMazurTheory.pu σ U, Module.Finite.map _ _, comp_mem σ hφ, atInfinitePlaces_imp₃ (atInfinitePlaces_transport σ hc) fun 𝕜 _ j hj u ψ hψ => ?_⟩
  obtain ⟨ψ, hψ', rfl⟩ := (mem_transportSubmodule σ).1 hψ
  rw [capelli_tr]; exact comp_mem σ (hj u ψ hψ')
end FontaineMazurTheory.FieldIsomorphismModules
namespace FontaineMazurTheory
theorem trRep : TrRep := by
  intro K _ _ L _ _ σ n W V h
  refine ⟨FieldIsomorphismModules.irreducibleSubquotient_transportSubmodule σ h.1, fun f hf => ?_⟩
  obtain ⟨φ, hφ, rfl⟩ := (FieldIsomorphismModules.mem_transportSubmodule σ).1 hf
  exact ⟨FieldIsomorphismModules.pre_tr σ (h.2 φ hφ).1, FieldIsomorphismModules.zf_comp_cjG_symm σ (h.2 φ hφ).2⟩
end FontaineMazurTheory
end
