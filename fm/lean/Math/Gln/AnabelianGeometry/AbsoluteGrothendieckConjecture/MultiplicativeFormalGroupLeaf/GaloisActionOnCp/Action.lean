import Mathlib.NumberTheory.Padics.Complex
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.KrullTopology
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Topology.Algebra.UniformRing

noncomputable section

open Filter Topology

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

variable (p : ℕ) [hp : Fact (Nat.Prime p)]

abbrev padicAbsGaloisGroup : Type := PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p

variable {p}

theorem isom_bar (σ : padicAbsGaloisGroup p) (x : PadicAlgCl p) : ‖σ x‖ = ‖x‖ := by
  show spectralNorm ℚ_[p] (PadicAlgCl p) (σ x) = spectralNorm ℚ_[p] (PadicAlgCl p) x
  exact (spectralNorm_eq_of_equiv σ x).symm

theorem isometry_bar (σ : padicAbsGaloisGroup p) : Isometry σ :=
  AddMonoidHomClass.isometry_of_norm σ (isom_bar σ)

theorem continuous_padicAbsGaloisGroup (σ : padicAbsGaloisGroup p) : Continuous (σ : PadicAlgCl p →+* PadicAlgCl p) :=
  (isometry_bar σ).continuous

def galoisExtendCompletion (σ : padicAbsGaloisGroup p) : ℂ_[p] →+* ℂ_[p] :=
  UniformSpace.Completion.mapRingHom (σ : PadicAlgCl p →+* PadicAlgCl p) (continuous_padicAbsGaloisGroup σ)

theorem galoisExtendCompletion_coe (σ : padicAbsGaloisGroup p) (a : PadicAlgCl p) :
    galoisExtendCompletion σ (a : ℂ_[p]) = ((σ a : PadicAlgCl p) : ℂ_[p]) :=
  UniformSpace.Completion.mapRingHom_coe (continuous_padicAbsGaloisGroup σ) a

theorem galoisExtendCompletion_continuous (σ : padicAbsGaloisGroup p) : Continuous (galoisExtendCompletion σ) := by
  show Continuous (fun x => galoisExtendCompletion σ x)
  simp only [galoisExtendCompletion, UniformSpace.Completion.mapRingHom_apply]
  exact UniformSpace.Completion.continuous_map

theorem galoisExtendCompletion_norm (σ : padicAbsGaloisGroup p) (x : ℂ_[p]) : ‖galoisExtendCompletion σ x‖ = ‖x‖ := by
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (continuous_norm.comp (galoisExtendCompletion_continuous σ)) continuous_norm
  | ih a => rw [galoisExtendCompletion_coe, PadicComplex.norm_extends, PadicComplex.norm_extends, isom_bar]

instance instMulSemiringActionAbsGaloisPadicComplex : MulSemiringAction (padicAbsGaloisGroup p) ℂ_[p] where
  smul σ x := galoisExtendCompletion σ x
  one_smul x := by
    show galoisExtendCompletion 1 x = x
    induction x using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq (galoisExtendCompletion_continuous 1) continuous_id
    | ih a => rw [galoisExtendCompletion_coe, AlgEquiv.one_apply]
  mul_smul σ τ x := by
    show galoisExtendCompletion (σ * τ) x = galoisExtendCompletion σ (galoisExtendCompletion τ x)
    induction x using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq (galoisExtendCompletion_continuous _) ((galoisExtendCompletion_continuous σ).comp (galoisExtendCompletion_continuous τ))
    | ih a => rw [galoisExtendCompletion_coe, galoisExtendCompletion_coe, galoisExtendCompletion_coe, AlgEquiv.mul_apply]
  smul_zero σ := map_zero (galoisExtendCompletion σ)
  smul_add σ x y := map_add (galoisExtendCompletion σ) x y
  smul_one σ := map_one (galoisExtendCompletion σ)
  smul_mul σ x y := map_mul (galoisExtendCompletion σ) x y

theorem padicAbsGalois_smul_def (σ : padicAbsGaloisGroup p) (x : ℂ_[p]) : σ • x = galoisExtendCompletion σ x := rfl

theorem padicAbsGalois_smul_coe (σ : padicAbsGaloisGroup p) (a : PadicAlgCl p) :
    σ • (a : ℂ_[p]) = ((σ a : PadicAlgCl p) : ℂ_[p]) :=
  galoisExtendCompletion_coe σ a

theorem norm_padicAbsGalois_smul (σ : padicAbsGaloisGroup p) (x : ℂ_[p]) : ‖σ • x‖ = ‖x‖ :=
  galoisExtendCompletion_norm σ x

theorem padicAbsGalois_smul_algebraMap (σ : padicAbsGaloisGroup p) (q : ℚ_[p]) :
    σ • (algebraMap ℚ_[p] ℂ_[p] q) = algebraMap ℚ_[p] ℂ_[p] q := by
  rw [IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p], ← PadicComplex.coe_eq,
    padicAbsGalois_smul_coe, AlgEquiv.commutes]

theorem compactSpace_padicAbsGaloisGroup : CompactSpace (padicAbsGaloisGroup p) := inferInstance

theorem padicAbsGaloisGroup_isTopologicalGroup : IsTopologicalGroup (padicAbsGaloisGroup p) := inferInstance

theorem padicAbsGaloisGroup_t2Space : T2Space (padicAbsGaloisGroup p) := inferInstance

theorem padicAbsGalois_eventually_apply_eq (a : PadicAlgCl p) (σ₀ : padicAbsGaloisGroup p) :
    ∀ᶠ σ in 𝓝 σ₀, σ a = σ₀ a := by
  have hU : (MulAction.stabilizer (padicAbsGaloisGroup p) a : Set (padicAbsGaloisGroup p)) ∈ 𝓝 (1 : padicAbsGaloisGroup p) :=
    (stabilizer_isOpen_of_isIntegral a).mem_nhds (one_mem _)
  have ht : Tendsto (fun σ : padicAbsGaloisGroup p => σ₀⁻¹ * σ) (𝓝 σ₀) (𝓝 1) := by
    have := (continuous_const_mul σ₀⁻¹).tendsto σ₀
    rwa [inv_mul_cancel] at this
  filter_upwards [ht hU] with σ hσ
  have h1 : (σ₀⁻¹ * σ) a = a := hσ
  have h2 := congrArg σ₀ h1
  rw [AlgEquiv.mul_apply, ← AlgEquiv.mul_apply σ₀ σ₀⁻¹, mul_inv_cancel, AlgEquiv.one_apply] at h2
  exact h2

theorem continuous_padicAbsGalois_orbit (x : ℂ_[p]) : Continuous fun σ : padicAbsGaloisGroup p => σ • x := by
  rw [continuous_iff_continuousAt]
  intro σ₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨a, ha⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt x (half_pos hε)
  filter_upwards [padicAbsGalois_eventually_apply_eq a σ₀] with σ hσ
  have e1 : dist (σ • x) (σ • (a : ℂ_[p])) = dist x (a : ℂ_[p]) := by
    rw [dist_eq_norm, dist_eq_norm, padicAbsGalois_smul_def, padicAbsGalois_smul_def, ← map_sub, galoisExtendCompletion_norm]
  have e2 : σ • (a : ℂ_[p]) = σ₀ • (a : ℂ_[p]) := by
    rw [padicAbsGalois_smul_coe, padicAbsGalois_smul_coe, hσ]
  have e3 : dist (σ₀ • (a : ℂ_[p])) (σ₀ • x) = dist x (a : ℂ_[p]) := by
    rw [dist_eq_norm, dist_eq_norm, padicAbsGalois_smul_def, padicAbsGalois_smul_def, ← map_sub, galoisExtendCompletion_norm,
      ← norm_neg, neg_sub]
  calc dist (σ • x) (σ₀ • x)
      ≤ dist (σ • x) (σ • (a : ℂ_[p])) + dist (σ • (a : ℂ_[p])) (σ₀ • x) := dist_triangle _ _ _
    _ = dist x (a : ℂ_[p]) + dist x (a : ℂ_[p]) := by rw [e1, e2, e3]
    _ < ε / 2 + ε / 2 := add_lt_add ha ha
    _ = ε := add_halves ε

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
