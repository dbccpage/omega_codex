import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralMeasure.Polarization
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Filter MeasureTheory Topology
open scoped Classical ENNReal NNReal InnerProductSpace
noncomputable section
namespace ArtinGaloisProofs.HeckeSpectralMeasurePair
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis

section pairm
variable {k : Type} [Field k] [NumberField k] {r : ℕ} {Z : Fix k r} {Sg : Finset (RamanujanSelberg.Pl k)} [Z.μ.IsMulRightInvariant]
  [NeZero r] {Φ : ((PlaceCartanIndex Sg r → ℂ) → ℂ) → HS Z Sg →L[ℂ] HS Z Sg} {μ : HS Z Sg → Measure (PlaceCartanIndex Sg r → ℂ)}

def uP (a b : SphericalL2Submodule₂ Z Sg) (j : Fin 4) : SphericalL2Submodule₂ Z Sg := a + (Complex.I ^ (j : ℕ)) • b

def νP (μ : HS Z Sg → Measure (PlaceCartanIndex Sg r → ℂ)) (a b : SphericalL2Submodule₂ Z Sg) (j : Fin 4) : Measure (Dat k) :=
  Measure.map (piD Sg) (μ (toH Z Sg (uP a b j)))

def ρP (μ : HS Z Sg → Measure (PlaceCartanIndex Sg r → ℂ)) (a b : SphericalL2Submodule₂ Z Sg) : Measure (Dat k) := ∑ j, νP μ a b j

def hP (μ : HS Z Sg → Measure (PlaceCartanIndex Sg r → ℂ)) (a b : SphericalL2Submodule₂ Z Sg) (j : Fin 4) (y : Dat k) : ℝ :=
  ((νP μ a b j).rnDeriv (ρP μ a b) y).toReal

def gP (μ : HS Z Sg → Measure (PlaceCartanIndex Sg r → ℂ)) (a b : SphericalL2Submodule₂ Z Sg) (y : Dat k) : ℂ :=
  (1 / 4 : ℂ) * ∑ j : Fin 4, Complex.I ^ (j : ℕ) * (hP μ a b j y : ℂ)

variable (hS : SpecOut (CartanHeckeOperator Z Sg) Φ μ) (a b : SphericalL2Submodule₂ Z Sg)
include hS

theorem νP_fin (j : Fin 4) : IsFiniteMeasure (νP μ a b j) := fin_map hS _

theorem ρP_apply (s : Set (Dat k)) : ρP μ a b s = ∑ j, νP μ a b j s := by
  rw [ρP, Measure.coe_finsetSum, Finset.sum_apply]

theorem ρP_fin : IsFiniteMeasure (ρP μ a b) := by
  have := fun j => νP_fin hS a b j
  exact ⟨by rw [ρP_apply hS]; exact ENNReal.sum_lt_top.2 fun j _ => measure_lt_top _ _⟩

theorem νP_le (j : Fin 4) : νP μ a b j ≤ ρP μ a b := Measure.le_iff'.2 fun s => by
  rw [ρP_apply hS]; exact Finset.single_le_sum (f := fun i => νP μ a b i s) (fun _ _ => bot_le) (Finset.mem_univ j)

theorem hP_meas (j : Fin 4) : Measurable (hP μ a b j) := (Measure.measurable_rnDeriv _ _).ennreal_toReal

theorem hP_le (j : Fin 4) : ∀ᵐ y ∂ρP μ a b, hP μ a b j y ≤ 1 := by
  have := ρP_fin hS a b
  filter_upwards [Measure.rnDeriv_le_one_of_le (νP_le hS a b j)] with y hy
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hy)

theorem measurable_gP : Measurable (gP μ a b) :=
  measurable_const.mul (Finset.measurable_sum _ fun j _ => measurable_const.mul
    (Complex.measurable_ofReal.comp (hP_meas hS a b j)))

theorem ae_norm_gP_le_one : ∀ᵐ y ∂ρP μ a b, ‖gP μ a b y‖ ≤ 1 := by
  have h := ae_all_iff.2 fun j => hP_le hS a b j
  filter_upwards [h] with y hy
  unfold gP
  rw [norm_mul]
  have h0 : ∀ j, 0 ≤ hP μ a b j y := fun j => ENNReal.toReal_nonneg
  calc ‖(1 / 4 : ℂ)‖ * ‖∑ j : Fin 4, Complex.I ^ (j : ℕ) * (hP μ a b j y : ℂ)‖
      ≤ ‖(1 / 4 : ℂ)‖ * ∑ j : Fin 4, ‖Complex.I ^ (j : ℕ) * (hP μ a b j y : ℂ)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
    _ ≤ ‖(1 / 4 : ℂ)‖ * ∑ _j : Fin 4, (1 : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (norm_nonneg _)
        rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (h0 j)]
        exact hy j
    _ = 1 := by simp

theorem integral_mul_polarizedDensity {F : Dat k → ℂ} (hF : ∀ j, Integrable F (νP μ a b j)) :
    ∫ y, F y * gP μ a b y ∂ρP μ a b = (1 / 4 : ℂ) * ∑ j : Fin 4, Complex.I ^ (j : ℕ) * ∫ y, F y ∂νP μ a b j := by
  have := ρP_fin hS a b
  have hfin := fun j => νP_fin hS a b j
  have hac : ∀ j, νP μ a b j ≪ ρP μ a b := fun j => Measure.absolutelyContinuous_of_le (νP_le hS a b j)
  have hi : ∀ j, Integrable (fun y => hP μ a b j y • F y) (ρP μ a b) := fun j => (integrable_rnDeriv_smul_iff (hac j)).2 (hF j)
  have e : (fun y => F y * gP μ a b y) = fun y => (1 / 4 : ℂ) * ∑ j : Fin 4, Complex.I ^ (j : ℕ) * (hP μ a b j y • F y) := by
    funext y; unfold gP; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.real_smul]; ring
  rw [e, integral_const_mul, integral_finsetSum _ fun j _ => (hi j).const_mul _]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  congr 1
  exact integral_rnDeriv_smul (hac j)

end pairm
end ArtinGaloisProofs.HeckeSpectralMeasurePair
