import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralMeasure.PolarizedMeasure
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Filter MeasureTheory Topology
open scoped Classical ENNReal NNReal InnerProductSpace
noncomputable section
namespace ArtinGaloisProofs.HeckeSpectralMeasurePair
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis

section pair1
variable {k : Type} [Field k] [NumberField k] {r : ℕ} {Z : Fix k r} {Sg : Finset (RamanujanSelberg.Pl k)} (a b : SphericalL2Submodule₂ Z Sg)

theorem uP_val (j : Fin 4) : (uP a b j).1 = a.1 + Complex.I ^ (j : ℕ) • b.1 := rfl

theorem heckeWord_polarizationVector (l : LocalElementWord k r) (j : Fin 4) (g : RamanujanSelberg.G k r) :
    hkW l (uP a b j).1 g = hkW l a.1 g + Complex.I ^ (j : ℕ) * hkW l b.1 g := by
  rw [uP_val, add_comm, heckeWord_smul_add, add_comm]; rfl

end pair1

section pair2
variable {k : Type} [Field k] [NumberField k] {r : ℕ} {Z : Fix k r} {Sg : Finset (RamanujanSelberg.Pl k)} [Z.μ.IsMulRightInvariant]
  [NeZero r] {Φ : ((PlaceCartanIndex Sg r → ℂ) → ℂ) → HS Z Sg →L[ℂ] HS Z Sg} {μ : HS Z Sg → Measure (PlaceCartanIndex Sg r → ℂ)}
  (hS : SpecOut (CartanHeckeOperator Z Sg) Φ μ) (a b : SphericalL2Submodule₂ Z Sg)
include hS

theorem ae_polarizedMeasure_mem_spectralCarrier : ∀ᵐ y ∂ρP μ a b, y ∈ SpectralCarrier Sg r := by
  rw [ae_iff, ρP_apply hS]
  refine Finset.sum_eq_zero fun j _ => ?_
  have := ae_map_mem_spectralCarrier hS (toH Z Sg (uP a b j))
  rwa [ae_iff] at this

theorem pol_B {l l' : LocalElementWord k r} (hl : ∀ p ∈ l ++ l', p.1 ∉ Sg) :
    (1 / 4 : ℂ) * ∑ j : Fin 4, Complex.I ^ (j : ℕ) * ∫ g in Z.D, hkW l (uP a b j).1 g * star (hkW l' (uP a b j).1 g) ∂Z.μ =
      ∫ g in Z.D, hkW l a.1 g * star (hkW l' b.1 g) ∂Z.μ := by
  have h1 : ∀ p ∈ l, p.1 ∉ Sg := fun p hp => hl p (List.mem_append_left _ hp)
  have h2 : ∀ p ∈ l', p.1 ∉ Sg := fun p hp => hl p (List.mem_append_right _ hp)
  have hi : ∀ j : Fin 4, Integrable (fun g => hkW l (uP a b j).1 g * star (hkW l' (uP a b j).1 g)) (Z.μ.restrict Z.D) :=
    fun j => int_mul Z (sphericalL2_heckeWord Z Sg h1 (uP a b j).2).2.2.2 (sphericalL2_heckeWord Z Sg h2 (uP a b j).2).2.2.2
  have e : ∫ g in Z.D, (1 / 4 : ℂ) * ∑ j : Fin 4, Complex.I ^ (j : ℕ) *
      (hkW l (uP a b j).1 g * star (hkW l' (uP a b j).1 g)) ∂Z.μ =
      (1 / 4 : ℂ) * ∑ j : Fin 4, Complex.I ^ (j : ℕ) *
        ∫ g in Z.D, hkW l (uP a b j).1 g * star (hkW l' (uP a b j).1 g) ∂Z.μ := by
    rw [integral_const_mul, integral_finsetSum _ fun j _ => (hi j).const_mul _]
    congr 1
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  rw [← e]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  simp only [heckeWord_polarizationVector]
  exact pol_pt _ _ _ _

theorem integral_evW_mul_gP_eq_setIntegral_hkW {l l' : LocalElementWord k r} (hl : ∀ p ∈ l ++ l', p.1 ∉ Sg) :
    ∫ y, evW l y * star (evW l' y) * gP μ a b y ∂ρP μ a b = ∫ g in Z.D, hkW l a.1 g * star (hkW l' b.1 g) ∂Z.μ := by
  rw [integral_mul_polarizedDensity hS a b (fun j => (F_int hS _ l l').2)]
  rw [← pol_B hS a b hl]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show νP μ a b j = Measure.map (piD Sg) (μ (toH Z Sg (uP a b j))) from rfl, moment_map_eq_integral_heckeWord hS (uP a b j) hl]

end pair2
end ArtinGaloisProofs.HeckeSpectralMeasurePair
