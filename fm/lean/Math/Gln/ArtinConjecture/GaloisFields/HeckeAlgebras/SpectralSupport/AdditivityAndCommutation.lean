import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralSupport.HeckeAdjoint
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConvolutionKernel.RationalPointCounting
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.WhittakerCoefficientLinear
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralSesquilinearForm
open ArtinGalois.AdelicMeasuresSpectralDensities

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem finite_rationalPoints_mem_translate_tsupport {f : RamanujanSelberg.G k r → ℂ} (hs : HasCompactSupport f) (u x : RamanujanSelberg.G k r) :
    {a : RationalGeneralLinear k r | (a : RamanujanSelberg.G k r) ∈ (fun p : RamanujanSelberg.G k r => u * p * x⁻¹) '' tsupport f}.Finite :=
  ArtinGaloisProofs.AutomorphicKernelBound.finite_GQ_mem_of_isCompact _ (hs.image ((continuous_const_mul u).mul continuous_const))

theorem eq_zero_of_notMem_translate_tsupport {f : RamanujanSelberg.G k r → ℂ} (hs : HasCompactSupport f) (u x : RamanujanSelberg.G k r) (a : RationalGeneralLinear k r)
    (ha : a ∉ (finite_rationalPoints_mem_translate_tsupport hs u x).toFinset) : f (u⁻¹ * a.1 * x) = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro hm
  apply ha
  rw [Set.Finite.mem_toFinset]
  refine ⟨u⁻¹ * a.1 * x, hm, ?_⟩
  show u * (u⁻¹ * (a : RamanujanSelberg.G k r) * x) * x⁻¹ = a
  rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]

theorem summable_rational_translates {f : RamanujanSelberg.G k r → ℂ} (hc : Continuous f) (hs : HasCompactSupport f) (u x : RamanujanSelberg.G k r) :
    Summable fun a : RationalGeneralLinear k r => f (u⁻¹ * a.1 * x) :=
  summable_of_ne_finset_zero (eq_zero_of_notMem_translate_tsupport hs u x)

theorem tsum_rationalPoints_eq_kernelSum (f : RamanujanSelberg.G k r → ℂ) (u x : RamanujanSelberg.G k r) :
    ∑' a : RationalGeneralLinear k r, f (u⁻¹ * a.1 * x) = ArtinGaloisProofs.AutomorphicKernelBound.LatticeKernelSum (RationalGeneralLinear k r) (fun y => f y⁻¹) x u := by
  rw [← (Equiv.inv (RationalGeneralLinear k r)).tsum_eq (fun a : RationalGeneralLinear k r => f (u⁻¹ * a.1 * x))]
  unfold ArtinGaloisProofs.AutomorphicKernelBound.LatticeKernelSum
  congr 1

theorem P_int (Z : Fix k r) {f : RamanujanSelberg.G k r → ℂ} (hc : Continuous f) (hs : HasCompactSupport f) (x : RamanujanSelberg.G k r) :
    IntegrableOn (fun u : AdelicUpperUnipotent k r => (∑' a : RationalGeneralLinear k r, f (u.1⁻¹ * a.1 * x)) * Z.χ u.1) Z.DU Z.μU := by
  have i1 : LocallyCompactSpace (RamanujanSelberg.Ad k) := inferInstanceAs (LocallyCompactSpace (InfiniteAdeleRing k × AutomorphicRepresentationsGL.FiniteAdeles₄ k))
  have i2a : T2Space (InfiniteAdeleRing k) := inferInstanceAs (T2Space ((v : InfinitePlace k) → v.Completion))
  have i2 : T2Space (RamanujanSelberg.Ad k) := inferInstanceAs (T2Space (InfiniteAdeleRing k × AutomorphicRepresentationsGL.FiniteAdeles₄ k))
  have i3 : LocallyCompactSpace (RamanujanSelberg.G k r) := SymplecticTransfer.gl_closedEmb.locallyCompactSpace
  let F := fun g : RamanujanSelberg.G k r => ArtinGaloisProofs.AutomorphicKernelBound.LatticeKernelSum (RationalGeneralLinear k r) (fun y => f y⁻¹) x g
  have hFc : Continuous F := ArtinGaloisProofs.AutomorphicKernelBound.continuous_Sf ArtinGaloisProofs.AutomorphicKernelBound.finite_GQ_mem_of_isCompact (hc.comp continuous_inv)
    (hs.comp_homeomorph (Homeomorph.inv _)) x
  have hFi : ∀ (a : RationalGeneralLinear k r) g, F (a.1 * g) = F g := fun a g => ArtinGaloisProofs.AutomorphicKernelBound.Sf_left_invariant _ x a g
  obtain ⟨C, hC⟩ := ArtinGaloisProofs.SpectralMeasureMeasurability.exists_bound_on_adelicUnipotent F hFc hFi
  have e : (fun u : AdelicUpperUnipotent k r => (∑' a : RationalGeneralLinear k r, f (u.1⁻¹ * a.1 * x)) * Z.χ u.1) = fun u => F u.1 * Z.χ u.1 :=
    funext fun u => by rw [tsum_rationalPoints_eq_kernelSum]
  rw [e]
  have hcont : Continuous fun u : AdelicUpperUnipotent k r => F u.1 * (Z.χ u.1 : ℂ) :=
    (hFc.comp continuous_subtype_val).mul (ArtinGaloisProofs.SpectralMeasureMeasurability.chi_cont Z)
  refine Measure.integrableOn_of_bounded (M := C) (by rw [Z.one]; exact ENNReal.one_ne_top)
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
  rw [norm_mul, ArtinGaloisProofs.SpectralMeasureMeasurability.chi_norm, mul_one]
  exact hC u

theorem P_sum (Z : Fix k r) {ι : Type} (s : Finset ι) (f : ι → RamanujanSelberg.G k r → ℂ) (hc : ∀ i, Continuous (f i))
    (hs : ∀ i, HasCompactSupport (f i)) : Z.P (fun g => ∑ i ∈ s, f i g) = fun g => ∑ i ∈ s, Z.P (f i) g := by
  funext g
  unfold Fix.P
  have hpt : ∀ u : AdelicUpperUnipotent k r, (∑' a : RationalGeneralLinear k r, ∑ i ∈ s, f i (u.1⁻¹ * a.1 * g)) * Z.χ u.1 =
      ∑ i ∈ s, (∑' a : RationalGeneralLinear k r, f i (u.1⁻¹ * a.1 * g)) * Z.χ u.1 := fun u => by
    rw [Summable.tsum_finsetSum fun i _ => summable_rational_translates (hc i) (hs i) u.1 g, Finset.sum_mul]
  simp_rw [hpt]
  exact integral_finsetSum s fun i _ => P_int Z (hc i) (hs i) g

theorem periodization_comp_mul_right (Z : Fix k r) (f : RamanujanSelberg.G k r → ℂ) (z : RamanujanSelberg.G k r) :
    Z.P (fun g => f (g * z)) = fun g => Z.P f (g * z) := by
  funext g; simp only [Fix.P, mul_assoc]

theorem P_hecke (Z : Fix k r) {f : RamanujanSelberg.G k r → ℂ} (hc : Continuous f) (hs : HasCompactSupport f) (v : RamanujanSelberg.Pl k)
    (y : GL (Fin r) (v.adicCompletion k)) : Z.P (RamanujanSelberg.hecke v y f) = RamanujanSelberg.hecke v y (Z.P f) := by
  have e1 : RamanujanSelberg.hecke v y f = fun g => ∑ c ∈ (orbit_fin v y).toFinset, f (g * RamanujanSelberg.finitePlaceEmbedding v c.out) :=
    funext (hecke_sum v y f)
  have e2 := P_sum Z (orbit_fin v y).toFinset (fun c g => f (g * RamanujanSelberg.finitePlaceEmbedding v c.out))
    (fun c => hc.comp (continuous_mul_const (RamanujanSelberg.finitePlaceEmbedding v c.out)))
    (fun c => hs.comp_homeomorph (Homeomorph.mulRight (RamanujanSelberg.finitePlaceEmbedding v c.out)))
  rw [e1, e2]
  funext g
  rw [hecke_sum]
  exact Finset.sum_congr rfl fun c _ => congrFun (periodization_comp_mul_right Z f _) g

end ArtinGaloisProofs.SpectralSesquilinearForm
