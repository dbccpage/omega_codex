import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.ThetaDerivativeDecay
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.ConeGeometry
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K ArtinGalois.Z ArtinGalois.QuotientStokesForms
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z6thd
theorem omegaClosed_of (hDer : ArtinGalois.OmegaClosedThetaDecay.OmegaDerivUnderIntegral) (hLeib : ArtinGalois.OmegaClosedThetaDecay.OmegaLeibniz) : OmegaClosed := by
  intro hH hDivD hPt hInt K _ _ N X D φ η om hD hη hφ hom heq a x hx
  have hopen : IsOpen X.cone := ArtinGaloisProofs.StabilizerFiniteness.cone_open X
  have hdiff : DifferentiableAt ℝ (om · a) x :=
    ((heq.smooth a).differentiableOn (by simp)).differentiableAt (hopen.mem_nhds hx)
  have key : ∀ (w : Fin X.q → X.H) (u : X.H), fderiv ℝ (fun y => om y a w) x u =
      ∫ z in D, fderiv ℝ (fun y => omI X φ η y a w z) x u ∂X.μ := by
    intro w u
    have e : (fun y => om y a w) =ᶠ[nhds x] fun y => ∫ z in D, omI X φ η y a w z ∂X.μ := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact hom y hy a w
    rw [e.fderiv_eq]
    exact (hDer hH hInt K N X D φ η hD hη hφ a w x hx u).2
  refine ContinuousAlternatingMap.ext fun v => funext fun k => ?_
  obtain ⟨n, o, β, hβ, hid⟩ := hLeib hH hPt hInt K N X D φ η hD hη hφ a x hx v k
  obtain ⟨h1, h2, h3, h4, h5⟩ := hβ
  have hz := (hDivD K N X D n o β hD h1 h2 h3 h4 h5).2
  have hI : ∀ i : Fin (X.q + 1), Integrable
      (fun z => fderiv ℝ (fun y => omI X φ η y a (i.removeNth v) z) x (v i)) (X.μ.restrict D) :=
    fun i => (hDer hH hInt K N X D φ η hD hη hφ a (i.removeNth v) x hx (v i)).1
  rw [extDeriv_apply hdiff]
  simp only [key]
  rw [show (0 : X.H [⋀^Fin (X.q + 1)]→L[ℝ] (X.δ → ℂ)) v k = 0 from rfl, ← hz]
  set F : Fin (X.q + 1) → X.Z → X.δ → ℂ :=
    fun i z => fderiv ℝ (fun y => omI X φ η y a (i.removeNth v) z) x (v i) with hF
  let L : Fin (X.q + 1) → (X.δ → ℂ) →L[ℝ] ℂ := fun i => ((-1 : ℤ) ^ i.val) • ContinuousLinearMap.proj k
  have hL : ∀ i y, L i y = ((-1 : ℤ) ^ i.val • y) k := fun i y => by simp [L]
  calc _ = ∑ i, L i (∫ z in D, F i z ∂X.μ) := by simp only [hL, Finset.sum_apply]; rfl
    _ = ∑ i, ∫ z in D, L i (F i z) ∂X.μ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        exact ((L i).integral_comp_comm (hI i)).symm
    _ = ∫ z in D, ∑ i, L i (F i z) ∂X.μ :=
        (integral_finsetSum _ fun i _ => (L i).integrable_comp (hI i)).symm
    _ = _ := by
        refine setIntegral_congr_fun hD.1 fun z hz => ?_
        rw [← hid z (hD.2.1 z hz)]
        simp only [hL, Finset.sum_apply, hF]
end ArtinGaloisProofs.z6thd
