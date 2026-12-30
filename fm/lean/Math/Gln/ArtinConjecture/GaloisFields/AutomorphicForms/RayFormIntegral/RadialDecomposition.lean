import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RayFormIntegral.Fubini
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RayFormIntegral.RadialIntegral
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Filter
open scoped Classical ContDiff ComplexOrder Topology ENNReal
noncomputable section
namespace ArtinGaloisProofs.RayFormEdgeVectors
open ArtinGalois.Z ArtinGalois.QuotientStokesForms ArtinGalois.RayForm ArtinGaloisProofs.SlabStokes
set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def TruncatedRadialIntegrand (φ : Setup.Test (K := K) (N := N)) (η : X.ValuedDifferentialForm X.q) (c' : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q + 1) → X.H)) (v' : X.δ → ℂ)
    (p : (Fin X.q → ℝ) × X.Z) : ℂ :=
  if p.1 ∈ Setup.simp X.q ∧ p.2.1 ∈ X.cone then omI X φ η (X.pt c'.2 p.1) c'.1 (edge₄ X c'.2) p.2 ⬝ᵥ v' else 0

lemma Hc_meas (hD : ArtinGalois.OmegaClosedThetaDecay.ThD) (hP : PullbackHasSum) {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ}
    (hPol : X.IsPol P) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) {η : X.ValuedDifferentialForm X.q}
    (hη : X.Closed false η) (c' : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q + 1) → X.H)) (hc : ∀ i, c'.2 i ∈ X.cone) (v' : X.δ → ℂ) :
    Measurable (TruncatedRadialIntegrand X φ η c' v') := by
  have := ArtinGaloisProofs.StabilizerFiniteness.countable_ga_quotient X
  set S : Set ((Fin X.q → ℝ) × X.H) := Setup.simp X.q ×ˢ X.cone with hS
  have hSm : MeasurableSet S := (simp_compact X.q).measurableSet.prod (ArtinGaloisProofs.StabilizerFiniteness.cone_open X).measurableSet
  have hq : ∀ q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U, Measurable fun s => S.piecewise
      (fun s : (Fin X.q → ℝ) × X.H => omI X φ η (X.pt c'.2 s.1) c'.1 (edge₄ X c'.2) (s.2, q) ⬝ᵥ v') 0 s := by
    intro q
    have h0 : ContinuousOn (fun s : (Fin X.q → ℝ) × X.H => omI X φ η (X.pt c'.2 s.1) c'.1 (edge₄ X c'.2) (s.2, q)) S :=
      ContinuousOn.comp (g := fun p : X.H × X.H => omI X φ η p.1 c'.1 (edge₄ X c'.2) (p.2, q))
        (f := fun s : (Fin X.q → ℝ) × X.H => (X.pt c'.2 s.1, s.2)) (t := X.cone ×ˢ X.cone)
        (jc X hD hP hPol hφ hη c'.1 (edge₄ X c'.2) q)
        (((pt_cont X c'.2).comp continuous_fst).prodMk continuous_snd).continuousOn
        (fun s hs => ⟨pt_mem X c'.2 hc s.1 hs.1, hs.2⟩)
    have h1 : ContinuousOn (fun s : (Fin X.q → ℝ) × X.H =>
        omI X φ η (X.pt c'.2 s.1) c'.1 (edge₄ X c'.2) (s.2, q) ⬝ᵥ v') S := by
      have h2 := (DotProductContinuousLinearMap X v').continuous.comp_continuousOn h0
      refine h2.congr fun s _ => ?_
      simp only [Function.comp_apply, Ld_apply_eq_dotProduct]
    exact h1.measurable_piecewise continuousOn_const hSm
  have hHm : Measurable fun p : ((Fin X.q → ℝ) × X.H) × (FiniteAdelicGeneralLinear₂ K N ⧸ X.U) => S.piecewise
      (fun s : (Fin X.q → ℝ) × X.H => omI X φ η (X.pt c'.2 s.1) c'.1 (edge₄ X c'.2) (s.2, p.2) ⬝ᵥ v') 0 p.1 :=
    measurable_from_prod_countable_left hq
  have hG := hHm.comp (MeasurableEquiv.prodAssoc (α := Fin X.q → ℝ) (β := X.H) (γ := FiniteAdelicGeneralLinear₂ K N ⧸ X.U)).symm.measurable
  convert hG using 1
  funext p
  simp [TruncatedRadialIntegrand, Set.piecewise, hS, MeasurableEquiv.prodAssoc]

def ConeTruncatedIntegrand (φ : Setup.Test (K := K) (N := N)) (η : X.ValuedDifferentialForm X.q) (c' : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q + 1) → X.H)) (v' : X.δ → ℂ)
    (z : X.Z) : ℂ := ∫ t in Setup.simp X.q, TruncatedRadialIntegrand X φ η c' v' (t, z)

lemma Gc_eq (φ : Setup.Test (K := K) (N := N)) (η : X.ValuedDifferentialForm X.q) (c' : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q + 1) → X.H))
    (v' : X.δ → ℂ) (z : X.Z) (hz : z.1 ∈ X.cone) : ConeTruncatedIntegrand X φ η c' v' z = SimplexIntegratedIntegrand X φ η c' v' z :=
  setIntegral_congr_fun (simp_compact X.q).measurableSet fun t ht => by simp [TruncatedRadialIntegrand, ht, hz]

theorem radialDecomposition_holds : RadialDecomposition := by
  intro hTD hH K _ _ N X D φ η hDD hη hφ c' hc v'
  have hH' := hH
  obtain ⟨_, _, _, _, hP, hQ, hL, _, _⟩ := hH
  obtain ⟨P, hPol⟩ := (hP K N X).1
  have hGm : Measurable (ConeTruncatedIntegrand X φ η c' v') :=
    (StronglyMeasurable.integral_prod_left (f := fun t z => TruncatedRadialIntegrand X φ η c' v' (t, z))
      (μ := volume.restrict (Setup.simp X.q)) (Hc_meas X hTD hP hPol hφ hη c' hc v').stronglyMeasurable).measurable
  have hinv : ∀ g z, z.1 ∈ X.cone → ConeTruncatedIntegrand X φ η c' v' z =
      ((LinearMap.det (ArtinGaloisProofs.ThetaIntegralHolomorphy.actLinearMap₃ X g) : ℝ) : ℂ) * ConeTruncatedIntegrand X φ η c' v' (ArtinGaloisProofs.StabilizerFiniteness.mv X g z) := by
    intro g z hz
    have hgz : (ArtinGaloisProofs.StabilizerFiniteness.mv X g z).1 ∈ X.cone := ArtinGaloisProofs.StabilizerFiniteness.act_cone X g hz
    rw [Gc_eq X φ η c' v' z hz, Gc_eq X φ η c' v' _ hgz, SimplexIntegratedIntegrand, SimplexIntegratedIntegrand, ← integral_const_mul]
    refine setIntegral_congr_fun (simp_compact X.q).measurableSet fun t ht => ?_
    rw [ArtinGaloisProofs.OmegaIntegrability.omI_inv X hP hPol hφ hη c'.1 (edge₄ X c'.2) (pt_mem X c'.2 hc t ht) g z hz, smul_dotProduct,
      smul_eq_mul]
  have hFi := (rayFormFubini_holds hTD hH' K N X D φ η hDD hη hφ c' hc v').1
  have hGi : IntegrableOn (ConeTruncatedIntegrand X φ η c' v') D X.μ :=
    hFi.congr_fun (fun z hz => (Gc_eq X φ η c' v' z (hDD.2.1 z hz)).symm) hDD.1
  obtain ⟨h1, h2⟩ := rad_int X hL hQ hDD (ConeTruncatedIntegrand X φ η c' v') hGm hinv hGi
  have hrad : ∀ z : X.Z, z.1 ∈ X.cone → rad X (ConeTruncatedIntegrand X φ η c' v') z = rad X (SimplexIntegratedIntegrand X φ η c' v') z := fun z hz =>
    setIntegral_congr_fun measurableSet_Ioi fun r hr => by
      rw [Gc_eq X φ η c' v' (r • z.1, z.2) (cone_smul X hr hz)]
  have hsm := measurableSet_slab₆ X hDD.1
  refine ⟨h1.congr_fun (fun z hz => hrad z (hDD.2.1 z hz.1)) hsm, ?_⟩
  rw [← setIntegral_congr_fun hDD.1 (fun z hz => Gc_eq X φ η c' v' z (hDD.2.1 z hz)), h2,
    setIntegral_congr_fun hsm (fun z hz => hrad z (hDD.2.1 z hz.1))]

end ArtinGaloisProofs.RayFormEdgeVectors
