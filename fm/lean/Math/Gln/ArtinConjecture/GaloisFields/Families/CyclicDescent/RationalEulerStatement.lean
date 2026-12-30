import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)
open LocalCorrespondence (lf)
set_option genInjectivity false
set_option genSizeOf false

def TwistedEulerPolynomialRational [CanP] : Prop := AllF fun B D _ _ φ0 𝓕 => ∀ (w : RamanujanSelberg.Pl D.K) (η : Gal D.K →* ℂˣ) (m : ℕ), (B.p : 𝓞 D.K) ∉ w.asIdeal →
  D.LiesAbovePlaceSet₂ D.S0 w → (∃ v : RamanujanSelberg.Pl D.F, PlaceLiesAbove w v ∧ D.nn ≤ v.asIdeal) → 0 < m → η ^ m = 1 → IsOpen (η.ker : Set (Gal D.K)) →
  (∀ z : Ql B.p, z ^ m = 1 → ∃ t, 𝓕.x0 t = z) →
  (∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ V, ArtinGalois.Aut.HasFiniteLocalParameter r w φ0 V → ∀ u, LocalCorrespondence.LF.deg u = 0 → V.ρ u ^ m = 1) →
  ∃ (H : 𝓕.TT[X]) (v : 𝓕.TT), v ≠ 0 ∧ H.coeff 0 = v ∧ ∀ χ x Fs, 𝓕.Appr χ x Fs → ∃ (P : ℕ → (Ql B.p)[X]) (H' : 𝓕.TT[X]) (s : 𝓕.TT),
    x s ≠ 0 ∧ C s * H = C v * H' ∧ (∀ᶠ n in NatHyperfilter₂, EulTw B w (Fs n) η (P n)) ∧ PolynomialTendsto P (C (x s)⁻¹ * H'.map x)
def TwistedEulerRationalOfInputs : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → FinOrderCharsZariskiDense → FamilyThroughAnchorTheorems → TwistedEulerPolynomialRational
def FixedComponentDescentOfInputs : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → FinOrderCharsZariskiDense → FamilyThroughAnchorTheorems → BaseChangeTowerProperties → ArtinGalois.FA.F_degree → L7b → FamilyLevelIndependence → FamilyBaseChangeTheorem →
  FamilyChangeOfDatum → FamilyAxisTheorem → CyclicGeneratorAction → ComponentAnchorEtale → InvariantCyclicDescent → TwistedEulerPolynomialRational → FixedComponentCyclicDescent
end ArtinGalois.Fam
