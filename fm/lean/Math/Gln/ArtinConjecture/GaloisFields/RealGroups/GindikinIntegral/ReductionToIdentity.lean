import Gln.ArtinConjecture.GaloisFields.RealGroups.GindikinIntegral.PositiveDefiniteCone
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.GindikinIntegralSplit
open ArtinGalois.Z

def one (N : ℕ) : Fin N → Fin N → ℝ := fun a b => if a = b then 1 else 0

def GindikinIntegrandAtBase {N d : ℕ} (ξ : GL (Fin N) ℂ →* Matrix (Fin d) (Fin d) ℂ) (x : Fin N → Fin N → ℝ) (s : ℂ)
    (y : Fin N → Fin N → ℝ) (a b : Fin d) : ℂ :=
  (((hm y).det.re / (hm x).det.re : ℝ) : ℂ) ^ s * cexp (-(hm y * (hm x)⁻¹).trace) *
    (I ^ (N * (N - 1) / 2) * ((hm x).det ^ N)⁻¹) * ((hm y * (hm x)⁻¹).det ^ (-(N : ℤ)) * tE ξ (hm y * (hm x)⁻¹)⁻¹ a b)

def SigMove : Prop := ∀ (N d : ℕ) (ξ : GL (Fin N) ℂ →* Matrix (Fin d) (Fin d) ℂ) (s c : ℂ),
  (∀ a b : Fin d, IntegrableOn (fun y => GindikinIntegrandAtBase ξ (one N) s y a b) (PosDefHermitianCone N) ∧
    ∫ y in PosDefHermitianCone N, GindikinIntegrandAtBase ξ (one N) s y a b = if a = b then c else 0) →
  ∀ x : Fin N → Fin N → ℝ, (hm x).PosDef → ∀ a b : Fin d, ∫ y in PosDefHermitianCone N, GindikinIntegrandAtBase ξ x s y a b = if a = b then c else 0

def SigOne : Prop := ∀ (N : ℕ), 0 < N → ∀ (k : Fin N → ℤ), StrictAnti k → ∀ (d : ℕ)
  (ξ : GL (Fin N) ℂ →* Matrix (Fin d) (Fin d) ℂ),
  (∃ ξ' : GL (Fin N) ℂ →* Matrix (Fin d) (Fin d) ℂ, (∀ g, ξ' g = (ξ g⁻¹)ᵀ) ∧ IsHighestWeightRep₂ (fun i => k i + i.val) ξ') →
  ArtinGalois.AutZ.ArchimedeanIntegralFormula → ∃ r : ℝ, ∀ s : ℂ, r < s.re → ∀ a b : Fin d,
  IntegrableOn (fun y => GindikinIntegrandAtBase ξ (one N) s y a b) (PosDefHermitianCone N) ∧ ∫ y in PosDefHermitianCone N, GindikinIntegrandAtBase ξ (one N) s y a b =
    if a = b then (2 * Real.pi * I) ^ (N * (N - 1) / 2) * ∏ i, Gamma (s + ((k i : ℤ) : ℂ)) else 0

theorem sig_of (hM : SigMove) (hO : SigOne) : Sig := by
  intro N hN k hk d ξ hw hKZ
  obtain ⟨r, hr⟩ := hO N hN k hk d ξ hw hKZ
  exact ⟨r, fun s hs x hx a b => hM N d ξ s _ (hr s hs) x hx a b⟩

end ArtinGaloisProofs.GindikinIntegralSplit
