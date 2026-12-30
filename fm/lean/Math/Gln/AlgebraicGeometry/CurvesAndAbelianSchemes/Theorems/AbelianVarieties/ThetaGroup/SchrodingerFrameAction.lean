import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ThetaGroups.GroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ThetaGroups.LevelGroup
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaGroup.MulAction
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaGroup.ScalarAction
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_SchrodingerFrame_act_ofScalar_mul_lift_mul_dualLift_sigma

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators

namespace SchrodingerRepresentation
namespace ActLinear

variable {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f) (𝓛 : A.Modules)
  {R : Type} [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S))

theorem act_add (θ : ThetaPt f L 𝓛 t) (s s' : Γ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛, ⊤)) :
    θ.act (s + s') = θ.act s + θ.act s' := by
  show θ.iso.hom.app _ (Scheme.Modules.pullbackLocalSection _ (s + s')) =
    θ.iso.hom.app _ (Scheme.Modules.pullbackLocalSection _ s) + θ.iso.hom.app _ (Scheme.Modules.pullbackLocalSection _ s')
  rw [Scheme.Modules.pullbackLocalSection_add, map_add]

theorem translate_app_baseScalar (x : SchemeHomOver t f) (r : R) :
    (translate f L t x).app ⊤ (baseScalar f t r) = baseScalar f t r := by
  unfold baseScalar
  conv_rhs => rw [← translate_snd f L t x]
  rfl

theorem act_smul (θ : ThetaPt f L 𝓛 t) (r : R) (s : Γ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛, ⊤)) :
    θ.act (baseScalar f t r • s) = baseScalar f t r • θ.act s := by
  have key : θ.act (baseScalar f t r • s) =
      (((translate f L t θ.pt).app ⊤ (baseScalar f t r)) •
        (θ.iso.hom.app ((translate f L t θ.pt) ⁻¹ᵁ ⊤) (Scheme.Modules.pullbackLocalSection _ s)) :
          Γ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛, (translate f L t θ.pt) ⁻¹ᵁ ⊤)) := by
    show θ.iso.hom.app _ (Scheme.Modules.pullbackLocalSection _ (baseScalar f t r • s)) = _
    rw [Scheme.Modules.pullbackLocalSection_smul, Scheme.Modules.Hom.app_smul]
  rw [key, translate_app_baseScalar]
  rfl

end SchrodingerRepresentation.ActLinear

namespace SchrodingerRepresentation
namespace ThetaRep

variable {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f) (𝓛 : A.Modules)
  {R : Type} [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S))

theorem baseScalar_mul (r r' : R) : baseScalar f t (r * r') = baseScalar f t r * baseScalar f t r' :=
  map_mul (baseScalarHom f t) r r'

end SchrodingerRepresentation.ThetaRep

open SchrodingerRepresentation.ActLinear SchrodingerRepresentation.ThetaRep in
theorem solution
    {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f) (𝓛 : A.Modules)
    {R : Type} [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S))
    {g : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (d : ℕ) [NeZero d] (ω : R) (hω : ω ^ (2 * d) = 1)
    (F : SchrodingerFrame f L 𝓛 t δ) (z : ThetaLevel.Heis δ d)
    (χ : AddChar (ThetaLevel.LevelGroupAuxType δ) R) (hχ : ∀ y, χ y = ThetaLevel.thetaChar δ d R ω z.k y)
    (c : Rˣ) (hc : (c : R) = ThetaLevel.omegaPow d R ω z.a) (y : ThetaLevel.LevelGroupAuxType δ) :
    (ThetaPt.ofScalar c * F.lift z.h * F.dualLift χ).act (F.σ y) =
      baseScalar f t (ThetaLevel.omegaPow d R ω (z.a + ThetaLevel.pair δ d z.k y)) • F.σ (y + z.h) := by
  rw [ThetaPt.mul_act, ThetaPt.mul_act, F.dualLift_act, act_smul, F.lift_act, act_smul, ThetaPt.ofScalar_act, smul_smul,
    ← baseScalar_mul, hc, hχ, ThetaLevel.thetaChar, ← ThetaLevel.omegaPow_add d R ω hω, add_comm z.h y, add_comm (ThetaLevel.pair δ d z.k y) z.a]
end S_AlgebraicGeometry_Polarisation_SchrodingerFrame_act_ofScalar_mul_lift_mul_dualLift_sigma
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators

theorem AlgebraicGeometry.Polarisation.SchrodingerFrame.act_ofScalar_mul_lift_mul_dualLift_sigma
    {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f) (𝓛 : A.Modules)
    {R : Type} [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S))
    {g : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (d : ℕ) [NeZero d] (ω : R) (hω : ω ^ (2 * d) = 1)
    (F : SchrodingerFrame f L 𝓛 t δ) (z : ThetaLevel.Heis δ d)
    (χ : AddChar (ThetaLevel.LevelGroupAuxType δ) R) (hχ : ∀ y, χ y = ThetaLevel.thetaChar δ d R ω z.k y)
    (c : Rˣ) (hc : (c : R) = ThetaLevel.omegaPow d R ω z.a) (y : ThetaLevel.LevelGroupAuxType δ) :
    (ThetaPt.ofScalar c * F.lift z.h * F.dualLift χ).act (F.σ y) =
      baseScalar f t (ThetaLevel.omegaPow d R ω (z.a + ThetaLevel.pair δ d z.k y)) • F.σ (y + z.h) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_SchrodingerFrame_act_ofScalar_mul_lift_mul_dualLift_sigma.solution
end
