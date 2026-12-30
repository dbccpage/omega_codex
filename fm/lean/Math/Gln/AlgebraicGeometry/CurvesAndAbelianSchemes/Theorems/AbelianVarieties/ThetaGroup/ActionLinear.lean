import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ThetaGroups.GroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ThetaGroups.LevelGroup
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_ThetaPt_act_add_and_act_baseScalar_smul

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

open SchrodingerRepresentation.ActLinear in
theorem solution
    {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f) (𝓛 : A.Modules)
    {R : Type} [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)) (θ : ThetaPt f L 𝓛 t) :
    (∀ s s' : Γ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛, ⊤), θ.act (s + s') = θ.act s + θ.act s') ∧
      ∀ (r : R) (s : Γ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛, ⊤)),
        θ.act (baseScalar f t r • s) = baseScalar f t r • θ.act s :=
  ⟨act_add f L 𝓛 t θ, act_smul f L 𝓛 t θ⟩
end S_AlgebraicGeometry_Polarisation_ThetaPt_act_add_and_act_baseScalar_smul
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators

theorem AlgebraicGeometry.Polarisation.ThetaPt.act_add_and_act_baseScalar_smul
    {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f) (𝓛 : A.Modules)
    {R : Type} [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)) (θ : ThetaPt f L 𝓛 t) :
    (∀ s s' : Γ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛, ⊤), θ.act (s + s') = θ.act s + θ.act s') ∧
      ∀ (r : R) (s : Γ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛, ⊤)),
        θ.act (baseScalar f t r • s) = baseScalar f t r • θ.act s := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_ThetaPt_act_add_and_act_baseScalar_smul.solution
end
