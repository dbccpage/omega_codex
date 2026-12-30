import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.Statement
namespace ArtinSoluble.L.Multivectors
open Fam IsLocalRing
variable {p : ℕ} [Fact p.Prime] (C : Type) {B : Base p} {W : Basic} {L : LimitField p} [B.Over L.toSubgroup] {T Λ' A : Type}
  [CommRing T] [IsLocalRing T] [CommRing Λ'] [IsLocalRing Λ'] [IsNoetherianRing Λ'] [PComplete p Λ']
  [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra C A]

structure OnJet (V : Values B W) (𝔏 : Locals p) (Y : Forms B W L T) (f : T →+* Λ') [IsLocalHom f] (κ : Λ' →+* A)
    (η : Blocks W.N A fun v : B.PrimesAboveP L => v.K) where
  Λ : Type
  [ring : CommRing Λ]
  [loc : IsLocalRing Λ]
  [noeth : IsNoetherianRing Λ]
  [pComplete : PComplete p Λ]
  [complete : IsAdicComplete (maximalIdeal Λ) Λ]
  X : Forms B W L Λ
  q : T →+* Λ
  [isLocal : IsLocalHom q]
  ι : Λ →+* A
  comp : ι.comp q = κ.comp f
  S₀_eq : X.S₀ = Y.S₀
  Θ_eq : ∀ S [Fact (IsLevel L.toSubgroup S)], Y.S₀ ⊆ S → ∀ t, V.Θ X 1 S t = (edge B L S).spec q (V.Θ Y 1 S t)
  isOver : ∀ S [Fact (IsLevel L.toSubgroup S)], Y.S₀ ⊆ S → ∀ t, ((edge B L S).spec f (V.Θ Y 1 S t)).IsOver
  val_eq : ∀ S [Fact (IsLevel L.toSubgroup S)], Y.S₀ ⊆ S → ∀ t,
    (edge B L S).val ι (V.Θ X 1 S t) =ᶠ[(edge B L S).near C] (edge B L S).val κ ((edge B L S).spec f (V.Θ Y 1 S t))
  Z : Multivector C V 𝔏 X 1 ι η

attribute [instance] OnJet.ring OnJet.loc OnJet.noeth OnJet.pComplete OnJet.complete OnJet.isLocal

end ArtinSoluble.L.Multivectors
