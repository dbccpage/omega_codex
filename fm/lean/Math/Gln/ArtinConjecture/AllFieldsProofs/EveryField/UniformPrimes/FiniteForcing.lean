import Gln.ArtinConjecture.AllFieldsProofs.EveryField.UniformPrimes.Defs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.UniformPrimes.UnitCase
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.UniformLevel
open ArtinSoluble ArtinSoluble.L ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.NewtonLifting
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {R : Type} [CommRing R]

theorem exists_forcing {D : Setting p} (A : D.Cls) [CA.IsCNL R]
    [Finite (IsLocalRing.ResidueField R)] (hp : ¬ IsUnit (p : R)) (hN : ¬ p ∣ n + 1) {I₁ 𝔟 J : Ideal R} (S : A.Level)
    {ρ : D.K.G → Mat n R} (hρ : IsAdm I₁ 𝔟 J ρ) (cont : IsCont R ρ)
    (unr : ∀ g ∈ inertiaOff D.K.G S.1.set, MatrixCongruent I₁ (ρ g) 1) :
    ∃ W : Set (Place p), W.Finite ∧ W ⊆ A.set \ S.1.set ∧
      ∀ (N a : ℕ) (ρ' : Representation ℤ D.K.G (slB n 𝔟 (lvl J N) →+ ZMod (p ^ a))),
        Dual.IsDual (adB hρ N) ρ' AddMonoidHom.eval → ∀ y ∈ Dual.Z1S ρ' S.1.set,
        (∀ w ∈ W, ∀ φ : D.K.G, Place.IsFrob D.K.G w φ → Good 𝔟 J N a ρ y φ) →
        ∀ w ∈ A.set \ S.1.set, ∀ φ : D.K.G, Place.IsFrob D.K.G w φ → Good 𝔟 J N a ρ y φ := by
  exact FoxCalculusForcing.forcing_of_unit A hp S hρ cont unr (FoxCalculusForcing.isUnit_size hp hN)

end ArtinAllFieldsProofs.UniformLevel
