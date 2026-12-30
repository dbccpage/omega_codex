import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.KTheory.SimplicialKHomology
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.CharacteristicClass.EulerClass
namespace ArtinAllFields.ComplexKTheory
open ArtinAllFields.Tr CategoryTheory TensorProduct

theorem exists_charClass (p : ℕ) [Fact p.Prime] : ∃ h : HomologyTheory p,
    ∀ (Γ : Type) [Group Γ] (Ξ : (h.H 0).obj (B Γ) ⟶ (h.H 0).obj (B Γ)) (χ : Γ →* ℂ), (∀ γ, χ γ ^ p = 1) → ∃ Θ : CharClass p Γ,
      ∀ n (s : Cyc p n →* Γ) c, h.HasMark Ξ s c →
        ∃ d : ℕ, ∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (z : Cocycle (Cyc p n) Y),
          p ^ d • (Θ.val (z.map s) - c ⊗ₜ[ℤ] (z.line (χ.comp s) - 1)) = 0 :=
  let ⟨h, e, he⟩ := exists_theory p
  ⟨h, fun _ _ Ξ _ hχ => Flat.of_theory hχ h e he Ξ⟩

end ArtinAllFields.ComplexKTheory
