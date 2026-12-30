import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerElements.FixedQuotient
import Gln.AnabelianGeometry.Foundations.Statements.Places.Basic

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots

def GeometricPartFixesSquare : Prop := ForallWittCurveData fun p l _ _ K _ _ 𝒪 r₀ E em X a _ t d => ∀ i₁ i₂ U₁ U₂ a' α₁ α₂ w (N : ℕ), IsUnitRootCharacter p l 𝒪 E em X (t i₁) (d i₁) U₁ →
  IsUnitRootCharacter p l 𝒪 E em X (t i₂) (d i₂) U₂ → (∀ g, fr p E (kF (K := K) p) a ((U₁ g : (RamifiedWittVector p E (kF (K := K) p))ˣ) : RamifiedWittVector p E (kF (K := K) p)) = U₁ g ∧ fr p E (kF (K := K) p) a ((U₂ g : (RamifiedWittVector p E (kF (K := K) p))ˣ) : RamifiedWittVector p E (kF (K := K) p)) = U₂ g) → IsUnitRootKummerElement p l 𝒪 r₀ X a' (t i₁) α₁ → IsUnitRootKummerElement p l 𝒪 r₀ X a' (t i₂) α₂ →
  (∀ w' (g : X.G) (n : ℕ), Gd X.F X.S w' → HE.Fr p g.1 w' n → fr p E (kF (K := K) p) 1 (em (d i₁ g.1)) = em (d i₂ g.1)) → Gd X.F X.S w →
  (∃ g ∈ X.G, ∃ n, HE.Fr p g w n ∧ (𝒪.valuation (t i₁ g) ≠ 1 ∨ 𝒪.valuation (t i₂ g) ≠ 1)) → 1 ≤ N →
  (∀ g : X.G, HE.InertAt g.1 w → fr p E (kF (K := K) p) 1 ((U₁ g : (RamifiedWittVector p E (kF (K := K) p))ˣ) : RamifiedWittVector p E (kF (K := K) p)) ^ N = ((U₂ g : (RamifiedWittVector p E (kF (K := K) p))ˣ) : RamifiedWittVector p E (kF (K := K) p)) ^ N) →
  ∃ (U : Subgroup (HE.GK K)) (k : ℕ), (∀ g ∈ X.G, g ^ (p ^ k) ∈ U) ∧
    ∀ g ∈ HE.barPart (K := K) p X.G, g ∈ U → g ((α₁ ^ p / α₂) ^ 2) = (α₁ ^ p / α₂) ^ 2

theorem geometricPartFixesSquare_red : CoversAndCorrespondences → GeometricPartFixesSquare → LC := by
  intro hCr2 hCore p l _ _ hpl ka K _ _ _ _ _ hK 𝒪 r₀ E a₁ Fd em X a s t d h1 hX hOut h2 h3
    i₁ i₂ U₁ U₂ a' α₁ α₂ w N hU₁ hU₂ hfr hK₁ hK₂ hdet hw hns hN hin
  obtain ⟨U, k, hpow, hcore⟩ := hCore p l hpl ka K hK 𝒪 r₀ E a₁ Fd em X a s t d h1 hX hOut h2 h3
    i₁ i₂ U₁ U₂ a' α₁ α₂ w N hU₁ hU₂ hfr hK₁ hK₂ hdet hw hns hN hin
  exact geometricPart_end p X (fun c n hn => ((hCr2 p l hpl ka K hK X hX.1).2.2.2.1 c n hn).2)
    α₁ α₂ a' hK₁.1 hK₁.2.2.1 hK₂.2.2.1 U k hpow hcore

end AffineCurveCorrespondences
end G
end PadicSections
