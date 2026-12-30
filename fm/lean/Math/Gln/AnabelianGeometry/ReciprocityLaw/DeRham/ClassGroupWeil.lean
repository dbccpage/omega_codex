import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.ClassGroup

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
open NumberField IsDedekindDomain Filter Polynomial Reduction

def ClassGroupWeil : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra (AlgebraicClosure K) F] (J : Finset F)
    (ℓ : ℕ) [Fact ℓ.Prime], IsForm K (AlgebraicClosure K) J →
    ∃ T : TateModule K (AlgebraicClosure K) J ℓ, ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      ∃ P : ℤ[X], (∀ z : ℂ, aeval z P = 0 → ‖z‖ ^ 2 = v.asIdeal.absNorm) ∧
        ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.IsPrime → 𝔓.LiesOver v.asIdeal →
          ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
            (∀ x : 𝓞 (AlgebraicClosure K), σ • x - x ^ v.asIdeal.absNorm ∈ 𝔓) →
            (T.ρ σ).charpoly = P.map (Int.castRingHom _)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
