import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.LinkedSummands
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Lift
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.FormalSecant.Secant
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev}
variable {𝔜 : Chain O A} {E : Scal O}

theorem Bases.Under.tripod {B : Bases O A} (h : B.Under 𝔜) (C : Type) [Field C] [CharZero C] [IsAlgClosed C] [Algebra O C]
    {v : D.K.Prime} (hv : v.place ∈ A.set) : ∀ᶠ S in high A, ∀ f ∉ B.Z 0 (2 * D.b) 0 S, ∃ g ∉ genericParallelLegIdeal O D,
    ∀ v₀ : PlainLocalUniversalRing O D Empty (2 * D.b) →ₐ[O] C, Module.Finite O v₀.range → genericParallelLegIdeal O D ≤ RingHom.ker v₀ → v₀ g ≠ 0 →
    ∀ X : Set (PlainUniversalRingEmpty O D (2 * D.b)), X.Countable → (∀ 𝔓 ∈ B.fibre S (RingHom.ker v₀), Disjoint X 𝔓) →
    ∃ (N : Num O C) (z : PlainUniversalRingEmpty O D (2 * D.b + 2 * D.b + 1) →ₐ[O] N.Λ) (c : _ →ₐ[O] N.Λ), B.Z 0 _ 0 S ≤ RingHom.ker z ∧ z f ≠ 0 ∧
      Apart (E := N.E) (frob v) z ∧ B.General S v₀ X (z.comp (subSolutionHom O D _ 0 _)) ∧ B.General S v₀ X c ∧ ∃ k : ℕ, ∀ u ∈ DistinguishedWildPrimes D, ∀ j : ℤ,
        ∃ z', Apart (E := N.E) (frob v) z' ∧ Linked (E := N.E) 𝔜 S u (p ^ k * j) c (z.comp (toK O D Empty _)) z' := TripodSolutions.IntegralHeckeFunctions.tripod h C hv

end ArtinAllFields.EF.LocalAtP
