import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.SliceData
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Points.BoundaryRing
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles
open Function
open Rep (BoundaryRing boundaryRingReduction)

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} [X.Principal] (F : Forms D.toR (BoundaryRing D X.Λ))

structure Imports : Prop where
  drops : F.Drops X (algebraMap _ _)
  residual : ∀ (κ : Type) [Field κ] [IsAlgClosed κ] [Algebra (Iwasawa X.Λbar D.Γ) κ] (g : BoundaryRing D X.Λbar →ₐ[Iwasawa X.Λbar D.Γ] κ),
    Injective g → Residual X.toSliceRing X.n (F.map (g.toRingHom.comp (boundaryRingReduction X).π))
  solved : ∃ N : D.Layer → ℕ, ∀ (K : Type) [Field K] [IsAlgClosed K] (j : BoundaryRing D X.Λ →+* K), Injective j →
    ∃ (lam : ℤ_[p]ˣ) (w : Lifts D.toR K), ¬ (p : ℤ_[p]) ∣ lam + 1 ∧ ∀ L Q, L.Safe → L.Splits Q → Solves L Q (F.map j) lam w ∧
      (N L ≤ Q.card → Rational (Set.range (j ∘ algebraMap (Iwasawa X.Λ D.Γ) _)) (Set.range j) (w L Q))

structure BoundaryRingData (F₀ : Forms D.toR (BoundaryRing D X.Λ)) extends Data X where
  o' : (boundaryRingReduction X).O ⊥ →+* O
  o'_inj : Injective o'
  o_eq : o = o'.comp (Rep.toBoundaryRing X)
  F_eq : F = F₀.map (o'.comp (algebraMap _ _))
  𝔸_eq : 𝔸 = Set.range fun a : BoundaryRing D X.Λ => i (o' (algebraMap _ _ a))

end ArtinSoluble.L.LagrangianBundles
