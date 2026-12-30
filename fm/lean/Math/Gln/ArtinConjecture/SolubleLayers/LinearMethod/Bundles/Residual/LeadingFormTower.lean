import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Residual.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.PrincipalSliceForms
namespace ArtinSoluble.L.LagrangianBundles.Tr
open Function
open Rep (BoundaryRing boundaryRingReduction)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} [X.Principal] {M : SliceTheory.Meas X}

theorem imports (hM : M.Layers) (G : ∀ b, Gal M b)
    (h : ∃ N : D.Layer → ℕ, ∀ (K : Type) [Field K] [IsAlgClosed K] (j : BoundaryRing D X.Λ →+* K), Injective j →
      ∃ (lam : ℤ_[p]ˣ) (w : Lifts D.toR K), ¬ (p : ℤ_[p]) ∣ lam + 1 ∧ ∀ L Q, L.Safe → L.Splits Q → Solves L Q ((hM.tower.F ⊥).map j) lam w ∧
        (N L ≤ Q.card → Rational (Set.range (j ∘ algebraMap (Iwasawa X.Λ D.Γ) _)) (Set.range j) (w L Q))) : Imports (X := X) (hM.tower.F ⊥) := by
  refine ⟨hM.drops, fun κ _ _ _ g hg => ?_, h⟩
  have ex (A : Type) [CommRing A] [IsDomain A] : ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (j : A →+* K), Injective j :=
    ⟨AlgebraicClosure (FractionRing A), inferInstance, inferInstance, (algebraMap (FractionRing A) _).comp (algebraMap A _),
      (algebraMap (FractionRing A) _).injective.comp (IsFractionRing.injective A _)⟩
  obtain ⟨K, _, _, j, hj⟩ := ex (BoundaryRing D X.Λ)
  obtain ⟨N, h⟩ := h
  obtain ⟨lam, w, -, s⟩ := h K j hj
  exact residual hM (j := j) hj (fun L Q a b => (s L Q a b).1) (g.comp_algebraMap ▸ hg.comp (Rep.edgeΓ D).algebraMap_injective)
    g.toRingHom g.commutes (g.toRingHom.comp (boundaryRingReduction X).π) (fun _ => rfl) G

end ArtinSoluble.L.LagrangianBundles.Tr
