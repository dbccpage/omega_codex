import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.FunctionFieldPresentation

open MvPolynomial

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

def componentEmbeddingsVisiblePoints : Prop :=
  ∀ {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) {d : ℕ} {HH : Type} [Field HH] [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH] {D' : Fin (d + 1) → Derivation ℤ HH HH} {Y : Type} [Fintype Y] {u : Y → Fin (d + 1) → HH} {M : Y → HH} {Γ : Type} [Fintype Γ] {x : Γ → Fin (d + 1) → K} (h : isHyperplaneMomentData K d HH D' u M x) (Ω : Type) [Field Ω] [Algebra HH Ω] (k0 : Type) [Field k0] [Algebra k0 Ω] (y y' : Y) (hs : sameVanishingIdeal k0 (fun j => algebraMap HH Ω (u y j)) (fun j => algebraMap HH Ω (u y' j))),
    ∃ σ : IntermediateField.adjoin k0 (Set.range (fun j => algebraMap HH Ω (u y j))) →ₐ[k0] Ω,
      ∀ j, σ ⟨algebraMap HH Ω (u y j), IntermediateField.subset_adjoin k0 _ ⟨j, rfl⟩⟩ =
        algebraMap HH Ω (u y' j)

open scoped Classical in
def traceEqSumVisiblePoints : Prop :=
  ∀ {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) {d : ℕ} {HH : Type} [Field HH] [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH] {D' : Fin (d + 1) → Derivation ℤ HH HH} {Y : Type} [Fintype Y] {u : Y → Fin (d + 1) → HH} {M : Y → HH} {Γ : Type} [Fintype Γ] {x : Γ → Fin (d + 1) → K} (h : isHyperplaneMomentData K d HH D' u M x) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra HH Ω] (k0 : Type) [Field k0] [Algebra k0 Ω] (a : Fin (d + 1)) (c : K →+* k0) (hc : ∀ c0, algebraMap k0 Ω (c c0) = algebraMap HH Ω (extensionConstHom K d HH c0)) (th : Fin (d + 1) → k0) (hth : ∀ l, l ≠ a → algebraMap k0 Ω (th l) = algebraMap HH Ω (extensionVar K d HH l)) (htr : Transcendental k0 (algebraMap HH Ω (extensionVar K d HH a))) (y : Y) [Algebra (RatFunc k0) (IntermediateField.adjoin k0 (Set.range (fun j => algebraMap HH Ω (u y j))))] [IsScalarTower k0 (RatFunc k0) (IntermediateField.adjoin k0 (Set.range (fun j => algebraMap HH Ω (u y j))))] [FiniteDimensional (RatFunc k0) (IntermediateField.adjoin k0 (Set.range (fun j => algebraMap HH Ω (u y j))))] (hX : (algebraMap (RatFunc k0) (IntermediateField.adjoin k0 (Set.range (fun j => algebraMap HH Ω (u y j)))) RatFunc.X : Ω) = algebraMap HH Ω (extensionVar K d HH a)) (σ : Y → (IntermediateField.adjoin k0 (Set.range (fun j => algebraMap HH Ω (u y j))) →ₐ[k0] Ω)) (hσ : ∀ y', sameVanishingIdeal k0 (fun j => algebraMap HH Ω (u y j)) (fun j => algebraMap HH Ω (u y' j)) → ∀ j, σ y' ⟨algebraMap HH Ω (u y j), IntermediateField.subset_adjoin k0 _ ⟨j, rfl⟩⟩ = algebraMap HH Ω (u y' j)) (g : IntermediateField.adjoin k0 (Set.range (fun j => algebraMap HH Ω (u y j)))),
    ((algebraMap (RatFunc k0)
      (IntermediateField.adjoin k0 (Set.range (fun j => algebraMap HH Ω (u y j))))
        (Algebra.trace (RatFunc k0) _ g) : Ω)) =
      ∑ y' ∈ Finset.univ.filter (fun y' => sameVanishingIdeal k0 (fun j => algebraMap HH Ω (u y j))
        (fun j => algebraMap HH Ω (u y' j))), σ y' g

end AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂
