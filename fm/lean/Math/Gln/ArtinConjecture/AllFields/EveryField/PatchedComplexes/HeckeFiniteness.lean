import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Weights.Main
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx
variable {p N M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev} {A : Type} [CommRing A]
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  {Λ : Type} [CommRing Λ]

def Eig.weights (e : Eig N S Λ) : Set Λ :=
  {r | ∃ v k, e.η v k = r} ∪ {r | ∃ w ∈ ArtinSoluble.pPlaces p, ∃ g ∈ w.I ⊓ F.G, ∃ i, (e.δ i (S.loc w g) : Λ) - 1 = r}

def Eig.values (e : Eig N S Λ) : Set Λ := {r | ∃ v k, e.s v k = r} ∪ {r | ∃ i a, e.δ i (S.part {v | Gal.Wild v.1} a) = r} ∪
  {r | ∃ v ∉ S.primes, ∃ k, (e.hecke v).coeff k = r}

theorem Num.finite_values [ArtinSoluble.CA.IsCNL Λ] [IsDomain Λ] [Algebra ℤ_[p] Λ] [ArtinSoluble.CA.IsCNL A] [Algebra A Λ] [IsLocalHom (algebraMap A Λ)] (dp : S.IsDeep)
    (hp : ¬ IsUnit (p : Λ)) {e : Eig N S Λ} (sm : e.Small) {𝒜} (h𝒜 : 𝒜 = ⊥ ∨ 𝒜 = ⊤) {k} (occ : D.mult 𝒜 .univ e ⊥ k ≠ 0)
    (wt : e.weights ⊆ Set.range (algebraMap A Λ)) : Module.Finite A (Algebra.adjoin A e.values) :=
  WeightEigenvalues.finite D h𝒜 dp hp sm occ (fun v i => wt (.inl ⟨v, i, rfl⟩)) fun w hw g hg i => wt (.inr ⟨w, hw, g, hg, i, rfl⟩)

end ArtinAllFields.EF.Sh
