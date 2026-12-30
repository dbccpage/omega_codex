import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.GradedMaps
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules
open CategoryTheory
variable {A ι : Type} [CommRing A]

variable (A ι) in
structure OperatorComplex where
  X : Cx A
  op : ι → (X ⟶ X)

def OperatorComplex.IsCone (a : ι) (c : A) (K K' : OperatorComplex A ι) : Prop :=
  let t := K.op a - c • 𝟙 K.X
  ∃ (h : ∀ b, t ≫ K.op b = K.op b ≫ t) (e : K'.X ≅ CochainComplex.mappingCone t),
    ∀ b, K'.op b ≫ e.hom = e.hom ≫ CochainComplex.mappingCone.map t t (K.op b) (K.op b) (h b)

def OperatorComplex.IsKoszul : List (ι × A) → OperatorComplex A ι → OperatorComplex A ι → Prop
  | [], K, K' => K = K'
  | x :: l, K, K' => ∃ K₁, IsCone x.1 x.2 K K₁ ∧ IsKoszul l K₁ K'

abbrev twist (s : A →+* A) : Cx A ⥤ Cx A := (ModuleCat.restrictScalars s).mapHomologicalComplex _
def untwist {s : A →+* A} {X : Cx A} {i : ℤ} (x : ((twist s).obj X).X i) : X.X i := x

def kosSign {h : ℕ} (J : Finset (Fin h)) (i : Fin h) : ℤ := (-1) ^ (J.filter (· < i)).card

structure IsBruhat (s : A →+* A) (I : Ideal A) {f : ℕ} (a : Fin (f + 1) → A) (c : A) {X : Cx A}
    (M : Finset (Fin (f + 1)) → Mat X ((twist s).obj X)) : Prop where
  invol : ∀ x, s (s x) = x
  congr : ∀ x, s x - x ∈ I
  mem : ∀ i, a i ∈ I
  rel : ∀ (J : Finset _) (i j : ℤ), i + J.card + 1 = j → comm J.card (M J) i j = ∑ k ∈ Jᶜ, (kosSign J k * a k) • M (insert k J) i j
  top : M .univ = 0
  res : ∀ i x, untwist (M ∅ i i x) - c • x ∈ I • (⊤ : Submodule A (X.X i))

end ArtinAllFields.CyclicPatchedModules
