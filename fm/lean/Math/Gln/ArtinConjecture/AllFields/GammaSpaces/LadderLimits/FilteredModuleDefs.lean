import Gln.ArtinConjecture.AllFields.GammaSpaces.LadderLimits.Defs
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Lim
open CategoryTheory

structure FilteredModuleOverAlgebra (W Λ : Type) [CommRing W] [CommGroup Λ] where
  (A E : Type)
  [ring : CommRing A]
  [grp : AddCommGroup E]
  [mod : Module A E]
  ev : MonoidAlgebra W Λ →+* A
  F : ℕ →o Submodule A E
attribute [instance] FilteredModuleOverAlgebra.ring FilteredModuleOverAlgebra.grp FilteredModuleOverAlgebra.mod

namespace FilteredModuleOverAlgebra
section
variable {W Λ : Type} [CommRing W] [CommGroup Λ] (X : FilteredModuleOverAlgebra W Λ) (b : ℕ) (l : List (MonoidAlgebra W Λ)) {r : ℕ}

def comb (v : Fin r → X.E) (w : Fin r → W) : X.E := ∑ i, X.ev (algebraMap _ _ (w i)) • v i

structure IsParam (M D : ℕ) (g : ℕ → X.A) : Prop where
  nil : ∀ i < D, ∃ z ∈ Ideal.ofList (l.map X.ev), ∀ c, ∀ v ∈ X.F c, g i ^ b • v = z • v
  coreg : ∀ c, c + b ≤ M → ∀ i < D, ∀ v ∈ X.F c, (∀ a < i, g a • v = 0) → ∃ w ∈ X.F (c + b), (∀ a < i, g a • w = 0) ∧ g i • w = v
  gen : ∃ v : Fin b → X.E, (∀ i, v i ∈ X.F b) ∧ ∀ c, ∀ x ∈ X.F c, (∀ i < D, g i • x = 0) → ∃ w, x = X.comb v w

def HasMatrix (π : W) (h : MonoidAlgebra W Λ) (a : Fin r → Fin r → W) : Prop :=
  ∃ v : Fin r → X.E, (∀ i, v i ∈ X.F b) ∧ (∀ i, ∀ s ∈ l, X.ev s • v i = 0) ∧ (∀ i, X.ev h • v i = X.comb v (a i)) ∧ (∀ w, X.comb v w = 0 → ∀ i, π ∣ w i) ∧
    ∀ c, ∀ x ∈ X.F c, (∀ s ∈ l, X.ev s • x = 0) → ∃ w, x = X.comb v w
end

def IsLayerFiltration {p n : ℕ} [Fact p.Prime] {S κ : Type} [Field κ] (X : FilteredModuleOverAlgebra (WittVector p κ) (Lat S (p ^ n))) (L : Ladders S p κ n) (j k d : ℕ) : Prop :=
  InRange p (L.X k) d d ∧ ∃ e : ∀ c, (H (ZMod (p ^ j)) d).obj (L.obj k c) →+ X.E, (∀ c, Function.Injective (e c)) ∧
    (∀ c v, v ∈ X.F c ↔ ∃ x, e c x = v) ∧ ∀ c c' (h : c ≤ c') (b : κˣ) t x,
      e c' ((H _ _).map (L.map h (Lat.norm S (p ^ k) (p ^ n) t) (b ^ p ^ (n - k))) x) = X.ev (.single t (Tr.teich p κ b)) • e c x

end FilteredModuleOverAlgebra
end ArtinAllFields.GammaSpaceModel.Lim
