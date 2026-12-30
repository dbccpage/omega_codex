import Mathlib
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules
open CategoryTheory

abbrev Cx (A : Type) [CommRing A] : Type 1 := CochainComplex (ModuleCat.{0} A) ℤ

variable {A : Type} [CommRing A] {X Y Z : Cx A}

abbrev Mat (X Y : Cx A) : Type := ∀ i j : ℤ, X.X i →ₗ[A] Y.X j

def comp (n : ℤ) (g : Mat Y Z) (f : Mat X Y) : Mat X Z := fun i j => g (i + n) j ∘ₗ f i (i + n)
@[inherit_doc] scoped notation:80 g:80 " ∘[" n "] " f:81 => comp n g f

def mat (f : X ⟶ Y) : Mat X Y := fun i => Pi.single (M := fun j => X.X i →ₗ[A] Y.X j) i (f.f i).hom
@[simp] theorem mat_same (f : X ⟶ Y) (i : ℤ) : mat f i i = (f.f i).hom := by simp [mat]

def dif (X : Cx A) : Mat X X := fun i j => (X.d i j).hom

def comm (n : ℤ) (f : Mat X Y) : Mat X Y := f ∘[1] dif X - n.negOnePow • dif Y ∘[n] f

def IsChainMapMod (𝔟 : Ideal A) (n : ℤ) (f : Mat X Y) : Prop :=
  ∀ i j, i + n + 1 = j → comm n f i j ∈ 𝔟 • (⊤ : Submodule A (X.X i →ₗ[A] Y.X j))

def Null (𝔟 : Ideal A) (n : ℤ) (f : Mat X Y) : Prop :=
  ∀ i j, i + n = j → ∃ (a : X.X i →ₗ[A] Y.X (j - 1)) (b : X.X (i + 1) →ₗ[A] Y.X j),
    f i j - dif Y (j - 1) j ∘ₗ a - b ∘ₗ dif X i (i + 1) ∈ 𝔟 • (⊤ : Submodule A (X.X i →ₗ[A] Y.X j))

def Inter (𝔟 : Ideal A) (n : ℤ) (f : Mat X Y) (a : X ⟶ X) (b : Y ⟶ Y) : Prop := Null 𝔟 n (f ∘[0] mat a - mat b ∘[n] f)

def IsDeriv {𝔟 : Ideal A} (D : Derivation ℤ A (A ⧸ 𝔟)) (κ : Mat X X) : Prop :=
  ∃ c : ∀ i, X.X i →+ X.X i ⧸ 𝔟 • (⊤ : Submodule A (X.X i)),
    (∀ i (a b : A) x, D a = Ideal.Quotient.mk 𝔟 b → c i (a • x) = a • c i x + Submodule.Quotient.mk (b • x)) ∧
    ∀ i j x y, i + 1 = j → c i x = Submodule.Quotient.mk y → c j (dif X i j x) = Submodule.Quotient.mk (dif X i j y + κ i j x)

def IsSplit (f : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  f ≫ g = 0 ∧ ∀ i, ∃ (r : Y.X i ⟶ X.X i) (s : Z.X i ⟶ Y.X i), f.f i ≫ r = 𝟙 _ ∧ s ≫ g.f i = 𝟙 _ ∧ r ≫ f.f i + g.f i ≫ s = 𝟙 _

variable (X)
def cyc (𝔟 : Ideal A) (i : ℤ) : Submodule A (X.X i) := (𝔟 • ⊤ : Submodule A (X.X (i + 1))).comap (dif X i (i + 1))
def boundary₂ (𝔟 : Ideal A) (i : ℤ) : Submodule A (X.X i) := LinearMap.range (dif X (i - 1) i) ⊔ 𝔟 • ⊤

def IsTermwiseFiniteFree : Prop := ∀ i, Module.Finite A (X.X i) ∧ Module.Free A (X.X i)

structure IsTop (𝔟 : Ideal A) (k : ℤ) (𝔞 : Ideal A) : Prop where
  above : ∀ i > k, cyc X 𝔟 i ≤ boundary₂ X 𝔟 i
  gen : ∃ v ∈ cyc X 𝔟 k, (∀ y ∈ cyc X 𝔟 k, ∃ a : A, y - a • v ∈ boundary₂ X 𝔟 k) ∧ ∀ a : A, a • v ∈ boundary₂ X 𝔟 k ↔ a ∈ 𝔞

structure IsLine (𝔟 : Ideal A) (k : ℤ) (𝔞 : Ideal A) : Prop extends IsTop X 𝔟 k 𝔞 where
  below : ∀ i < k, cyc X 𝔟 i ≤ boundary₂ X 𝔟 i

variable {X}
def HasVal (𝔟 : Ideal A) (k : ℤ) (f : X ⟶ X) (a : A) : Prop := ∀ y ∈ cyc X 𝔟 k, f.f k y - a • y ∈ boundary₂ X 𝔟 k

structure IsTri (𝔟 : Ideal A) (f : X ⟶ Y) (g : Y ⟶ Z) : Prop where
  exact : ∀ i, ∀ y ∈ cyc Y 𝔟 i, g.f i y ∈ boundary₂ Z 𝔟 i ↔ ∃ x ∈ cyc X 𝔟 i, y - f.f i x ∈ boundary₂ Y 𝔟 i
  surj : ∀ i, (∀ x ∈ cyc X 𝔟 (i + 1), f.f (i + 1) x ∈ boundary₂ Y 𝔟 (i + 1) → x ∈ boundary₂ X 𝔟 (i + 1)) →
    ∀ z ∈ cyc Z 𝔟 i, ∃ y ∈ cyc Y 𝔟 i, z - g.f i y ∈ boundary₂ Z 𝔟 i

end ArtinAllFields.CyclicPatchedModules
