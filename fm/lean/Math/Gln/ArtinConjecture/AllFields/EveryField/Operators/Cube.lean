import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Defs
noncomputable section
open scoped Classical
open Matrix
namespace ArtinAllFields.EF.Op
variable {D V M B : Type} [Fintype D] [AddCommGroup M] [CommRing B] {a b : ℕ}

def cube (c : List V → M) (v : Set D → V) : M := Kron.kuhn c fun T : Finset (Fin (Fintype.card D)) => v {d | Fintype.equivFin D d ∈ T}

def susp (top : V → Prop) (c : List V → M) (s : List V) : M := if (∀ v ∈ s.dropLast, ¬ top v) ∧ ∃ v ∈ s, top v then c s.dropLast else 0

abbrev SquareMatrix₁₃ (N : ℕ) (B : Type) : Type := Matrix (Fin N) (Fin N) B

def blk : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) B ≃ₐ[B] SquareMatrix₁₃ (a + b) B := reindexAlgEquiv B B finSumFinEquiv

def tri (l : SquareMatrix₁₃ a B × SquareMatrix₁₃ b B) (y : Matrix (Fin a) (Fin b) B) : SquareMatrix₁₃ (a + b) B := blk (fromBlocks l.1 y 0 l.2)

theorem tri_mul (l l' : SquareMatrix₁₃ a B × SquareMatrix₁₃ b B) (y y') : tri l y * tri l' y' = tri (l * l') (l.1 * y' + y * l'.2) := by
  simp [tri, ← map_mul, fromBlocks_multiply]

@[simp] theorem tri_one : tri (1 : SquareMatrix₁₃ a B × SquareMatrix₁₃ b B) 0 = 1 := by simp [tri]

def rad (m : Matrix (Fin a) (Fin b) B) : GL (Fin (a + b)) B := ⟨tri 1 m, tri 1 (-m), by simp [tri_mul], by simp [tri_mul]⟩

def levi : GL (Fin a) B × GL (Fin b) B →* GL (Fin (a + b)) B := MonoidHom.toHomUnits
  ⟨⟨fun g => tri (g.1.val, g.2.val) 0, tri_one⟩, by simp [tri_mul]⟩

def cosetSum {G : Type} [AddCommGroup G] (Δ : Set G) (f : G → M) : M := ∑ᶠ y : G ⧸ AddSubgroup.closure Δ, f y.out

end ArtinAllFields.EF.Op
