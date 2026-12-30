import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Weights
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Filter Topology
variable {p : ℕ} [Fact p.Prime] {H M R : Type} [Group H] [AddCommGroup M]

def periods {X : Type} (f : H → X) : Subgroup H where
  carrier := {u | ∀ g, f (g * u) = f g}
  one_mem' := by simp
  mul_mem' h k g := by rw [← mul_assoc, k, h]
  inv_mem' {u} h g := by simpa using (h (g * u⁻¹)).symm

variable (p) in
def avg [Module ℂ_[p] M] (f : H → M) : M := ((periods f).index : ℂ_[p])⁻¹ • ∑ᶠ g : H ⧸ periods f, f g.out

@[simp] def onSide : Bool → H → H → H
  | true, y, g => g * y
  | false, y, g => y * g

variable [CommRing R] [Module R M]

def comb (x : H →₀ R) (F : H → M) : M := x.sum fun g a => a • F g

def Rel (s : Bool) (ω : H → R) (x : H →₀ R) : Prop := ∀ y, comb x (ω ∘ onSide s y) = 0

def Follows (s : Bool) (ω : H → R) (F : H → M) : Prop := ∀ x, Rel s ω x → comb x F = 0

variable (K : PField p) (N : ℕ)

def cong (c : ℕ) : Set (GL (Fin N) K) := {g | ∀ i j, ‖(g.1 - 1) i j‖ ≤ (p : ℝ)⁻¹ ^ (c + 1)}

structure Line where
  J : Subgroup (GL (Fin N) K)
  isOpen : IsOpen (J : Set (GL (Fin N) K))
  int : ∀ g ∈ J, ∀ i j, ‖g i j‖ ≤ 1
  cen : ∀ u : Kˣ, ‖(u : K)‖ = 1 → Matrix.GeneralLinearGroup.scalar (Fin N) u ∈ J
  ϰ : J →* ℂ_[p]ˣ
  smooth : IsLocallyConstant ϰ

variable {K N}

structure Line.IsMax (Λ : Line K N) : Prop where
  mem : ∀ g : GL (Fin N) K, (∀ i j, ‖g i j‖ ≤ 1) → ‖(g.det : K)‖ = 1 → g ∈ Λ.J
  one : Λ.ϰ = 1

def Inv {X : Type} (s : Bool) (c : ℕ) (F : GL (Fin N) K → X) : Prop := ∀ y ∈ cong K N c, F ∘ onSide s y = F

def modul (u : K) : ℂ_[p] := (p : ℂ_[p]) ^ (-(Algebra.norm ℚ_[p] u).valuation)

def Upper (b : GL (Fin N) K) (d : Fin N → Kˣ) : Prop := b.1.BlockTriangular id ∧ ∀ k, b k k = d k

variable [Algebra ℂ_[p] R] (η : Fin N → Kˣ →* Rˣ)

def SmoothChars : Prop := ∀ k, IsLocallyConstant (η k)

def Generic : Prop := ∀ i j, i ≠ j → ∀ r : ℤ, ∃ u : Kˣ, IsUnit ((η i u : R) - modul (u : K) ^ r • (η j u : R))

def borel (s : Bool) (d : Fin N → Kˣ) : R := ∏ k, modul (d k : K) ^ (if s then k.rev else k : ℕ) • (η k (d k) : R)

structure InPrincipalSeries (f : GL (Fin N) K → R) : Prop where
  smooth : ∃ c, Inv true c f
  left : ∀ b d, Upper b d → ∀ g, f (b * g) = borel η true d * f g

namespace Line
variable (Λ : Line K N)

def mean [Module ℂ_[p] M] (f : GL (Fin N) K → M) : M := avg p fun k : Λ.J => (Λ.ϰ k : ℂ_[p])⁻¹ • f k

structure Eigen (f : GL (Fin N) K → R) : Prop extends InPrincipalSeries η f where
  right : ∀ g (k : Λ.J), f (g * k) = (Λ.ϰ k : ℂ_[p]) • f g

structure IsSph (ω : GL (Fin N) K → R) : Prop where
  smooth : SmoothChars η
  line : ∃ f, Λ.Eigen η f ∧ (∃ x, f x = 1) ∧ (∀ f', Λ.Eigen η f' → ∃ a : R, f' = a • f) ∧
    ∀ x g, Λ.mean (fun k => f (x * k * g)) = ω g * f x

end Line
end ArtinSoluble.L.Multivectors
