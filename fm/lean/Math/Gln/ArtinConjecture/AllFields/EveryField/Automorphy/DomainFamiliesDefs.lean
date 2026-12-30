import Gln.ArtinConjecture.AllFields.EveryField.FieldsWeightsLevels
import Gln.ArtinConjecture.AllFields.GaloisPoints.TriangularAlgebra
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinSoluble ArtinSoluble.L Gal
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def IntegerSubring₂ (E : PField p) : Subring (PadicAlgCl p) where
  carrier := {x | x ∈ E ∧ ‖x‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by simp
  add_mem' a b := ⟨add_mem a.1 b.1, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a.2 b.2)⟩
  mul_mem' a b := ⟨mul_mem a.1 b.1, by rw [norm_mul]; exact mul_le_one₀ a.2 (norm_nonneg _) b.2⟩

structure Dom (E : PField p) where
  R : Type
  [ring : CommRing R]
  [dom : IsDomain R]
  [char : CharZero R]
  [cnl : CA.IsCNL R]
  [alg : Algebra (IntegerSubring₂ E) R]
  [loc : IsLocalHom (algebraMap (IntegerSubring₂ E) R)]
  [fin : Finite (IsLocalRing.ResidueField R)]
  [fd : FiniteDimensional ℚ_[p] E]

namespace Dom
attribute [instance] ring dom char cnl alg loc fin
variable {E : PField p} (B : Dom E)
instance : CoeSort (Dom E) Type := ⟨R⟩
@[ext] structure Pt where
  f : B →+* PadicAlgCl p
  lin : ∀ a : IntegerSubring₂ E, f (algebraMap _ B a) = a
  le : ∀ a, ‖f a‖ ≤ 1
  lt : ∀ a, ¬ IsUnit a → ‖f a‖ < 1
def Dense (Z : B.Pt → Prop) : Prop := ∀ a : B, (∀ b, Z b → b.f a = 0) → a = 0
def IsMark (z : B.Pt → PadicAlgCl p) : Prop := (∀ b, z b ≠ 0) ∧ ∃ (k : ℕ) (a : B), ∀ b, (p : PadicAlgCl p) ^ k * z b = b.f a
end Dom

variable {G R : Type} [Group G] [TopologicalSpace G] [CommRing R]
def IsResiduallyTrivial (y : Mat n R) : Prop := ∀ i k, ¬ IsUnit ((y - 1) i k)
structure IsLift (x : G → Mat n R) : Prop where
  mul : ∀ g h, x (g * h) = x g * x h
  cont : IsCont R x
  res : ∀ g, IsResiduallyTrivial (x g)
structure IsLiftQ (x : G → Mat n (PadicAlgCl p)) : Prop where
  mul : ∀ g h, x (g * h) = x g * x h
  cont : Continuous x
  res : ∀ g i k, ‖(x g - 1) i k‖ < 1
def Conj {G : Type} (x y : G → Mat n R) : Prop := ∃ γ : Mat n R, IsUnit γ ∧ ∀ g, x g * γ = γ * y g

def epsL : PadicAbsoluteGaloisGroup₂ p →* ℤ_[p]ˣ := (cyclotomicCharacter (PadicAlgCl p) p).comp (MulSemiringAction.toRingAut (PadicAbsoluteGaloisGroup₂ p) (PadicAlgCl p))
def toQ (u : ℤ_[p]ˣ) : PadicAlgCl p := algebraMap ℚ_[p] _ (u : ℤ_[p])
def resDeg (𝒦 : PField p) : ℕ := sInf {f | 0 < f ∧ ∃ s ∈ 𝒦.fixingSubgroup, HasDeg s f}

structure Plain (𝒦 : PField p) : Prop where
  fd : FiniteDimensional ℚ_[p] 𝒦
  mu : ∀ s ∈ 𝒦.fixingSubgroup, (p : ℤ_[p]) ∣ epsL s - 1
  ex : ∃ s ∈ 𝒦.fixingSubgroup, HasDeg s 0 ∧ ¬ (p : ℤ_[p]) ^ 2 ∣ epsL s - 1
def IsGaloisTower₂ : PField p → PField p → Prop := Relation.ReflTransGen fun 𝒦 𝒦' =>
  𝒦 ≤ 𝒦' ∧ ∀ s ∈ 𝒦.fixingSubgroup, ∀ x ∈ 𝒦', s x ∈ 𝒦'

end ArtinAllFields.EF.EveryFieldAutomorphy
