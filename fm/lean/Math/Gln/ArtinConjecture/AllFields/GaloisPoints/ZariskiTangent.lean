import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
noncomputable section
namespace ArtinAllFields.Gal
variable {R R' M : Type} [CommRing R] [CommRing R'] [CommRing M]

structure Point (R : Type) [CommRing R] : Type 1 where
  {k : Type}
  [field : Field k]
  f : R →+* k
attribute [instance] Point.field

namespace Point
variable (z : Point R)
instance : Algebra R z.k := z.f.toAlgebra
def ker : Ideal R := RingHom.ker z.f
@[simp] theorem mem_ker {a : R} : a ∈ z.ker ↔ z.f a = 0 := .rfl
instance : z.ker.IsPrime := RingHom.ker_isPrime _
def comap (g : R' →+* R) : Point R' := ⟨z.f.comp g⟩
@[simp] theorem ker_comap (g : R' →+* R) : (z.comap g).ker = z.ker.comap g := rfl
def ofPrime (P : Ideal R) [P.IsPrime] : Point R := ⟨algebraMap R P.ResidueField⟩
@[simp] theorem ker_ofPrime (P : Ideal R) [P.IsPrime] : (ofPrime P).ker = P := P.ker_algebraMap_residueField
def dim : ℕ := ((ringKrullDim (R ⧸ z.ker)).unbotD 0).toNat
end Point

def Der (f : R →+* M) (s : Set R) : Submodule M (R → M) where
  carrier := {d | (∀ a b, d (a + b) = d a + d b) ∧ (∀ a b, d (a * b) = f a * d b + f b * d a) ∧ ∀ a ∈ s, d a = 0}
  zero_mem' := by simp
  add_mem' a b := ⟨fun _ _ => by simp only [Pi.add_apply, a.1, b.1]; ring,
    fun _ _ => by simp only [Pi.add_apply, a.2.1, b.2.1]; ring, fun x h => by simp [a.2.2 x h, b.2.2 x h]⟩
  smul_mem' _ _ a := ⟨fun _ _ => by simp [a.1, mul_add], fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul, a.2.1]; ring,
    fun x h => by simp [a.2.2 x h]⟩

def Point.tangentDim (z : Point R) (s : Set R) : ℕ := Module.finrank z.k (Der z.f s)

def OpenOn (I : Ideal R) (Φ : Point R → Prop) : Prop := ∃ J : Ideal R, ∀ z : Point R, I ≤ z.ker → (Φ z ↔ ¬ J ≤ z.ker)

theorem OpenOn.of_le {I : Ideal R} {Φ} (h : OpenOn I Φ) {y z : Point R} (hy : I ≤ y.ker) (le : y.ker ≤ z.ker) (hz : Φ z) : Φ y :=
  let ⟨_, H⟩ := h; (H y hy).2 fun e => (H z (hy.trans le)).1 hz (e.trans le)
theorem OpenOn.mono {I I' : Ideal R} {Φ} (h : OpenOn I Φ) (le : I ≤ I') : OpenOn I' Φ :=
  h.imp fun _ H z hz => H z (le.trans hz)

variable (p : ℕ) [Fact p.Prime]

class ResFin (p : ℕ) (R : Type) [CommRing R] : Prop where
  finite (p R) : Finite (R ⧸ Ring.jacobson R)
  p_mem (p R) : (p : R) ∈ nonunits R

def IsCut (I : Ideal R) (d : ℕ) : Prop :=
  ∃ (a : ℕ) (π : MvPowerSeries (Fin a) ℤ_[p] →+* R) (s : Finset (MvPowerSeries (Fin a) ℤ_[p])),
    Function.Surjective π ∧ I.comap π = Ideal.span s ∧ s.card + d ≤ a

def fibre {n : ℕ} (t : Fin n → R) : Ideal R := Ideal.span (insert (p : R) (Set.range t))

structure IsNice (I : Ideal R) {n : ℕ} (t : Fin n → R) (e : ℕ) : Prop where
  cut : IsCut p I (e + n)
  ne_top : I ⊔ fibre p t ≠ ⊤
  smooth : ∀ z : Point R, I ⊔ fibre p t ≤ z.ker → z.tangentDim (I ∪ Set.range t) ≤ e ∨ z.dim + 4 ≤ e

end ArtinAllFields.Gal
