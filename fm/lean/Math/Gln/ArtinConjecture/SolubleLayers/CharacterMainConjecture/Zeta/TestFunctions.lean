import Mathlib

noncomputable section
namespace ArtinSoluble.C.Zeta
open NumberField IsDedekindDomain

def periods {G X : Type} [CommGroup G] (f : G → X) : Subgroup G where
  carrier := {h | ∀ g, f (g * h) = f g}
  one_mem' := by simp
  mul_mem' a b g := by rw [← mul_assoc, b, a]
  inv_mem' {h} a g := by rw [← a (g * h⁻¹)]; simp

def mean {G : Type} [CommGroup G] (f : G → ℂ) : ℂ := (∑ᶠ c : G ⧸ periods f, f c.out) / (periods f).index

def diff {A X : Type} [Mul A] [Sub X] (f : A → X) : (r : ℕ) → (Fin r → A) → A → X
  | 0, _, b => f b
  | r + 1, a, b => diff f r (Fin.tail a) (b * a 0) - diff f r (Fin.tail a) b

abbrev Pl (K : Type) [Field K] : Type := HeightOneSpectrum (𝓞 K)

variable {K : Type} [Field K] [NumberField K]

def ord (v : Pl K) (x : K) : ℤ := -WithZero.log (v.valuation K x)

def Near (V : Set (Pl K)) (M : ℕ) (x y : K) : Prop := ∀ v ∈ V, v.valuation K (x - y) ≤ v.valuation K M

def UnitsAt (V : Set (Pl K)) : Subgroup Kˣ where
  carrier := {x | ∀ v ∈ V, v.valuation K x = 1}
  one_mem' := by simp
  mul_mem' a b v h := by simp [a v h, b v h]
  inv_mem' a v h := by simp [a v h]

structure IsUnitBasis {ι : Type} [Fintype ι] (S : Set (Pl K)) (x : ι → Kˣ) : Prop where
  mem : ∀ i, x i ∈ UnitsAt Sᶜ
  basis : ∀ y ∈ UnitsAt Sᶜ, ∃! n : ι → ℤ, IsOfFinOrder (y / ∏ i, x i ^ n i)

def cls (v : Pl K) : ClassGroup (𝓞 K) := ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩

def classNo (S : Set (Pl K)) : ℕ := (Subgroup.closure (cls '' S)).index

variable (Cn Mx : Set (Pl K))

structure IsClasses (R : Finset (Pl K →₀ ℤ)) : Prop where
  prime : ∀ a ∈ R, ∀ v ∈ Cn, a v = 0
  bij : Set.BijOn (fun a : Pl K →₀ ℤ => a.prod fun v n => cls v ^ n) R Set.univ

def IsTest {X : Type} [Zero X] (N : ℕ) (φ : K × UnitsAt Cn → X) : Prop :=
  ∃ M : ℕ, 0 < M ∧ (∀ x y, φ (x, y) ≠ 0 → Near Cnᶜ 1 (M * x) 0) ∧
    (∀ x x' (y y' : UnitsAt Cn), Near Cnᶜ M x x' → Near Cn M y.1 y'.1 → φ (x, y) = φ (x', y')) ∧
    ∀ x (y z : UnitsAt Cn), Near (Cn \ Mx) M z.1 1 → φ (x, y * z ^ N) = φ (x, y)

variable {Cn} in
def pull {X : Type} (g : UnitsAt Cn) (φ : K × UnitsAt Cn → X) : K × UnitsAt Cn → X := fun z => φ (g.1 * z.1, g * z.2)

structure IsCochain {F : Type} [NormedField F] {n : ℕ} (C : ℕ → ℝ) (ρ : F) (L : Kˣ → Fin (n + 1) → F)
    (E : (Fin n → UnitsAt Cn) → (K × UnitsAt Cn → F) →ₗ[F] F) : Prop where
  bound : ∀ g φ, IsTest Cn Mx 1 φ → ∀ r : ℝ, (∀ z, ‖φ z‖ ≤ r) → ‖E g φ‖ ≤ C 1 * r
  cobd : ∀ (g : Fin (n + 1) → UnitsAt Cn) φ c, IsTest Cn Mx 1 φ → (∀ y, φ (0, y) = c) →
    ∑ i : Fin (n + 1), (-1) ^ i.1 * E (g ∘ i.succAbove) (pull (g i) φ - φ) = c * ρ * (Matrix.of fun i => L (g i)).det

def psi (a : K) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * Algebra.trace ℚ K (Classical.epsilon fun t : K => Near Cn 1 t a ∧ Near Cnᶜ 1 t 0))

def vol : ℝ := ∏ᶠ v ∈ Cn, (1 - (v.asIdeal.absNorm : ℝ)⁻¹) /
  √((v.asIdeal.absNorm : ℝ) ^ multiplicity v.asIdeal (differentIdeal ℤ (𝓞 K)))

def hecke {d : ℕ} (Φ : Fin d → K →+* ℂ) (φ : K × UnitsAt Cn → ℂ) (k : ℕ) : ℂ :=
  ((k - 1).factorial : ℂ) ^ d * ∑' x : Kˣ ⧸ UnitsAt (Set.univ : Set (Pl K)),
    vol Cn * mean (fun y : UnitsAt Cn => φ (x.out, y) * psi Cn (x.out / y.1)) / (∏ i, Φ i x.out) ^ k

def SmoothAt {A : Type} [CommGroup A] (v : Pl K) (r : Kˣ →* A) : Prop :=
  ∃ M : ℕ, 0 < M ∧ ∀ x : Kˣ, Near {v} M x 1 → r x = 1

structure Ray (T : Set (Pl K)) (A : Type) [CommGroup A] where
  loc : Pl K → Kˣ →* A
  frob : Pl K → A
  smooth : ∀ v, SmoothAt v (loc v)
  unr : ∀ v ∉ T, ∀ x : Kˣ, loc v x = frob v ^ ord v x
  prod : ∀ x, ∏ᶠ v, loc v x = 1

open Classical in
def Ray.test {T : Set (Pl K)} {A X : Type} [CommGroup A] [Zero X] (χ : Ray T A) (f : A → X) (a : Pl K →₀ ℤ)
    (z : K × UnitsAt Cn) : X :=
  if h : z.1 ≠ 0 ∧ ∀ v ∉ Cn, 0 ≤ ord v z.1 + a v ∧ (v ∈ T → ord v z.1 + a v = 0) then
    f ((∏ᶠ v ∈ Tᶜ, χ.frob v ^ a v) / (∏ᶠ v ∈ T \ Cn, χ.loc v (Units.mk0 z.1 h.1)) / ∏ᶠ v ∈ Cn, χ.loc v z.2)
  else 0

end ArtinSoluble.C.Zeta
