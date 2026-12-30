import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Defs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Statement
noncomputable section
namespace ArtinAllFields.Kron
open Matrix NumberField
open ArtinSoluble.Z.K (Af Pl idem cob box CMTypeData Witt)
variable {E K J A : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Fintype J] [DecidableEq J] [CommRing A]

section
variable (P : Set (Pl E)) (χ : Eˣ →* A) (μ : Set (Af E) → A)

def general (Ξ : Set (J → E)) : Set (J → Af E) :=
  {y | (∀ ξ ∈ Ξ, idem Pᶜ * pair ξ y ≠ 0) ∧
    ∀ T ⊆ Ξ, (∃ f ≠ 0, ∀ ξ ∈ T, ξ ⬝ᵥ f = 0) → ∃ f, (∀ ξ ∈ T, ξ ⬝ᵥ f = 0) ∧ idem P * pair f y ≠ 0}

structure IsPow (m : Set (J → Af E) → A) : Prop where
  dist : IsDist (Set.univ.pi fun _ => punct P) m
  pi : ∀ U : J → Set (Af E), (∀ i, IsTest (punct P) (U i)) → m (Set.univ.pi U) = ∏ i, μ (U i)

open Classical in
def symbol (m : Set (J → Af E) → A) (ξ : Matrix J J E) (U : Set (J → Af E)) : A :=
  if h : IsUnit ξ then χ (GeneralLinearGroup.det h.unit) * m (act P h.unit '' U) else 0

structure IsSczechRelation : Prop where
  odd : χ (-1) = -1
  dist : IsDist (punct P) μ
  rel : ∀ n : ℕ, ∃ m : Set (Fin n → Af E) → A, IsPow P μ m ∧ ∀ (ξ : Fin (n + 1) → Fin n → E) U, IsTest (general P (Set.range ξ)) U →
    ∑ i : Fin (n + 1), (-1) ^ i.1 * symbol P χ m (.of (ξ ∘ i.succAbove)) U = 0

def cube {n : ℕ} (o : Fin n ≃ J) (c : List (LVx E J) → Set (J → Af E) → A) (U : Set (J → Af E)) : A :=
  kuhn (c · U) fun T : Finset (Fin n) => (1, Submodule.span E ((fun i => Pi.single (o i) 1) '' T))

def HasSymbol (c : List (LVx E J) → Set (J → Af E) → A) : Prop :=
  ∃ u : ℤˣ, IsPow P μ fun U => (u : ℤ) * cube (Fintype.equivFin J).symm c U

def HasResidue (p : ℕ) : Prop :=
  ∃ u : ℤˣ, (p : A) ∣ μ {y | (fun _ : Unit => y) ∈ box P 1 (p : E) ∩ (box Pᶜ 0 (1 : E) \ box Pᶜ 0 (1 + p : E))} - (u : ℤ)
end

variable {p d : ℕ} [Fact p.Prime]

structure IsQuad (X : CMTypeData E p) (χ : Eˣ →* Witt p) : Prop where
  rank : Module.finrank ℚ E = 2
  split : X.mixed = ∅
  b : X.b = 1
  eps : ∀ σ ∈ X.Φ, ∀ a : Eˣ, ∃ n : ℤ, (χ a : ℂ_[p]) = X.ι (σ a) * (p : ℂ_[p]) ^ n

def IsKatz (X : CMTypeData E p) (μ : Set (Af E) → Witt p) : Prop :=
  ∃ m : ArtinSoluble.Z.K.AdelicDistribution E p Unit, ArtinSoluble.Z.K.IsDist m ∧ (∀ U, IsTest (punct X.conn) U → (μ U : ℂ_[p]) = m fun y => U.indicator 1 (y ())) ∧
    ∀ x (N : ℕ), N ≠ 0 → box .univ x (N : E) ⊆ punct X.conn → ∀ e, m (X.test x N e) =
      open ArtinSoluble.Z.K in X.per e * X.ι (gauss (fun _ => 1) (X.frac (schwartz X.conn x N) e))

variable [Algebra E K] (b : Module.Basis (Fin d) E K)

variable (K) in
def above (P : Set (Pl E)) : Set (Pl K) := {w | ∃ v ∈ P, w.asIdeal.under (𝓞 E) = v.asIdeal}

def resRat (t : Rat K J) : Rat E (J × Fin d) := (fun a => Algebra.trace E K (t.1 a.1 * b a.2), fun a => b.repr (t.2 a.1) a.2)

def restrictScalarsGL₂ : GL J K →* GL (J × Fin d) E :=
  Units.map ((compRingEquiv J (Fin d) E).toRingHom.comp (Algebra.leftMulMatrix b).toRingHom.mapMatrix).toMonoidHom

def restrictScalarsVertex (v : Vx K J) : Vx E (J × Fin d) :=
  ((restrictScalarsGL₂ b v.1.1, Submodule.span E ((fun l => (resRat b (0, l)).2) '' v.1.2)), resRat b v.2)

def resSet (P : Set (Pl E)) (U : Set (J → Af K)) : Set (J × Fin d → Af E) := closure (pt P ∘ resRat b '' (pt (above K P) ⁻¹' U))

def IsRes {P : Set (Pl E)} {P' : Set (Pl K)} {χ : Eˣ →* A} {χ' : Kˣ →* A} (κ : Kron p 1 P χ) (κ' : Kron p d P' χ') : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] s U, κ'.c J s U = κ.c (J × Fin d) (s.map (restrictScalarsVertex b)) (resSet b P U)

def IsStd (X : CMTypeData E p) {P' : Set (Pl K)} {χ' : Kˣ →* Witt p} (κ' : Kron p d P' χ') : Prop :=
  ∃ (χ : _) (μ : _) (b : Module.Basis (Fin d) E K) (κ : Kron p 1 X.conn χ), IsQuad X χ ∧ IsKatz X μ ∧ P' = above K X.conn ∧
    χ' = χ.comp (Units.map (Algebra.norm E)) ∧ IsRes b κ κ' ∧
    ∀ (J : Type) [Fintype J] [DecidableEq J], HasSymbol X.conn μ fun s => κ.c J (s.map (·, 0))

variable (p d) in
structure IsSide (P : Set (Pl K)) : Prop where
  wild : ∀ w ∈ P, (p : 𝓞 K) ∈ w.asIdeal
  half : ∏ᶠ w ∈ P, FinitePlace.mk w (p : K) = ((p : ℝ) ^ d)⁻¹
  rank : Module.finrank ℚ K = 2 * d

end ArtinAllFields.Kron
