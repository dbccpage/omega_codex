import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.HalvesDefs
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
open scoped Matrix
noncomputable section
namespace ArtinAllFields.EF.MC
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk
variable {p : ℕ} [Fact p.Prime] {G H ι ι' σ Λ A A' : Type} [CommRing Λ] [CommRing A] [CommRing A']

abbrev Form (G ι A : Type) [CommRing A] : Type := G × ι →₀ A

namespace Form
def val (c : Form G ι A) (z : G → ι → A) : A := c.sum fun a r => r * z a.1 a.2
def map (f : A →+* A') (c : Form G ι A) : Form G ι A' := c.mapRange f f.map_zero
def push (φ : G → H) (c : Form G ι A) : Form H ι A := c.mapDomain (Prod.map φ id)
def comp [Fintype ι'] (c : Form G ι A) (X : Matrix ι ι' A) : Form G ι' A := c.sum fun a r => ∑ k, .single (a.1, k) (r * X a.2 k)
end Form

variable [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

section
variable [Group G] [TopologicalSpace G] (f : Λ →+* A) (r : MatRep G ι Λ)
def Form.on (c : Form G ι A) (z : contCocycles Λ r.lin ∅) : A := c.val fun g => f ∘ z.1 g
def Spanned (c : σ → Form G ι A) (c' : Form G ι A) : Prop := ∃ a : σ → A, c'.on f r = ∑ i, a i • (c i).on f r
structure IsCond (c : σ → Form G ι A) : Prop where
  cycle : ∀ i v, (c i).val (fun g => (r g).map f *ᵥ v - v) = 0
  indep : ∃ z : σ → _, IsUnit (Matrix.of fun i k => (c i).on f r (z k)).det
structure Regular (ε : G → Λ) : Prop where
  zero : ∀ v : ι → A, (∀ g i, ((r g).map f *ᵥ v - v) i ∈ nonunits A) → ∀ i, v i ∈ nonunits A
  two : ∀ v : ι → A, (∀ g i, (v ᵥ* (r g).map f - f (ε g) • v) i ∈ nonunits A) → ∀ i, v i ∈ nonunits A
end

variable {K : PField p} [FiniteDimensional ℚ_[p] K] [IsLocalRing Λ]

def fixingCyclotomicCharacter : K.fixingSubgroup →* ℤ_[p]ˣ :=
  (cyclotomicCharacter (PadicAlgCl p) p).comp ((MulSemiringAction.toRingAut (PadicAbsoluteGaloisGroup₂ p) (PadicAlgCl p)).comp (Subgroup.subtype _))

variable (t : Bool) (j : Unr p →+* Λ) (f : Λ →+* A) (r : MatRep K.fixingSubgroup ι Λ)

namespace CohomologyPosition

def IsPar (T : Λ) : Prop := ∃ χ : K.fixingSubgroup →* Λ, (∀ w : weil K, (recip w : K) = p + 1 → χ (weilToGalois w) - 1 = T) ∧
  IsCont Λ χ ∧ (∀ g, χ g - 1 ∈ nonunits Λ) ∧ (∀ g i k, f (((r g - χ g • 1) ^ Fintype.card ι) i k) ∈ nonunits A) ∧
  (∀ w : weil K, deg w.1 = 0 → cyc w.1 = 1 → f (χ (weilToGalois w) - 1) ∈ nonunits A) ∧ ∃ w : weil K, deg w.1 = 0 ∧ IsUnit (f (χ (weilToGalois w) - 1))

structure BanachPoint (T : Λ) where
  R : Type
  [ring : NormedCommRing R] [alg : Algebra (Unr p) R] [coef : Coef p R] [nontrivial : Nontrivial R]
  e : Λ →+* R
  point : IsPoint e
  unr : ∀ a, e (j a) = algebraMap _ _ a
  scale : IsScale (e T)

namespace BanachPoint
attribute [instance] ring alg coef nontrivial
variable {j} {T : Λ} (x : BanachPoint j T)
def Close (k : ℕ) : Prop := ∀ a, f a ∈ nonunits A → ‖x.e a‖ ≤ ‖x.e T‖ ^ k
variable (K) in
def ctr : ℝ := centre p ‖(Module.finrank ℚ_[p] K * p : ℚ_[p])‖ ‖x.e T‖
def IsCut : Prop := ∀ ρ : ContinuousWeilRep K x.R ι, (∀ w, (r (weilToGalois w)).map x.e = ρ w) → Cut ρ (x.ctr K)
def IsPositionCocycle (z : K.fixingSubgroup → ι → x.R) : Prop := (z ∈ Blk.cocycles fun g => (r g).map x.e) ∧
  ∀ ρ : ContinuousWeilRep K x.R ι, (∀ w, (r (weilToGalois w)).map x.e = ρ w) → ofGal ρ z ∈ pos ρ (x.ctr K) t
end BanachPoint

def Kills (T : Λ) (n : ℕ) (c : Form K.fixingSubgroup ι Λ) : Prop := ∀ᶠ k in Filter.atTop, ∀ x : BanachPoint j T, x.Close f k →
  (∀ a, f a ∈ Ring.jacobson A ^ (n + 1) → x.e a = 0) → ∀ z, x.IsPositionCocycle t r z → (c.map x.e).val z = 0

def FormAt (T : Λ) (c : Form K.fixingSubgroup ι A) : Prop :=
  ∀ n : ℕ, c ∈ Submodule.span A (Form.map f '' {c | Kills t j f r T n c}) ⊔ Ring.jacobson A ^ (n + 1) • ⊤

end CohomologyPosition

structure AtEdge : Prop where
  cont : r.Cont Λ
  char : (p : A) ∈ nonunits A
  scalar : ∃ χ : K.fixingSubgroup →* Λ, IsCont Λ χ ∧ (∀ g, χ g - 1 ∈ nonunits Λ) ∧
    (∀ g i k, f (((r g - χ g • 1) ^ Fintype.card ι) i k) ∈ nonunits A) ∧
    (∀ w : weil K, deg w.1 = 0 → cyc w.1 = 1 → f (χ (weilToGalois w) - 1) ∈ nonunits A) ∧
    ∃ w : weil K, deg w.1 = 0 ∧ IsUnit (f (χ (weilToGalois w) - 1))
  finite : ∀ᶠ g in nhds 1, ∃ a : Λ, ∀ i k, f ((r g - a • 1 : Matrix ι ι Λ) i k) ∈ nonunits A
  curve : ∀ a, IsUnit (f a) → ∀ T ∈ nonunits Λ, ∃ (n : ℕ) (b : Λ), f (T ^ n - a * b) ∈ nonunits A

def IsForm (c : Form K.fixingSubgroup ι A) : Prop := ∃ T, CohomologyPosition.IsPar f r T ∧ CohomologyPosition.FormAt t j f r T c

structure IsPos (c : σ → Form K.fixingSubgroup ι A) : Prop extends IsCond f r c where
  card : 2 * Fintype.card σ = Module.finrank ℚ_[p] K * Fintype.card ι
  form : ∀ i, IsForm t j f r (c i)

end ArtinAllFields.EF.MC
