import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamiliesDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.PeriodFamilyDefs
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinSoluble ArtinSoluble.L Gal
open ArtinSoluble.L.Blk (weil mono recip deg weilToGalois)
variable {p : ℕ} [Fact p.Prime] (C : Const p) {𝒦 E : PField p} [FiniteDimensional ℚ_[p] 𝒦]

open Classical in
def chi (s : weil 𝒦) : PadicAlgCl p :=
  mono (K := 𝒦) (fun σ => if ∀ x : 𝒦, ↑x = C.B.j C.B.root → σ x = x then 1 else 0) (recip s) * (p : PadicAlgCl p) ^ (-(deg s.1 / 2))

def IsPow {B : Dom E} (w : B) (X : 𝒦.fixingSubgroup → B) : Prop := IsCont B X ∧
  ∀ (b : B.Pt) (s : weil 𝒦) (l : ℂ_[p]), ‖l‖ ≤ ‖(p : ℂ_[p])‖ → NormedSpace.exp l ^ (p ^ 2 - 1) = (chi C s : ℂ_[p]) ^ (p ^ 2 - 1) →
    (b.f (X (weilToGalois s)) : ℂ_[p]) = NormedSpace.exp (b.f w * l)

structure IsOrd (V : 𝒦.fixingSubgroup → Mat (2 * C.b) (PadicAlgCl p)) : Prop extends IsLiftQ V where
  tri : ∀ s i k, k < i → V s i k = 0
  wt : ∀ s, HasDeg s.1 0 → ∀ i, V s i i = toQ (epsL s.1) ^ C.h i

def TrueAt {B : Dom E} (b : B.Pt) (w : B) (ρ : 𝒦.fixingSubgroup → Mat (2 * C.b) B) (z : Fin C.N → B.Pt → PadicAlgCl p) : Prop :=
  ∃ (δ : Fin C.N → 𝒦.fixingSubgroup →* B) (X : 𝒦.fixingSubgroup → B), IsPow C w X ∧ (∀ i, IsCont B (δ i)) ∧
    (∀ i s, b.f (δ i s) = b.f (ρ s i i)) ∧
    (∀ i b' s, HasDeg s.1 (resDeg 𝒦) → b'.f (δ i s) = toQ (epsL s.1) ^ C.h i * z i b') ∧
    (∀ s, (ρ s).det = X s * ∏ i, δ i s) ∧
    ∀ (S : Type) [CommRing S] [IsLocalRing S] [Algebra ℂ_[p] S] [Module.Finite ℂ_[p] S] (f : B →+* S),
      (∀ a : IntegerSubring₂ E, f (algebraMap _ B a) = algebraMap ℂ_[p] S a.1) → (∀ a, IsNilpotent (f a - algebraMap ℂ_[p] S (b.f a))) →
      ∀ i ≠ Fin.last _, LocalAtP.HasPeriod ℂ_[p] fun s => (δ i s • (ρ s⁻¹).transpose).map f

variable (𝒦) in
def size (z : Fin C.N → PadicAlgCl p) : ℝ := ‖z (Fin.last _)‖ / (p : ℝ) ^ (resDeg 𝒦 * (2 * C.b * C.κ))

variable {I : Type}
structure IsFam {B : Dom E} (w : B) (ρ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) B) (z : I → Fin C.N → B.Pt → PadicAlgCl p) : Prop where
  w : ¬ IsUnit w
  rep : ∀ u, IsLift (ρ u)
  mark : ∀ u i, B.IsMark (z u i)

variable (𝒦 I) in
abbrev MatrixFunctionTuple : Type := I → 𝒦.fixingSubgroup → Mat (2 * C.b) (PadicAlgCl p)

structure IsGood (w₁ : ℕ) (E₀ : PField p) (V₀ : MatrixFunctionTuple C 𝒦 I)
    (G₁ : PadicAlgCl p → MatrixFunctionTuple C 𝒦 I → (I → Fin C.N → PadicAlgCl p) → Prop) (G₂ : MatrixFunctionTuple C 𝒦 I → Prop) : Prop where
  fd : FiniteDimensional ℚ_[p] E₀
  ord : ∀ u, IsOrd C (V₀ u)
  start : ∀ E ≥ E₀, ∀ (B : Dom E) (w : B) (ρ z), IsFam C w ρ z → ∀ b₀ : B.Pt, b₀.f w = 0 → (∀ u s, (ρ u s).map b₀.f = V₀ u s) →
    (∀ u, TrueAt C b₀ w (ρ u) (z u)) → ∀ b : B.Pt, G₁ (b.f w) (fun u s => (ρ u s).map b.f) (z · · b)
  closed₁ : ∀ E ≥ E₀, ∀ (B : Dom E) (w : B) (ρ z), IsFam C w ρ z →
    B.Dense (fun b => G₁ (b.f w) (fun u s => (ρ u s).map b.f) (z · · b)) → ∀ b : B.Pt, G₁ (b.f w) (fun u s => (ρ u s).map b.f) (z · · b)
  control : ∃ c < (1 : ℝ), ∀ V z, G₁ w₁ V z → (∀ u i, z u i ≠ 0) → (∀ u, c < size C 𝒦 (z u)) → G₂ V
  closed₂ : ∀ E ≥ E₀, ∀ (B : Dom E) (ρ : I → _ → Mat (2 * C.b) B), (∀ u, IsLift (ρ u)) →
    B.Dense (fun b => G₂ fun u s => (ρ u s).map b.f) → ∀ b : B.Pt, G₂ fun u s => (ρ u s).map b.f

variable (𝒦) in
def Reaches (w₁ : ℕ) (V : PadicAbsoluteGaloisGroup₂ p → Mat (2 * C.b) (PadicAlgCl p)) : Prop :=
  ∀ (I : Type) [Finite I] (E₀) (V₀ : MatrixFunctionTuple C 𝒦 I) (G₁ G₂), IsGood C w₁ E₀ V₀ G₁ G₂ →
    ∀ W : MatrixFunctionTuple C 𝒦 I, (∀ u, IsLiftQ (W u) ∧ Conj (W u) fun s => V s) → G₂ W

end ArtinAllFields.EF.EveryFieldAutomorphy
