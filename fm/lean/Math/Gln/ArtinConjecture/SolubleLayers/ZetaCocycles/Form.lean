import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Places
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.LocalGlobalCompatibility

noncomputable section

namespace ArtinSoluble.Z

open NumberField Polynomial Filter

def HasDeg (v : QPlace) (φ : GQ) (n : ℕ) : Prop := ∃ φ₀, v.IsFrob φ₀ ∧ (φ₀ ^ n)⁻¹ * φ ∈ v.I

def resDeg (G : Subgroup GQ) (v : QPlace) : ℕ := (v.D ⊓ G ⊔ v.I).relIndex v.D

def IsFrob (G : Subgroup GQ) (v : QPlace) (φ : GQ) : Prop := φ ∈ G ∧ HasDeg v φ (resDeg G v)

def almostAll : Filter QPlace := atTop.comap QPlace.char

structure IsFinitePlaceSet (G : Subgroup GQ) (S : Set QPlace) : Prop where
  stable : ∀ g ∈ G, ∀ v ∈ S, g • v ∈ S
  finite : (QPlace.char '' S).Finite

structure IsFn {X : Type} [TopologicalSpace X] (G : Subgroup GQ) (S : Set QPlace) (f : GQ → X) : Prop where
  cont : ContinuousOn f G
  comm : ∀ g ∈ G, ∀ a ∈ G, ∀ b ∈ G, f (g * (a * b)) = f (g * (b * a))
  unr : ∀ v ∉ S, ∀ g ∈ G, ∀ i ∈ G, i ∈ v.I → f (g * i) = f g

structure IsChar {X : Type} [TopologicalSpace X] [CommMonoid X] (G : Subgroup GQ) (S : Set QPlace)
    (χ : GQ → X) : Prop where
  cont : ContinuousOn χ G
  one : χ 1 = 1
  mul : ∀ a ∈ G, ∀ b ∈ G, χ (a * b) = χ a * χ b
  unr : ∀ v ∉ S, ∀ i ∈ G, i ∈ v.I → χ i = 1

def ofRoots {A : Type} [CommRing A] (a : Multiset A) : A[X] := (a.map fun α => 1 - C α * X).prod

structure Form : Type where
  K : IntermediateField ℚ Qb
  [numberField : NumberField K]
  f : RamanujanSelberg.Form K
  x : ℝ
  odd : Odd f.n
  sph : ∀ᶠ v in cofinite, ∃ a, RamanujanSelberg.Sat v f.φ a
  weights : (K →+* ℂ) → Finset ℤ
  inf : ∀ σ, ∃ ψ : RamanujanSelberg.G K f.n → ℂ, RamanujanSelberg.IsCuspForm ψ ∧ (∀ᶠ v in cofinite, ∀ a, RamanujanSelberg.Sat v f.φ a → RamanujanSelberg.Sat v ψ a) ∧
    RamanujanSelberg.HasInfinitesimalCharacter σ ψ ((weights σ).val.map fun k : ℤ => (k : ℂ) - x)

attribute [instance] Form.numberField

def IsStdPsi {K : Type} [Field K] [NumberField K] (w : RamanujanSelberg.Pl K) (ψ : AddChar (LocalCorrespondence.lf w).K Circle) : Prop :=
  Continuous ψ ∧ ∀ a : K, (∀ u : RamanujanSelberg.Pl K, u ≠ w → u.valuation K a ≤ 1) →
    ψ (algebraMap K _ a) = Circle.exp (-2 * Real.pi * (Algebra.trace ℚ K a : ℚ))

namespace Form

variable (π : Form)

def N : ℕ := π.f.n

def G : Subgroup GQ := π.K.fixingSubgroup

def wt (g : GQ) : Finset ℤ := π.weights (Qb.toC.comp ((g : Qb →+* Qb).comp (algebraMap π.K Qb)))

def pl (v : QPlace) : RamanujanSelberg.Pl π.K :=
  ⟨v.ideal.under (𝓞 π.K), inferInstance,
    Ring.ne_bot_of_isMaximal_of_not_isField inferInstance (RingOfIntegers.not_isField _)⟩

def IsPar (w : RamanujanSelberg.Pl π.K) (V : LocalCorrespondence.WD (LocalCorrespondence.lf w) π.f.n) : Prop :=
  ∃ a ε r σ, LocalCorrespondence.IsLocalLanglandsData a ε r ∧ RegularReciprocity.St.LocOf w π.f.φ σ ∧ LocalCorrespondence.WD.Iso (r _ _ σ) V

def euler (w : RamanujanSelberg.Pl π.K) : ℂ[X] := Classical.epsilon fun H => ∃ V Φ, π.IsPar w V ∧ LocalCorrespondence.LF.deg Φ = -1 ∧
  ∀ s : ℂ, H.eval (((LocalCorrespondence.lf w).q : ℂ) ^ (-s)) = V.WeilDeligneLFactorInv Φ (s + π.x)

def gamma (w : RamanujanSelberg.Pl π.K) : ℂ → ℂ := Classical.epsilon fun γ => ∃ a ε r V V' Φ ψ, LocalCorrespondence.IsLocalLanglandsData a ε r ∧
  π.IsPar w V ∧ V.IsDual V' ∧ LocalCorrespondence.LF.deg Φ = -1 ∧ IsStdPsi w ψ ∧
  ∀ s : ℂ, γ s = V.eps ε Φ ψ (s + π.x) * V.WeilDeligneLFactorInv Φ (s + π.x) / V'.WeilDeligneLFactorInv Φ (1 - (s + π.x))

def IsBracket (S T : Set QPlace) (F : ℂ → ℂ) : Prop := Differentiable ℂ F ∧ ∃ c : ℝ, ∀ s : ℂ, c < s.re →
  ∃ L, HasProd (fun w : {w // w ∉ π.pl '' S} => ((π.euler w.1).eval (((LocalCorrespondence.lf w.1).q : ℂ) ^ (-s)))⁻¹) L ∧
    F s = L * ∏ᶠ w ∈ π.pl '' T, (π.gamma w s)⁻¹

def bracket (S T : Set QPlace) : ℂ → ℂ := Classical.epsilon (π.IsBracket S T)

def Unr (v : QPlace) : Prop := ∃ V, π.IsPar (π.pl v) V ∧ V.Unr

def Critical (Φ : Set GQ) : Prop := ∀ g, ∀ k ∈ π.wt g, 1 ≤ k ↔ g ∈ Φ

variable {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p])

def H (v : QPlace) : ℂ_[p][X] := (π.euler (π.pl v)).map ι

def IsSumAt (v : QPlace) {n : Type} (γ : n → GQ → ℂ_[p]) : Prop :=
  (∀ j, IsChar (v.D ⊓ π.G) Set.univ (γ j)) ∧
  ∃ (V : _) (i : _) (e : Fin π.f.n ≃ n), π.IsPar (π.pl v) V ∧ RegularReciprocity.St.Over (π.pl v) i ∧ V.N = 0 ∧
    ∀ w g, RegularReciprocity.St.IsWeilGroupImage i w g → g ∈ v.D ∧ (LocalCorrespondence.LF.nrm π.x w • V.ρ w).map ι = Matrix.diagonal fun j => γ (e j) g

def Per (Φ : Set GQ) (Ω : GQ → ℂ_[p]) : ℂ_[p] :=
  ∏ᶠ (σ : GQ ⧸ π.G) (_ : σ.out ∈ Φ), (∏ k ∈ π.wt σ.out, ((k - 1).toNat.factorial : ℂ_[p]) * Ω σ.out ^ (-k)) *
    ∏ k ∈ π.wt (Qb.conj * σ.out), (ι (2 * Real.pi * Complex.I) / Ω σ.out) ^ (-k)

def Val (Φ : Set GQ) (Ω : GQ → ℂ_[p]) (S T : Set QPlace) : ℂ_[p] := π.Per ι Φ Ω * ι (π.bracket S T 0)

structure IsPadicAvatar (χ : GQ → ℂ_[p]) : Prop where
  rank : π.N = 1
  char : IsChar π.G Set.univ χ
  frob : ∀ᶠ v in almostAll, ∀ φ, IsFrob π.G v φ → π.H ι v = 1 - C (χ φ) * X

structure IsTwist (χ : GQ → ℂ_[p]) (π' : Form) : Prop where
  field : π'.G = π.G
  alg : ∃ α : Form, α.G = π.G ∧ α.IsPadicAvatar ι χ
  frob : ∀ᶠ v in almostAll, ∀ φ, IsFrob π.G v φ → π'.H ι v = (π.H ι v).comp (C (χ φ) * X)

structure IsBC (π₁ : Form) : Prop where
  le : π₁.G ≤ π.G
  frob : ∀ᶠ v in almostAll, ∃ a, π.euler (π.pl v) = ofRoots a ∧
    π₁.euler (π₁.pl v) = ofRoots (a.map (· ^ (resDeg π₁.G v / resDeg π.G v)))

structure IsInd (π₁ : Form) : Prop where
  le : π₁.G ≤ π.G
  frob : ∀ᶠ v in almostAll, ∃ s : Finset QPlace, Set.BijOn π₁.pl s (π₁.pl '' {w | π.pl w = π.pl v}) ∧
    π.euler (π.pl v) = ∏ w ∈ s, (π₁.euler (π₁.pl w)).comp (X ^ (resDeg π₁.G w / resDeg π.G w))
  wt : ∀ g k, k ∈ π.wt g ↔ ∃ h ∈ π.G, k ∈ π₁.wt (g * h)

structure IsConj (a : GQ) (π' : Form) : Prop where
  field : ∀ g, a * g * a⁻¹ ∈ π'.G ↔ g ∈ π.G
  frob : ∀ᶠ v in almostAll, π'.euler (π'.pl (a • v)) = π.euler (π.pl v)

structure Polarised (c : GQ) : Prop where
  field : ∀ g, c * g * c⁻¹ ∈ π.G ↔ g ∈ π.G
  sq : c * c ∈ π.G
  dual : ∀ᶠ v in almostAll, ∃ a, π.euler (π.pl v) = ofRoots a ∧ π.euler (π.pl (c • v)) = ofRoots (a.map (·⁻¹))
  unr : ∀ v, π.pl (c • v) = π.pl v → π.Unr v
  central : ∀ᶠ v in almostAll, π.pl (c • v) = π.pl v → (π.euler (π.pl v)).coeff π.N = -1

end Form

variable {p : ℕ} [Fact p.Prime]

def placesOf (ι : ℂ →+* ℂ_[p]) (Φ : Set GQ) : Set QPlace :=
  {v | ∃ g ∈ Φ, ∀ x : AlgebraicIntegers₃, x ∈ v.ideal ↔ ‖ι (Qb.toC (g x))‖ < 1}

structure Base (p : ℕ) [Fact p.Prime] where
  odd : p ≠ 2
  ι : ℂ →+* ℂ_[p]
  E : OpenSubgroup GQ
  index : E.toSubgroup.index = 2
  imaginary : Qb.conj ∉ E
  split : ∀ v : QPlace, v.char = p → v.D ≤ E.toSubgroup
  Ω : ℂ_[p]
  Ω_ne : Ω ≠ 0

namespace Base

variable (B : Base p)

def type (star : Bool) : Set GQ := {g | g ∈ B.E ↔ star = false}

def P (star : Bool) : Set QPlace := placesOf B.ι (B.type star)

structure IsModulus (star : Bool) (G : Subgroup GQ) (S T : Set QPlace) : Prop where
  finS : IsFinitePlaceSet G S
  finT : IsFinitePlaceSet G T
  P_sub : B.P star ⊆ T
  sub : T ⊆ S
  ConjugatePlaces_subset : B.P (!star) ⊆ S \ T

structure IsKatz (star : Bool) (π : Form) (S T : Set QPlace) (θ : (GQ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) : Prop where
  bound : ∀ f, IsFn π.G S f → ∀ r : ℝ, (∀ g ∈ π.G, ‖f g‖ ≤ r) → ‖θ f‖ ≤ r
  val : ∀ χ π', IsChar π.G S χ → π.IsTwist B.ι χ π' → π'.Critical (B.type star) →
    π'.IsBracket S T (π'.bracket S T) ∧ θ χ = π'.Val B.ι (B.type star) (fun _ => B.Ω) S T

def katzThetaMeasure (star : Bool) (π : Form) (S T : Set QPlace) : (GQ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] :=
  Classical.epsilon (B.IsKatz star π S T)

def katz (star : Bool) (π : Form) (S : Set QPlace) : (GQ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] :=
  B.katzThetaMeasure star π S (B.P star)

end Base

structure Flip (B : Base p) where
  seven_le : 7 ≤ p
  k : OpenSubgroup GQ
  le_E : k ≤ B.E
  cm : ∀ g : GQ, Qb.conj⁻¹ * (g * Qb.conj * g⁻¹) ∈ k
  unr : ∀ v : QPlace, v.char = p → v.I ≤ k.toSubgroup
  τ₀ : GQ
  τ₀_mem : τ₀ ∈ B.E
  v : QPlace
  v_mem : v ∈ placesOf B.ι {τ₀}
  deg : ¬ v.D ≤ k.toSubgroup
  second : ∃ w ∈ B.P false, ∀ g ∈ k, g • v ≠ w
  Ω : GQ ⧸ k.toSubgroup → GQ ⧸ k.toSubgroup → ℂ_[p]
  Ω_ne : ∀ τ σ, Ω τ σ ≠ 0

namespace Flip

variable {B : Base p} (F : Flip B)

def Induces (τ : GQ) : Prop := ∃ g ∈ F.k, g • F.v ∈ placesOf B.ι {τ}

def embeddingsOver₂ (τ : GQ) : Set GQ := {g | τ⁻¹ * g ∈ F.k}

def type (τ : GQ) : Set GQ := (B.type false \ F.embeddingsOver₂ τ) ∪ F.embeddingsOver₂ (Qb.conj * τ)

def mixed : Set QPlace := placesOf B.ι (F.embeddingsOver₂ F.τ₀ ∪ F.embeddingsOver₂ (Qb.conj * F.τ₀))

def Val (τ : GQ) (π : Form) (S : Set QPlace) : ℂ_[p] :=
  π.Val B.ι (F.type τ) (fun σ => F.Ω τ σ) S (B.P false)

end Flip

end ArtinSoluble.Z
