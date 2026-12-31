import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.PeriodMatrices
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Statements

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology ComplexConjugate Real ContDiff

namespace Surf
variable (S : Surf)

def IsSmoothEverywhere (p q : ℤ) (a : S.C → ℂ) : Prop := ∀ P, S.SmoothAt p q a P

def IsClosedForm (a b : S.C → ℂ) : Prop := S.IsSmoothEverywhere 1 0 a ∧ S.IsSmoothEverywhere 0 1 b ∧ S.delBar₂ 1 a = S.del 1 b

def seg (ψ : ℂ → S.C) (z w : ℂ) (a b : S.C → ℂ) : ℂ := ∫ t in (0 : ℝ)..1,
  (S.pull 1 0 a ψ (z + t * (w - z)) * (w - z) + S.pull 0 1 b ψ (z + t * (w - z)) * conj (w - z))

inductive Joins : S.C → S.C → ((S.C → ℂ) → (S.C → ℂ) → ℂ) → Prop
  | step {ψ c r z w} : S.Param ψ (ball c r) → z ∈ ball c r → w ∈ ball c r → Joins (ψ z) (ψ w) (S.seg ψ z w)
  | trans {P Q R I J} : Joins P Q I → Joins Q R J → Joins P R (I + J)

def Weak (D : S.C →₀ ℤ) (f β : S.C → ℂ) : Prop := S.IsSmoothEverywhere 0 1 β ∧ ∀ P, ∃ u : ℂ → ℂ, u (S.pt P) ≠ 0 ∧
  (∀ᶠ z in 𝓝 (S.pt P), ContDiffAt ℝ ∞ u z ∧ S.rd 0 1 β P z = dzBar u z / u z) ∧
    ∀ᶠ z in 𝓝 (S.pt P), z ≠ S.pt P ∨ D P = 0 → f (S.loc P z) = (z - S.pt P) ^ D P * u z

structure IsBasis {g : ℕ} (φ : Fin g → S.C → ℂ) : Prop where
  hol : ∀ j P, S.HolAt 1 (φ j) P
  on : ∀ i j, (S.int fun P => φ i P * conj (φ j P)) = if i = j then 1 else 0
  all : ∀ a, (∀ P, S.HolAt 1 a P) → ∃ v : Fin g → ℂ, a = ∑ j, v j • φ j

def vecOf {g : ℕ} (φ : Fin g → S.C → ℂ) (I : (S.C → ℂ) → (S.C → ℂ) → ℂ) : EuclideanSpace ℂ (Fin g) :=
  WithLp.toLp 2 fun j => I (φ j) 0

def lattice {g : ℕ} (φ : Fin g → S.C → ℂ) : AddSubgroup (EuclideanSpace ℂ (Fin g)) :=
  AddSubgroup.closure {x | ∃ P I, S.Joins P P I ∧ x = S.vecOf φ I}

end Surf

def Weyl : Prop := ∀ (U : Set ℂ) (f g : ℂ → ℂ), IsOpen U → LocallyIntegrableOn f U → ContDiffOn ℝ ∞ g U →
  (∀ χ : ℂ → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ U → ∫ z, f z * dzBar χ z = -∫ z, g z * χ z) →
    ∃ f' : ℂ → ℂ, ContDiffOn ℝ ∞ f' U ∧ f' =ᵐ[volume.restrict U] f ∧ ∀ z ∈ U, dzBar f' z = g z

def Divergence : Prop := ∀ (c : ℂ) (r : ℝ) (ν : ℂ → ℂ), ContDiff ℝ ∞ ν →
  tsupport ν ⊆ {z | |(z - c).re| < r ∧ |(z - c).im| < r} → ∫ z, ν z = 0 → ∃ a b : ℂ → ℂ, ContDiff ℝ ∞ a ∧
    ContDiff ℝ ∞ b ∧ tsupport a ∪ tsupport b ⊆ {z | |(z - c).re| < r ∧ |(z - c).im| < r} ∧ ∀ z, ν z = dzBar a z + dz b z

def TopExact : Prop := ∀ (S : Surf) ν, S.IsSmoothEverywhere 1 1 ν → S.int ν = 0 →
  ∃ a b, S.IsSmoothEverywhere 1 0 a ∧ S.IsSmoothEverywhere 0 1 b ∧ ν = S.delBar₂ 1 a + S.del 1 b

def Riesz : Prop := ∀ (S : Surf) ν, S.IsSmoothEverywhere 1 1 ν → S.int ν = 0 → (∀ P, (ν P).im = 0) → ∃ a : S.C → ℂ,
  (∀ ψ U, S.Param ψ U → LocallyIntegrableOn (S.pull 1 0 a ψ) U) ∧ (∀ b, S.IsSmoothEverywhere 0 1 b → S.AreaIntegrable fun P => a P * b P) ∧
  (∀ u, S.IsSmoothEverywhere 0 0 u → (S.int fun P => a P * S.delBar₂ 0 u P) = -S.int fun P => ν P * u P) ∧
    ∀ a' b', S.IsClosedForm a' b' → (S.int fun P => a P * b' P) = S.int fun P => conj (a P) * a' P

def Dirichlet : Prop := ∀ (S : Surf) ν, S.IsSmoothEverywhere 1 1 ν → S.int ν = 0 → (∀ P, (ν P).im = 0) → ∃ a, S.IsSmoothEverywhere 1 0 a ∧
  S.delBar₂ 1 a = ν ∧ ∀ a' b', S.IsClosedForm a' b' → (S.int fun P => a P * b' P) = S.int fun P => conj (a P) * a' P

def LocalPrim : Prop := ∀ (S : Surf) a b ψ c r, S.IsClosedForm a b → S.Param ψ (ball c r) → ∃ F : ℂ → ℂ,
  ContDiffOn ℝ ∞ F (ball c r) ∧ ∀ z ∈ ball c r, dz F z = S.pull 1 0 a ψ z ∧ dzBar F z = S.pull 0 1 b ψ z ∧
    ∀ w ∈ ball c r, S.seg ψ z w a b = F w - F z

def JoinLaws : Prop := ∀ S : Surf, (∀ P Q, ∃ I, S.Joins P Q I) ∧ ∀ P Q I, S.Joins P Q I → S.Joins Q P (-I) ∧
  (∀ a b a' b' (r : ℂ), S.IsSmoothEverywhere 1 0 a → S.IsSmoothEverywhere 0 1 b → S.IsSmoothEverywhere 1 0 a' → S.IsSmoothEverywhere 0 1 b' →
    I (r • a + a') (r • b + b') = r * I a b + I a' b') ∧
  (∀ a b, I (fun R => conj (b R)) (fun R => conj (a R)) = conj (I a b)) ∧
  ∀ u, S.IsSmoothEverywhere 0 0 u → I (S.del 0 u) (S.delBar₂ 0 u) = u Q - u P ∧
    ((∀ R, u R ≠ 0) → exp (I (S.del 0 u / u) (S.delBar₂ 0 u / u)) = u Q / u P)

def Exact : Prop := ∀ (S : Surf) a b, S.IsClosedForm a b →
  ((∀ P I, S.Joins P P I → I a b = 0) → ∃ u, S.IsSmoothEverywhere 0 0 u ∧ S.del 0 u = a ∧ S.delBar₂ 0 u = b) ∧
  ((∀ P I, S.Joins P P I → exp (I a b) = 1) → ∃ u, S.IsSmoothEverywhere 0 0 u ∧ (∀ R, u R ≠ 0) ∧ S.del 0 u / u = a ∧ S.delBar₂ 0 u / u = b)

def WeakLaws : Prop := ∀ S : Surf, (∀ D f β, S.Weak D f β → (∀ b, S.IsSmoothEverywhere 0 1 b → S.AreaIntegrable fun P => S.del 0 f P / f P * b P) ∧
    (β = 0 → S.IsDiv 0 f D) ∧ (D = 0 → S.IsSmoothEverywhere 0 0 f ∧ (∀ R, f R ≠ 0) ∧ β = S.delBar₂ 0 f / f) ∧ ∀ D' f' β', S.Weak D' f' β' →
      ∃ h, S.Weak (D + D') h (β + β') ∧ S.del 0 h / h =ᶠ[cofinite] S.del 0 f / f + S.del 0 f' / f') ∧
  ∀ u, S.IsSmoothEverywhere 0 0 u → (∀ R, u R ≠ 0) → S.Weak 0 u (S.delBar₂ 0 u / u) ∧ S.IsClosedForm (S.del 0 u / u) (S.delBar₂ 0 u / u)

def ThomStep : Prop := ∀ (S : Surf) ψ c r, S.Param ψ (ball c r) → ∀ z ∈ ball c r, ∀ w ∈ ball c r, ∃ f β,
  S.Weak (Finsupp.single (ψ w) 1 - Finsupp.single (ψ z) 1) f β ∧ ∀ a b, S.IsClosedForm a b →
    (S.int fun R => β R * a R) - (S.int fun R => S.del 0 f R / f R * b R) = π * S.seg ψ z w a b

def Thom : Prop := ∀ (S : Surf) P Q I, S.Joins P Q I → ∃ f β,
  S.Weak (Finsupp.single Q 1 - Finsupp.single P 1) f β ∧ ∀ a b, S.IsClosedForm a b →
    (S.int fun R => β R * a R) - (S.int fun R => S.del 0 f R / f R * b R) = π * I a b

def Solvable : Prop := ∀ S : Surf, S.Poisson ∧ S.Dbar

def BasisExists : Prop := ∀ S : Surf, ∃ φ : Fin S.genus → S.C → ℂ, S.IsBasis φ

def Pairing : Prop := ∀ (S : Surf) g (φ : Fin g → S.C → ℂ), S.IsBasis φ →
  (∀ x ∈ S.lattice φ, ∀ y ∈ S.lattice φ, ∃ n : ℤ, sy x y = n) ∧ (∀ x, (∀ y ∈ S.lattice φ, sy x y = 0) → x = 0) ∧
    DiscreteTopology (S.lattice φ)

def AbelMap : Prop := ∀ (S : Surf) g (φ : Fin g → S.C → ℂ), S.IsBasis φ → ∃ m : S.Map (S.lattice φ),
  m.curve.Minimal ∧ ∀ P Q I, S.Joins P Q I → m.curve.x Q - m.curve.x P - S.vecOf φ I ∈ S.lattice φ

def Onto : Prop := ∀ (S : Surf) g (φ : Fin g → S.C → ℂ) x, S.IsBasis φ →
  ∃ (n : ℕ) (P Q : Fin n → S.C) (I : Fin n → _), (∀ k, S.Joins (P k) (Q k) (I k)) ∧ x = ∑ k, S.vecOf φ (I k)

def AbelDual : Prop := ∀ (S : Surf) g (φ : Fin g → S.C → ℂ) (n : ℕ) (P Q : Fin n → S.C) (I : Fin n → _), S.IsBasis φ →
  (∀ k, S.Joins (P k) (Q k) (I k)) → (∀ y ∈ S.lattice φ, ∃ m : ℤ, sy (∑ k, S.vecOf φ (I k)) y = m) →
    ∃ a, S.IsDiv 0 a (∑ k, (Finsupp.single (Q k) 1 - Finsupp.single (P k) 1))

def AbelSum : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (Λ : AddSubgroup W) [DiscreteTopology Λ] (c : Curve Λ) a D, c.IsDiv 0 a D → c.aj D ∈ Λ

def OddCurve : Prop := ∀ g : ℕ, 1 ≤ g → ∃ (S : Surf) (P : S.C) (a : S.C → ℂ), (∀ R, S.HolAt 1 a R) ∧
  S.IsDiv 1 a (Finsupp.single P (2 * g - 2))

structure Abel.Stages : Prop where
  weyl : Weyl
  divergence : Divergence
  topExact : Divergence → TopExact
  riesz : TopExact → Riesz
  dirichlet : Weyl → Riesz → Dirichlet
  localPrim : LocalPrim
  joinLaws : JoinLaws
  exact : LocalPrim → JoinLaws → Exact
  weakLaws : WeakLaws
  thomStep : LocalPrim → ThomStep
  thom : WeakLaws → ThomStep → Thom
  solvable : Dirichlet → WeakLaws → Thom → Exact → Solvable
  basisExists : BasisExists
  pairing : JoinLaws → Exact → WeakLaws → Thom → Solvable → Pairing
  abelMap : LocalPrim → JoinLaws → AbelMap
  onto : LocalPrim → JoinLaws → Onto
  abelDual : JoinLaws → Exact → WeakLaws → Thom → Solvable → AbelDual
  abelSum : AbelSum
  top : BasisExists → Pairing → AbelMap → Onto → AbelDual → AbelSum → JacobianExists
  oddCurve : OddCurve
  occurs : OneCurve → JacobianExists → OddCurve → GenusOccurs

theorem Abel.Stages.final (S : Abel.Stages) : JacobianExists :=
  have e := S.exact S.localPrim S.joinLaws
  have t := S.thom S.weakLaws (S.thomStep S.localPrim)
  have s := S.solvable (S.dirichlet S.weyl (S.riesz (S.topExact S.divergence))) S.weakLaws t e
  S.top S.basisExists (S.pairing S.joinLaws e S.weakLaws t s) (S.abelMap S.localPrim S.joinLaws)
    (S.onto S.localPrim S.joinLaws) (S.abelDual S.joinLaws e S.weakLaws t s) S.abelSum

end AbcNumberFields.Torelli
