import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.FieldClass

open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open NumberField.InfinitePlace.Completion (ringEquivRealOfIsReal ringEquivComplexOfIsComplex)
open scoped ComplexConjugate InnerProductSpace ENNReal

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Spectrum
variable {k : Type} [Field k] [NumberField k] {n : ℕ}

section
variable {Γ H ι : Type} [Group Γ] [NormedAddCommGroup H] [InnerProductSpace ℂ H] (U : Γ →* H ≃ₗᵢ[ℂ] H)
def IsSubrep (W : Submodule ℂ H) : Prop := IsClosed (W : Set H) ∧ ∀ g, ∀ ξ ∈ W, U g ξ ∈ W
def IsIrrep (W : Submodule ℂ H) : Prop := IsSubrep U W ∧ W ≠ ⊥ ∧ ∀ W' ≤ W, IsSubrep U W' → W' = ⊥ ∨ W' = W
structure Decomposes (S : ι → Submodule ℂ H) : Prop where
  countable : Countable ι
  hilbertSum : Pairwise (fun i j => S i ⟂ S j) ∧ (⨆ i, S i).topologicalClosure = ⊤
  irreducible : Function.Injective S ∧ ∀ W, IsIrrep U W ↔ ∃ i, S i = W
  subrep : ∀ W, IsSubrep U W → (⨆ i, ⨆ _ : S i ≤ W, S i).topologicalClosure = W
  once : ∀ i (T : S i →L[ℂ] H), (∀ g (ξ ξ' : S i), ξ'.1 = U g ξ.1 → T ξ' = U g (T ξ)) → ∀ ξ, T ξ ∈ S i
end

section
local instance borelG : MeasurableSpace (G k n) := borel _
variable (μ : Measure (G k n ⧸ RationalTimesCentre k n)) (η : (Ad k)ˣ →* ℂ)
def IsUnitary : Prop := Continuous η ∧ (∀ z, ‖η z‖ = 1) ∧ ∀ x : kˣ, η (Units.map (algebraMap k (Ad k)).toMonoidHom x) = 1
def Central (f : G k n → ℂ) : Prop := ∀ z g, f (blockScalarDiagonal n z * g) = η z * f g
def AlmostAll (P : G k n → Prop) : Prop := ∀ m : Measure (G k n), m.IsHaarMeasure → ∀ᵐ g ∂m, P g
def IsL2 (f : G k n → ℂ) : Prop := Measurable f ∧ (∀ (γ : GL (Fin n) k) g, f (GeneralLinearGroup.map (algebraMap k (Ad k)) γ * g) = f g) ∧
  Central η f ∧ ∫⁻ y, ‖f y.out⁻¹‖ₑ ^ 2 ∂μ < ⊤
def IsCell {i : ℕ} (ν : Measure (Blk n i → Ad k)) (D : Set (Blk n i → Ad k)) : Prop := ν.IsAddHaarMeasure ∧
  IsAddFundamentalDomain (AddSubgroup.pi Set.univ fun _ : Blk n i => AdeleRing.principalSubgroup (𝓞 k) k) D ν
def IsL2Cusp (f : G k n → ℂ) : Prop := IsL2 μ η f ∧ ∀ i, 0 < i → i < n → ∀ (ν : Measure (Blk n i → Ad k)) D, IsCell ν D →
  AlmostAll fun g => ∫ x in D, f (uni x * g) ∂ν = 0
structure Sound : Prop where
  cells : (∃ m : Measure (G k n), m.IsHaarMeasure) ∧ ∀ i, ∃ (ν : Measure (Blk n i → Ad k)) (D : Set (Blk n i → Ad k)), IsCell ν D
  product : ∀ f f', IsL2 μ η f → IsL2 μ η f' → Integrable (fun y => f y.out⁻¹ * star (f' y.out⁻¹)) μ
  term : ∀ f, IsL2 μ η f → ∀ i (ν : Measure (Blk n i → Ad k)) D, IsCell ν D → AlmostAll fun g => IntegrableOn (fun x => f (uni x * g)) D ν
  forms : ∀ φ, IsCuspForm φ ∧ Central η φ ↔ IsL2Cusp μ η φ ∧ Continuous φ ∧ (∃ C, ∀ g, ‖φ g‖ ≤ C) ∧ φ ≠ 0
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (U : G k n →* H ≃ₗᵢ[ℂ] H) (J : (G k n → ℂ) →ₗ[ℂ] H)
structure IsCuspidalSpace : Prop where
  linear : ∃ P : Submodule ℂ (G k n → ℂ), ∀ f, f ∈ P ↔ IsL2Cusp μ η f
  onto : ∀ ξ, ∃ f, IsL2Cusp μ η f ∧ J f = ξ
  same : ∀ f f', IsL2Cusp μ η f → IsL2Cusp μ η f' → (J f = J f' ↔ AlmostAll fun g => f g = f' g)
  product : ∀ f f', IsL2Cusp μ η f → IsL2Cusp μ η f' → ⟪J f', J f⟫_ℂ = ∫ y, f y.out⁻¹ * star (f' y.out⁻¹) ∂μ
  act : ∀ f y, IsL2Cusp μ η f → IsL2Cusp μ η (fun g => f (g * y)) ∧ U y (J f) = J fun g => f (g * y)
variable (n) in
def Reps : Type := {A : Set (G k n → ℂ) // (A.Nonempty ∧ ∀ φ ∈ A, generated φ = A) ∧ ∀ φ ∈ A, Central η φ}
def space (π : Reps n η) : Submodule ℂ H := (Submodule.span ℂ (J '' π.1)).topologicalClosure
def Exhausts : Prop := (∀ ξ, Continuous fun g => U g ξ) ∧ Decomposes U (space η J) ∧
  ∀ (π : Reps n η) φ, IsCuspForm φ → Central η φ → (J φ ∈ space η J π ↔ φ ∈ π.1)
end


section
open scoped Topology Matrix.Norms.Operator Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable (k n) in
abbrev Lie : Type := Matrix (Fin n) (Fin n) (mixedEmbedding.mixedSpace k)
def atInf : (Lie k n)ˣ →* G k n := emb
  { toFun := fun x => ((InfiniteAdeleRing.ringEquiv_mixedSpace k).symm x, 0)
    map_zero' := Prod.ext (map_zero _) rfl
    map_add' := fun x y => Prod.ext (map_add _ x y) (add_zero _).symm
    map_mul' := fun x y => Prod.ext (map_mul _ x y) (mul_zero _).symm }
def infPart : G k n →* (Lie k n)ˣ := GeneralLinearGroup.map ((InfiniteAdeleRing.ringEquiv_mixedSpace k).toRingHom.comp (RingHom.fst _ _))
def atK (κ : unitary (Lie k n)) : G k n := atInf (Unitary.toUnits κ)
def ex (X : Lie k n) : G k n := atInf (Matrix.isUnit_exp X).unit
def R (y : G k n) (φ : G k n → ℂ) : G k n → ℂ := fun g => φ (g * y)
def D (X : Lie k n) (φ : G k n → ℂ) : G k n → ℂ := fun g => deriv (fun t : ℝ => φ (g * ex (t • X))) 0
def act (p : List (Lie k n) →₀ ℝ) (φ : G k n → ℂ) : G k n → ℂ := p.sum fun w c => c • w.foldr D φ
def InCentre (p : List (Lie k n) →₀ ℝ) : Prop :=
  (p.sum fun w c => c • (w.map (UniversalEnvelopingAlgebra.ι ℝ)).prod) ∈ Subalgebra.center ℝ (UniversalEnvelopingAlgebra ℝ (Lie k n))
def FiniteSpan (A : Set (G k n → ℂ)) : Prop := FiniteDimensional ℂ (Submodule.span ℂ A)
def IsSmooth (φ : G k n → ℂ) : Prop := ∀ g, ∃ Φ : Lie k n → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) Φ {x | IsUnit x} ∧ ∀ h, φ (g * atInf h) = Φ h.val
def FixedBy (N : Set (G k n)) (φ : G k n → ℂ) : Prop := ∀ y ∈ N, infPart y = 1 → R y φ = φ
def HasSomeLevel (φ : G k n → ℂ) : Prop := ∃ N ∈ 𝓝 (1 : G k n), FixedBy N φ
def KFinite (φ : G k n → ℂ) : Prop := FiniteSpan (Set.range fun κ => R (atK κ) φ)
def ZFinite (φ : G k n → ℂ) : Prop := FiniteSpan {ψ | ∃ p, InCentre p ∧ ψ = act p φ}
variable (η : (Ad k)ˣ →* ℂ)
structure IsAutomorphicCusp (φ : G k n → ℂ) : Prop where
  inv : ∀ (γ : GL (Fin n) k) g, φ (GeneralLinearGroup.map (algebraMap k (Ad k)) γ * g) = φ g
  central : Central η φ
  smooth : IsSmooth φ
  level : HasSomeLevel φ
  kFinite : KFinite φ
  zFinite : ZFinite φ
  moderate : ∀ x : G k n, ∃ (C : ℝ) (r : ℕ), ∀ y : (Lie k n)ˣ, ‖φ (atInf y * x)‖ ≤ C * (‖y.val‖ + ‖y.inv‖) ^ r
  cusp : ∀ i, 0 < i → i < n → ∀ (ν : Measure (Blk n i → Ad k)) E, IsCell ν E → ∀ g, ∫ x in E, φ (uni x * g) ∂ν = 0
def IsModule (N : Submodule ℂ (G k n → ℂ)) : Prop := ∀ φ ∈ N, IsAutomorphicCusp η φ ∧ (∀ X, D X φ ∈ N) ∧ ∀ y, (infPart y).val ∈ unitary (Lie k n) → R y φ ∈ N
def IsSimple (N : Submodule ℂ (G k n → ℂ)) : Prop := IsModule η N ∧ N ≠ ⊥ ∧ ∀ N' ≤ N, IsModule η N' → N' = ⊥ ∨ N' = N
def Admissible (S : Submodule ℂ (G k n → ℂ)) : Prop := ∀ N ∈ 𝓝 (1 : G k n), ∀ d (ρ : unitary (Lie k n) →* Matrix (Fin d) (Fin d) ℂ),
  FiniteSpan {φ | ∃ f : Fin d → G k n → ℂ, φ ∈ Set.range f ∧ ∀ a, f a ∈ S ∧ FixedBy N (f a) ∧ ∀ κ, R (atK κ) (f a) = ∑ b, ρ κ b a • f b}
structure Matches (S : Reps n η → Submodule ℂ (G k n → ℂ)) : Prop where
  vectors : ∀ π φ, φ ∈ S π ↔ φ = 0 ∨ φ ∈ π.1 ∧ HasSomeLevel φ ∧ KFinite φ
  directSum : iSupIndep S ∧ ∀ φ, IsAutomorphicCusp η φ ↔ φ ∈ ⨆ π, S π
  simple : Function.Injective S ∧ ∀ N, IsSimple η N ↔ ∃ π, S π = N
  submodule : ∀ N, IsModule η N → ⨆ π, ⨆ _ : S π ≤ N, S π = N
  admissible : ∀ π, Admissible (S π)
end

structure Free : Prop where
  measure (K : Type) [Field K] [NumberField K] (n : ℕ) : 0 < n → ∃! μ : Measure (G K n ⧸ RationalTimesCentre K n), IsInvariant μ
  strong (K : Type) [Field K] [NumberField K] (n : ℕ) (φ ψ : G K n → ℂ) : 0 < n → IsCuspForm φ → IsCuspForm ψ → IsEigen φ → IsEigen ψ →
    ((∀ᶠ v in cofinite, ∃ a, Sat v φ a ∧ Sat v ψ a) ↔ generated φ = generated ψ)
  uniform (K : Type) [Field K] [NumberField K] (f : Form K) : ∀ ψ ∈ generated f.φ, ∀ C, IsCompact C → ∀ δ > (0 : ℝ), ∃ w ∈ translates id f.φ, ∀ g ∈ C, ‖w g - ψ g‖ < δ
  character (K : Type) [Field K] [NumberField K] (π : CuspidalRep K) : ∃! η, IsUnitary η ∧ ∀ φ ∈ π.vectors, Central η φ
  spectrum (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (G K n ⧸ RationalTimesCentre K n)) (η) : 0 < n → IsInvariant μ → IsUnitary η → Sound μ η ∧
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (U : G K n →* H ≃ₗᵢ[ℂ] H) (J : (G K n → ℂ) →ₗ[ℂ] H),
      IsCuspidalSpace μ η U J ∧ Exhausts η U J
  borelJacquet (K : Type) [Field K] [NumberField K] (n : ℕ) (η : (Ad K)ˣ →* ℂ) : 0 < n → IsUnitary η →
    (∀ φ : G K n → ℂ, IsAutomorphicCusp η φ → φ ≠ 0 → IsCuspForm φ) ∧ ∃ S : Reps n η → Submodule ℂ (G K n → ℂ), Matches η S

structure OnGood (𝒢 : FieldClass) (K : Type) [Field K] [NumberField K] : Prop where
  tempered (n : ℕ) (μ : Measure (G K n ⧸ RationalTimesCentre K n)) (η f) : 0 < n → IsInvariant μ → IsUnitary η → IsL2Cusp μ η f →
    (∀ v, HasAlmostSquareIntegrableCoefficient (finitePlaceEmbedding v) f) ∧ (∀ w hw, HasAlmostSquareIntegrableCoefficient (infinitePlaceEmbedding w (ringEquivRealOfIsReal hw)) f) ∧ ∀ w hw, HasAlmostSquareIntegrableCoefficient (infinitePlaceEmbedding w (ringEquivComplexOfIsComplex hw)) f

end GeneralLinearForms.MainStatements₂.Spectrum
