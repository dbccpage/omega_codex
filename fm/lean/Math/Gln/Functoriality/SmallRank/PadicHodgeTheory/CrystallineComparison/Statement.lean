import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.AdicCompletion
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.PhiModules
import Gln.Functoriality.SmallRank.Schemes.TopForms.Statement
import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.SemisimplicialFunctors
section

open CategoryTheory Ideal PadicHodge AlgebraicGeometry
open scoped TensorProduct

namespace PerfectRingCohomology.T
variable (p : ℕ) [Fact p.Prime]
def CohomologyAlmostFiniteness : Prop := ∀ {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {X : Scheme.{0}} (f : X ⟶ UnitarySimilitudeShimura.Sp R₀) (d : ℕ),
  Base ι → UnitarySimilitudeShimura.SP d f → ∀ i, IsAlmostFinitelyGenerated p (Ainf p) (FunctorExtGroup (ZZ (TestObjectOverScheme ι f)) (onE (pt ι f) (TiltModTFunctor p)) i)
variable {p} {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {X : Scheme.{0}} (f : X ⟶ UnitarySimilitudeShimura.Sp R₀)
structure Prim where
  T : Tow p (ZModPowCohomology ι f)
  hr : ∀ i {n m} (h : m ≤ n), T.r i h = ZModPowCohomology.r ι f i h
  act_r : ∀ g i {n m} (h : m ≤ n) x, ZModPowCohomology.r ι f i h (ZModPowCohomology.act ι f g i n x) = ZModPowCohomology.act ι f g i m (ZModPowCohomology.r ι f i h x)
  act_smul : ∀ g i n (z : ℤ_[p]) x, ZModPowCohomology.act ι f g i n (z • x) = z • ZModPowCohomology.act ι f g i n x
  act_mul : ∀ g h i n x, ZModPowCohomology.act ι f (g * h) i n x = ZModPowCohomology.act ι f g i n (ZModPowCohomology.act ι f h i n x)
  act_one : ∀ i n x, ZModPowCohomology.act ι f 1 i n x = x
  u : ∀ i n, ZModPowCohomology ι f i n →ₛₗ[(algebraMap (Ainf p) (AmaxRing p)).comp (algebraMap ℤ_[p] (Ainf p))] AmaxModPowCohomology ι f i n
  u_r : ∀ i {n m} (h : m ≤ n) x, AmaxModPowCohomology.r ι f i h (u i n x) = u i m (ZModPowCohomology.r ι f i h x)
  u_act : ∀ g i n x, AmaxModPowCohomology.act ι f g i n (u i n x) = u i n (ZModPowCohomology.act ι f g i n x)
  actSmulSemilinear : ∀ g i n (a : AmaxRing p) x, AmaxModPowCohomology.act ι f g i n (a • x) = σM g.1 a • AmaxModPowCohomology.act ι f g i n x
  iso : letI : Algebra ℤ_[p] (AmaxRing p) :=
      ((algebraMap (Ainf p) (AmaxRing p)).comp (algebraMap ℤ_[p] (Ainf p))).toAlgebra
    ∀ i, ∃ k : ℕ, ∀ n, ∃ a : AmaxRing p ⊗[ℤ_[p]] ZModPowCohomology ι f i n →ₗ[AmaxRing p] AmaxModPowCohomology ι f i n,
      (∀ x, a (1 ⊗ₜ x) = u i n x) ∧ IsoUp (algebraMap (Ainf p) (AmaxRing p) (mu1 p) ^ k) a
def Crs : Prop := ∀ i, ∃ b : AmaxRing p, b ≠ 0 ∧ ∀ x : ∀ n, AmaxModPowCohomology ι f i n,
  (∀ n m (h : m ≤ n), AmaxModPowCohomology.r ι f i h (x n) = x m) →
  ∃ (J : Type) (e : J → AmaxRing p) (y : J → ∀ n, AmaxModPowCohomology ι f i n),
    (∀ j n m (h : m ≤ n), AmaxModPowCohomology.r ι f i h (y j n) = y j m) ∧
    (∀ j n g, AmaxModPowCohomology.act ι f g i n (y j n) = y j n) ∧
    ∀ n, ∃ F : Finset J, b • x n = ∑ j ∈ F, e j • y j n
variable (p)
def ComparisonDataExists : Prop := ∀ {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {X : Scheme.{0}} (f : X ⟶ UnitarySimilitudeShimura.Sp R₀) (d : ℕ),
  Base ι → UnitarySimilitudeShimura.SP d f → Nonempty (Prim ι f)
def SmoothProperCrystallineComparison : Prop := ∀ {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {X : Scheme.{0}} (f : X ⟶ UnitarySimilitudeShimura.Sp R₀) (d : ℕ),
  Base ι → UnitarySimilitudeShimura.SP d f → Crs ι f
def MaxPeriodRingEquiv : Prop := ∃ e : AmaxRing p ≃+* AmaxWithCoefficients p ℤ_[p],
  (∀ a, e (algebraMap (Ainf p) _ a) = algebraMap (AinfWithCoefficients p ℤ_[p]) _ (iR p ℤ_[p] a)) ∧
  ∀ g x, e (σM g x) = (mσ ℤ_[p] g).M (e x)
end PerfectRingCohomology.T
end
section

open CategoryTheory Ideal PadicHodge AlgebraicGeometry
universe u
namespace PerfectRingCohomology.T
variable (p : ℕ) [Fact p.Prime]
def CrystallineOfEmbeddingInEtaleCohomology : Prop := ∀ {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {X : Scheme.{0}} (f : X ⟶ UnitarySimilitudeShimura.Sp R₀)
  (i : ℕ), Base ι → Nonempty (Prim ι f) → Crs ι f →
  ∀ (V : Type) [AddCommGroup V] [Module ℚ_[p] V] (r : ℕ) (b : Module.Basis (Fin r) ℚ_[p] V)
    (W : Γ p → Module.End ℚ_[p] V) (τ : LRep p r) (N : Type u) [AddCommGroup N] [Module ℤ_[p] N]
    (q : N →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] V) (ν : Fix ι → N → N) (α : ∀ n, N →ₗ[ℤ_[p]] ZModPowCohomology ι f i n),
    (∀ g ∈ Fix ι, (τ g).val = (LinearMap.toMatrix b b (W g)).map (algebraMap _ _)) →
    Submodule.span ℚ_[p] (Set.range q) = ⊤ → (∀ g x, q (ν g x) = W g (q x)) →
    (∀ n m (h : m ≤ n) x, ZModPowCohomology.r ι f i h (α n x) = α m x) →
    (∀ g n x, α n (ν g x) = ZModPowCohomology.act ι f g i n (α n x)) →
    (∀ x (k : ℕ), (∀ n, (p : ℤ_[p]) ^ k • α n x = 0) → q x = 0) → IsCrystallineWithWeights (Fix ι) τ (Set.Ici 0)
end PerfectRingCohomology.T
end
section

namespace PerfectRingCohomology
variable (p : ℕ) [Fact p.Prime]
theorem maxPeriodRingEquiv_holds : T.MaxPeriodRingEquiv p := ⟨Q.eM p, Q.eM_alg, Q.eM_σ⟩
end PerfectRingCohomology
end
section

open CategoryTheory AlgebraicGeometry PadicHodge

namespace PerfectRingCohomology.Q
variable (p : ℕ) [Fact p.Prime]
def Cov : Prop := ∀ {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {X : Scheme.{0}} (f : X ⟶ UnitarySimilitudeShimura.Sp R₀)
  (d : ℕ), Base ι → UnitarySimilitudeShimura.SP d f → ∃ (h₀ : TestObjectOverScheme ι f ⥤ Type) (u : h₀ ⟶ ptF _), (∀ c, Function.Surjective (u.app c)) ∧
    ∀ a, ∃ B : Pf p, B.IsTiltParameterTorsionFree ∧ Nonempty (CorepresentationOver (cechNerveTuples u a) B)
def ClosedConditionCorepresentable : Prop := ∀ {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) (R : Type) [CommRing R] [Algebra R₀ R]
  (m : ℕ) (x : Fin m → R), Algebra.adjoin R₀ (Set.range x) = ⊤ → ∃ (B : Pf p) (_ : B.IsTiltParameterTorsionFree)
    (e : ∀ c : PerfectTestObject p, (B ⟶ c.toPf) ≃
      {z : (ptR ι R).obj c × (Fin m → c.T) // ∀ i, c.θ (WittVector.teichmuller p (z.2 i)) = z.1.1 (x i)}),
    ∀ (c c' : PerfectTestObject p) (a : c ⟶ c') (b : B ⟶ c.toPf), (e c' (b ≫ a.f)).1 = ((ptR ι R).map a (e c b).1.1,
      fun i => a.f.f ((e c b).1.2 i))
def Sum : Prop := ∀ (hX : PerfectTestObject p ⥤ Type) (h₀ : hX.Elements ⥤ Type) (u : h₀ ⟶ ptF _),
  (∀ c, Function.Surjective (u.app c)) → (∀ a, ∃ B : Pf p, B.IsTiltParameterTorsionFree ∧ Nonempty (CorepresentationOver (cechNerveTuples u a) B)) →
  ∀ (R : Type) [CommRing R] [Algebra (Ainf p) R] (F : Pf p ⥤ ModuleCat.{0} R), Good F →
  ∀ (J : Type) (q : ℕ), IsAlmostIso p (FunctorExtGroup.sum (ZZ _) (onE hX F) J q)
end PerfectRingCohomology.Q
end
