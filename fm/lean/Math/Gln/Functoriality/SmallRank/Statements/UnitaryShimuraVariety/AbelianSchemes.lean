import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Defs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RiemannForm
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.NilpotentThickenings.Affine
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianKrullRelativeDimensionOfFibreDimension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.PullbackMonoidalBasic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.DualMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.TensorMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyIsomorphicOnBase.Equivalence
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyIsomorphicOnBase.Tensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyIsomorphicOnBase.PullbackOfCommSquare
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyIsomorphicOnBase.TensorPullbackInvertible
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.IsoOfLocallyIsoRigidified
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.GlobalFunctions.JacobianGlobalFunctionsOfBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.TheoremOfTheCube
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianProduct
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianPullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.InvertibleSheaf.FiniteSectionsBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianGeometricallyIntegralOverField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafSections.TensorSectionNonzero
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct MonoidalCategory
noncomputable section
namespace UnitaryShimuraModels
open AbS
abbrev Inv {A : SmallScheme₄} (M : A.Modules) : Prop := Scheme.Modules.IsInvertible M
abbrev tp {A : SmallScheme₄} (M : A.Modules) (n : ℕ) : A.Modules := Scheme.Modules.moduleTensorPower M n
def IsIsog {R : Type} [CommRing R] {g g' : ℕ} {X : AbS R g} {Y : AbS R g'} (φ : Hom X Y) : Prop :=
  IsFinite (Hom.m φ) ∧ Flat (Hom.m φ) ∧ Surjective (Hom.m φ)

def LieEx : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (X : AbS R g),
  Nonempty X.Lie ∧ ∀ (d : X.Lie) (𝔭 : PrimeSpectrum R), Module.rankAtStalk d.V 𝔭 = g
def ExistsUniqueLieDifferential : Prop := ∀ (R : Type) [CommRing R] (g g' : ℕ) (X : AbS R g) (Y : AbS R g') (d : X.Lie) (d' : Y.Lie)
  (φ : Hom X Y), ∃! D : d.V →ₗ[R] d'.V, Lie.IsDifferentialOf d d' φ D
def LieAlgebraBaseChange : Prop := ∀ (R R' : Type) [CommRing R] [CommRing R'] [Algebra R R'] (g : ℕ) (X : AbS R g)
  (X' : AbS R' g) (gA : X'.A ⟶ X.A), IsBC (algebraMap R R') X X' gA → ∀ (d : X.Lie) (d' : X'.Lie),
  ∃ e : R' ⊗[R] d.V ≃ₗ[R'] d'.V, ∀ (T : Type) [CommRing T] [Algebra R T] [Algebra R' T] [IsScalarTower R R' T]
    (I : Ideal T) (h : I * I = ⊥) (a : I) (v : d.V),
    (d'.τ T I h (a ⊗ₜ e (1 ⊗ₜ v))).1 ≫ gA = (d.τ T I h (a ⊗ₜ v)).1
def AbelianSchemeBaseChangeExists : Prop := ∀ (R R' : Type) [CommRing R] [CommRing R'] (φ : R →+* R') (g : ℕ) (X : AbS R g),
  ∃ (X' : AbS R' g) (gA : X'.A ⟶ X.A), IsBC φ X X' gA
def PointBaseChange : Prop := ∀ (R R' : Type) [CommRing R] [CommRing R'] (φ : R →+* R') (g : ℕ) (X : AbS R g)
  (X' : AbS R' g) (gA : X'.A ⟶ X.A), IsBC φ X X' gA → ∀ (T : SmallScheme₄) (t' : T ⟶ Sp R'),
  ∃ e : X'.Pt t' ≃+ X.Pt (t' ≫ spm φ), ∀ x, (e x).1 = x.1 ≫ gA
def HomBaseChange : Prop := ∀ (R R' : Type) [CommRing R] [CommRing R'] (φ : R →+* R') (g g' : ℕ) (X : AbS R g)
  (X' : AbS R' g) (gX : X'.A ⟶ X.A) (Y : AbS R g') (Y' : AbS R' g') (gY : Y'.A ⟶ Y.A),
  IsBC φ X X' gX → IsBC φ Y Y' gY → ∃ b : Hom X Y →+ Hom X' Y', ∀ u,
    Hom.m (b u) ≫ gY = gX ≫ Hom.m u ∧ ∀ u' : Hom X' Y', Hom.m u' ≫ gY = gX ≫ Hom.m u → u' = b u
def IsogOf : Prop := ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (g : ℕ) (X Y : AbS R g) (φ : Hom X Y)
  (ψ : Hom Y X) (n : ℕ), 0 < n → Hom.comp ψ φ = n • Hom.id X → IsIsog φ ∧ Hom.comp φ ψ = n • Hom.id Y
def Factor : Prop := ∀ (R : Type) [CommRing R] (g g' g'' : ℕ) (X : AbS R g) (Y : AbS R g') (Z : AbS R g'')
  (φ : Hom X Y) (ψ : Hom X Z), IsIsog φ →
  (∀ (T : Type) [CommRing T] [Algebra R T] (x : X.P T), Hom.app φ _ x = 0 → Hom.app ψ _ x = 0) →
  ∃! χ : Hom Y Z, Hom.comp χ φ = ψ
def Rigid : Prop := (∀ (R R' : Type) [CommRing R] [IsNoetherianRing R] [CommRing R'] (φ : R →+* R') (g g' : ℕ)
    (X : AbS R g) (X' : AbS R' g) (gX : X'.A ⟶ X.A) (Y : AbS R g') (u : Hom X Y), IsBC φ X X' gX →
    ((Function.Surjective φ ∧ IsNilpotent (RingHom.ker φ)) ∨ Function.Injective φ) →
    gX ≫ Hom.m u = gX ≫ Hom.m (0 : Hom X Y) → u = 0) ∧
  (∀ (k : Type) [Field k] [IsAlgClosed k] (g g' : ℕ) (X : AbS k g) (Y : AbS k g') (u : Hom X Y) (l : ℕ),
    l.Prime → (l : k) ≠ 0 → (∀ (n : ℕ) (x : X.P k), l ^ n • x = 0 → Hom.app u _ x = 0) → u = 0) ∧
  ∀ (R R' : Type) [CommRing R] [IsNoetherianRing R] [CommRing R'] (φ : R →+* R') (g : ℕ)
    (X Y : AbS R g) (X' Y' : AbS R' g) (gX : X'.A ⟶ X.A) (gY : Y'.A ⟶ Y.A) (u : Hom X Y) (u' : Hom X' Y'),
    IsBC φ X X' gX → IsBC φ Y Y' gY → Function.Surjective φ → IsNilpotent (RingHom.ker φ) →
    Hom.m u' ≫ gY = gX ≫ Hom.m u → IsIso (Hom.m u') → IsIso (Hom.m u)
def ClCalc : Prop := ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (g g' : ℕ) (X : AbS R g) (Y : AbS R g'),
  Equivalence (fun M M' : {M : X.A.Modules // Inv M} => SameCl X M.1 M'.1) ∧
  (∀ M M', Inv M → Inv M' → LocallyIsomorphicOnBase X M M' → SameCl X M M') ∧
  (∀ M M' N N', Inv M → Inv M' → Inv N → Inv N' → SameCl X M M' → SameCl X N N' →
    SameCl X (M ⊗ N) (M' ⊗ N')) ∧
  (∀ M M' (n : ℕ), Inv M → Inv M' → 0 < n → (SameCl X (tp M n) (tp M' n) ↔ SameCl X M M')) ∧
  (∀ M (n : ℕ), Inv M → SameCl X (pb (Hom.m (n • Hom.id X)) M) (tp M (n ^ 2))) ∧
  (∀ (φ : Hom X Y) M M', Inv M → Inv M' → SameCl Y M M' → SameCl X (pb (Hom.m φ) M) (pb (Hom.m φ) M')) ∧
  (∀ M M', Inv M → Inv M' → SameCl X M M' →
    ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.P T), MemPolarisationKernel X M x ↔ MemPolarisationKernel X M' x) ∧
  (∀ M (n : ℕ), Inv M → ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.P T),
    MemPolarisationKernel X (tp M n) x ↔ MemPolarisationKernel X M (n • x)) ∧
  ∀ (φ : Hom X Y) M, Inv M → ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.P T),
    MemPolarisationKernel Y M (Hom.app φ _ x) → MemPolarisationKernel X (pb (Hom.m φ) M) x
def Ros {R : Type} [CommRing R] {g : ℕ} (X : AbS R g) {O : Type} [Ring O] [StarRing O] (i : O →+* End X)
    (M : X.A.Modules) : Prop :=
  Polarisation.RosatiCompatible X.f X.L M (fun b => Hom.m (End.h (i b))) (fun b => Hom.over (End.h (i b))) star
def Nrm {R : Type} [CommRing R] {g : ℕ} (X : AbS R g) {O : Type} [Ring O] [StarRing O] (i : O →+* End X)
    (a : O) (M : X.A.Modules) : Prop :=
  Polarisation.IsSymmetric X.f X.L M ∧
    LocallyIsomorphicOnBase X (pb (Hom.m (End.h (i a))) M) (pb (Hom.m (End.h (i (star a)))) M)
def RosatiCalculus : Prop := ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (g : ℕ) (X : AbS R g) (O : Type) [Ring O]
  [StarRing O] (i : O →+* End X),
  (∀ M M', Inv M → Inv M' → SameCl X M M' → Ros X i M → Ros X i M') ∧
  (∀ M (n : ℕ), Inv M → 0 < n → (Ros X i (tp M n) ↔ Ros X i M)) ∧
  (∀ M (c : O), Inv M → Ros X i M → ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.P T),
    MemPolarisationKernel X (pb (Hom.m (End.h (i c))) M) x ↔ MemPolarisationKernel X M (Hom.app (End.h (i (star c * c))) _ x)) ∧
  (∀ M (c : O) (n : ℕ), Inv M → Ros X i M → star c * c = n →
    SameCl X (pb (Hom.m (End.h (i c))) M) (tp M n)) ∧
  ∀ (a : O) (t₀ : ℤ), a ∈ Subring.center O → Odd t₀ → a + star a = t₀ →
    (∀ M M', Inv M → Inv M' → SameCl X M M' → Nrm X i a M → Nrm X i a M' → LocallyIsomorphicOnBase X M M') ∧
    (∀ M (n : ℕ), Inv M → Nrm X i a M → Nrm X i a (tp M n)) ∧
    ∀ M, Inv M → Ros X i M → ∃ M', Inv M' ∧ SameCl X M M' ∧ Nrm X i a M'
def ClRigid : Prop := ∀ (R R' : Type) [CommRing R] [CommRing R'] (φ : R →+* R') (g : ℕ)
  (X : AbS R g) (X' : AbS R' g) (gX : X'.A ⟶ X.A) (M M' : X.A.Modules), IsBC φ X X' gX → Inv M → Inv M' →
  (IsNoetherianRing R → SameCl X M M' → SameCl X' (pb gX M) (pb gX M')) ∧
  (IsArtinianRing R → IsLocalRing R → Nontrivial R' → Function.Surjective φ →
    SameCl X' (pb gX M) (pb gX M') → SameCl X M M') ∧
  (IsNoetherianRing R → Function.Injective φ → (SameCl X' (pb gX M) (pb gX M') → SameCl X M M') ∧
    (LocallyIsomorphicOnBase X' (pb gX M) (pb gX M') → LocallyIsomorphicOnBase X M M'))
def HomExt : Prop := ∀ (O Ω : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Ω]
  [IsAlgClosed Ω] [CharZero Ω] [Algebra O Ω] [FaithfulSMul O Ω] [Algebra.IsAlgebraic O Ω]
  (𝒪 : ValuationSubring Ω) (ι : O →+* 𝒪) [IsLocalHom ι], 𝒪.subtype.comp ι = algebraMap O Ω →
  ∀ (g g' : ℕ) (X : AbS O g) (Y : AbS O g') (XΩ : AbS Ω g) (YΩ : AbS Ω g') (gX : XΩ.A ⟶ X.A) (gY : YΩ.A ⟶ Y.A),
  IsBC (algebraMap O Ω) X XΩ gX → IsBC (algebraMap O Ω) Y YΩ gY → ∀ u : Hom XΩ YΩ,
  ∃ (O' : Subring Ω) (_ : IsDiscreteValuationRing O') (ι' : O →+* O') (_ : O' ≤ 𝒪.toSubring),
    (∀ x : O', IsUnit x ↔ 𝒪.valuation x = 1) ∧ O'.subtype.comp ι' = algebraMap O Ω ∧
    ∀ (X' : AbS O' g) (Y' : AbS O' g') (hX : X'.A ⟶ X.A) (hY : Y'.A ⟶ Y.A) (kX : XΩ.A ⟶ X'.A)
      (kY : YΩ.A ⟶ Y'.A), IsBC ι' X X' hX → IsBC ι' Y Y' hY → IsBC O'.subtype X' XΩ kX →
      IsBC O'.subtype Y' YΩ kY → kX ≫ hX = gX → kY ≫ hY = gY →
      ∃ u' : Hom X' Y', Hom.m u ≫ kY = kX ≫ Hom.m u'
def Pos {R : Type} [CommRing R] {g : ℕ} (X : AbS R g) (M : X.A.Modules) : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (sk : R →+* k), 0 < Scheme.Modules.geomFibreH0Finrank X.f M k sk
def KEq {R : Type} [CommRing R] {g : ℕ} (X : AbS R g) (M : X.A.Modules) (t : ℕ) : Prop :=
  ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.P T), MemPolarisationKernel X M x ↔ t • x = 0
def Root : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (g : ℕ) (X : AbS k g),
  (∀ (M : X.A.Modules) (t : ℕ), Inv M → 0 < t → (∀ x : X.P k, t • x = 0 → MemPolarisationKernel X M x) →
    ∃ M₀, Inv M₀ ∧ SameCl X M (tp M₀ t)) ∧
  (∀ (M : X.A.Modules) (t : ℕ), Inv M → 0 < t → (∀ x : X.P k, MemPolarisationKernel X M x ↔ t • x = 0) → KEq X M t) ∧
  ∀ (M M₀ : X.A.Modules) (t s : ℕ), Inv M → Inv M₀ → 0 < t → 0 < s → KEq X M s → SameCl X M (tp M₀ t) →
    (Pos X M ↔ Pos X M₀)
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels.Lie
open UnitaryShimuraModels.AbS

@[ext] structure Ex (S M : Type) where
  a : S
  m : M
namespace Ex
variable {R S M : Type} [CommRing R] [CommRing S] [AddCommGroup M] [Module S M]
instance instAdd : Add (Ex S M) := ⟨fun x y => ⟨x.a + y.a, x.m + y.m⟩⟩
instance instNeg : Neg (Ex S M) := ⟨fun x => ⟨-x.a, -x.m⟩⟩
instance instZero : Zero (Ex S M) := ⟨⟨0, 0⟩⟩
instance instOne : One (Ex S M) := ⟨⟨1, 0⟩⟩
instance instMul : Mul (Ex S M) := ⟨fun x y => ⟨x.a * y.a, x.a • y.m + y.a • x.m⟩⟩
omit [Module S M] in
@[simp] theorem add_a (x y : Ex S M) : (x + y).a = x.a + y.a := rfl
omit [Module S M] in
@[simp] theorem add_m (x y : Ex S M) : (x + y).m = x.m + y.m := rfl
omit [Module S M] in
@[simp] theorem neg_a (x : Ex S M) : (-x).a = -x.a := rfl
omit [Module S M] in
@[simp] theorem neg_m (x : Ex S M) : (-x).m = -x.m := rfl
omit [Module S M] in
@[simp] theorem zero_a : (0 : Ex S M).a = 0 := rfl
omit [Module S M] in
@[simp] theorem zero_m : (0 : Ex S M).m = 0 := rfl
omit [Module S M] in
@[simp] theorem one_a : (1 : Ex S M).a = 1 := rfl
omit [Module S M] in
@[simp] theorem one_m : (1 : Ex S M).m = 0 := rfl
@[simp] theorem mul_a (x y : Ex S M) : (x * y).a = x.a * y.a := rfl
@[simp] theorem mul_m (x y : Ex S M) : (x * y).m = x.a • y.m + y.a • x.m := rfl
instance instCommRing : CommRing (Ex S M) := CommRing.ofMinimalAxioms
  (fun _ _ _ => by ext <;> simp [add_assoc]) (fun _ => by ext <;> simp) (fun _ => by ext <;> simp)
  (fun _ _ _ => by ext <;> simp [mul_assoc]; module) (fun _ _ => by ext <;> simp [mul_comm, add_comm])
  (fun _ => by ext <;> simp) (fun _ _ _ => by ext <;> simp [mul_add]; module)
def inl : S →+* Ex S M where
  toFun s := ⟨s, 0⟩
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := by ext <;> simp
  map_add' _ _ := by ext <;> simp
instance instAlgebra [Algebra R S] : Algebra R (Ex S M) := (inl.comp (algebraMap R S)).toAlgebra
variable [Algebra R S]
@[simp] theorem alg_a (r : R) : (algebraMap R (Ex S M) r).a = algebraMap R S r := rfl
@[simp] theorem alg_m (r : R) : (algebraMap R (Ex S M) r).m = 0 := rfl
@[simp] theorem smul_a (r : R) (x : Ex S M) : (r • x).a = algebraMap R S r * x.a := by
  rw [Algebra.smul_def]; rfl
@[simp] theorem smul_m (r : R) (x : Ex S M) : (r • x).m = algebraMap R S r • x.m := by
  rw [Algebra.smul_def]; simp
instance instIsScalarTower : IsScalarTower R S (Ex S M) := IsScalarTower.of_algebraMap_eq fun _ => rfl
variable (R S M) in
def fst : Ex S M →ₐ[R] S where
  toFun := Ex.a
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
@[simp] theorem fst_apply (x : Ex S M) : fst R S M x = x.a := rfl
variable (S) in
def inr : M →ₗ[S] Ex S M where
  toFun m := ⟨0, m⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
@[simp] theorem inr_a (m : M) : (inr S m).a = 0 := rfl
@[simp] theorem inr_m (m : M) : (inr S m).m = m := rfl
theorem inr_mul (m m' : M) : inr S m * inr S m' = 0 := by ext <;> simp
theorem decomp (x : Ex S M) : x = algebraMap S _ x.a + inr S x.m := by ext <;> simp
variable (S M) in
def J : Ideal (Ex S M) := RingHom.ker (fst S S M).toRingHom
theorem mem_J {x : Ex S M} : x ∈ J S M ↔ x.a = 0 := Iff.rfl
theorem J_sq : J S M * J S M = ⊥ := by
  rw [eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  rw [mem_J] at hx hy
  rw [Ideal.mem_bot]; ext <;> simp [hx, hy]
variable (R) in
def lift {T : Type} [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T] (φ : M →ₗ[S] T)
    (h : ∀ m m', φ m * φ m' = 0) : Ex S M →ₐ[R] T where
  toFun x := algebraMap S T x.a + φ x.m
  map_one' := by simp
  map_zero' := by simp
  map_mul' x y := by
    simp only [mul_a, mul_m, map_mul, map_add, map_smul, Algebra.smul_def, mul_add, add_mul, h]; ring
  map_add' x y := by simp; ring
  commutes' r := by simp [← IsScalarTower.algebraMap_apply]
@[simp] theorem lift_apply {T : Type} [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    (φ : M →ₗ[S] T) (h : ∀ m m', φ m * φ m' = 0) (x : Ex S M) :
    lift R φ h x = algebraMap S T x.a + φ x.m := rfl
theorem hom_ext {N T : Type} [AddCommGroup N] [Module R N] [CommRing T] [Algebra R T]
    {h h' : Ex R N →ₐ[R] T} (H : ∀ n, h (inr R n) = h' (inr R n)) : h = h' := by
  refine AlgHom.ext fun x => ?_
  rw [decomp x, map_add, map_add, H, AlgHom.commutes, AlgHom.commutes]
variable (R) in
def map {M' : Type} [AddCommGroup M'] [Module S M'] (φ : M →ₗ[S] M') : Ex S M →ₐ[R] Ex S M' :=
  lift R (inr S ∘ₗ φ) fun _ _ => inr_mul _ _
@[simp] theorem map_a {M' : Type} [AddCommGroup M'] [Module S M'] (φ : M →ₗ[S] M') (x : Ex S M) :
    (map R φ x).a = x.a := by simp [map]
@[simp] theorem map_m {M' : Type} [AddCommGroup M'] [Module S M'] (φ : M →ₗ[S] M') (x : Ex S M) :
    (map R φ x).m = φ x.m := by simp [map]
variable (R S) in
def jE : S ≃ₗ[R] J S S where
  toFun s := ⟨inr S s, rfl⟩
  invFun x := x.1.m
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' r s := Subtype.ext (by ext <;> simp [Algebra.smul_def])
  left_inv _ := rfl
  right_inv x := Subtype.ext (by ext; exacts [x.2.symm, rfl])
@[simp] theorem squareZeroInclusion_coe (s : S) : (jE R S s : Ex S S) = inr S s := rfl
end Ex

variable {R : Type} [CommRing R] {g g' : ℕ} {X : AbS R g} {Y : AbS R g'}
section
variable {T T' T'' : Type} [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T'] [CommRing T''] [Algebra R T'']
theorem map_val (u : T →ₐ[R] T') (x : X.P T) : (P.map X u x).1 = spm u.toRingHom ≫ x.1 := rfl
theorem map_map (u : T →ₐ[R] T') (w : T' →ₐ[R] T'') (x : X.P T) :
    P.map X w (P.map X u x) = P.map X (w.comp u) x := by
  apply Subtype.ext
  rw [map_val, map_val, map_val, ← Category.assoc, ← Spec.map_comp]; rfl
theorem map_id (x : X.P T) : P.map X (AlgHom.id R T) x = x := by
  apply Subtype.ext
  rw [map_val]
  have : spm (AlgHom.id R T).toRingHom = 𝟙 _ := Spec.map_id _
  rw [this, Category.id_comp]
theorem app_map (φ : Hom X Y) (u : T →ₐ[R] T') (x : X.P T) :
    Hom.app φ _ (P.map X u x) = P.map Y u (Hom.app φ _ x) := Hom.app_res φ _ _ x
theorem map_mk_iff (u : T →ₐ[R] T') (hu : Function.Surjective u) (I : Ideal T)
    (hI : ∀ t, t ∈ I ↔ u t = 0) (x : X.P T) :
    P.map X (Ideal.Quotient.mkₐ R I) x = 0 ↔ P.map X u x = 0 := by
  obtain rfl : I = RingHom.ker u := Ideal.ext hI
  let e := Ideal.quotientKerAlgEquivOfSurjective hu
  have h1 : e.toAlgHom.comp (Ideal.Quotient.mkₐ R (RingHom.ker u)) = u := AlgHom.ext fun _ => rfl
  have h2 : e.symm.toAlgHom.comp u = Ideal.Quotient.mkₐ R (RingHom.ker u) :=
    AlgHom.ext fun t => e.symm_apply_eq.mpr rfl
  constructor
  · intro h; rw [← h1, ← map_map, h, map_zero]
  · intro h; rw [← h2, ← map_map, h, map_zero]
end
theorem map_J_iff {S M : Type} [CommRing S] [AddCommGroup M] [Module S M] [Algebra R S] (x : X.P (Ex S M)) :
    P.map X (Ideal.Quotient.mkₐ R (Ex.J S M)) x = 0 ↔ P.map X (Ex.fst R S M) x = 0 :=
  map_mk_iff _ (fun s => ⟨⟨s, 0⟩, rfl⟩) _ (fun _ => Iff.rfl) x
end UnitaryShimuraModels.Lie
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels.Lie
open UnitaryShimuraModels.AbS

variable {R : Type} [CommRing R] {g g' : ℕ} {X : AbS R g}
def tS (d : X.Lie) (S : Type) [CommRing S] [Algebra R S] : S ⊗[R] d.V →+ X.P (Ex S S) :=
  (d.τ (Ex S S) (Ex.J S S) Ex.J_sq).comp ((Ex.jE R S).rTensor d.V).toLinearMap.toAddMonoidHom
variable (d : X.Lie) (S : Type) [CommRing S] [Algebra R S]
theorem tS_tmul_eq_tau_tmul (s : S) (v : d.V) : tS d S (s ⊗ₜ v) = d.τ (Ex S S) (Ex.J S S) Ex.J_sq (Ex.jE R S s ⊗ₜ v) := rfl
theorem tangentPoint_injective : Function.Injective (tS d S) :=
  (d.inj _ _ _).comp ((Ex.jE R S).rTensor d.V).injective
theorem exists_tS_eq_iff_map_fst_eq_zero (x : X.P (Ex S S)) : (∃ z, tS d S z = x) ↔ P.map X (Ex.fst R S S) x = 0 := by
  rw [← map_J_iff, ← d.range _ _ Ex.J_sq]
  constructor
  · rintro ⟨z, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨w, rfl⟩ := ((Ex.jE R S).rTensor d.V).surjective z
    exact ⟨w, rfl⟩
theorem map_tS_tmul_eq_tau_tmul {T : Type} [CommRing T] [Algebra R T] (u : Ex S S →ₐ[R] T) (I : Ideal T) (h : I * I = ⊥)
    (a : I) (s : S) (v : d.V) (H : u (Ex.inr S s) = a) : P.map X u (tS d S (s ⊗ₜ v)) = d.τ T I h (a ⊗ₜ v) :=
  d.nat _ _ u _ _ _ _ _ _ _ H
theorem tangentPoint_smul₂ (c : S) (z : S ⊗[R] d.V) :
    tS d S (c • z) = P.map X (Ex.map R (c • LinearMap.id)) (tS d S z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul s v =>
    rw [TensorProduct.smul_tmul', tS_tmul_eq_tau_tmul d S (c • s)]
    exact (map_tS_tmul_eq_tau_tmul d S _ _ _ _ _ _ (by ext <;> simp)).symm

theorem key {X' : AbS S g'} (d' : X'.Lie) (β : X.P (Ex S S) →+ X'.P (Ex S S))
    (h0 : ∀ x, P.map X (Ex.fst R S S) x = 0 → P.map X' (Ex.fst S S S) (β x) = 0)
    (hc : ∀ (c : S) x, β (P.map X (Ex.map R (c • LinearMap.id)) x) =
      P.map X' (Ex.map S (c • LinearMap.id)) (β x)) :
    ∃ E : S ⊗[R] d.V →ₗ[S] d'.V, ∀ z, tS d' S (1 ⊗ₜ E z) = β (tS d S z) := by
  have h1 : ∀ z, ∃ w : d'.V, tS d' S (1 ⊗ₜ w) = β (tS d S z) := fun z => by
    obtain ⟨w, hw⟩ := (exists_tS_eq_iff_map_fst_eq_zero d' S _).2 (h0 _ ((exists_tS_eq_iff_map_fst_eq_zero d S _).1 ⟨z, rfl⟩))
    refine ⟨TensorProduct.lid S _ w, ?_⟩
    rw [← hw, ← TensorProduct.lid_symm_apply, LinearEquiv.symm_apply_apply]
  choose E hE using h1
  have hi : ∀ w w' : d'.V, tS d' S (1 ⊗ₜ w) = tS d' S (1 ⊗ₜ w') → w = w' := fun w w' h =>
    (TensorProduct.lid S _).symm.injective (tangentPoint_injective d' S h)
  refine ⟨⟨⟨E, fun x y => hi _ _ ?_⟩, fun c x => hi _ _ ?_⟩, hE⟩
  · rw [TensorProduct.tmul_add, map_add, hE, hE, hE, map_add, map_add]
  · dsimp only
    rw [RingHom.id_apply, TensorProduct.tmul_smul, tangentPoint_smul₂ d' S, hE, hE, tangentPoint_smul₂, hc]

variable (R) in
def ev {T : Type} [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T] {I : Ideal T}
    (h : I * I = ⊥) (a : I) : Ex S S →ₐ[R] T :=
  Ex.lift R (LinearMap.toSpanSingleton S T a) fun m m' => by
    have : (a : T) * a = 0 := by rw [← Ideal.mem_bot, ← h]; exact Ideal.mul_mem_mul a.2 a.2
    simp [this]
theorem map_ev_tangentPoint {T : Type} [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T] {I : Ideal T}
    (h : I * I = ⊥) (a : I) (v : d.V) : P.map X (ev R S h a) (tS d S (1 ⊗ₜ v)) = d.τ T I h (a ⊗ₜ v) :=
  map_tS_tmul_eq_tau_tmul d S _ _ _ _ _ _ (by simp [ev])

section BC
variable {R' : Type} [CommRing R'] [Algebra R R'] {X' : AbS R' g} {gA : X'.A ⟶ X.A}
  (H : IsBC (algebraMap R R') X X' gA)
  (T : Type) [CommRing T] [Algebra R T] [Algebra R' T] [IsScalarTower R R' T]
theorem specMap_algebraMap_tower₃ : spm (algebraMap R' T) ≫ spm (algebraMap R R') = spm (algebraMap R T) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
theorem mul_congr {W : SmallScheme₄} {t t' : W ⟶ Sp R} (h : t = t') (a b : W ⟶ X.A) (ha hb ha' hb') :
    (X.L.mul t ⟨a, ha⟩ ⟨b, hb⟩).1 = (X.L.mul t' ⟨a, ha'⟩ ⟨b, hb'⟩).1 := by subst h; rfl
def bc : X'.P T →+ X.P T :=
  AddMonoidHom.mk' (fun x => ⟨x.1 ≫ gA, by rw [Category.assoc, H.pb.w, ← Category.assoc, x.2, specMap_algebraMap_tower₃]⟩)
    fun x y => Subtype.ext ((H.add _ x y).trans (mul_congr (specMap_algebraMap_tower₃ T) _ _ _ _ _ _))
theorem baseChangePoint_val₂ (x : X'.P T) : (bc H T x).1 = x.1 ≫ gA := rfl
theorem baseChangePoint_bijective : Function.Bijective (bc H T) := by
  constructor
  · intro x y h
    exact Subtype.ext (H.pb.hom_ext (congrArg Subtype.val h) (x.2.trans y.2.symm))
  · intro x
    exact ⟨⟨H.pb.lift x.1 (spm (algebraMap R' T)) (x.2.trans (specMap_algebraMap_tower₃ T).symm), H.pb.lift_snd _ _ _⟩,
      Subtype.ext (H.pb.lift_fst _ _ _)⟩
theorem baseChangePoint_map {T' : Type} [CommRing T'] [Algebra R T'] [Algebra R' T'] [IsScalarTower R R' T']
    (u : T →ₐ[R] T') (u' : T →ₐ[R'] T') (hu : u.toRingHom = u'.toRingHom) (x : X'.P T) :
    bc H T' (P.map X' u' x) = P.map X u (bc H T x) := by
  apply Subtype.ext
  rw [baseChangePoint_val₂, map_val, map_val, baseChangePoint_val₂, hu, Category.assoc]
end BC
end UnitaryShimuraModels.Lie
namespace UnitaryShimuraModels
open UnitaryShimuraModels.AbS UnitaryShimuraModels.Lie
theorem lieD_holds : ExistsUniqueLieDifferential := by
  intro R _ g g' X Y d d' φ
  obtain ⟨E, hE⟩ := key d R d' (Hom.app φ _) (fun x hx => by rw [← app_map, hx, map_zero])
    (fun c x => app_map φ _ x)
  refine ⟨E ∘ₗ (TensorProduct.lid R d.V).symm.toLinearMap, fun T _ _ I h a v => ?_, fun D hD => ?_⟩
  · rw [← map_ev_tangentPoint d R, ← map_ev_tangentPoint d' R, app_map, ← hE]; rfl
  · ext v
    apply (TensorProduct.lid R _).symm.injective
    apply tangentPoint_injective d' R
    exact (hD _ _ _ _ v).symm.trans (hE (1 ⊗ₜ v)).symm
theorem lieBC_holds : LieAlgebraBaseChange := by
  intro R R' _ _ _ g X X' gA H d d'
  let β := AddEquiv.ofBijective _ (baseChangePoint_bijective H (Ex R' R'))
  have hβ : ∀ x, bc H _ (β.symm x) = x := β.apply_symm_apply
  have h0 : ∀ x, P.map X (Ex.fst R R' R') (bc H _ x) = 0 ↔ P.map X' (Ex.fst R' R' R') x = 0 := fun x => by
    rw [← baseChangePoint_map H _ (Ex.fst R R' R') (Ex.fst R' R' R') rfl]
    exact map_eq_zero_iff _ (baseChangePoint_bijective H R').1
  obtain ⟨E, hE⟩ := key d R' d' β.symm.toAddMonoidHom (fun x hx => (h0 _).1 (by erw [hβ]; exact hx))
    (fun c x => (baseChangePoint_bijective H _).1 (by
      rw [baseChangePoint_map H _ (Ex.map R (c • LinearMap.id)) _ rfl]; erw [hβ, hβ]))
  have hE' : ∀ z, bc H _ (tS d' R' (1 ⊗ₜ E z)) = tS d R' z := fun z => by rw [hE]; exact hβ _
  refine ⟨LinearEquiv.ofBijective E ⟨fun z w h => ?_, fun w => ?_⟩, fun T _ _ _ _ I h a v => ?_⟩
  · apply tangentPoint_injective d R'; rw [← hE', ← hE', h]
  · obtain ⟨z, hz⟩ := (exists_tS_eq_iff_map_fst_eq_zero d R' _).2 ((h0 _).2 ((exists_tS_eq_iff_map_fst_eq_zero d' R' _).1 ⟨1 ⊗ₜ w, rfl⟩))
    refine ⟨z, (TensorProduct.lid R' _).symm.injective (tangentPoint_injective d' R' ((baseChangePoint_bijective H _).1 ?_))⟩
    exact (hE' z).trans hz
  · rw [← map_ev_tangentPoint d R', ← map_ev_tangentPoint d' R', ← hE', ← baseChangePoint_map H _ (ev R R' h a) (ev R' R' h a) rfl]; rfl
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels.Lie
open UnitaryShimuraModels.AbS

variable {R : Type} [CommRing R] {g : ℕ} {X : AbS R g} {N : Type} [AddCommGroup N] [Module R N]
theorem Ex.lift_inr {S M T : Type} [CommRing S] [Algebra R S] [AddCommGroup M] [Module S M] [CommRing T]
    [Algebra R T] [Algebra S T] [IsScalarTower R S T] (φ : M →ₗ[S] T) (h : ∀ m m', φ m * φ m' = 0) (m : M) :
    Ex.lift R φ h (Ex.inr S m) = φ m := by simp
theorem Ex.map_inr {S M M' : Type} [CommRing S] [Algebra R S] [AddCommGroup M] [Module S M] [AddCommGroup M']
    [Module S M'] (φ : M →ₗ[S] M') (m : M) : Ex.map R φ (Ex.inr S m) = Ex.inr S (φ m) := by ext <;> simp
variable (X) in
structure Rep (u : X.P (Ex R N)) : Prop where
  zero : P.map X (Ex.fst R R N) u = 0
  inj : ∀ (T : Type) [CommRing T] [Algebra R T] (h h' : Ex R N →ₐ[R] T), P.map X h u = P.map X h' u → h = h'
  surj : ∀ (T : Type) [CommRing T] [Algebra R T] (I : Ideal T), I * I = ⊥ → ∀ x : X.P T,
    P.map X (Ideal.Quotient.mkₐ R I) x = 0 → ∃ h : Ex R N →ₐ[R] T, P.map X h u = x
variable {u : X.P (Ex R N)} (H : Rep X u)
include H
theorem Rep.zero_iff {T : Type} [CommRing T] [Algebra R T] (h : Ex R N →ₐ[R] T) :
    P.map X h u = 0 ↔ ∀ n, h (Ex.inr R n) = 0 := by
  have h0 : P.map X ((Algebra.ofId R T).comp (Ex.fst R R N)) u = 0 := by rw [← map_map, H.zero, map_zero]
  constructor
  · intro h1 n
    rw [H.inj T _ _ (h1.trans h0.symm)]; simp
  · intro h1
    rw [← h0]; congr 2
    exact Ex.hom_ext fun n => by simp [h1]
theorem Rep.add_univ : P.map X (Ex.map R (LinearMap.inl R N N)) u + P.map X (Ex.map R (LinearMap.inr R N N)) u =
    P.map X (Ex.map R (LinearMap.inl R N N + LinearMap.inr R N N)) u := by
  obtain ⟨h, hh⟩ := H.surj _ _ Ex.J_sq
    (P.map X (Ex.map R (LinearMap.inl R N N)) u + P.map X (Ex.map R (LinearMap.inr R N N)) u) (by
      rw [map_J_iff, map_add, map_map, map_map, (H.zero_iff _).2 (by simp), (H.zero_iff _).2 (by simp), add_zero])
  have e1 : (Ex.map R (LinearMap.fst R N N)).comp h = AlgHom.id R _ := by
    apply H.inj
    rw [← map_map, hh, map_add, map_map, map_map,
      (H.zero_iff ((Ex.map R (LinearMap.fst R N N)).comp (Ex.map R (LinearMap.inr R N N)))).2
        (fun n => by ext <;> simp), add_zero]
    congr 2
    exact Ex.hom_ext fun n => by ext <;> simp
  have e2 : (Ex.map R (LinearMap.snd R N N)).comp h = AlgHom.id R _ := by
    apply H.inj
    rw [← map_map, hh, map_add, map_map, map_map,
      (H.zero_iff ((Ex.map R (LinearMap.snd R N N)).comp (Ex.map R (LinearMap.inl R N N)))).2
        (fun n => by ext <;> simp), zero_add]
    congr 2
    exact Ex.hom_ext fun n => by ext <;> simp
  rw [← hh]; congr 2
  refine Ex.hom_ext fun n => ?_
  have a1 := DFunLike.congr_fun e1 (Ex.inr R n)
  have a2 := DFunLike.congr_fun e2 (Ex.inr R n)
  ext
  · simpa using congrArg Ex.a a1
  · simpa using congrArg Ex.m a1
  · simpa using congrArg Ex.m a2
omit H in
theorem sq0 {T : Type} [CommRing T] {I : Ideal T} (h : I * I = ⊥) (a b : I) : (a : T) * b = 0 := by
  rw [← Ideal.mem_bot, ← h]; exact Ideal.mul_mem_mul a.2 b.2
omit H in
def lf {T : Type} [CommRing T] [Algebra R T] {I : Ideal T} (h : I * I = ⊥) (φ : N →ₗ[R] I) : Ex R N →ₐ[R] T :=
  Ex.lift R (I.subtype.restrictScalars R ∘ₗ φ) fun _ _ => sq0 h _ _
omit H in
@[simp] theorem lf_apply_inr {T : Type} [CommRing T] [Algebra R T] {I : Ideal T} (h : I * I = ⊥) (φ : N →ₗ[R] I)
    (n : N) : lf h φ (Ex.inr R n) = φ n := Ex.lift_inr _ _ n
def Rep.σ {T : Type} [CommRing T] [Algebra R T] {I : Ideal T} (h : I * I = ⊥) : (N →ₗ[R] I) →+ X.P T :=
  AddMonoidHom.mk' (fun φ => P.map X (lf h φ) u) fun φ ψ => by
    have := congrArg (P.map X (lf h (φ.coprod ψ))) H.add_univ
    rw [map_add, map_map, map_map, map_map] at this
    have e : ∀ χ : N →ₗ[R] N × N, (lf h (φ.coprod ψ)).comp (Ex.map R χ) = lf h (φ.coprod ψ ∘ₗ χ) :=
      fun χ => Ex.hom_ext fun n => by simp [Ex.map_inr]
    rw [e, e, e, LinearMap.comp_add, LinearMap.coprod_inl, LinearMap.coprod_inr] at this
    exact this.symm
theorem Rep.σ_apply {T : Type} [CommRing T] [Algebra R T] {I : Ideal T} (h : I * I = ⊥) (φ : N →ₗ[R] I) :
    H.σ h φ = P.map X (lf h φ) u := rfl
def Rep.lie [Module.Finite R N] [Module.Projective R N] : X.Lie where
  V := Module.Dual R N
  τ T _ _ I h := (H.σ h).comp
    (TensorProduct.comm R _ _ ≪≫ₗ dualTensorHomEquiv R N I).toLinearMap.toAddMonoidHom
  inj T _ _ I h := by
    refine Function.Injective.comp (g := H.σ h) (fun φ ψ e => ?_)
      (TensorProduct.comm R _ _ ≪≫ₗ dualTensorHomEquiv R N I).injective
    ext n
    simpa using DFunLike.congr_fun (H.inj T _ _ e) (Ex.inr R n)
  range T _ _ I h x := by
    constructor
    · rintro ⟨z, rfl⟩
      change P.map X _ (H.σ h _) = 0
      rw [H.σ_apply, map_map, H.zero_iff]
      intro n
      simp [Ideal.Quotient.eq_zero_iff_mem]
    · intro hx
      obtain ⟨k, rfl⟩ := H.surj T I h x hx
      rw [map_map, H.zero_iff] at hx
      let φ : N →ₗ[R] I := LinearMap.codRestrict (I.restrictScalars R) (k.toLinearMap ∘ₗ Ex.inr R)
        fun n => Ideal.Quotient.eq_zero_iff_mem.1 (hx n)
      obtain ⟨z, hz⟩ := (TensorProduct.comm R _ _ ≪≫ₗ dualTensorHomEquiv R N I).surjective φ
      refine ⟨z, (congrArg (H.σ h) hz).trans ?_⟩
      rw [H.σ_apply]; congr 2
      exact Ex.hom_ext fun n => lf_apply_inr h φ n
  nat T T' _ _ _ _ w I I' h h' a a' v e := by
    change P.map X _ (H.σ h _) = H.σ h' _
    rw [H.σ_apply, H.σ_apply, map_map]; congr 2
    refine Ex.hom_ext fun n => ?_
    simp [dualTensorHomEquiv, e]
omit H
variable (X) in
def Univ (S Q : Type) [CommRing S] [Algebra R S] [AddCommGroup Q] [Module S Q] (x : X.P (Ex S Q)) : Prop :=
  P.map X (Ex.fst R S Q) x = 0 ∧ ∀ (M : Type) [AddCommGroup M] [Module S M] (y : X.P (Ex S M)),
    P.map X (Ex.fst R S M) y = 0 → ∃! φ : Q →ₗ[S] M, P.map X (Ex.map R φ) x = y
variable {S : Type} [CommRing S] [Algebra R S]
theorem Univ.equiv {Q Q' : Type} [AddCommGroup Q] [Module S Q] [AddCommGroup Q'] [Module S Q']
    {x : X.P (Ex S Q)} {x' : X.P (Ex S Q')} (h : Univ X S Q x) (h' : Univ X S Q' x') :
    Nonempty (Q ≃ₗ[S] Q') := by
  have A : ∀ {Q Q' : Type} [AddCommGroup Q] [Module S Q] [AddCommGroup Q'] [Module S Q']
      {x : X.P (Ex S Q)} {x' : X.P (Ex S Q')} (h : Univ X S Q x) (φ : Q →ₗ[S] Q') (ψ : Q' →ₗ[S] Q),
      P.map X (Ex.map R φ) x = x' → P.map X (Ex.map R ψ) x' = x → ψ ∘ₗ φ = LinearMap.id := by
    intro Q Q' _ _ _ _ x x' h φ ψ h1 h2
    refine (h.2 Q x h.1).unique ?_ ?_
    · rw [← h1, map_map] at h2
      refine Eq.trans ?_ h2; congr 2
      ext <;> simp
    · have : Ex.map R (LinearMap.id : Q →ₗ[S] Q) = AlgHom.id R _ := by ext <;> simp
      rw [this, map_id]
  obtain ⟨φ, h1, -⟩ := h.2 Q' x' h'.1
  obtain ⟨ψ, h2, -⟩ := h'.2 Q x h.1
  exact ⟨LinearEquiv.ofLinearMap φ ψ (A h' ψ φ h2 h1) (A h φ ψ h1 h2)⟩
def Ex.snd (S M : Type) [CommRing S] [AddCommGroup M] [Module S M] : Ex S M →ₗ[S] M where
  toFun := Ex.m
  map_add' _ _ := rfl
  map_smul' _ _ := by simp
@[simp] theorem Ex.snd_apply {S M : Type} [CommRing S] [AddCommGroup M] [Module S M] (x : Ex S M) :
    Ex.snd S M x = x.m := rfl
theorem Rep.univ (H : Rep X u) (S : Type) [CommRing S] [Algebra R S] : ∃ x, Univ X S (S ⊗[R] N) x := by
  let k : Ex R N →ₐ[R] Ex S (S ⊗[R] N) :=
    Ex.lift R ((Ex.inr S).restrictScalars R ∘ₗ TensorProduct.mk R S N 1) fun _ _ => Ex.inr_mul _ _
  have hk : ∀ n, k (Ex.inr R n) = Ex.inr S (1 ⊗ₜ n) := fun n => Ex.lift_inr _ _ n
  refine ⟨P.map X k u, ?_, fun M _ _ y hy => ?_⟩
  · rw [map_map, H.zero_iff]; intro n; simp [hk]
  obtain ⟨h, rfl⟩ := H.surj _ _ Ex.J_sq y ((map_J_iff y).2 hy)
  rw [map_map, H.zero_iff] at hy
  refine existsUnique_of_exists_of_unique
    ⟨Ex.snd S M ∘ₗ LinearMap.liftBaseChange S (h.toLinearMap ∘ₗ Ex.inr R), ?_⟩ fun φ ψ h1 h2 => ?_
  · rw [map_map]; congr 2
    refine Ex.hom_ext fun n => ?_
    ext
    · simpa [hk] using (hy n).symm
    · simp [hk]
  · rw [map_map] at h1 h2
    have e := H.inj _ _ _ (h1.trans h2.symm)
    refine LinearMap.ext fun z => ?_
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul s n =>
      have : φ (1 ⊗ₜ n) = ψ (1 ⊗ₜ n) := by
        simpa [hk] using congrArg Ex.m (DFunLike.congr_fun e (Ex.inr R n))
      rw [← mul_one s, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul, this]
end UnitaryShimuraModels.Lie
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels.Lie
open UnitaryShimuraModels.AbS

theorem ker_mul_self_eq_bot_of_closedImmersion {W Z Y : SmallScheme₄} (i : W ⟶ Z) (ι : Z ⟶ Y) [IsClosedImmersion ι] [QuasiCompact i]
    (h : (i ≫ ι).ker * (i ≫ ι).ker ≤ ι.ker) : i.ker * i.ker = ⊥ := by
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (fun U : Y.affineOpens => ⟨ι ⁻¹ᵁ U, U.2.preimage ι⟩) ?_ fun U => ?_
  · rw [← ι.preimage_iSup, iSup_affineOpens_eq_top, Scheme.Hom.preimage_top]
  · have hs := ι.app_surjective U U.2
    have h1 := h U
    rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ideal_mul, Pi.mul_apply,
      Scheme.IdealSheafData.ideal_map_of_isAffineHom, Scheme.Hom.ker_apply ι] at h1
    rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
    refine eq_bot_iff.2 (Ideal.mul_le.2 fun a ha b hb => ?_)
    obtain ⟨a, rfl⟩ := hs a
    obtain ⟨b, rfl⟩ := hs b
    have := h1 (Ideal.mul_mem_mul (I := Ideal.comap _ _) (J := Ideal.comap _ _) ha hb)
    rwa [RingHom.mem_ker, map_mul] at this
theorem mul_self_le_ker_of_isAffineHom {W Z Y : SmallScheme₄} (q : W ⟶ Z) (x : Z ⟶ Y) [IsAffineHom x] (hq : q.ker * q.ker = ⊥)
    (J : Y.IdealSheafData) (h : J ≤ (q ≫ x).ker) : J * J ≤ x.ker := by
  intro U
  have h1 := h U
  rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ideal_map_of_isAffineHom] at h1
  rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, Scheme.Hom.ker_apply]
  refine Ideal.mul_le.2 fun a ha b hb => ?_
  have h2 := congrArg (fun K => K.ideal ⟨x ⁻¹ᵁ U, U.2.preimage x⟩) hq
  rw [RingHom.mem_ker, map_mul]
  exact Ideal.mem_bot.1 (h2.le (Ideal.mul_mem_mul (Ideal.mem_comap.1 (h1 ha)) (Ideal.mem_comap.1 (h1 hb))))
theorem specMap_ker_mul_self_eq_bot_iff {T T' : Type} [CommRing T] [CommRing T'] (φ : T →+* T') :
    (spm φ).ker * (spm φ).ker = ⊥ ↔ RingHom.ker φ * RingHom.ker φ = ⊥ := by
  let e := (Scheme.ΓSpecIso (CommRingCat.of T)).commRingCatIsoToRingEquiv
  let e' := (Scheme.ΓSpecIso (CommRingCat.of T')).commRingCatIsoToRingEquiv
  have hn : ∀ a, e' ((spm φ).appTop.hom a) = φ (e a) := fun a =>
    congrArg (fun k => k.hom a) (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ))
  have hm : ∀ a, a ∈ (spm φ).ker.ideal ⟨⊤, isAffineOpen_top _⟩ ↔ e a ∈ RingHom.ker φ := fun a => by
    rw [Scheme.Hom.ker_apply, RingHom.mem_ker, RingHom.mem_ker, ← hn, map_eq_zero_iff _ e'.injective]; rfl
  constructor
  · intro h
    refine eq_bot_iff.2 (Ideal.mul_le.2 fun a ha b hb => ?_)
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    have h2 := congrArg (fun K => K.ideal ⟨⊤, isAffineOpen_top _⟩) h
    have := Ideal.mem_bot.1 (h2.le (Ideal.mul_mem_mul ((hm a).2 ha) ((hm b).2 hb)))
    rw [← map_mul]; erw [this]; simp
  · intro h
    refine eq_bot_iff.2 (Scheme.IdealSheafData.le_of_isAffine (Ideal.mul_le.2 fun a ha b hb => ?_))
    have := Ideal.mem_bot.1 (h.le (Ideal.mul_mem_mul ((hm a).1 ha) ((hm b).1 hb)))
    rw [← map_mul, map_eq_zero_iff _ e.injective] at this
    exact Ideal.mem_bot.2 this

variable {R : Type} [CommRing R] {g : ℕ} {X : AbS R g}
theorem ex_alg {B T : Type} [CommRing B] [Algebra R B] [CommRing T] [Algebra R T] (j : X.P B) (x : X.P T)
    (l : Sp T ⟶ Sp B) (hl : l ≫ j.1 = x.1) : ∃ h : B →ₐ[R] T, P.map X h j = x := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective l
  have h1 : Spec.map (CommRingCat.ofHom (algebraMap R B) ≫ φ) = spm (algebraMap R T) := by
    rw [Spec.map_comp, ← x.2, ← hl, Category.assoc, j.2]
  have h2 := Spec.map_injective h1
  exact ⟨⟨φ.hom, fun r => congrArg (fun k => k.hom r) h2⟩, Subtype.ext hl⟩
theorem inj_alg {B T : Type} [CommRing B] [Algebra R B] [CommRing T] [Algebra R T] (j : X.P B) [Mono j.1]
    (h h' : B →ₐ[R] T) (H : P.map X h j = P.map X h' j) : h = h' := by
  have h1 : spm h.toRingHom = spm h'.toRingHom := (cancel_mono j.1).1 (congrArg Subtype.val H)
  exact AlgHom.ext fun b => congrArg (fun k => k.hom b) (Spec.map_injective h1)
variable (X) in
def zs : Sp R ⟶ X.A := (0 : X.P R).1
theorem zero_val (T : Type) [CommRing T] [Algebra R T] : (0 : X.P T).1 = spm (algebraMap R T) ≫ zs X := by
  rw [← map_zero (P.map X (Algebra.ofId R T))]; rfl
variable (X) in
theorem ex_nbhd : ∃ (B : Type) (_ : CommRing B) (j : Sp B ⟶ X.A), IsClosedImmersion j ∧
    j.ker = (zs X).ker * (zs X).ker := by
  have := X.bundle.proper
  have : IsClosedImmersion (zs X ≫ X.f) := by
    have : zs X ≫ X.f = 𝟙 _ := (0 : X.P R).2.trans (Spec.map_id _)
    rw [this]; infer_instance
  have : IsClosedImmersion (zs X) := IsClosedImmersion.of_comp _ X.f
  let K := (zs X).ker * (zs X).ker
  have hK : K.subschemeι.ker ≤ (zs X).ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι]; exact fun U => Ideal.mul_le_left
  let i := IsClosedImmersion.lift _ _ hK
  have hi : i ≫ K.subschemeι = zs X := IsClosedImmersion.lift_fac _ _ _
  have : IsClosedImmersion (i ≫ K.subschemeι) := by rw [hi]; infer_instance
  have : IsClosedImmersion i := IsClosedImmersion.of_comp_isClosedImmersion i K.subschemeι
  have h2 := ker_mul_self_eq_bot_of_closedImmersion i K.subschemeι (by rw [hi, Scheme.IdealSheafData.ker_subschemeι])
  have : IsAffine K.subscheme := isAffine_of_isClosedImmersion_of_isNilpotent_ker i ⟨2, by rw [sq, h2]; rfl⟩
  refine ⟨Γ(K.subscheme, ⊤), inferInstance, K.subscheme.isoSpec.inv ≫ K.subschemeι, inferInstance, ?_⟩
  rw [Scheme.Hom.ker_comp_of_isIso, Scheme.IdealSheafData.ker_subschemeι]
variable (X) in
theorem ex_rep : ∃ (N : Type) (_ : AddCommGroup N) (_ : Module R N) (u : X.P (Ex R N)), Rep X u := by
  obtain ⟨B, _, j, _, hj⟩ := ex_nbhd X
  have := X.bundle.proper
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (j ≫ X.f)
  let : Algebra R B := φ.hom.toAlgebra
  let v : X.P B := ⟨j, hφ.symm⟩
  have : IsClosedImmersion v.1 := ‹_›
  have hs : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.P T), j.ker ≤ x.1.ker →
      ∃ h : B →ₐ[R] T, P.map X h v = x := fun T _ _ x hx =>
    ex_alg v x (IsClosedImmersion.lift j x.1 hx) (IsClosedImmersion.lift_fac _ _ _)
  obtain ⟨ε, hε⟩ := hs R 0 (by rw [hj]; exact fun U => Ideal.mul_le_left)
  have hε' : spm ε.toRingHom ≫ j = zs X := congrArg Subtype.val hε
  have h2 := (specMap_ker_mul_self_eq_bot_iff _).1 (ker_mul_self_eq_bot_of_closedImmersion (spm ε.toRingHom) j (by rw [hε', hj]))
  let N := (RingHom.ker ε.toRingHom).restrictScalars R
  let k : Ex R N →ₐ[R] B := Ex.lift R N.subtype fun a b => sq0 h2 a b
  have hk : ∀ x, k x = algebraMap R B x.a + x.m := fun _ => rfl
  have hεk : ε.comp k = Ex.fst R R N := Ex.hom_ext fun n => by
    rw [AlgHom.comp_apply, hk, Ex.inr_a, map_zero, zero_add]; exact n.2
  have hb : Function.Bijective k := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      have h3 : x.a = 0 := by rw [← Ex.fst_apply (R := R), ← hεk, AlgHom.comp_apply, hx, map_zero]
      rw [hk, h3, map_zero, zero_add] at hx
      exact Ex.ext h3 (Subtype.ext hx)
    · intro b
      refine ⟨⟨ε b, ⟨b - algebraMap R B (ε b), ?_⟩⟩, by rw [hk]; simp⟩
      change ε _ = 0
      simp
  let e := AlgEquiv.ofBijective k hb
  have he : k.comp e.symm.toAlgHom = AlgHom.id R B := AlgHom.ext e.apply_symm_apply
  have he' : e.symm.toAlgHom.comp k = AlgHom.id R _ := AlgHom.ext e.symm_apply_apply
  refine ⟨N, inferInstance, inferInstance, P.map X e.symm.toAlgHom v, ?_, fun T _ _ h h' H => ?_,
    fun T _ _ I hI x hx => ?_⟩
  · rw [← hεk, map_map, AlgHom.comp_assoc, he, AlgHom.comp_id, hε]
  · rw [map_map, map_map] at H
    rw [← h.comp_id, ← h'.comp_id, ← he', ← AlgHom.comp_assoc, ← AlgHom.comp_assoc, inj_alg v _ _ H]
  · have : IsAffineHom (x.1 ≫ X.f) := by rw [x.2]; infer_instance
    have : IsAffineHom x.1 := IsAffineHom.of_comp x.1 X.f
    obtain ⟨h, rfl⟩ := hs T x (by
      rw [hj]
      refine mul_self_le_ker_of_isAffineHom (spm (Ideal.Quotient.mk I)) x.1 ((specMap_ker_mul_self_eq_bot_iff _).2 (by rwa [Ideal.mk_ker])) _ ?_
      have h4 : spm (Ideal.Quotient.mk I) ≫ x.1 = _ := (congrArg Subtype.val hx).trans (zero_val _)
      rw [h4]
      exact Scheme.Hom.le_ker_comp _ _)
    exact ⟨h.comp k, by rw [map_map, AlgHom.comp_assoc, he, AlgHom.comp_id]⟩
end UnitaryShimuraModels.Lie
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels.Lie
open UnitaryShimuraModels.AbS
open KaehlerDifferential
variable {R : Type} [CommRing R] {g : ℕ} {X : AbS R g}
theorem chart_univ {C S : Type} [CommRing C] [Algebra R C] [CommRing S] [Algebra R S] [Algebra C S]
    [IsScalarTower R C S] (j : X.P C) [IsOpenImmersion j.1] (b : Module.Basis (Fin g) C Ω[C⁄R])
    (h0 : P.map X (IsScalarTower.toAlgHom R C S) j = 0) : ∃ x, Univ X S (Fin g → S) x := by
  let k : C →ₐ[R] Ex S (Fin g → S) :=
    { toFun c := ⟨algebraMap C S c, fun i => algebraMap C S (b.repr (D R C c) i)⟩
      map_one' := by ext <;> simp
      map_zero' := by ext <;> simp
      map_mul' x y := by ext <;> simp [Algebra.smul_def]
      map_add' x y := by ext <;> simp
      commutes' r := by ext <;> simp [← IsScalarTower.algebraMap_apply] }
  have hka : ∀ c, (k c).a = algebraMap C S c := fun _ => rfl
  have hkm : ∀ c, (k c).m = fun i => algebraMap C S (b.repr (D R C c) i) := fun _ => rfl
  refine ⟨P.map X k j, by rw [map_map]; exact h0, fun M _ _ y hy => ?_⟩
  have hy' : spm (Ex.fst R S M).toRingHom ≫ y.1 = spm (algebraMap C S) ≫ j.1 :=
    congrArg Subtype.val (hy.trans h0.symm)
  have hr : Set.range y.1 ⊆ Set.range j.1 := by
    rintro _ ⟨p, rfl⟩
    have hs := (PrimeSpectrum.isHomeomorph_comap (Ex.fst R S M).toRingHom
      (fun s => ⟨1, one_pos, ⟨s, 0⟩, by simp⟩) (fun z hz => ⟨2, by
        rw [sq]; exact sq0 Ex.J_sq ⟨z, hz⟩ ⟨z, hz⟩⟩)).surjective
    obtain ⟨q, rfl⟩ := hs p
    exact ⟨spm (algebraMap C S) q, (congrArg (fun k => k q) hy').symm⟩
  obtain ⟨h, rfl⟩ := ex_alg j y (IsOpenImmersion.lift j.1 y.1 hr) (IsOpenImmersion.lift_fac _ _ _)
  rw [map_map] at hy
  have ha : ∀ c, (h c).a = algebraMap C S c := DFunLike.congr_fun (inj_alg j _ _ (hy.trans h0.symm))
  have : IsScalarTower R C (Ex S M) := IsScalarTower.of_algebraMap_eq fun r => by
    ext <;> simp [← IsScalarTower.algebraMap_apply]
  let δ : Derivation R C (Ex S M) :=
    Derivation.mk' (h.toLinearMap - (IsScalarTower.toAlgHom R C (Ex S M)).toLinearMap) fun x y => by
      ext <;> simp [ha, sub_eq_add_neg]
  have hδ : ∀ c, (δ c).m = (h c).m := fun c => by simp [δ, sub_eq_add_neg]
  refine existsUnique_of_exists_of_unique
    ⟨(Pi.basisFun S (Fin g)).constr S fun i => (δ.liftKaehlerDifferential (b i)).m, ?_⟩ fun φ ψ h1 h2 => ?_
  · rw [map_map]; congr 2
    refine AlgHom.ext fun c => ?_
    ext
    · simp [hka, ha]
    · rw [← hδ, ← δ.liftKaehlerDifferential_comp_D, ← b.sum_repr (D R C c), map_sum, ← Ex.snd_apply (x := ∑ _, _),
        map_sum]
      simp [hkm]
  · rw [map_map] at h1 h2
    have e := inj_alg j _ _ (h1.trans h2.symm)
    have key : ∀ w ∈ Submodule.span C (Set.range (D R C)),
        φ (fun i => algebraMap C S (b.repr w i)) = ψ (fun i => algebraMap C S (b.repr w i)) := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨c, rfl⟩ := hw
        simpa [hkm] using congrArg Ex.m (DFunLike.congr_fun e c)
      | zero => simp [← Pi.zero_def]
      | add x y _ _ hx hy => simp [← Pi.add_def, hx, hy]
      | smul c x _ hx =>
        have : (fun i => algebraMap C S (b.repr (c • x) i)) =
          algebraMap C S c • fun i => algebraMap C S (b.repr x i) := by ext; simp
        rw [this, map_smul, map_smul, hx]
    refine (Pi.basisFun S (Fin g)).ext fun i => ?_
    have := key (b i) (by rw [span_range_derivation]; trivial)
    have h3 : (fun l => algebraMap C S (b.repr (b i) l)) = Pi.basisFun S (Fin g) i := by
      ext l; by_cases h : i = l <;> simp [h, eq_comm]
    rwa [h3] at this

variable (X) in
theorem ex_chart (x : X.A) : ∃ (C : Type) (_ : CommRing C) (_ : Algebra R C) (j : X.P C),
    IsOpenImmersion j.1 ∧ x ∈ Set.range j.1 ∧ Nonempty (Module.Basis (Fin g) C Ω[C⁄R]) := by
  have := X.bundle.smooth
  have := RelativeGroupLaw.smoothOfRelativeDimension_of_forall_topologicalKrullDim_eq X.L g X.dim
  obtain ⟨C₀, j₀, _, p, rfl⟩ : ∃ (C₀ : CommRingCat.{0}) (j₀ : Spec C₀ ⟶ X.A) (_ : IsOpenImmersion j₀)
      (p : Spec C₀), j₀ p = x := by
    obtain ⟨p, hp⟩ := X.A.affineOpenCover.covers x
    exact ⟨_, X.A.affineOpenCover.f _, inferInstance, p, hp⟩
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (j₀ ≫ X.f)
  have h1 : SmoothOfRelativeDimension (0 + g) (j₀ ≫ X.f) := inferInstance
  rw [zero_add, ← hφ] at h1
  obtain ⟨s, hs, H⟩ := (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension g)).1 h1
  obtain ⟨t, ht, htp⟩ : ∃ t ∈ s, t ∉ p.asIdeal := by
    by_contra! hc
    exact p.2.ne_top (top_le_iff.1 (hs ▸ Ideal.span_le.2 hc))
  let : Algebra R (Localization.Away t) := ((algebraMap C₀ (Localization.Away t)).comp φ.hom).toAlgebra
  have : Algebra.IsStandardSmoothOfRelativeDimension g R (Localization.Away t) := H t ht
  obtain ⟨q, hq⟩ : p ∈ Set.range (PrimeSpectrum.comap (algebraMap C₀ (Localization.Away t))) := by
    rw [PrimeSpectrum.localization_away_comap_range _ t]; exact htp
  have : Nontrivial (Localization.Away t) := PrimeSpectrum.nonempty_iff_nontrivial.1 ⟨q⟩
  have : Algebra.IsStandardSmooth R (Localization.Away t) :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth g
  refine ⟨Localization.Away t, inferInstance, inferInstance,
    ⟨spm (algebraMap C₀ (Localization.Away t)) ≫ j₀, ?_⟩, ?_, ⟨q, congrArg j₀ hq⟩, ?_⟩
  · rw [Category.assoc, ← hφ, ← Spec.map_comp]; rfl
  · have : IsOpenImmersion (spm (algebraMap C₀ (Localization.Away t))) :=
      Scheme.isOpenImmersion_SpecMap_localizationAway t
    dsimp only; infer_instance
  · exact ⟨Module.finBasisOfFinrankEq _ _ (Module.finrank_eq_of_rank_eq
      (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential g))⟩

variable {N : Type} [AddCommGroup N] [Module R N] {u : X.P (Ex R N)}
theorem Rep.loc (H : Rep X u) (p : PrimeSpectrum R) : ∃ r ∉ p.asIdeal, ∀ (S : Type) [CommRing S] [Algebra R S],
    IsUnit (algebraMap R S r) → Nonempty (S ⊗[R] N ≃ₗ[S] (Fin g → S)) := by
  obtain ⟨C, _, _, j, _, hj, ⟨b⟩⟩ := ex_chart X (zs X p)
  have ho : IsOpen ((zs X) ⁻¹' Set.range j.1) :=
    j.1.isOpenEmbedding.isOpen_range.preimage (zs X).continuous
  obtain ⟨_, ⟨r, rfl⟩, hp, hr⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hj ho
  refine ⟨r, hp, fun S _ _ hS => ?_⟩
  have hr' : Set.range (0 : X.P S).1 ⊆ Set.range j.1 := by
    rintro _ ⟨q, rfl⟩
    rw [zero_val]
    exact hr (a := PrimeSpectrum.comap (algebraMap R S) q) fun h => q.2.ne_top (Ideal.eq_top_of_isUnit_mem _ h hS)
  obtain ⟨e, he⟩ := ex_alg j 0 (IsOpenImmersion.lift j.1 _ hr') (IsOpenImmersion.lift_fac _ _ _)
  let : Algebra C S := e.toRingHom.toAlgebra
  have : IsScalarTower R C S := IsScalarTower.of_algebraMap_eq fun r => (e.commutes r).symm
  obtain ⟨x, hx⟩ := H.univ S
  obtain ⟨x', hx'⟩ := chart_univ j b he
  exact hx.equiv hx'
end UnitaryShimuraModels.Lie
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels.Lie
open UnitaryShimuraModels.AbS

variable {R : Type} [CommRing R] {g : ℕ} {X : AbS R g}
variable {N : Type} [AddCommGroup N] [Module R N] {u : X.P (Ex R N)}
theorem Rep.fp (H : Rep X u) : Module.FinitePresentation R N ∧ Module.Flat R N := by
  let s : Set R := {r | Nonempty (Localization.Away r ⊗[R] N ≃ₗ[Localization.Away r]
    (Fin g → Localization.Away r))}
  have hs : Ideal.span s = ⊤ := by
    by_contra hc
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hc
    obtain ⟨r, hr, h⟩ := H.loc ⟨m, hm.isPrime⟩
    exact hr (hle (Ideal.subset_span (h _ (IsLocalization.Away.algebraMap_isUnit r))))
  constructor
  · exact Module.FinitePresentation.of_localizationSpan' s hs (Rₚ := fun r => Localization.Away r.1)
      (fun r => TensorProduct.mk R (Localization.Away r.1) N 1) fun r =>
        Module.FinitePresentation.of_equiv r.2.some.symm
  · refine Module.flat_of_isLocalized_span R N s hs (fun r => Localization.Away r.1 ⊗[R] N)
      (fun r => TensorProduct.mk R (Localization.Away r.1) N 1) fun r => ?_
    have : Module.Flat (Localization.Away r.1) (Localization.Away r.1 ⊗[R] N) :=
      Module.Flat.of_linearEquiv r.2.some
    exact Module.Flat.trans R (Localization.Away r.1) _
theorem nonempty_dual_baseChange_equiv [Module.Finite R N] [Module.Projective R N] (S : Type) [CommRing S] [Algebra R S] :
    Nonempty (S ⊗[R] Module.Dual R N ≃ₗ[S] Module.Dual S (S ⊗[R] N)) := by
  let a : S ⊗[R] Module.Dual R N →ₗ[S] (N →ₗ[R] S) :=
    LinearMap.liftBaseChange S (LinearMap.llcomp R N R S (Algebra.linearMap R S))
  have : ∀ z, a z = (TensorProduct.comm R _ _ ≪≫ₗ dualTensorHomEquiv R N S) z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul s f => ext n; simp [a, dualTensorHomEquiv, Algebra.smul_def, mul_comm]
  have hb : Function.Bijective a := by
    rw [funext this]; exact LinearEquiv.bijective _
  exact ⟨LinearEquiv.ofBijective a hb ≪≫ₗ LinearMap.liftBaseChangeEquiv S⟩
theorem lie_unique (d d' : X.Lie) : Nonempty (d.V ≃ₗ[R] d'.V) := by
  have hid : ∀ {T : SmallScheme₄} (t : T ⟶ Sp R) (x : X.Pt t), Hom.app (Hom.id X) t x = x :=
    fun t x => Subtype.ext (Category.comp_id _)
  have A : ∀ (d d' : X.Lie) D D', Lie.IsDifferentialOf d d' (Hom.id X) D → Lie.IsDifferentialOf d' d (Hom.id X) D' →
      D' ∘ₗ D = LinearMap.id := fun d d' D D' h h' =>
    (lieD_holds R g g X X d d (Hom.id X)).unique
      (fun T _ _ I hI a v => by rw [LinearMap.comp_apply, ← h', ← h]; simp only [hid])
      fun T _ _ I hI a v => hid _ _
  obtain ⟨D, h, -⟩ := lieD_holds R g g X X d d' (Hom.id X)
  obtain ⟨D', h', -⟩ := lieD_holds R g g X X d' d (Hom.id X)
  exact ⟨LinearEquiv.ofLinearMap D D' (A _ _ _ _ h' h) (A _ _ _ _ h h')⟩
end UnitaryShimuraModels.Lie
namespace UnitaryShimuraModels
open UnitaryShimuraModels.AbS UnitaryShimuraModels.Lie
theorem lieEx_holds : LieEx := by
  intro R _ g X
  obtain ⟨N, _, _, u, H⟩ := ex_rep X
  obtain ⟨_, _⟩ := H.fp
  have : Module.Projective R N := Module.Flat.projective_of_finitePresentation
  refine ⟨⟨H.lie⟩, fun d p => ?_⟩
  obtain ⟨e⟩ := lie_unique d H.lie
  obtain ⟨r, hr, h⟩ := H.loc p
  obtain ⟨e1⟩ := h (Localization.AtPrime p.asIdeal)
    (IsLocalization.map_units (M := p.asIdeal.primeCompl) _ ⟨r, hr⟩)
  obtain ⟨e2⟩ := nonempty_dual_baseChange_equiv (R := R) (N := N) (Localization.AtPrime p.asIdeal)
  rw [Module.rankAtStalk_eq_of_equiv e, Module.rankAtStalk_eq_finrank_tensorProduct]
  refine e2.finrank_eq.trans (e1.dualMap.finrank_eq.symm.trans ?_)
  rw [Module.finrank_linearMap_self]; simp
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped MonoidalCategory
open AlgebraicGeometry.Polarisation
noncomputable section
namespace UnitaryShimuraModels.Cl
open AbS
instance picSetoid (A : SmallScheme₄) : Setoid {M : A.Modules // Inv M} where
  r M N := Nonempty (M.1 ≅ N.1)
  iseqv := ⟨fun _ => ⟨Iso.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ => ⟨e ≪≫ e'⟩⟩
def Pic (A : SmallScheme₄) : Type 1 := Quotient (picSetoid A)
def cl {A : SmallScheme₄} (M : A.Modules) (h : Inv M) : Pic A := Quotient.mk _ ⟨M, h⟩
variable {A B C : SmallScheme₄}
theorem cl_eq {M N : A.Modules} {h : Inv M} {h' : Inv N} : cl M h = cl N h' ↔ Nonempty (M ≅ N) :=
  Quotient.eq (r := picSetoid A)
theorem cl_ind {p : Pic A → Prop} (h : ∀ M hM, p (cl M hM)) (c : Pic A) : p c :=
  Quotient.ind (fun M => h M.1 M.2) c
theorem inv_unit (A : SmallScheme₄) : Inv (𝟙_ A.Modules) := Scheme.Modules.isInvertible_unit A
theorem inv_tensor {M N : A.Modules} (h : Inv M) (h' : Inv N) : Inv (M ⊗ N) := h.tensor_monoidalV2 h'
theorem inv_dual {M : A.Modules} (h : Inv M) : Inv (Scheme.Modules.dual M) := h.dual_monoidalV2.1
theorem invertible_pullback (m : A ⟶ B) {M : B.Modules} (h : Inv M) : Inv (pb m M) := h.pullback m
theorem invertible_tensorPower {M : A.Modules} (h : Inv M) : ∀ n, Inv (tp M n)
  | 0 => inv_unit A
  | n + 1 => inv_tensor (invertible_tensorPower h n) h
instance : Add (Pic A) := ⟨Quotient.map₂ (fun M N => ⟨M.1 ⊗ N.1, inv_tensor M.2 N.2⟩)
    fun _ _ ⟨e⟩ _ _ ⟨e'⟩ => ⟨MonoidalCategory.tensorIso e e'⟩⟩
instance : Zero (Pic A) := ⟨cl _ (inv_unit A)⟩
theorem cl_tensor {M N : A.Modules} (h : Inv M) (h' : Inv N) (h'' : Inv (M ⊗ N)) :
    cl (M ⊗ N) h'' = cl M h + cl N h' := rfl
theorem cl_unit (h : Inv (𝟙_ A.Modules)) : cl (𝟙_ A.Modules) h = 0 := rfl
theorem cl_eq_zero {M : A.Modules} {h : Inv M} : cl M h = 0 ↔ Nonempty (M ≅ 𝟙_ A.Modules) :=
  cl_eq (h' := inv_unit A)
theorem exists_neg (c : Pic A) : ∃ d, d + c = 0 := by
  induction c using cl_ind with
  | h M hM => exact ⟨cl _ (inv_dual hM), (cl_eq_zero (h := inv_tensor (inv_dual hM) hM)).2
      (hM.dual_monoidalV2.2.map fun e => β_ _ _ ≪≫ e)⟩
instance : Neg (Pic A) := ⟨fun c => (exists_neg c).choose⟩
instance : AddCommGroup (Pic A) where
  add_assoc a b c := Quotient.inductionOn₃ a b c fun _ _ _ => Quotient.sound ⟨α_ _ _ _⟩
  zero_add a := Quotient.inductionOn a fun _ => Quotient.sound ⟨λ_ _⟩
  add_zero a := Quotient.inductionOn a fun _ => Quotient.sound ⟨ρ_ _⟩
  add_comm a b := Quotient.inductionOn₂ a b fun _ _ => Quotient.sound ⟨β_ _ _⟩
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel c := (exists_neg c).choose_spec
theorem cl_dual {M : A.Modules} (h : Inv M) (h' : Inv (Scheme.Modules.dual M)) :
    cl (Scheme.Modules.dual M) h' = - cl M h :=
  eq_neg_of_add_eq_zero_right ((cl_eq_zero (h := inv_tensor h h')).2 h.dual_monoidalV2.2)
theorem cl_tensorPower {M : A.Modules} (h : Inv M) : ∀ (n : ℕ) (h' : Inv (tp M n)), cl (tp M n) h' = n • cl M h
  | 0, _ => (zero_nsmul _).symm
  | n + 1, _ => by rw [succ_nsmul, ← cl_tensorPower h n (invertible_tensorPower h n)]; rfl
def pbc (m : A ⟶ B) : Pic B →+ Pic A :=
  AddMonoidHom.mk' (Quotient.map (fun M => ⟨pb m M.1, invertible_pullback m M.2⟩)
    fun _ _ ⟨e⟩ => ⟨(Scheme.Modules.pullback m).mapIso e⟩) fun a b =>
    Quotient.inductionOn₂ a b fun M N =>
      (cl_eq (h := invertible_pullback m (inv_tensor M.2 N.2)) (h' := inv_tensor (invertible_pullback m M.2) (invertible_pullback m N.2))).2
        ⟨Scheme.Modules.pullbackTensorObjIso m M.1 N.1⟩
theorem cl_pullback₂ (m : A ⟶ B) {M : B.Modules} (h : Inv M) (h' : Inv (pb m M)) :
    cl (pb m M) h' = pbc m (cl M h) := rfl
theorem picPullback_comp (m : A ⟶ B) (m' : B ⟶ C) (c : Pic C) : pbc m (pbc m' c) = pbc (m ≫ m') c :=
  Quotient.inductionOn c fun M => Quotient.sound ⟨(Scheme.Modules.pullbackComp m m').app M.1⟩
theorem picPullback_id (c : Pic A) : pbc (𝟙 A) c = c :=
  Quotient.inductionOn c fun M => Quotient.sound ⟨(Scheme.Modules.pullbackId A).app M.1⟩

variable {S S' : Type} [CommRing S] [CommRing S']
theorem locIso_of_iso (g : A ⟶ Sp S) {M N : A.Modules} (h : Nonempty (M ≅ N)) : LocIsoOnBase g M N :=
  fun _ => ⟨⊤, trivial, h.map fun e => (Scheme.Modules.pullback _).mapIso e⟩
def LocEq (g : A ⟶ Sp S) (c d : Pic A) : Prop :=
  ∀ M hM N hN, cl M hM = c → cl N hN = d → LocIsoOnBase g M N
theorem locEq_cl (g : A ⟶ Sp S) {M N : A.Modules} (hM : Inv M) (hN : Inv N) :
    LocEq g (cl M hM) (cl N hN) ↔ LocIsoOnBase g M N :=
  ⟨fun h => h M hM N hN rfl rfl, fun h _ _ _ _ e e' =>
    have E := LocIsoOnBase.equivalence g
    E.trans (locIso_of_iso g (cl_eq.1 e)) (E.trans h (locIso_of_iso g (cl_eq.1 e'.symm)))⟩
theorem LocEq.add {g : A ⟶ Sp S} {a b c d : Pic A} (h : LocEq g a b) (h' : LocEq g c d) :
    LocEq g (a + c) (b + d) := by
  induction a using cl_ind; induction b using cl_ind; induction c using cl_ind; induction d using cl_ind
  rw [locEq_cl] at h h'
  exact (locEq_cl g (inv_tensor ‹_› ‹_›) (inv_tensor ‹_› ‹_›)).2 (h.tensor h')
theorem LocEq.refl (g : A ⟶ Sp S) (a : Pic A) : LocEq g a a := by
  induction a using cl_ind
  exact (locEq_cl g _ _).2 (locIso_of_iso g ⟨Iso.refl _⟩)
theorem LocEq.symm {g : A ⟶ Sp S} {a b : Pic A} (h : LocEq g a b) : LocEq g b a :=
  fun M hM N hN e e' => (LocIsoOnBase.equivalence g).symm (h N hN M hM e' e)
def Loc (g : A ⟶ Sp S) : AddSubgroup (Pic A) where
  carrier := {c | LocEq g c 0}
  zero_mem' := LocEq.refl g 0
  add_mem' h h' := by simpa using LocEq.add h h'
  neg_mem' {a} h := by simpa using (LocEq.add h (LocEq.refl g (-a))).symm
theorem locIso_iff (g : A ⟶ Sp S) {M N : A.Modules} (hM : Inv M) (hN : Inv N) :
    LocIsoOnBase g M N ↔ cl M hM - cl N hN ∈ Loc g := by
  rw [← locEq_cl g hM hN]
  exact ⟨fun h => show LocEq _ _ _ by simpa [sub_eq_add_neg] using h.add (LocEq.refl g (-cl N hN)),
    fun h => by simpa using LocEq.add h (LocEq.refl g (cl N hN))⟩
theorem locIso_unit_iff (g : A ⟶ Sp S) {M : A.Modules} (hM : Inv M) :
    LocIsoOnBase g M (𝟙_ A.Modules) ↔ cl M hM ∈ Loc g := by
  rw [locIso_iff g hM (inv_unit A), cl_unit, sub_zero]
theorem picPullback_mem_loc_of_mem_loc {g : A ⟶ Sp S} (g' : B ⟶ Sp S') (m : B ⟶ A) (φ : Sp S' ⟶ Sp S)
    (w : m ≫ g = g' ≫ φ) {c : Pic A} (h : c ∈ Loc g) : pbc m c ∈ Loc g' := by
  induction c using cl_ind with
  | h M hM =>
  have := (locIso_iff g' (invertible_pullback m hM) (invertible_pullback m (inv_unit A))).1
    (LocIsoOnBase.pullback_of_comp_eq g' m φ w ((locIso_unit_iff g hM).2 h))
  rwa [cl_pullback₂ m hM, cl_pullback₂ m (inv_unit A), cl_unit, map_zero, sub_zero] at this
theorem picPullback_from_base_mem_loc (g : A ⟶ Sp S) (c : Pic (Sp S)) : pbc g c ∈ Loc g := by
  induction c using cl_ind with
  | h M hM =>
  have := (locIso_unit_iff g (inv_tensor (inv_unit A) (invertible_pullback g hM))).1
    (locIsoOnBase_tensor_pullback_of_isInvertible g (𝟙_ A.Modules) M hM)
  rwa [cl_tensor (inv_unit A) (invertible_pullback g hM), cl_unit, zero_add] at this
theorem eq_of_mem_loc {g : A ⟶ Sp S} (hA : AbelianSchemePropertyBundle S g) (e : Sp S ⟶ A)
    (he : e ≫ g = 𝟙 _) {c : Pic A} (h : c ∈ Loc g) : c = pbc g (pbc e c) := by
  have h1 : c - pbc g (pbc e c) ∈ Loc g := sub_mem h (picPullback_from_base_mem_loc g _)
  have h2 : pbc e (c - pbc g (pbc e c)) = 0 := by rw [map_sub, picPullback_comp e g, he, picPullback_id, sub_self]
  rw [← sub_eq_zero]
  generalize c - pbc g (pbc e c) = d at h1 h2
  induction d using cl_ind with
  | h M hM =>
  have := hA.proper
  obtain ⟨α⟩ := cl_eq_zero.1 h2
  exact cl_eq_zero.2 (nonempty_iso_of_locIsoOnBase_of_pullback_iso_unit_of_forall_bijective g
    (fun T' _ _ => hA.bijective_algebraMap_sections_pullback T') e he M _ hM (inv_unit A)
    ((locIso_unit_iff g hM).2 h1) α (Scheme.Modules.pullbackUnitIso e))
theorem mem_loc_iff {g : A ⟶ Sp S} (hA : AbelianSchemePropertyBundle S g) (e : Sp S ⟶ A)
    (he : e ≫ g = 𝟙 _) {c : Pic A} (hc : pbc e c = 0) : c ∈ Loc g ↔ c = 0 :=
  ⟨fun h => by rw [eq_of_mem_loc hA e he h, hc, map_zero], fun h => h ▸ zero_mem _⟩
theorem eq_zero_of_local [IsLocalRing S] (c : Pic (Sp S)) : c = 0 := by
  induction c using cl_ind with
  | h M hM =>
  obtain ⟨U, hU, ⟨e⟩⟩ := hM.exists_trivialization (IsLocalRing.closedPoint S)
  obtain rfl : U = ⊤ := (IsLocalRing.closed_point_mem_iff (R := S)).1 hU
  have h : pbc (⊤ : (Sp S).Opens).ι (cl M hM) = 0 := cl_eq_zero.2 ⟨e⟩
  have := congrArg (pbc (Sp S).topIso.inv) h
  rwa [picPullback_comp, map_zero, ← Scheme.topIso_hom, Iso.inv_hom_id, picPullback_id] at this
end UnitaryShimuraModels.Cl
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped MonoidalCategory
open AlgebraicGeometry.Polarisation
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace UnitaryShimuraModels.Cl
open AbS
variable {R : Type} [CommRing R] {g g' : ℕ} {X : AbS R g} {Y : AbS R g'} {T T' : SmallScheme₄}
  {t : T ⟶ Sp R} {t' : T' ⟶ Sp R}
def e0 (X : AbS R g) : Sp R ⟶ X.A := (0 : X.Pt (𝟙 _)).1
theorem e0_f (X : AbS R g) : e0 X ≫ X.f = 𝟙 _ := (0 : X.Pt (𝟙 _)).2
theorem zero_val (X : AbS R g) (t : T ⟶ Sp R) : (0 : X.Pt t).1 = t ≫ e0 X :=
  (congrArg Subtype.val (map_zero (Pt.res X t (Category.comp_id t)))).symm
theorem sub_mem_iff {G : Type*} [AddCommGroup G] {H : AddSubgroup G} {a b : G} (h : b ∈ H) :
    a - b ∈ H ↔ a ∈ H := ⟨fun k => by simpa using add_mem k h, fun k => sub_mem k h⟩
open scoped MonObj in
theorem cube (c : Pic X.A) (x y z : X.Pt t) :
    pbc (x + y + z).1 c + (pbc x.1 c + (pbc y.1 c + pbc z.1 c)) =
      pbc (x + y).1 c + (pbc (x + z).1 c + (pbc (y + z).1 c + pbc (0 : X.Pt t).1 c)) := by
  induction c using cl_ind with
  | h M hM =>
  let _ := X.L.grpObjOverMk
  have h := nonempty_pullback_mul_mul_tensor_iso_tensor_pullback_one_of_commRing X.f X.L X.comm X.bundle M hM
    (Y := Over.mk t) (schemeHomOverToOverHom x) (schemeHomOverToOverHom y) (schemeHomOverToOverHom z)
  have k : ∀ a b : X.Pt t, schemeHomOverToOverHom a * schemeHomOverToOverHom b =
      schemeHomOverToOverHom (a + b) := fun a b => overHomToSchemeHomOver_injective (by
    rw [X.L.overHomToSchemeHomOver_mul]; simp only [overHomToSchemeHomOver_schemeHomOverToOverHom]; rfl)
  simp only [k] at h
  rw [zero_val, ← picPullback_comp]
  exact (cl_eq (h := inv_tensor (invertible_pullback _ hM) (inv_tensor (invertible_pullback _ hM) (inv_tensor (invertible_pullback _ hM) (invertible_pullback _ hM))))
    (h' := inv_tensor (invertible_pullback _ hM) (inv_tensor (invertible_pullback _ hM) (inv_tensor (invertible_pullback _ hM)
      (invertible_pullback _ (invertible_pullback _ hM)))))).2 h
def bil (c : Pic X.A) (x y : X.Pt t) : Pic T :=
  pbc (x + y).1 c - pbc x.1 c - pbc y.1 c + pbc (0 : X.Pt t).1 c
theorem bil_comm (c : Pic X.A) (x y : X.Pt t) : bil c x y = bil c y x := by
  unfold bil; rw [add_comm x y]; abel
theorem bil_add_right (c : Pic X.A) (x y z : X.Pt t) : bil c x (y + z) = bil c x y + bil c x z := by
  have := cube c x y z
  unfold bil; rw [← add_assoc x y z, eq_sub_of_add_eq this]; abel
theorem bil_add_left (c : Pic X.A) (x y z : X.Pt t) : bil c (x + y) z = bil c x z + bil c y z := by
  rw [bil_comm, bil_add_right, bil_comm c z, bil_comm c z]
def pairingAddHom (X : AbS R g) (t : T ⟶ Sp R) : Pic X.A →+ X.Pt t →+ X.Pt t →+ Pic T :=
  AddMonoidHom.mk' (fun c => AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (bil c x) (bil_add_right c x))
    fun x y => AddMonoidHom.ext (bil_add_left c x y)) fun c d => by
      ext x y; simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, bil, map_add]; abel
theorem pairingAddHom_apply (c : Pic X.A) (x y : X.Pt t) : pairingAddHom X t c x y = bil c x y := rfl
@[simp] theorem bil_zero_right (c : Pic X.A) (x : X.Pt t) : bil c x 0 = 0 := map_zero (pairingAddHom X t c x)
@[simp] theorem bil_zero_left (c : Pic X.A) (x : X.Pt t) : bil c 0 x = 0 := by rw [bil_comm, bil_zero_right]
theorem bil_add (c d : Pic X.A) (x y : X.Pt t) : bil (c + d) x y = bil c x y + bil d x y := by
  simp [← pairingAddHom_apply]
theorem bil_sub (c d : Pic X.A) (x y : X.Pt t) : bil (c - d) x y = bil c x y - bil d x y := by
  simp [← pairingAddHom_apply]
theorem bil_nsmul (n : ℕ) (c : Pic X.A) (x y : X.Pt t) : bil (n • c) x y = n • bil c x y := by
  simp [← pairingAddHom_apply]
theorem bil_nsmul_left (n : ℕ) (c : Pic X.A) (x y : X.Pt t) : bil c (n • x) y = n • bil c x y := by
  simp [← pairingAddHom_apply]
theorem bil_nsmul_right (n : ℕ) (c : Pic X.A) (x y : X.Pt t) : bil c x (n • y) = n • bil c x y := by
  simp [← pairingAddHom_apply]
theorem picPullback_bil_eq_bil_res (ψ : T' ⟶ T) (h : ψ ≫ t = t') (c : Pic X.A) (x y : X.Pt t) :
    pbc ψ (bil c x y) = bil c (Pt.res X ψ h x) (Pt.res X ψ h y) := by
  unfold bil
  rw [← map_add, ← map_zero (Pt.res X ψ h)]
  simp only [map_add (pbc ψ), map_sub, picPullback_comp, Pt.res_val]
theorem bil_picPullback_eq_bil_app (φ : Hom X Y) (c : Pic Y.A) (x y : X.Pt t) :
    bil (pbc (Hom.m φ) c) x y = bil c (Hom.app φ t x) (Hom.app φ t y) := by
  unfold bil
  rw [← map_add, ← map_zero (Hom.app φ t)]
  simp only [picPullback_comp, Hom.app_val]
theorem bil_base (d : Pic (Sp R)) (x y : X.Pt t) : bil (pbc X.f d) x y = 0 := by
  unfold bil
  simp only [picPullback_comp]
  rw [(x + y).2, x.2, y.2, (0 : X.Pt t).2]; abel
theorem bil_of_mem_loc {c : Pic X.A} (h : c ∈ Loc X.f) (x y : X.Pt t) : bil c x y = 0 := by
  rw [eq_of_mem_loc X.bundle (e0 X) (e0_f X) h, bil_base]
def p1 (X : AbS R g) : X.Pt (pullback.fst X.f X.f ≫ X.f) := ⟨pullback.fst _ _, rfl⟩
def p2 (X : AbS R g) : X.Pt (pullback.fst X.f X.f ≫ X.f) := ⟨pullback.snd _ _, pullback.condition.symm⟩
def pair (x y : X.Pt t) : T ⟶ pullback X.f X.f := pullback.lift x.1 y.1 (x.2.trans y.2.symm)
theorem pair_over (x y : X.Pt t) : pair x y ≫ pullback.fst X.f X.f ≫ X.f = t := by
  rw [pair, pullback.lift_fst_assoc, x.2]
theorem res_pair_p1 (x y : X.Pt t) : Pt.res X (pair x y) (pair_over x y) (p1 X) = x :=
  Subtype.ext (pullback.lift_fst _ _ _)
theorem res_pair_p2 (x y : X.Pt t) : Pt.res X (pair x y) (pair_over x y) (p2 X) = y :=
  Subtype.ext (pullback.lift_snd _ _ _)
theorem comp_pair (ψ : T' ⟶ T) (h : ψ ≫ t = t') (x y : X.Pt t) :
    ψ ≫ pair x y = pair (Pt.res X ψ h x) (Pt.res X ψ h y) := by
  apply pullback.hom_ext <;> simp [pair, pullback.lift_fst, pullback.lift_snd]
theorem pair_p1_p2 : pair (p1 X) (p2 X) = 𝟙 _ := by
  apply pullback.hom_ext <;> simp [pair, p1, p2]
def mum (c : Pic X.A) : Pic (pullback X.f X.f) := bil c (p1 X) (p2 X)
theorem picPullback_pair_mum_eq_bil (c : Pic X.A) (x y : X.Pt t) : pbc (pair x y) (mum c) = bil c x y := by
  rw [mum, picPullback_bil_eq_bil_res _ (pair_over x y), res_pair_p1, res_pair_p2]
theorem inv_mumford {M : X.A.Modules} (hM : Inv M) : Inv (mumfordBundle X.f X.L M) :=
  inv_tensor (invertible_pullback _ hM) (inv_tensor (invertible_pullback _ (inv_dual hM)) (invertible_pullback _ (inv_dual hM)))
theorem cl_mumford {M : X.A.Modules} (hM : Inv M) (h : Inv (mumfordBundle X.f X.L M)) :
    cl _ h = mum (cl M hM) - pbc (pullback.fst X.f X.f ≫ X.f) (pbc (e0 X) (cl M hM)) := by
  have : cl _ h = pbc (p1 X + p2 X).1 (cl M hM) + (pbc (p1 X).1 (cl _ (inv_dual hM)) +
    pbc (p2 X).1 (cl _ (inv_dual hM))) := rfl
  rw [this, cl_dual hM, mum, bil, zero_val, picPullback_comp, map_neg, map_neg]; abel
theorem cl_pullback_mumfordBundle {M : X.A.Modules} (hM : Inv M) (x y : X.Pt t)
    (h : Inv (pb (pair x y) (mumfordBundle X.f X.L M))) :
    cl _ h = bil (cl M hM) x y - pbc t (pbc (e0 X) (cl M hM)) := by
  rw [cl_pullback₂ _ (inv_mumford hM), cl_mumford hM, map_sub, picPullback_pair_mum_eq_bil, picPullback_comp (pair x y), pair_over]
theorem bundle2 (X : AbS R g) : AbelianSchemePropertyBundle R (pullback.fst X.f X.f ≫ X.f) :=
  X.bundle.prodStr_commRing X.bundle
theorem locallyTrivial_iff_eq_zero {Q : Pic (pullback X.f X.f)} (h : pbc (pair (0 : X.Pt (𝟙 _)) 0) Q = 0) :
    Q ∈ Loc (pullback.fst X.f X.f ≫ X.f) ↔ Q = 0 := mem_loc_iff (bundle2 X) _ (pair_over _ _) h
theorem eq_zero_iff_pair {Q : Pic (pullback X.f X.f)} :
    Q = 0 ↔ ∀ (T : SmallScheme₄) (t : T ⟶ Sp R) (x y : X.Pt t), pbc (pair x y) Q = 0 :=
  ⟨fun h _ _ _ _ => by rw [h, map_zero], fun h => by
    have := h _ _ (p1 X) (p2 X); rwa [pair_p1_p2, picPullback_id] at this⟩
theorem sameCl_iff_mum_cl_eq {M N : X.A.Modules} (hM : Inv M) (hN : Inv N) :
    SameCl X M N ↔ mum (cl M hM) = mum (cl N hN) := by
  rw [SameCl, locIso_iff _ (inv_mumford hM) (inv_mumford hN), cl_mumford hM, cl_mumford hN, sub_sub_sub_comm,
    ← map_sub (pbc _), sub_mem_iff (picPullback_from_base_mem_loc _ _), locallyTrivial_iff_eq_zero, sub_eq_zero]
  · rw [map_sub, picPullback_pair_mum_eq_bil, picPullback_pair_mum_eq_bil, bil_zero_left, bil_zero_left, sub_self]
theorem sameCl_iff {M N : X.A.Modules} (hM : Inv M) (hN : Inv N) :
    SameCl X M N ↔ ∀ (T : SmallScheme₄) (t : T ⟶ Sp R) (x y : X.Pt t), bil (cl M hM) x y = bil (cl N hN) x y := by
  rw [sameCl_iff_mum_cl_eq hM hN, ← sub_eq_zero, eq_zero_iff_pair]
  simp only [map_sub, picPullback_pair_mum_eq_bil, sub_eq_zero]
theorem sliceAt_eq (x : X.Pt t) : sliceAt X.f x = pair (t := pullback.snd X.f t ≫ t)
    ⟨pullback.fst X.f t, pullback.condition⟩ (Pt.res X (pullback.snd X.f t) rfl x) := rfl
theorem memKernel_iff {M : X.A.Modules} (hM : Inv M) {S : Type} [CommRing S] {s : Sp S ⟶ Sp R} (x : X.Pt s) :
    MemKernel X.f X.L M s x ↔ ∀ (T : SmallScheme₄) (ψ : T ⟶ Sp S) (y : X.Pt (ψ ≫ s)),
      bil (cl M hM) y (Pt.res X ψ rfl x) = 0 := by
  have hA : AbelianSchemePropertyBundle S (pullback.snd X.f s) :=
    X.bundle.of_isPullback (IsPullback.of_hasPullback X.f s)
  have k : ∀ (T : SmallScheme₄) (ψ : T ⟶ Sp S) (y : X.Pt (ψ ≫ s)), pbc (pullback.lift y.1 ψ y.2)
      (bil (t := pullback.snd X.f s ≫ s) (cl M hM) ⟨pullback.fst X.f s, pullback.condition⟩
        (Pt.res X (pullback.snd X.f s) rfl x)) = bil (cl M hM) y (Pt.res X ψ rfl x) := fun T ψ y => by
    rw [picPullback_bil_eq_bil_res _ (t' := ψ ≫ s) (by rw [pullback.lift_snd_assoc])]
    congr 1 <;> apply Subtype.ext <;> simp [pullback.lift_fst, pullback.lift_snd_assoc]
  rw [MemKernel, locIso_unit_iff _ (invertible_pullback _ (inv_mumford hM)), sliceAt_eq]
  erw [cl_pullback_mumfordBundle hM]
  rw [← picPullback_comp (pullback.snd X.f s), sub_mem_iff (picPullback_from_base_mem_loc _ _),
    mem_loc_iff hA (pullback.lift (0 : X.Pt (𝟙 _ ≫ s)).1 (𝟙 _) (0 : X.Pt (𝟙 _ ≫ s)).2) (pullback.lift_snd _ _ _)]
  · exact ⟨fun h T ψ y => by rw [← k, h, map_zero], fun h => h _ _ _⟩
  · rw [k, bil_zero_left]
theorem inK_iff_pairing_eq_zero {M : X.A.Modules} (hM : Inv M) {S : Type} [CommRing S] [Algebra R S] (x : X.P S) :
    MemPolarisationKernel X M x ↔ ∀ (T : SmallScheme₄) (ψ : T ⟶ Sp S) (y : X.Pt (ψ ≫ spm (algebraMap R S))),
      bil (cl M hM) y (Pt.res X ψ rfl x) = 0 := memKernel_iff hM x
end UnitaryShimuraModels.Cl
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped MonoidalCategory
open AlgebraicGeometry.Polarisation
noncomputable section
namespace UnitaryShimuraModels.RosatiCalculusLemmas
open AbS
variable {R R' : Type} [CommRing R] [CommRing R'] {T T' : SmallScheme₄}

theorem loc_of_iso (t : T ⟶ Sp R) {M N : T.Modules} (e : M ≅ N) : LocIsoOnBase t M N :=
  fun _ => ⟨⊤, trivial, ⟨(Scheme.Modules.pullback _).mapIso e⟩⟩
theorem inv_unit (T : SmallScheme₄) : Inv (𝟙_ T.Modules) := Scheme.Modules.isInvertible_unit T
theorem inv_tensorPower {M : T.Modules} (h : Inv M) : ∀ n, Inv (tp M n)
  | 0 => inv_unit T
  | n + 1 => (inv_tensorPower h n).tensor_monoidalV2 h
theorem inv_dual {M : T.Modules} (h : Inv M) : Inv (Scheme.Modules.dual M) := h.dual_monoidalV2.1

def setoid (t : T ⟶ Sp R) : Setoid {M : T.Modules // Inv M} where
  r M N := LocIsoOnBase t M.1 N.1
  iseqv := ⟨fun _ => (LocIsoOnBase.equivalence t).refl _, fun h => (LocIsoOnBase.equivalence t).symm h,
    fun h h' => (LocIsoOnBase.equivalence t).trans h h'⟩
def Pic (t : T ⟶ Sp R) : Type 1 := Quotient (setoid t)
def mk (t : T ⟶ Sp R) (M : T.Modules) (h : Inv M) : Pic t := Quotient.mk (setoid t) ⟨M, h⟩
theorem mk_eq {t : T ⟶ Sp R} {M N : T.Modules} (h : Inv M) (h' : Inv N) :
    mk t M h = mk t N h' ↔ LocIsoOnBase t M N := Quotient.eq
theorem mk_iso (t : T ⟶ Sp R) {M N : T.Modules} (h : Inv M) (h' : Inv N) (e : M ≅ N) :
    mk t M h = mk t N h' := (mk_eq h h').2 (loc_of_iso t e)
theorem ind {t : T ⟶ Sp R} {p : Pic t → Prop} (H : ∀ M h, p (mk t M h)) (x : Pic t) : p x :=
  Quotient.inductionOn x fun M => H M.1 M.2
instance (t : T ⟶ Sp R) : Add (Pic t) := ⟨Quotient.map₂ (sa := setoid t) (sb := setoid t) (sc := setoid t)
  (fun M N => ⟨M.1 ⊗ N.1, M.2.tensor_monoidalV2 N.2⟩) fun _ _ h _ _ h' => LocIsoOnBase.tensor h h'⟩
instance (t : T ⟶ Sp R) : Zero (Pic t) := ⟨mk t _ (inv_unit T)⟩
theorem mk_add' (t : T ⟶ Sp R) {M N : T.Modules} (h : Inv M) (h' : Inv N) :
    mk t M h + mk t N h' = mk t (M ⊗ N) (h.tensor_monoidalV2 h') := rfl
instance (t : T ⟶ Sp R) : AddCommMonoid (Pic t) where
  add_assoc := ind fun _ _ => ind fun _ _ => ind fun _ _ => mk_iso t _ _ (α_ _ _ _)
  zero_add := ind fun _ _ => mk_iso t _ _ (λ_ _)
  add_zero := ind fun _ _ => mk_iso t _ _ (ρ_ _)
  add_comm := ind fun _ _ => ind fun _ _ => mk_iso t _ _ (β_ _ _)
  nsmul := nsmulRec
theorem ex_neg (t : T ⟶ Sp R) : ∀ x : Pic t, ∃ y, y + x = 0 := ind fun M h =>
  ⟨mk t _ (inv_dual h), by
    rw [add_comm]; exact mk_iso t _ _ h.dual_monoidalV2.2.some⟩
instance (t : T ⟶ Sp R) : Neg (Pic t) := ⟨fun x => (ex_neg t x).choose⟩
instance (t : T ⟶ Sp R) : AddCommGroup (Pic t) where
  neg_add_cancel x := (ex_neg t x).choose_spec
  zsmul := zsmulRec
theorem mk_tensor (t : T ⟶ Sp R) {M N : T.Modules} (h : Inv M) (h' : Inv N) (h'' : Inv (M ⊗ N)) :
    mk t (M ⊗ N) h'' = mk t M h + mk t N h' := rfl
theorem mk_unit (t : T ⟶ Sp R) (h) : mk t (𝟙_ T.Modules) h = 0 := rfl
theorem mk_dual (t : T ⟶ Sp R) {M : T.Modules} (h : Inv M) (h') :
    mk t (Scheme.Modules.dual M) h' = - mk t M h :=
  eq_neg_of_add_eq_zero_right (mk_iso t _ _ h.dual_monoidalV2.2.some)
theorem mk_tensorPower (t : T ⟶ Sp R) {M : T.Modules} (h : Inv M) : ∀ n h', mk t (tp M n) h' = n • mk t M h
  | 0, _ => (zero_nsmul _).symm
  | n + 1, _ => by rw [succ_nsmul, ← mk_tensorPower t h n (inv_tensorPower h n)]; rfl
def pull {t : T ⟶ Sp R} (t' : T' ⟶ Sp R') (m : T' ⟶ T) (φ : Sp R' ⟶ Sp R) (w : m ≫ t = t' ≫ φ) :
    Pic t →+ Pic t' :=
  AddMonoidHom.mk' (Quotient.map (sa := setoid t) (sb := setoid t') (fun M => ⟨pb m M.1, M.2.pullback m⟩)
    fun _ _ h => LocIsoOnBase.pullback_of_comp_eq t' m φ w h)
    (ind fun _ _ => ind fun _ _ => mk_iso t' _ _ (Scheme.Modules.pullbackTensorObjIso m _ _))
theorem pull_mk {t : T ⟶ Sp R} (t' : T' ⟶ Sp R') (m : T' ⟶ T) (φ : Sp R' ⟶ Sp R) (w : m ≫ t = t' ≫ φ)
    (M : T.Modules) (h : Inv M) : pull t' m φ w (mk t M h) = mk t' (pb m M) (h.pullback m) := rfl
theorem mk_pullback_pullback {T'' : SmallScheme₄} (t : T'' ⟶ Sp R) (m' : T'' ⟶ T') (m : T' ⟶ T) (n : T'' ⟶ T) (e : m' ≫ m = n)
    (M : T.Modules) (h h') : mk t (pb m' (pb m M)) h = mk t (pb n M) h' := by
  subst e; exact mk_iso t _ _ ((Scheme.Modules.pullbackComp _ _).app M)
theorem mk_pullback_id (t : T ⟶ Sp R) (M : T.Modules) (h h') : mk t (pb (𝟙 T) M) h = mk t M h' :=
  mk_iso t _ _ ((Scheme.Modules.pullbackId _).app M)
theorem pic_base (x : Pic (𝟙 (Sp R))) : x = 0 := by
  induction x using ind with | H M h => ?_
  refine (mk_eq h (inv_unit _)).2 fun s => ?_
  obtain ⟨U, hU, ⟨e⟩⟩ := h.1 s
  exact ⟨U, hU, ⟨e ≪≫ (Scheme.Modules.pullbackTensorUnitObjIso _).symm⟩⟩
theorem mk_pullback_base (t : T ⟶ Sp R) (M : (Sp R).Modules) (h : Inv M) (h') : mk t (pb t M) h' = 0 := by
  have := pull_mk (t := 𝟙 (Sp R)) t t (𝟙 _) rfl M h
  rw [pic_base (mk _ M h), map_zero] at this
  exact this.symm
end UnitaryShimuraModels.RosatiCalculusLemmas
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped MonoidalCategory MonObj
set_option linter.unusedVariables false
open AlgebraicGeometry.Polarisation
noncomputable section
namespace UnitaryShimuraModels.RosatiCalculusLemmas
open AbS
variable {R R' : Type} [CommRing R] [CommRing R'] {T T' : SmallScheme₄} {g g' : ℕ} {X : AbS R g} {Y : AbS R g'}

instance endMod (X : AbS R g) (t : T ⟶ Sp R) : Module (End X) (X.Pt t) where
  smul φ x := Hom.app (End.h φ) t x
  one_smul x := Subtype.ext (Category.comp_id _)
  mul_smul φ ψ x := Hom.comp_app _ _ t x
  smul_zero φ := map_zero (Hom.app (End.h φ) t)
  smul_add φ := map_add (Hom.app (End.h φ) t)
  add_smul φ ψ x := Hom.add_app _ _ t x
  zero_smul x := map_zero (Pt.res X x.1 x.2)
theorem smul_val {t : T ⟶ Sp R} (φ : End X) (x : X.Pt t) : (φ • x).1 = x.1 ≫ Hom.m (End.h φ) := rfl
def ev (s : T ⟶ Sp R') {M : X.A.Modules} (h : Inv M) {t : T ⟶ Sp R} (x : X.Pt t) : Pic s :=
  mk s (pb x.1 M) (h.pullback _)
def Lam (s : T ⟶ Sp R') {M : X.A.Modules} (h : Inv M) {t : T ⟶ Sp R} (x y : X.Pt t) : Pic s :=
  ev s h (x + y) - ev s h x - ev s h y
variable (s : T ⟶ Sp R') {t : T ⟶ Sp R} {φ : Sp R' ⟶ Sp R} {M M' : X.A.Modules}
theorem ev_pullback {N : Y.A.Modules} (h : Inv N) (m : X.A ⟶ Y.A) (h' : Inv (pb m N)) (x : X.Pt t) (y : Y.Pt t)
    (e : x.1 ≫ m = y.1) : ev s h' x = ev s h y := mk_pullback_pullback s _ _ _ e _ _ _
theorem ev_smul (h : Inv M) (c : End X) (h' : Inv (pb (Hom.m (End.h c)) M)) (x : X.Pt t) :
    ev s h' x = ev s h (c • x) := ev_pullback s h _ h' x _ rfl
theorem ev_tensor (h : Inv M) (h' : Inv M') (h'' : Inv (M ⊗ M')) (x : X.Pt t) :
    ev s h'' x = ev s h x + ev s h' x := mk_iso s _ _ (Scheme.Modules.pullbackTensorObjIso _ _ _)
theorem ev_tensorPower (h : Inv M) (x : X.Pt t) : ∀ n (h' : Inv (tp M n)), ev s h' x = n • ev s h x
  | 0, _ => by rw [zero_nsmul]; exact mk_iso s _ _ (Scheme.Modules.pullbackTensorUnitObjIso _)
  | n + 1, h' => by rw [succ_nsmul, ← ev_tensorPower h x n (inv_tensorPower h n)]; exact ev_tensor s _ _ _ x
theorem ev_dual (h : Inv M) (h' : Inv (Scheme.Modules.dual M)) (x : X.Pt t) : ev s h' x = - ev s h x := by
  refine eq_neg_of_add_eq_zero_right ?_
  rw [← ev_tensor s h h' (h.tensor_monoidalV2 h')]
  exact mk_iso s _ _ ((Scheme.Modules.pullback _).mapIso h.dual_monoidalV2.2.some ≪≫
    Scheme.Modules.pullbackTensorUnitObjIso _)
theorem ev_eq_of_lIso (w : t = s ≫ φ) (h : Inv M) (h' : Inv M') (e : LocallyIsomorphicOnBase X M M') (x : X.Pt t) :
    ev s h x = ev s h' x :=
  (mk_eq _ _).2 (LocIsoOnBase.pullback_of_comp_eq s x.1 φ (x.2.trans w) e)
theorem inv_mumfordBundle (h : Inv M) : Inv (mumfordBundle X.f X.L M) :=
  (h.pullback _).tensor_monoidalV2 (((inv_dual h).pullback _).tensor_monoidalV2 ((inv_dual h).pullback _))
def p1 (X : AbS R g) : X.Pt (pullback.fst X.f X.f ≫ X.f) := ⟨pullback.fst X.f X.f, rfl⟩
def p2 (X : AbS R g) : X.Pt (pullback.fst X.f X.f ≫ X.f) := ⟨pullback.snd X.f X.f, pullback.condition.symm⟩
def identityPoint (X : AbS R g) : X.Pt X.f := ⟨𝟙 _, Category.id_comp _⟩
theorem mk_mumfordBundle (h : Inv M) (s : pullback X.f X.f ⟶ Sp R') (h') :
    mk s (mumfordBundle X.f X.L M) h' = Lam s h (p1 X) (p2 X) := by
  unfold Lam
  rw [sub_eq_add_neg, sub_eq_add_neg, ← ev_dual s h (inv_dual h), ← ev_dual s h (inv_dual h), add_assoc]
  rfl
theorem mk_pullback_mumfordBundle_eq_lam (h : Inv M) (m : T ⟶ pullback X.f X.f) (x y : X.Pt t)
    (hx : m ≫ pullback.fst X.f X.f = x.1) (hy : m ≫ pullback.snd X.f X.f = y.1) (h') :
    mk s (pb m (mumfordBundle X.f X.L M)) h' = Lam s h x y := by
  have w : m ≫ pullback.fst X.f X.f ≫ X.f = t := by rw [← Category.assoc, hx, x.2]
  have e : m ≫ (p1 X + p2 X).1 = (x + y).1 := by
    have := congrArg Subtype.val (map_add (Pt.res X m w) (p1 X) (p2 X))
    rw [show Pt.res X m w (p1 X) = x from Subtype.ext hx, show Pt.res X m w (p2 X) = y from Subtype.ext hy] at this
    exact this
  have hd := inv_dual h
  unfold Lam
  rw [sub_eq_add_neg, sub_eq_add_neg, ← ev_dual s h hd, ← ev_dual s h hd, add_assoc]
  unfold ev
  rw [← mk_pullback_pullback s m _ _ e M ((h.pullback _).pullback _), ← mk_pullback_pullback s m _ _ hx _ ((hd.pullback _).pullback _),
    ← mk_pullback_pullback s m _ _ hy _ ((hd.pullback _).pullback _)]
  exact mk_iso s _ _ (Scheme.Modules.pullbackTensorObjIso _ _ _ ≪≫
    MonoidalCategory.whiskerLeftIso _ (Scheme.Modules.pullbackTensorObjIso _ _ _))
theorem cube (w : t = s ≫ φ) (h : Inv M) (x y z : X.Pt t) :
    ev s h (x + y + z) + (ev s h x + (ev s h y + ev s h z)) =
      ev s h (x + y) + (ev s h (x + z) + ev s h (y + z)) := by
  letI := X.L.grpObjOverMk
  have mul : ∀ a b : X.Pt t, (schemeHomOverToOverHom a * schemeHomOverToOverHom b :
      Over.mk t ⟶ Over.mk X.f) = schemeHomOverToOverHom (a + b) := fun a b => by
    apply overHomToSchemeHomOver_injective
    rw [X.L.overHomToSchemeHomOver_mul]
    simp only [overHomToSchemeHomOver_schemeHomOverToOverHom]
    rfl
  obtain ⟨e⟩ := nonempty_pullback_mul_mul_tensor_iso_tensor_pullback_one_of_commRing X.f X.L X.comm X.bundle M h
    (Y := Over.mk t) (schemeHomOverToOverHom x) (schemeHomOverToOverHom y) (schemeHomOverToOverHom z)
  simp only [mul] at e
  have h1 := h.pullback (X.L.one (𝟙 _)).1
  have z0 : mk s (pb t (pb (X.L.one (𝟙 _)).1 M)) (h1.pullback _) = 0 := by
    rw [← mk_pullback_pullback s s φ t w.symm _ ((h1.pullback _).pullback _)]
    exact mk_pullback_base s _ (h1.pullback _) _
  rw [← add_zero (ev s h (y + z)), ← z0]
  exact mk_iso s _ _ e
theorem Lam_comm (h : Inv M) (x y : X.Pt t) : Lam s h x y = Lam s h y x := by
  unfold Lam; rw [add_comm x y]; abel
theorem Lam_add (w : t = s ≫ φ) (h : Inv M) (x y z : X.Pt t) :
    Lam s h x (y + z) = Lam s h x y + Lam s h x z := by
  have := cube s w h x y z
  unfold Lam
  rw [← add_assoc x, eq_sub_of_add_eq this]; abel
def lam (w : t = s ≫ φ) (h : Inv M) : X.Pt t →+ X.Pt t →+ Pic s :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (Lam s h x) (Lam_add s w h x)) fun x y => by
    ext z
    show Lam s h (x + y) z = Lam s h x z + Lam s h y z
    rw [Lam_comm, Lam_add s w, Lam_comm s h z, Lam_comm s h z]
theorem lam_eq (w : t = s ≫ φ) (h : Inv M) (x y : X.Pt t) : Lam s h x y = lam s w h x y := rfl
theorem mumfordClass_tensorPower (h : Inv M) (n : ℕ) (h' : Inv (tp M n)) (x y : X.Pt t) : Lam s h' x y = n • Lam s h x y := by
  unfold Lam; simp only [ev_tensorPower s h _ n h', smul_sub]
theorem Lam_smul (h : Inv M) (c : End X) (h' : Inv (pb (Hom.m (End.h c)) M)) (x y : X.Pt t) :
    Lam s h' x y = Lam s h (c • x) (c • y) := by
  unfold Lam; simp only [ev_smul s h c h', smul_add]
def pr (x y : X.Pt t) : T ⟶ pullback X.f X.f := pullback.lift x.1 y.1 (x.2.trans y.2.symm)
theorem prodPoint_fst (x y : X.Pt t) : pr x y ≫ pullback.fst X.f X.f = x.1 := pullback.lift_fst _ _ _
theorem prodPoint_snd (x y : X.Pt t) : pr x y ≫ pullback.snd X.f X.f = y.1 := pullback.lift_snd _ _ _
theorem prodPoint_comp_structureMap (x y : X.Pt t) : pr x y ≫ pullback.fst X.f X.f ≫ X.f = t := by
  rw [← Category.assoc, prodPoint_fst, x.2]
theorem same_iff (h : Inv M) (h' : Inv M') : SameCl X M M' ↔
    Lam (pullback.fst X.f X.f ≫ X.f) h (p1 X) (p2 X) = Lam _ h' (p1 X) (p2 X) := by
  rw [← mk_mumfordBundle h _ (inv_mumfordBundle h), ← mk_mumfordBundle h' _ (inv_mumfordBundle h'), mk_eq]; rfl
theorem same_pts (w : t = s ≫ φ) (h : Inv M) (h' : Inv M') (e : SameCl X M M') (x y : X.Pt t) :
    Lam s h x y = Lam s h' x y := by
  rw [← mk_pullback_mumfordBundle_eq_lam s h _ x y (prodPoint_fst x y) (prodPoint_snd x y) ((inv_mumfordBundle h).pullback _),
    ← mk_pullback_mumfordBundle_eq_lam s h' _ x y (prodPoint_fst x y) (prodPoint_snd x y) ((inv_mumfordBundle h').pullback _), mk_eq]
  exact LocIsoOnBase.pullback_of_comp_eq s _ φ ((prodPoint_comp_structureMap x y).trans w) e
theorem lIso_iff_ev_eq (h : Inv M) (h' : Inv M') : LocallyIsomorphicOnBase X M M' ↔ ev X.f h (identityPoint X) = ev X.f h' (identityPoint X) := by
  refine (mk_eq h h').symm.trans ?_
  rw [← mk_pullback_id X.f M (h.pullback _) h, ← mk_pullback_id X.f M' (h'.pullback _) h']; rfl
def q1 (X : AbS R g) (φ : Sp R' ⟶ Sp R) : X.Pt (pullback.snd X.f φ ≫ φ) := ⟨pullback.fst X.f φ, pullback.condition⟩
theorem memKernel_iff_mumfordClass_eq_zero (h : Inv M) (x : X.Pt φ) : MemKernel X.f X.L M φ x ↔
    Lam (pullback.snd X.f φ) h (q1 X φ) (Pt.res X (pullback.snd X.f φ) rfl x) = 0 := by
  rw [← mk_pullback_mumfordBundle_eq_lam _ h (sliceAt X.f x) _ _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    ((inv_mumfordBundle h).pullback _), ← mk_unit _ (inv_unit _), mk_eq]; rfl
end UnitaryShimuraModels.RosatiCalculusLemmas
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped MonoidalCategory
open AlgebraicGeometry.Polarisation Opposite
noncomputable section
namespace UnitaryShimuraModels.RosatiCalculusLemmas
open AbS
theorem exists_unit_hom {X : Scheme.{0}} (M : X.Modules) (s : Γ(M, ⊤)) (hs : s ≠ 0) :
    ∃ φ : 𝟙_ X.Modules ⟶ M, φ ≠ 0 := by
  let σ : M.val.sections := PresheafOfModules.sectionsMk
    (fun U => M.presheaf.map (homOfLE (le_top (a := U.unop))).op s)
    (fun U V g => by
      show M.presheaf.map g (M.presheaf.map (homOfLE (le_top (a := U.unop))).op s) =
        M.presheaf.map (homOfLE (le_top (a := V.unop))).op s
      rw [← CategoryTheory.comp_apply, ← M.presheaf.map_comp]
      congr 1)
  refine ⟨M.unitHomEquiv.symm σ, fun h => hs ?_⟩
  have h1 := SheafOfModules.unitHomEquiv_apply_coe M (M.unitHomEquiv.symm σ) (op ⊤)
  rw [Equiv.apply_symm_apply, h] at h1
  have h2 : σ.val (op ⊤) = s := by
    show M.presheaf.map (homOfLE (le_top (a := (⊤ : X.Opens)))).op s = s
    rw [show (homOfLE (le_top (a := (⊤ : X.Opens)))).op = 𝟙 (op ⊤) from Subsingleton.elim _ _, M.presheaf.map_id]
    rfl
  rw [← h2, h1]
  show ((0 : 𝟙_ X.Modules ⟶ M).app ⊤) (1 : Γ(X, ⊤)) = 0
  rw [Scheme.Modules.Hom.zero_app]
  rfl
theorem app_top_one_ne_zero {X : Scheme.{0}} {M : X.Modules} (φ : 𝟙_ X.Modules ⟶ M) (hφ : φ ≠ 0) :
    (φ.app ⊤) (1 : Γ(X, ⊤)) ≠ 0 := by
  intro h
  apply hφ
  apply M.unitHomEquiv.injective
  apply PresheafOfModules.sections_ext
  intro U
  rw [SheafOfModules.unitHomEquiv_apply_coe, SheafOfModules.unitHomEquiv_apply_coe]
  have hU : (1 : X.ringCatSheaf.val.obj U) =
      (SheafOfModules.unit X.ringCatSheaf).val.map (homOfLE (le_top (a := U.unop))).op (1 : X.ringCatSheaf.val.obj (op ⊤)) :=
    (PresheafOfModules.unit_map_one _ (homOfLE (le_top (a := U.unop))).op).symm
  have h' : (φ.val.app (op ⊤)) (1 : X.ringCatSheaf.val.obj (op ⊤)) = 0 := h
  have h'' : ((0 : 𝟙_ X.Modules ⟶ M).val.app (op ⊤)) (1 : X.ringCatSheaf.val.obj (op ⊤)) = 0 := by
    show ((0 : 𝟙_ X.Modules ⟶ M).app ⊤) _ = 0
    rw [Scheme.Modules.Hom.zero_app]; rfl
  rw [hU, PresheafOfModules.naturality_apply, PresheafOfModules.naturality_apply]
  exact congrArg (fun y => (M.val.map (homOfLE (le_top (a := U.unop))).op) y) (h'.trans h''.symm)
variable {k : Type} [Field k] {g : ℕ} (X : AbS k g)
theorem pos_iff {M : X.A.Modules} (h : Inv M) (k' : Type) [Field k'] [IsAlgClosed k'] (sk : k →+* k') :
    0 < Scheme.Modules.geomFibreH0Finrank X.f M k' sk ↔
      ∃ φ : 𝟙_ _ ⟶ pb (pullback.fst X.f (spm sk)) M, φ ≠ 0 := by
  letI algX : Algebra k' Γ(pullback X.f (spm sk), ⊤) :=
    ((Scheme.ΓSpecIso (.of k')).inv ≫ (Limits.pullback.snd X.f (spm sk)).appLE ⊤ ⊤ le_top).hom.toAlgebra
  letI mod₀ : Module k' Γ(pb (pullback.fst X.f (spm sk)) M, ⊤) :=
    Module.compHom _ (algebraMap k' Γ(pullback X.f (spm sk), ⊤))
  have hfin : Module.Finite k' Γ(pb (pullback.fst X.f (spm sk)) M, ⊤) :=
    Scheme.Modules.IsInvertible.finite_sections_pullback_fst_of_abelianSchemePropertyBundle k X.f X.bundle _ h k' sk
  show 0 < Module.finrank k' Γ(pb (pullback.fst X.f (spm sk)) M, ⊤) ↔ _
  rw [Module.finrank_pos_iff]
  constructor
  · intro _
    obtain ⟨s₀, hs₀⟩ := exists_ne (0 : Γ(pb (pullback.fst X.f (spm sk)) M, ⊤))
    exact exists_unit_hom _ s₀ hs₀
  · rintro ⟨v, hv⟩
    exact nontrivial_of_ne _ _ (app_top_one_ne_zero v hv)
theorem ex_iso {A : SmallScheme₄} {M N : A.Modules} (e : M ≅ N) : (∃ φ : 𝟙_ _ ⟶ M, φ ≠ 0) → ∃ φ : 𝟙_ _ ⟶ N, φ ≠ 0 :=
  fun ⟨φ, h⟩ => ⟨φ ≫ e.hom, fun h' => h (by rw [← cancel_mono e.hom, h', zero_comp])⟩
theorem pos_tensor {M N : X.A.Modules} (h : Inv M) (h' : Inv N) (p : Pos X M) (p' : Pos X N) : Pos X (M ⊗ N) := by
  intro k' _ _ sk
  have hGI : GeometricallyIntegral X.f := X.bundle.geometricallyIntegral
  have : IsIntegral (pullback X.f (spm sk)) :=
    hGI.geometrically_isIntegral _ _ _ (IsPullback.of_hasPullback X.f (spm sk))
  exact (pos_iff X (h.tensor_monoidalV2 h') k' sk).2 (ex_iso (Scheme.Modules.pullbackTensorObjIso _ _ _).symm
    (Scheme.Modules.IsInvertible.exists_unit_hom_tensor_ne_zero _ _ (h.pullback _) (h'.pullback _)
      ((pos_iff X h k' sk).1 (p k' sk)) ((pos_iff X h' k' sk).1 (p' k' sk))))
theorem pos_iso {M N : X.A.Modules} (h : Inv M) (h' : Inv N) (e : M ≅ N) (p : Pos X M) : Pos X N :=
  fun k' _ _ sk => (pos_iff X h' k' sk).2 (ex_iso ((Scheme.Modules.pullback _).mapIso e) ((pos_iff X h k' sk).1 (p k' sk)))
theorem pos_tensorPower_succ {M : X.A.Modules} (h : Inv M) (p : Pos X M) : ∀ n, Pos X (tp M (n + 1))
  | 0 => pos_iso X h (inv_tensorPower h 1) (λ_ M).symm p
  | n + 1 => pos_tensor X (inv_tensorPower h _) h (pos_tensorPower_succ h p n) p
end UnitaryShimuraModels.RosatiCalculusLemmas
end
end
