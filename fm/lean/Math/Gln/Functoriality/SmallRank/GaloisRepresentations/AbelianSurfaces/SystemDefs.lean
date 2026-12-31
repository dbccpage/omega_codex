import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.Statements.AbelianSurfaces.Modularity
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.CyclicDescent
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.GroupObject
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianCommutativity
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.LineBundleOfMorphism
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Rigidity.JacobianPointedMorphismIsHomomorphism
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Rigidity.JacobianEqOnPrimePowerTorsion
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (IsOpenKernelHom ez um IsComplexConjugation₄ SplC normOfPlaceUnder IsQuadraticExtensionFld Full)
open scoped Classical Matrix Pointwise
noncomputable section
namespace AbelianSurfaceModularity
variable {l : ℕ} [Fact l.Prime]
def Sys.tq (S : Sys) (l : ℕ) [Fact l.Prime] (x : S.E) : SquareMatrix₄ 4 (Ql l) := (S.τ l x).map (zq l)
def Sys.IsTraceZeroSquareRoot (S : Sys) (x : S.E) (b : ℤ) : Prop := b ≠ 0 ∧ x * x = b ∧ ∀ (l : ℕ) [Fact l.Prime], (S.τ l x).trace = 0
def Sys.IsEigenspaceAction (S : Sys) (H : Subgroup G) (x : S.E) (β : Ql l) (s : Rep 2 (Ql l)) : Prop :=
  ∃ j : Matrix (Fin 4) (Fin 2) (Ql l), Function.Injective j.mulVec ∧ S.tq l x * j = β • j ∧
    ∀ g ∈ H, (up (S.ρ l) g).val * j = j * (s g).val
def Sys.IsEigenlatticeAction (S : Sys) (H : Subgroup G) (x : S.E) (β : ℤ_[l]) (s : Rep 2 ℤ_[l]) : Prop :=
  ∃ j : Matrix (Fin 4) (Fin 2) ℤ_[l], Function.Injective j.mulVec ∧ S.τ l x * j = β • j ∧
    ∀ g ∈ H, (S.ρ l g).val * j = j * (s g).val
def IsOrdinaryDistinguished₂ (k : Fld) (s : Rep 2 ℤ_[l]) : Prop := ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ X : GL (Fin 2) ℤ_[l],
  (∀ g ∈ loc k P, (X * s g * X⁻¹).val 1 0 = 0) ∧ (∀ g ∈ Ine P ⊓ Gal k, (X * s g * X⁻¹).val 1 1 = 1) ∧
  ∀ φ, IsFrob ⊥ P φ → φ ∈ Gal k → IsUnit ((X * s φ * X⁻¹).val 1 1 ^ 2 - 1)
structure M2 (k M : Fld) (a d : Ideal Zb → M) (B : Finset ℕ) (lam : M →+* ℚ_[l]) (s : Rep 2 ℤ_[l]) : Prop where
  hom : IsHom (Gal k) s
  cont : ContinuousOn (fun g => (s g).val) (Gal k)
  frob : ∀ P : Ideal Zb, P.IsMaximal → Off B P → (l : Zb) ∉ P → Unram k P s ∧ ∀ φ, IsFrob k P φ →
    (((s φ).val.trace : ℤ_[l]) : ℚ_[l]) = lam (a P) ∧ (((s φ).val.det : ℤ_[l]) : ℚ_[l]) = lam (d P)
  odd : ∀ c, IsComplexConjugation₄ c → (s c).val.det = -1
  ine : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ Ine P ⊓ Gal k, (s g).val.det = ez l g
  od : IsOrdinaryDistinguished₂ k s
def IsIntegralPureCoefficients (k M : Fld) (a d : Ideal Zb → M) (B : Finset ℕ) : Prop := FiniteDimensional ℚ M ∧ (∀ P, IsIntegral ℤ (a P) ∧
  IsIntegral ℤ (d P)) ∧ ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ (σ : M →+* ℂ) (α : ℂ),
    α ^ 2 - σ (a P) * α + σ (d P) = 0 → ‖α‖ = √(normOfPlaceUnder k P)
def Sys.IsRealNonscalarEndomorphism (S : Sys) (c : G) (u : S.E) : Prop := IsComplexConjugation₄ c ∧ S.a c u = u ∧ ∀ m : ℤ, ¬ IsNilpotent (u - m)
def Sys.Beta (S : Sys) : Prop := ∃ t b c, S.IsTraceZeroSquareRoot t b ∧ IsComplexConjugation₄ c ∧ S.a c t = t ∧ ∀ g, S.a g t = t ∨ S.a g t = -t
def Sys.Gamma (S : Sys) : Prop := ∃ t b v b' c, S.IsTraceZeroSquareRoot t b ∧ S.IsTraceZeroSquareRoot v b' ∧ IsComplexConjugation₄ c ∧ S.a c t = -t ∧ S.a c v = v ∧ v * t = -(t * v) ∧
  (∀ g, S.a g t = t ∨ S.a g t = -t) ∧
  ∀ g, S.a g t = t → ∃ m x y : ℤ, m ≠ 0 ∧ m • S.a g v = x • v + y • (t * v)
def Sys.IsModularSystem (S : Sys) : Prop := ∃ (l : ℕ) (_ : Fact l.Prime) (ι : Ql l ≃+* ℂ), Mod 1 ι ⊥ (up (S.ρ l))
namespace T
def NoCharacterOverRealField : Prop := ∀ (S : Sys) (l : ℕ) [Fact l.Prime] (k : Fld) (c : G) (χ : G → (Ql l)ˣ), S.SystemConsequences → S.Ord l →
  FiniteDimensional ℚ k → IsComplexConjugation₄ c → c ∈ Gal k → IsHom (Gal k) χ → ContinuousOn (fun g => (χ g : Ql l)) (Gal k) →
  ¬ ∀ g ∈ Gal k, (up (S.ρ l) g).val.charpoly.IsRoot (χ g)
def EndomorphismActionPieces : Prop := ∀ S : Sys, S.SystemConsequences → ((∀ g, ∃ f : S.E ≃+* S.E, ∀ x, S.a g x = f x) ∧ (∀ x, S.a 1 x = x) ∧
    (∀ g h x, S.a (g * h) x = S.a g (S.a h x)) ∧
    ∀ x, ∃ k : Fld, FiniteDimensional ℚ k ∧ ∀ g, g ∈ Gal k ↔ S.a g x = x) ∧
  ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (x : S.E) (b : ℤ), S.IsTraceZeroSquareRoot x b → (∀ g ∈ Gal k, S.a g x = x) →
    (∀ β : Ql l, β ^ 2 = b → (∃ s, S.IsEigenspaceAction (Gal k) x β s) ∧ ∀ s s', S.IsEigenspaceAction (Gal k) x β s → S.IsEigenspaceAction (Gal k) x (-β) s' → IsContinuousFinitelyRamified k s ∧
      (∀ g ∈ Gal k, (up (S.ρ l) g).val.charpoly = (s g).val.charpoly * (s' g).val.charpoly ∧
        2 * β * (s g).val.trace = β * (up (S.ρ l) g).val.trace + (S.tq l x * (up (S.ρ l) g).val).trace) ∧
      (IsQuadraticExtensionFld ⊥ k → (∀ g, g ∉ Gal k → S.a g x = -x) → IsInd ⊥ k s (up (S.ρ l)))) ∧
    ∀ β : ℤ_[l], β ^ 2 = b → (∃ s, S.IsEigenlatticeAction (Gal k) x β s) ∧ ∀ s, S.IsEigenlatticeAction (Gal k) x β s → S.IsEigenspaceAction (Gal k) x (zq l β) (up s)
def TraceFreePartSquare : Prop := ∀ (S : Sys) c u, S.SystemConsequences → S.IsRealNonscalarEndomorphism c u → ∃ u₀ b, S.IsTraceZeroSquareRoot u₀ b ∧ S.a c u₀ = u₀
def PieceOddDeterminant : Prop := ∀ (S : Sys) (x : S.E) (b : ℤ) (c : G), S.SystemConsequences → S.IsTraceZeroSquareRoot x b → IsComplexConjugation₄ c → S.a c x = x →
  ∀ (l : ℕ) [Fact l.Prime], (S.τ l x * (S.ρ l c).val).trace = 0
def WeightTwoCharIsCyclotomic : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (c : G) (s : Rep 2 (Ql l)), FiniteDimensional ℚ k → IsComplexConjugation₄ c → c ∈ Gal k →
  IsContinuousFinitelyRamified k s → InertiaEigenvaluesOneOrCyclotomic k s → IsPureOfWeight₅ 1 k s → (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ Ine P ⊓ Gal k,
    (s g).val.det = eps l g) ∧ ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal k ⊓ Gal N, (s g).val.det = eps l g
def CliffordStep : Prop := ∀ (S : Sys) (l : ℕ) [Fact l.Prime] c u b, S.SystemConsequences → S.Ord l → IsComplexConjugation₄ c → S.IsTraceZeroSquareRoot u b → S.a c u = u →
  ¬ PAb ⊥ (up (S.ρ l)) → S.Beta ∨ S.Gamma
def PiecesOrdinary : Prop := ∀ (S : Sys) (l : ℕ) [Fact l.Prime] (k : Fld) (x : S.E) (b : ℤ) (β : ℤ_[l]) (s s' : Rep 2 ℤ_[l]),
  S.SystemConsequences → S.Ord l → S.IsDistinguishedAt₂ l → S.IsTraceZeroSquareRoot x b → β ^ 2 = b → FiniteDimensional ℚ k → SplC l k → (∀ g ∈ Gal k, S.a g x = x) →
  S.IsEigenlatticeAction (Gal k) x β s → S.IsEigenlatticeAction (Gal k) x (-β) s' → (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ Ine P,
    (s g).val.det = ez l g) → IsOrdinaryDistinguished₂ k s
def SystemBigImage : Prop := ∀ (k M : Fld) (a : Ideal Zb → M) (B : Finset ℕ) (c : ℕ), TR k → IsIntegralPureCoefficients k M a (fun P => normOfPlaceUnder k P) B →
  (¬ ∃ K, IsQuadraticExtensionFld k K ∧ ∃ B' : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B' P → ¬ loc k P ≤ Gal K → a P = 0) →
  ∃ b : ℕ, ∀ (l : ℕ) [Fact l.Prime] (lam : M →+* ℚ_[l]) ρ, b < l → SplC l k → Bdd B c l → TotallyRealModularity.LatticeSystemMember k M a B lam ρ → Full k ρ
def OrdinaryFontaineMazurDescent : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (k k' : Fld) [NumberField k] (ι : Ql l ≃+* ℂ) (s : Rep 2 ℤ_[l]), C < l →
  TR k → TR k' → SolStep k k' → SplC l k' → IsContinuousFinitelyRamified k (up s) → (∀ g ∈ Gal k', (s g).val.det = ez l g) → IsOrdinaryDistinguished₂ k s → Full k' s →
  TotallyRealModularity.PrimeCyclicDescent.IsAttachedToWeightTwoForm (F := k) ι (EllipticTateModule.du s)
def WeightTwoModularity : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Fld) [NumberField k] (ι : Ql l ≃+* ℂ) (s : Rep 2 ℤ_[l]), TR k →
  IsHom (Gal k) s → IsPureOfWeight₅ 1 k (up s) → TotallyRealModularity.PrimeCyclicDescent.IsAttachedToWeightTwoForm (F := k) ι (EllipticTateModule.du s) → Mod 1 ι k (up s)
def GL2 : Prop := ∀ (k M : Fld) [NumberField k] (a d : Ideal Zb → M) (B : Finset ℕ), TR k → IsIntegralPureCoefficients k M a d B →
  ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ c : ℕ, ∃ b : ℕ, ∀ (l : ℕ) [Fact l.Prime] (lam : M →+* ℚ_[l]) (s : Rep 2 ℤ_[l])
    (ι : Ql l ≃+* ℂ), b < l → SplC l N → Bdd B c l → M2 k M a d B lam s → PAb k (up s) ∨ Mod 1 ι k (up s)
def HilbertNinetyCharacters : Prop := ∀ (F : Fld) (c : G) (η : G → Qbˣ), IsQuadraticExtensionFld ⊥ F → IsComplexConjugation₄ c → c ∉ Gal F → IsOpenKernelHom (Gal F) η →
  (∀ g ∈ Gal F, η g * η (c * g * c⁻¹) = 1) → ∃ χ : G → Qbˣ, IsOpenKernelHom (Gal F) χ ∧ ∀ g ∈ Gal F, χ g = η g * χ (c * g * c⁻¹)
def BetaCaseModular : Prop := ∀ S : Sys, S.SystemConsequences → S.Beta → S.IsModularSystem
def GammaCaseModular : Prop := ∀ S : Sys, S.SystemConsequences → S.Gamma → S.IsModularSystem
def I3 : Prop := ∀ S : Sys, S.Ok → (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ (l : ℕ) [Fact l.Prime], ∀ g ∈ Gal N, ∀ h ∈ Gal N,
  S.ρ l g * S.ρ l h = S.ρ l h * S.ρ l g) → S.IsModularSystem
def I4 : Prop := ∀ (S : Sys) c u, S.Ok → S.IsRealNonscalarEndomorphism c u → S.IsModularSystem
open CategoryTheory MonObj in
def GroupObjectToAbelianVariety : Prop := ∀ (A : Over (AlgebraicGeometry.Spec (.of ℚ))) [GrpObj A], IsAbelianSurface A →
  ∃ (A' : AV ℚ 2) (e : Additive (Pts A) ≃+ A'.Pt Qb), (∀ σ x, e (.ofMul (act σ x)) = A'.act σ (e (.ofMul x))) ∧
    (HasRealEndomorphism A → ∃ c φ, IsComplexConjugation₄ c ∧ A'.IsAlg Qb φ ∧ φ * A'.act c = A'.act c * φ ∧ ∀ m : ℤ, φ ≠ m)
def E3 : Prop := I3 → S3
def E4 : Prop := I4 → RealEndomorphismSurfaceModularity
end T
end AbelianSurfaceModularity
end
end
section
open CategoryTheory Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian CharactersWithLocalConditions AutomorphyLiftingStatement
open GoodReductionJacobian.RelativeGroupLaw
open scoped MonObj
noncomputable section
namespace AbelianSurfaceModularity.SystemToSurfaceStatement
attribute [local instance] MvPolynomial.gradedAlgebra

instance toQ (X : Scheme.{0}) : Subsingleton (X ⟶ Spec (.of ℚ)) :=
  ⟨fun _ _ => ext_to_Spec (CommRingCat.hom_ext (RingHom.ext_rat _ _))⟩

variable (A : Over (Spec (.of ℚ))) [GrpObj A]

@[reducible] def gr : GrpObj (Over.mk A.hom) := ‹GrpObj A›
attribute [local instance] gr

variable {A}

theorem proper (hA : IsAbelianSurface A) : IsProper A.hom := by
  obtain ⟨n, i, hi⟩ := hA.projective
  rw [show A.hom = i ≫ ProjSpace.π ℚ n from Subsingleton.elim _ _]
  infer_instance

theorem bundle (hA : IsAbelianSurface A) : AbelianSchemePropertyBundle ℚ A.hom where
  smooth := by have := hA.smooth; exact SmoothOfRelativeDimension.smooth 2 A.hom
  proper := proper hA
  connectedFibres s := by
    have := hA.connected.geometrically_connectedSpace (𝟙 _) (𝟙 _) A.hom (IsPullback.id_horiz A.hom)
    have h : A.hom.base ⁻¹' {s} = Set.univ := Set.eq_univ_of_forall fun x => Subsingleton.elim _ _
    rw [h]
    exact isConnected_univ
  hasGroupLaw := ⟨relativeGroupLawOfGrpObj ℚ A.hom⟩

theorem pres {X : Scheme.{0}} {f : X ⟶ Spec (.of ℚ)} {n : ℕ}
    (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℚ)) (hi : IsClosedImmersion i) :
    ∃ M : X.Modules, Scheme.Modules.IsInvertible M ∧ Scheme.Modules.ClosedImmersionBySections M f := by
  obtain rfl : i ≫ ProjSpace.π ℚ n = f := Subsingleton.elim _ _
  obtain ⟨L, P, h1, h2⟩ := ProjSpace.exists_projPresentation_toProj_eq_and_locallyTrivial i
  exact ⟨L, ⟨h2⟩, n, P, by rw [h1]; exact hi⟩

@[reducible] def av (hA : IsAbelianSurface A) (M : A.left.Modules) (h1 : Scheme.Modules.IsInvertible M)
    (h2 : Scheme.Modules.ClosedImmersionBySections M A.hom) : AV ℚ 2 where
  X := A.left
  f := A.hom
  L := relativeGroupLawOfGrpObj ℚ A.hom
  hc := (bundle hA).isCommutative _
  ab := bundle hA
  sm := hA.smooth
  M := M
  inv := h1
  amp := h2

variable (hA : IsAbelianSurface A) (M : A.left.Modules) (h1 : Scheme.Modules.IsInvertible M)
    (h2 : Scheme.Modules.ClosedImmersionBySections M A.hom)

def pe : Additive (Pts A) ≃+ (av hA M h1 h2).Pt Qb where
  toFun x := AlgPoints.ofPoint (overHomToSchemeHomOver (g := (pt Qbar).hom) (f := A.hom) x.toMul)
  invFun y := .ofMul (schemeHomOverToOverHom (AlgPoints.toPoint y))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem toPoint_pe_fst_eq_left (x : Pts A) : (AlgPoints.toPoint (pe hA M h1 h2 (.ofMul x))).1 = x.left := rfl

theorem pe_act_eq_act_pe (σ : Γ) (x : Additive (Pts A)) :
    pe hA M h1 h2 (.ofMul (act σ x.toMul)) = (av hA M h1 h2).act σ (pe hA M h1 h2 x) := rfl

end AbelianSurfaceModularity.SystemToSurfaceStatement
end
end
section
open CategoryTheory Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian CharactersWithLocalConditions AutomorphyLiftingStatement
open GoodReductionJacobian.RelativeGroupLaw
open scoped MonObj
noncomputable section
namespace AbelianSurfaceModularity.SystemToSurfaceStatement
attribute [local instance] gr

theorem exists_conj (K : Type) [Field K] [NumberField K] (ρ : K →+* ℝ) :
    ∃ (κ : K →+* Qb) (c : G), EllipticTateModule.IsComplexConjugation₄ c ∧ ∀ k, c (κ k) = κ k := by
  let κ : K →ₐ[ℚ] Qb := IsAlgClosed.lift
  let _ : Algebra K Qb := κ.toRingHom.toAlgebra
  let _ : Algebra K ℂ := (Complex.ofRealHom.comp ρ).toAlgebra
  have : IsScalarTower ℚ K Qb := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : Algebra.IsAlgebraic K Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  let φ : Qb →ₐ[K] ℂ := IsAlgClosed.lift
  let _ : Algebra Qb ℂ := φ.toRingHom.toAlgebra
  have : IsScalarTower ℚ Qb ℂ := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let χ : ℂ →ₐ[ℚ] ℂ := (starRingEnd ℂ).toRatAlgHom
  have hc : ∀ z, φ (χ.restrictNormal' Qb z) = star (φ z) := fun z => χ.restrictNormal_commutes Qb z
  refine ⟨κ.toRingHom, χ.restrictNormal' Qb, ⟨φ.toRingHom, hc⟩, fun k => φ.toRingHom.injective ?_⟩
  have h : φ (κ k) = ((ρ k : ℝ) : ℂ) := φ.commutes k
  exact (hc _).trans (by rw [show star (φ (κ.toRingHom k)) = star (φ (κ k)) from rfl, h]; simp; exact h.symm)

variable {A : Over (Spec (.of ℚ))} [GrpObj A] {K : Type} [Field K] [NumberField K]

abbrev BaseChangeToQbar₃ (A : Over (Spec (.of ℚ))) : Scheme.{0} := pullback A.hom (AV.sp ℚ Qb)
abbrev TT (A : Over (Spec (.of ℚ))) : Over (Spec (.of ℚ)) := Over.mk (pullback.fst A.hom (AV.sp ℚ Qb) ≫ A.hom)
def pr : TT A ⟶ A := Over.homMk (pullback.fst _ _) rfl
def kq (κ : K →+* Qb) : pt Qbar ⟶ pt K := Over.homMk (Spec.map (CommRingCat.ofHom κ)) (Subsingleton.elim _ _)
def qq (κ : K →+* Qb) : TT A ⟶ pt K :=
  Over.homMk (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom κ)) (Subsingleton.elim _ _)
def mk (v : TT A ⟶ A) : SchemeHomOver (pullback.snd A.hom (AV.sp ℚ Qb)) (pullback.snd A.hom (AV.sp ℚ Qb)) :=
  ⟨pullback.lift v.left (pullback.snd _ _) (Subsingleton.elim _ _), pullback.lift_snd _ _ _⟩
def PointAsOverHom (y : Spec (.of Qb) ⟶ BaseChangeToQbar₃ A) : pt Qbar ⟶ TT A := Over.homMk y (Subsingleton.elim _ _)
def sec (X : pt Qbar ⟶ A) : Spec (.of Qb) ⟶ BaseChangeToQbar₃ A := pullback.lift X.left (𝟙 _) (Subsingleton.elim _ _)
def F (u : A ⨯ pt K ⟶ A) (κ : K →+* Qb) (X : Pts A) : Pts A := prod.lift X (kq κ) ≫ u

theorem fst_mk (v : TT A ⟶ A) (y : Spec (.of Qb) ⟶ BaseChangeToQbar₃ A) :
    y ≫ (mk v).1 ≫ pullback.fst _ _ = (PointAsOverHom y ≫ v).left := by
  show y ≫ pullback.lift _ _ _ ≫ _ = y ≫ v.left
  rw [pullback.lift_fst]

theorem Yh_sec_comp_pr (X : pt Qbar ⟶ A) : PointAsOverHom (sec X) ≫ pr = X :=
  Over.OverMorphism.ext (pullback.lift_fst _ _ _)

theorem Yh_comp_qq_eq_kq (κ : K →+* Qb) (y : Spec (.of Qb) ⟶ BaseChangeToQbar₃ A) (hy : y ≫ pullback.snd _ _ = 𝟙 _) :
    PointAsOverHom y ≫ qq κ = kq κ := Over.OverMorphism.ext (by
  simp [PointAsOverHom, qq, kq, reassoc_of% hy])

theorem v_eval (u : A ⨯ pt K ⟶ A) (κ : K →+* Qb) (y : Spec (.of Qb) ⟶ BaseChangeToQbar₃ A) (hy : y ≫ pullback.snd _ _ = 𝟙 _) :
    PointAsOverHom y ≫ prod.lift pr (qq κ) ≫ u = F u κ (PointAsOverHom y ≫ pr) := by
  rw [← Category.assoc, prod.comp_lift, Yh_comp_qq_eq_kq _ _ hy, F]

theorem F_one (u : A ⨯ pt K ⟶ A) (κ : K →+* Qb) (hu : prod.lift 1 (𝟙 _) ≫ u = 1) : F u κ 1 = 1 := by
  have : prod.lift (1 : pt Qbar ⟶ A) (kq κ) = kq κ ≫ prod.lift 1 (𝟙 _) := by
    rw [prod.comp_lift, MonObj.comp_one, Category.comp_id]
  rw [F, this, Category.assoc, hu, MonObj.comp_one]

theorem F_act (u : A ⨯ pt K ⟶ A) (κ : K →+* Qb) (c : G) (hc : ∀ k, c (κ k) = κ k) (X : Pts A) :
    F u κ (act c X) = act c (F u κ X) := by
  have hk : Over.homMk (V := pt Qbar) (Spec.map (CommRingCat.ofHom (c : Qbar →+* Qbar)))
      (Subsingleton.elim _ _) ≫ kq κ = kq κ := by
    refine Over.OverMorphism.ext ?_
    simp only [kq, Over.comp_left, Over.homMk_left]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext hc
  simp only [F, act]
  rw [← Category.assoc, prod.comp_lift, hk]

theorem epi_W (κ : K →+* Qb) : Epi (prod.lift pr (qq κ) : TT A ⟶ A ⨯ pt K) := by
  let sn := (prod.snd : A ⨯ pt K ⟶ pt K).left
  let b := Spec.map (CommRingCat.ofHom κ)
  have hb : Flat b ∧ Surjective b := (flat_and_surjective_SpecMap_iff _).2 (by
    let _ := κ.toAlgebra
    exact (RingHom.faithfullyFlat_algebraMap_iff).2 inferInstance)
  have := hb.1
  have := hb.2
  have e1 : Epi (pullback.fst sn b) := Flat.epi_of_flat_of_surjective (pullback.fst sn b)
  let p1 : Over.mk (pullback.fst sn b ≫ (A ⨯ pt K).hom) ⟶ A ⨯ pt K := Over.homMk (pullback.fst sn b) rfl
  have : Epi p1 := @Over.epi_of_epi_left _ _ _ _ _ p1 e1
  let h : pullback sn b ⟶ BaseChangeToQbar₃ A := pullback.lift (pullback.fst sn b ≫ (prod.fst : A ⨯ pt K ⟶ A).left)
    (pullback.snd sn b) (Subsingleton.elim _ _)
  let hO : Over.mk (pullback.fst sn b ≫ (A ⨯ pt K).hom) ⟶ TT A := Over.homMk h (Subsingleton.elim _ _)
  have : hO ≫ prod.lift pr (qq κ) = p1 := by
    refine Limits.prod.hom_ext ?_ ?_
    · rw [Category.assoc, prod.lift_fst]
      exact Over.OverMorphism.ext (pullback.lift_fst _ _ _)
    · rw [Category.assoc, prod.lift_snd]
      refine Over.OverMorphism.ext ?_
      simp only [qq, hO, p1, h, Over.comp_left, Over.homMk_left]
      rw [pullback.lift_snd_assoc]
      exact (pullback.condition).symm
  exact epi_of_epi_fac this

end AbelianSurfaceModularity.SystemToSurfaceStatement
end
end
section
open CategoryTheory Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian CharactersWithLocalConditions AutomorphyLiftingStatement
open GoodReductionJacobian.RelativeGroupLaw
open scoped MonObj
noncomputable section
namespace AbelianSurfaceModularity
namespace SystemToSurfaceStatement
attribute [local instance] gr
variable {A : Over (Spec (.of ℚ))} [GrpObj A] {K : Type} [Field K] [NumberField K]

theorem one_left {t t' : Spec (.of Qb) ⟶ Spec (.of ℚ)} (h : t = t') :
    (1 : Over.mk t ⟶ Over.mk A.hom).left = (1 : Over.mk t' ⟶ Over.mk A.hom).left := by
  subst h; rfl

theorem mk_fst (v : TT A ⟶ A) : (mk v).1 ≫ pullback.fst _ _ = v.left := pullback.lift_fst _ _ _

abbrev bt (u : A ⨯ pt K ⟶ A) (κ : K →+* Qb) := mk (prod.lift pr (qq κ) ≫ u)

variable (hA : IsAbelianSurface A) (M : A.left.Modules) (h1 : Scheme.Modules.IsInvertible M)
    (h2 : Scheme.Modules.ClosedImmersionBySections M A.hom) (u : A ⨯ pt K ⟶ A) (κ : K →+* Qb)

theorem schemeHomOverComp_one_family_eq_one (hu : prod.lift 1 (𝟙 _) ≫ u = 1) :
    NeronModelInfra.schemeHomOverComp (((av hA M h1 h2).BaseChangedGroupLaw Qb).one (𝟙 _)) (bt u κ) =
      ((av hA M h1 h2).BaseChangedGroupLaw Qb).one (𝟙 _) := by
  obtain ⟨y, hy⟩ : ∃ y, y = ((av hA M h1 h2).BaseChangedGroupLaw Qb).one (𝟙 _) := ⟨_, rfl⟩
  rw [← hy]
  have hs : y.1 ≫ pullback.snd _ _ = 𝟙 _ := y.2
  have hf : PointAsOverHom y.1 ≫ pr = 1 := Over.OverMorphism.ext (by
    rw [hy]
    exact (pullback.lift_fst _ _ _).trans (one_left (Subsingleton.elim _ _)))
  refine Subtype.ext (pullback.hom_ext ?_ ?_)
  · show (y.1 ≫ (bt u κ).1) ≫ _ = y.1 ≫ _
    rw [Category.assoc, fst_mk, v_eval u κ y.1 hs, hf, F_one u κ hu]
    exact (congrArg Over.Hom.left hf).symm
  · show (y.1 ≫ (bt u κ).1) ≫ _ = y.1 ≫ _
    rw [Category.assoc, (bt u κ).2]

theorem apply_pe_eq_pe_F_of_ind {φ : (av hA M h1 h2).Pt Qb → (av hA M h1 h2).Pt Qb} (hφ : (av hA M h1 h2).Ind Qb (bt u κ) φ)
    (X : Pts A) : φ (pe hA M h1 h2 (.ofMul X)) = pe hA M h1 h2 (.ofMul (F u κ X)) := by
  have h3 := hφ (pe hA M h1 h2 (.ofMul X)) (sec X) (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _)
  rw [fst_mk, v_eval u κ (sec X) (pullback.lift_snd _ _ _), Yh_sec_comp_pr] at h3
  exact AlgPoints.toPoint_injective (Subtype.ext h3.symm)

theorem not_int (hc : ((av hA M h1 h2).BaseChangedGroupLaw Qb).IsCommutative)
    (ab : AbelianSchemePropertyBundle Qb ((av hA M h1 h2).fK Qb)) {φ : Module.End ℤ ((av hA M h1 h2).Pt Qb)}
    (hφ : (av hA M h1 h2).Ind Qb (bt u κ) φ) (m : ℤ) (hm : φ = m) : u = prod.fst ^ m := by
  have hFm : ∀ X, F u κ X = X ^ m := fun X => by
    have h3 := apply_pe_eq_pe_F_of_ind hA M h1 h2 u κ hφ X
    have h4 : pe hA M h1 h2 (.ofMul (F u κ X)) = pe hA M h1 h2 (.ofMul (X ^ m)) := by
      rw [← h3, hm, ofMul_zpow, map_zsmul, Module.End.intCast_apply]
    exact Additive.ofMul.injective ((pe hA M h1 h2).injective h4)
  have hb : bt u κ = mk (pr ^ m) := RelativeGroupLaw.eq_of_forall_isTorsionPoint_pow_schemeHomOverComp_eq Qb _
    ((av hA M h1 h2).BaseChangedGroupLaw Qb) hc ab 2 Nat.prime_two (by norm_num) _ _ fun j x _ =>
      Subtype.ext (pullback.hom_ext (by
        show (x.1 ≫ (bt u κ).1) ≫ _ = (x.1 ≫ (mk (pr ^ m)).1) ≫ _
        rw [Category.assoc, Category.assoc, fst_mk, fst_mk, v_eval u κ _ x.2, hFm, ← GrpObj.comp_zpow]) (by
        show (x.1 ≫ (bt u κ).1) ≫ _ = (x.1 ≫ (mk (pr ^ m)).1) ≫ _
        rw [Category.assoc, Category.assoc, (bt u κ).2, (mk (pr ^ m)).2]))
  have hv : prod.lift pr (qq κ) ≫ u = pr ^ m := Over.OverMorphism.ext (by
    rw [← mk_fst, ← mk_fst (pr ^ m), ← hb])
  have := epi_W (A := A) κ
  rw [← cancel_epi (prod.lift pr (qq κ)), hv, GrpObj.comp_zpow, prod.lift_fst]

end SystemToSurfaceStatement
open SystemToSurfaceStatement in
attribute [local instance] gr in
theorem groupObjectToAbelianVariety_of_baseChange (hB : T.AbelianBaseChangeBasics) : T.GroupObjectToAbelianVariety := by
  intro A _ hA
  obtain ⟨n, i, hi⟩ := hA.projective
  obtain ⟨M, h1, h2⟩ := pres (f := A.hom) i hi
  refine ⟨av hA M h1 h2, pe hA M h1 h2, fun σ x => pe_act_eq_act_pe hA M h1 h2 σ (.ofMul x), ?_⟩
  rintro ⟨K, _, _, ρ, u, hu1, hu2⟩
  obtain ⟨κ, c, hc, hk⟩ := exists_conj K ρ
  obtain ⟨hcm, ab, -, -, -, -, -, hind, -⟩ := hB ℚ 2 (av hA M h1 h2) Qb
  have hb : IsHomE ((av hA M h1 h2).BaseChangedGroupLaw Qb) (bt u κ) := fun t x y =>
    ab.schemeHomOverComp_mul_eq_mul_of_schemeHomOverComp_one_eq_one ab _ _ _ (schemeHomOverComp_one_family_eq_one hA M h1 h2 u κ hu1) t x y
  obtain ⟨φ, hφ⟩ := hind _ hb
  have h5 : ∀ X : Pts A, φ ((av hA M h1 h2).act c (pe hA M h1 h2 (.ofMul X))) =
      (av hA M h1 h2).act c (φ (pe hA M h1 h2 (.ofMul X))) := fun X => by
    rw [← pe_act_eq_act_pe hA M h1 h2 c (.ofMul X), apply_pe_eq_pe_F_of_ind hA M h1 h2 u κ hφ, apply_pe_eq_pe_F_of_ind hA M h1 h2 u κ hφ,
      ← pe_act_eq_act_pe hA M h1 h2 c (.ofMul (F u κ X))]
    exact congrArg _ (congrArg _ (F_act u κ c hk X))
  refine ⟨c, φ, hc, ⟨_, hb, hφ⟩, LinearMap.ext fun x => ?_, fun m hm =>
    hu2 m (not_int hA M h1 h2 u κ hcm ab hφ m hm)⟩
  obtain ⟨X, rfl⟩ := (pe hA M h1 h2).surjective x
  exact h5 X.toMul

end AbelianSurfaceModularity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Matrix Kronecker
noncomputable section
namespace AbelianSurfaceModularity.IsIntegralPureCoefficients
section
variable {K Γ : Type} [Field K] [Group Γ]
def cj (r : Γ →* GL (Fin 2) K) (g : Γ) (x : SquareMatrix₄ 2 K) : SquareMatrix₄ 2 K := (r g).val * x * (r g⁻¹).val
structure Dat (r : Γ →* GL (Fin 2) K) (Λ : Subring (SquareMatrix₄ 2 K)) (u : SquareMatrix₄ 2 K) (b : ℤ) : Prop where
  fin : ∃ H : Subgroup Γ, H.Normal ∧ H.FiniteIndex ∧ ∀ h ∈ H, ∃ μ : K, (r h).val = μ • (1 : SquareMatrix₄ 2 K)
  stab : ∀ g, ∀ x ∈ Λ, cj r g x ∈ Λ
  tr : ∀ x ∈ Λ, ∃ n : ℤ, 2 * x.trace = n
  mem : u ∈ Λ
  ne : b ≠ 0
  sq : u * u = b
  tr0 : u.trace = 0
def IsStableAxis (r : Γ →* GL (Fin 2) K) (Λ : Subring (SquareMatrix₄ 2 K)) (t : SquareMatrix₄ 2 K) : Prop :=
  t ∈ Λ ∧ t.trace = 0 ∧ (∃ b : ℤ, b ≠ 0 ∧ t * t = b) ∧ ∀ g, cj r g t = t ∨ cj r g t = -t
def Lift (r : Γ →* GL (Fin 2) K) (Λ : Subring (SquareMatrix₄ 2 K)) : Prop :=
  ∀ g, ∃ μ : K, μ ≠ 0 ∧ μ • (r g).val ∈ Λ
end
def StableAxisAlternative : Prop := ∀ (K Γ : Type) [Field K] [CharZero K] [IsAlgClosed K] [Group Γ] (r : Γ →* GL (Fin 2) K) Λ u b,
  Dat r Λ u b → (∃ t, IsStableAxis r Λ t ∧ ∀ g, cj r g u = u → cj r g t = t) ∨
    ∃ j ∈ Λ, j.trace = 0 ∧ u * j = -(j * u) ∧ ∃ b' : ℤ, b' ≠ 0 ∧ j * j = b'
def LF : Prop := ∀ (K Γ : Type) [Field K] [CharZero K] [IsAlgClosed K] [Group Γ] (r : Γ →* GL (Fin 2) K) Λ u b,
  Dat r Λ u b → ∀ j ∈ Λ, j.trace = 0 → u * j = -(j * u) → ∀ b' : ℤ, b' ≠ 0 → j * j = b' → Lift r Λ
def LiftedOrderStructure : Prop := ∀ (K Γ : Type) [Field K] [CharZero K] [IsAlgClosed K] [Group Γ] (r : Γ →* GL (Fin 2) K) Λ u b,
  Dat r Λ u b → Lift r Λ → ∀ (Γ' : Subgroup Γ) (c : Γ) (μ : K), c ∉ Γ' → (r c).val = μ • u →
  (∀ g, g ∉ Γ' → (r g).val.trace = 0 ∧ g * c ∈ Γ') → (∀ g, cj r g u = u) ∨
    ∃ t, IsStableAxis r Λ t ∧ cj r c t = -t ∧ u * t = -(t * u) ∧
      ∀ g, cj r g t = t → ∃ m x y : ℤ, m ≠ 0 ∧ m • cj r g u = x • u + y • (t * u)
def QuaternionAlternative : Prop := ∀ (K Γ : Type) [Field K] [CharZero K] [IsAlgClosed K] [Group Γ] (r : Γ →* GL (Fin 2) K) Λ u b,
  Dat r Λ u b → Lift r Λ → (∃ t, IsStableAxis r Λ t) ∨ ∃ I ∈ Λ, ∃ J ∈ Λ, ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧ I * J = -(J * I) ∧
    I * I = ((-m ^ 2 : ℤ) : SquareMatrix₄ 2 K) ∧ (J * J = ((-n ^ 2 : ℤ) : SquareMatrix₄ 2 K) ∨ J * J = ((-3 * n ^ 2 : ℤ) : SquareMatrix₄ 2 K))
def DL : Prop := ∀ (K Γ : Type) [Field K] [CharZero K] [IsAlgClosed K] [Group Γ] (r w : Γ →* GL (Fin 2) K) (e : Γ →* Kˣ)
  (c : Γ) (u : SquareMatrix₄ 2 K) (b : ℤ),
  (∀ g, (r g).val.trace * (w g).val.trace = e g * ((r g⁻¹).val.trace * (w g⁻¹).val.trace)) →
  (∀ g, ((r g).val ⊗ₖ (w g).val).det = (e g : K) ^ 2) →
  (∀ m : SquareMatrix₄ 2 K, (∀ h, r h = 1 → (w h).val.det = e h → (m * (w h).val).trace = 0) → m = 0) →
  (r (c * c)).val ⊗ₖ (w (c * c)).val = 1 → e c = -1 → b ≠ 0 → u * u = b → u.trace = 0 → cj r c u = u →
  (u * (r c).val).trace * (w c).val.trace = 0 → (∃ μ : K, (r c).val = μ • (1 : SquareMatrix₄ 2 K)) ∨
  ∃ (Γ' : Subgroup Γ) (μ : K), c ∉ Γ' ∧ (r c).val = μ • u ∧ ∀ g, g ∉ Γ' → (r g).val.trace = 0 ∧ g * c ∈ Γ'
def LocalQuaternionPairCondition : Prop := ∀ (p : ℕ) [Fact p.Prime] (I J c : SquareMatrix₄ 4 ℤ_[p]) (m n : ℤ), m ≠ 0 → n ≠ 0 → I * J = -(J * I) →
  I * I = ((-m ^ 2 : ℤ) : SquareMatrix₄ 4 ℤ_[p]) → (p = 2 ∧ J * J = ((-n ^ 2 : ℤ) : SquareMatrix₄ 4 ℤ_[p]) ∨
    p = 3 ∧ J * J = ((-3 * n ^ 2 : ℤ) : SquareMatrix₄ 4 ℤ_[p])) → I * c = c * I → J * c = c * J → c * c = 1 → c.trace = 0 → False
def RankTwoPiecesComparison : Prop := ∀ (K Γ : Type) [Field K] [CharZero K] (H : Set Γ) (ρ : Γ → SquareMatrix₄ 4 K) (s s' : Γ → SquareMatrix₄ 2 K)
  (j j' : Matrix (Fin 4) (Fin 2) K) (u u' : SquareMatrix₄ 4 K) (β : K), β ≠ 0 → Function.Injective j.mulVec →
  Function.Injective j'.mulVec → u * j = β • j → u * j' = (-β) • j' → (∀ h ∈ H, ρ h * j = j * s h) →
  (∀ h ∈ H, ρ h * j' = j' * s' h) → Submodule.span K (s '' H) = ⊤ → (∀ h ∈ H, u' * ρ h = ρ h * u') →
  u' * u' = β ^ 2 • (1 : SquareMatrix₄ 4 K) → u'.trace = 0 → u' = u ∨ u' = -u ∨
  ∃ Φ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K ≃ₐ[K] SquareMatrix₄ 4 K, (∀ x, (Φ x).trace = x.trace ∧ (Φ x).det = x.det) ∧
    ∀ h ∈ H, ρ h = Φ ((1 : SquareMatrix₄ 2 K) ⊗ₖ s h)
def TensorFactorization : Prop := ∀ (K Γ : Type) [Field K] [CharZero K] [Group Γ] (H : Subgroup Γ) (ρ : Γ →* GL (Fin 4) K)
  (s : Γ → SquareMatrix₄ 2 K) (Φ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K ≃ₐ[K] SquareMatrix₄ 4 K), H.Normal →
  Submodule.span K (s '' H) = ⊤ → (∀ h ∈ H, (ρ h).val = Φ ((1 : SquareMatrix₄ 2 K) ⊗ₖ s h)) →
  (∀ x : SquareMatrix₄ 4 K, (∀ h ∈ H, x * (ρ h).val = (ρ h).val * x) → ∃ y : SquareMatrix₄ 2 K, x = Φ (y ⊗ₖ (1 : SquareMatrix₄ 2 K))) ∧
  (∀ g, ∃ r w : GL (Fin 2) K, (ρ g).val = Φ (r.val ⊗ₖ w.val)) ∧
  ∀ r w m : SquareMatrix₄ 2 K, w ≠ 0 → r ⊗ₖ w = (1 : SquareMatrix₄ 2 K) ⊗ₖ m → ∃ μ : K, r = μ • (1 : SquareMatrix₄ 2 K)
def GaloisNonPotentiallyAbelianStructure : Prop := ∀ (S : Sys) (l : ℕ) [Fact l.Prime] (u : S.E) (b : ℤ), S.SystemConsequences → S.IsTraceZeroSquareRoot u b → ¬ PAb ⊥ (up (S.ρ l)) →
  ∃ (N : Fld) (β : Ql l) (s s' : Rep 2 (Ql l)), (Gal N).Normal ∧ (Gal N).FiniteIndex ∧ (∀ g ∈ Gal N, S.a g u = u) ∧
    β ^ 2 = b ∧ S.IsEigenspaceAction (Gal N) u β s ∧ S.IsEigenspaceAction (Gal N) u (-β) s' ∧
    Submodule.span (Ql l) ((fun g => (s g).val) '' Gal N) = ⊤ ∧
    ((∀ h ∈ Gal N, (s h).val.det ^ 2 = eps l h ^ 2) → ∀ m : SquareMatrix₄ 2 (Ql l),
      (∀ h ∈ Gal N, (s h).val.det = eps l h → (m * (s h).val).trace = 0) → m = 0)
end AbelianSurfaceModularity.IsIntegralPureCoefficients
end
end
section
open scoped Matrix Kronecker
noncomputable section
namespace AbelianSurfaceModularity.IsIntegralPureCoefficients
variable {K Γ E : Type} [Field K] [Group Γ] [Ring E] (Φ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K ≃ₐ[K] SquareMatrix₄ 4 K)

def kl : SquareMatrix₄ 2 K →+* SquareMatrix₄ 4 K where
  toFun y := Φ (y ⊗ₖ (1 : SquareMatrix₄ 2 K))
  map_one' := by simp
  map_mul' x y := by rw [← map_mul, ← Matrix.mul_kronecker_mul, one_mul]
  map_zero' := by simp
  map_add' x y := by rw [Matrix.add_kronecker, map_add]

def kk : Γ × GL (Fin 2) K × GL (Fin 2) K →* SquareMatrix₄ 4 K where
  toFun x := Φ (x.2.1.val ⊗ₖ x.2.2.val)
  map_one' := by simp
  map_mul' x y := by simp [Matrix.mul_kronecker_mul]

def KroneckerGraphSubgroup (ρ : Γ →* GL (Fin 4) K) : Subgroup (Γ × GL (Fin 2) K × GL (Fin 2) K) :=
  ((Units.coeHom _).comp (ρ.comp (MonoidHom.fst _ _))).eqLocus (kk Φ)
variable (ρ : Γ →* GL (Fin 4) K)
def pG : KroneckerGraphSubgroup Φ ρ →* Γ := (MonoidHom.fst _ _).comp (Subgroup.subtype _)
def pr : KroneckerGraphSubgroup Φ ρ →* GL (Fin 2) K := (MonoidHom.fst _ _).comp ((MonoidHom.snd _ _).comp (Subgroup.subtype _))
def pw : KroneckerGraphSubgroup Φ ρ →* GL (Fin 2) K := (MonoidHom.snd _ _).comp ((MonoidHom.snd _ _).comp (Subgroup.subtype _))
variable {Φ ρ}
lemma eq (x : KroneckerGraphSubgroup Φ ρ) : (ρ (pG Φ ρ x)).val = Φ ((pr Φ ρ x).val ⊗ₖ (pw Φ ρ x).val) := x.2

lemma kl_inj : Function.Injective (kl Φ) := RingHom.injective _

lemma kroneckerLeft_conj_mul (x : KroneckerGraphSubgroup Φ ρ) (y : SquareMatrix₄ 2 K) : kl Φ (cj (pr Φ ρ) x y) * (ρ (pG Φ ρ x)).val = (ρ (pG Φ ρ x)).val * kl Φ y := by
  rw [eq]
  show Φ _ * Φ _ = Φ _ * Φ _
  rw [← map_mul, ← map_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, cj, map_inv]
  simp [mul_assoc]

lemma act {τ : E →+* SquareMatrix₄ 4 K} {a : Γ → E → E} (eqv : ∀ g x, τ (a g x) * (ρ g).val = (ρ g).val * τ x)
    (x : KroneckerGraphSubgroup Φ ρ) {z : E} {y : SquareMatrix₄ 2 K} (h : τ z = kl Φ y) : τ (a (pG Φ ρ x) z) = kl Φ (cj (pr Φ ρ) x y) :=
  (Units.mul_left_inj (ρ (pG Φ ρ x))).1 (by rw [eqv, kroneckerLeft_conj_mul, h])

def HasIntegerSquareTraceZero (τ : E →+* SquareMatrix₄ 4 K) (t : E) : Prop := (∃ b : ℤ, b ≠ 0 ∧ t * t = b) ∧ (τ t).trace = 0

theorem mid (hBJ : StableAxisAlternative) (hLF : LF) (hGM : LiftedOrderStructure) (hHQ : QuaternionAlternative) (hDL : DL) [CharZero K] [IsAlgClosed K]
    (τ : E →+* SquareMatrix₄ 4 K) (a : Γ → E → E) (e : Γ →* Kˣ) (H : Subgroup Γ) (s : Γ → GL (Fin 2) K) (c : Γ) (u : E) (b : ℤ)
    (y : SquareMatrix₄ 2 K) (inj : Function.Injective τ) (eqv : ∀ g x, τ (a g x) * (ρ g).val = (ρ g).val * τ x)
    (hΦ : ∀ x, (Φ x).trace = x.trace ∧ (Φ x).det = x.det) (trZ : ∀ x, ∃ n : ℤ, (τ x).trace = n)
    (hn : H.Normal) (hf : H.FiniteIndex) (hH : ∀ h ∈ H, (ρ h).val = Φ ((1 : SquareMatrix₄ 2 K) ⊗ₖ (s h).val))
    (sur : ∀ g, ∃ r w : GL (Fin 2) K, (ρ g).val = Φ (r.val ⊗ₖ w.val))
    (sc : ∀ r w m : SquareMatrix₄ 2 K, w ≠ 0 → r ⊗ₖ w = (1 : SquareMatrix₄ 2 K) ⊗ₖ m → ∃ μ : K, r = μ • (1 : SquareMatrix₄ 2 K))
    (dual : ∀ g, (ρ g).val.trace = e g * (ρ g⁻¹).val.trace) (det : ∀ g, (ρ g).val.det = (e g : K) ^ 2)
    (sp : ∀ m : SquareMatrix₄ 2 K, (∀ h ∈ H, (s h).val.det = e h → (m * (s h).val).trace = 0) → m = 0)
    (cc : c * c = 1) (ec : e c = -1) (hy : τ u = kl Φ y) (b0 : b ≠ 0) (uu : u * u = b) (u0 : (τ u).trace = 0)
    (cu : a c u = u) (od : (τ u * (ρ c).val).trace = 0) :
    (∃ t, HasIntegerSquareTraceZero τ t ∧ a c t = t ∧ ∀ g, a g t = t ∨ a g t = -t) ∨
    (∃ t, HasIntegerSquareTraceZero τ t ∧ a c t = -t ∧ u * t = -(t * u) ∧ (∀ g, a g t = t ∨ a g t = -t) ∧
      ∀ g, a g t = t → ∃ m x y : ℤ, m ≠ 0 ∧ m • a g u = x • u + y • (t * u)) ∨
    ∃ (I J : E) (m n : ℤ), m ≠ 0 ∧ n ≠ 0 ∧ I * J = -(J * I) ∧ I * I = ((-m ^ 2 : ℤ) : E) ∧
      (J * J = ((-n ^ 2 : ℤ) : E) ∨ J * J = ((-3 * n ^ 2 : ℤ) : E)) ∧ a c I = I ∧ a c J = J := by
  have su : Function.Surjective (pG Φ ρ) := fun g => by
    obtain ⟨r, w, h⟩ := sur g
    exact ⟨⟨(g, r, w), h⟩, rfl⟩
  have tk : ∀ z, (kl Φ z).trace = 2 * z.trace := fun z => by
    show (Φ _).trace = _
    rw [(hΦ _).1, Matrix.trace_kronecker]; simp [mul_comm]
  let Λ : Subring (SquareMatrix₄ 2 K) := τ.range.comap (kl Φ)
  obtain ⟨C, rfl⟩ := su c
  have fx : ∀ {z y'} (_ : τ z = kl Φ y') x, (a (pG Φ ρ x) z = z ↔ cj (pr Φ ρ) x y' = y') ∧
      (a (pG Φ ρ x) z = -z ↔ cj (pr Φ ρ) x y' = -y') := fun h x => by
    rw [← inj.eq_iff, ← inj.eq_iff, act eqv x h, map_neg, h, ← map_neg, kl_inj.eq_iff, kl_inj.eq_iff]
    exact ⟨Iff.rfl, Iff.rfl⟩
  have yy : y * y = b := kl_inj (Φ := Φ) (by rw [map_mul, ← hy, ← map_mul, uu]; simp)
  have y0 : y.trace = 0 := by have := tk y; rw [← hy, u0] at this; simpa using this
  have D : Dat (pr Φ ρ) Λ y b := by
    refine ⟨⟨H.comap (pG Φ ρ), hn.comap _, ⟨by rw [Subgroup.index_comap_of_surjective _ su]; exact hf.1⟩, fun h hh => ?_⟩,
      fun g x ⟨z, hz⟩ => ⟨_, act eqv g hz⟩, fun x ⟨z, hz⟩ => by rw [← tk, ← hz]; exact trZ z, ⟨u, hy⟩, b0, yy, y0⟩
    exact sc _ _ _ (Units.ne_zero _) (Φ.injective ((eq h).symm.trans (hH _ hh)))
  have ax : ∀ t, IsStableAxis (pr Φ ρ) Λ t → ∃ z, τ z = kl Φ t ∧ HasIntegerSquareTraceZero τ z ∧ ∀ g, a g z = z ∨ a g z = -z := by
    rintro t ⟨⟨z, hz⟩, t0, ⟨b', hb, tt⟩, hg⟩
    refine ⟨z, hz, ⟨⟨b', hb, inj (by rw [map_mul, hz, ← map_mul, tt]; simp)⟩, by rw [hz, tk, t0, mul_zero]⟩, fun g => ?_⟩
    obtain ⟨x, rfl⟩ := su g
    exact (hg x).imp (fx hz x).1.2 (fx hz x).2.2
  have cy := (fx hy C).1.1 cu
  rcases hBJ K _ _ _ _ _ D with ⟨t, ht, h⟩ | ⟨j, hj, j0, uj, b', hb', jj⟩
  · obtain ⟨z, hz, q, g⟩ := ax t ht
    exact .inl ⟨z, q, (fx hz C).1.2 (h C cy), g⟩
  have L := hLF K _ _ _ _ _ D j hj j0 uj b' hb' jj
  have tr : ∀ x, (ρ (pG Φ ρ x)).val.trace = (pr Φ ρ x).val.trace * (pw Φ ρ x).val.trace := fun x => by
    rw [eq, (hΦ _).1, Matrix.trace_kronecker]
  rcases hDL K _ (pr Φ ρ) (pw Φ ρ) (e.comp (pG Φ ρ)) C y b (fun g => by rw [← tr, ← tr, dual, map_inv (pG Φ ρ)]; rfl)
    (fun g => by rw [← (hΦ _).2, ← eq, det]; rfl)
    (fun m hm => sp m fun h hh hd => hm ⟨(h, 1, s h), hH h hh⟩ rfl hd)
    (Φ.injective (by rw [← eq, map_mul, cc]; simp)) ec b0 yy y0 cy
    (by rw [← od, hy, eq, ← Matrix.trace_kronecker, ← (hΦ _).1]; congr 1
        show _ = Φ _ * Φ _
        rw [← map_mul, ← Matrix.mul_kronecker_mul, one_mul]) with ⟨μ, h⟩ | ⟨Γ', μ, h1, h2, h3⟩
  · have al : ∀ x, cj (pr Φ ρ) C x = x := fun x => by
      have : (pr Φ ρ C).val * x = x * (pr Φ ρ C).val := by rw [h]; simp
      rw [cj, this, map_inv]; simp
    rcases hHQ K _ _ _ _ _ D L with ⟨t, ht⟩ | ⟨I, ⟨i, hi⟩, J, ⟨k, hk⟩, m, n, hm, hn, p1, p2, p3⟩
    · obtain ⟨z, hz, q, g⟩ := ax t ht
      exact .inl ⟨z, q, (fx hz C).1.2 (al t), g⟩
    refine .inr (.inr ⟨i, k, m, n, hm, hn, inj ?_, inj ?_, p3.imp (fun p => inj ?_) fun p => inj ?_,
      (fx hi C).1.2 (al _), (fx hk C).1.2 (al _)⟩)
    · rw [map_neg, map_mul, map_mul, hi, hk, ← map_mul, ← map_mul, p1, map_neg]
    · rw [map_mul, hi, ← map_mul, p2, map_intCast, map_intCast]
    · rw [map_mul, hk, ← map_mul, p, map_intCast, map_intCast]
    · rw [map_mul, hk, ← map_mul, p, map_intCast, map_intCast]
  rcases hGM K _ _ _ _ _ D L Γ' C μ h1 h2 h3 with h | ⟨t, ht, p1, p2, p3⟩
  · refine .inl ⟨u, ⟨⟨b, b0, uu⟩, u0⟩, cu, fun g => ?_⟩
    obtain ⟨x, rfl⟩ := su g
    exact .inl ((fx hy x).1.2 (h x))
  obtain ⟨z, hz, q, g⟩ := ax t ht
  refine .inr (.inl ⟨z, q, (fx hz C).2.2 p1, inj ?_, g, fun g hg => ?_⟩)
  · rw [map_neg, map_mul, map_mul, hy, hz, ← map_mul, ← map_mul, p2, map_neg]
  obtain ⟨x, rfl⟩ := su g
  obtain ⟨m, v, w, hm, h⟩ := p3 x ((fx hz x).1.1 hg)
  refine ⟨m, v, w, hm, inj ?_⟩
  rw [map_zsmul, act eqv x hy, ← map_zsmul, h]
  simp only [map_add, map_zsmul, map_mul, hy, hz]
end AbelianSurfaceModularity.IsIntegralPureCoefficients
end
end
section
open scoped Matrix
noncomputable section
namespace AbelianSurfaceModularity.CliffordMatrixCases
open AbelianSurfaceModularity.IsIntegralPureCoefficients
variable {K Γ : Type} [Field K] [Group Γ] (r : Γ →* GL (Fin 2) K)

lemma ic (n : ℤ) : ((n : ℤ) : SquareMatrix₄ 2 K) = (n : K) • (1 : SquareMatrix₄ 2 K) := by
  rw [Int.cast_smul_eq_zsmul, zsmul_one]

lemma rr (g : Γ) : (r g).val * (r g⁻¹).val = 1 := by
  rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]

lemma rr' (g : Γ) : (r g⁻¹).val * (r g).val = 1 := by
  rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]

lemma conjAction_map_mul (g : Γ) (x y : SquareMatrix₄ 2 K) : cj r g (x * y) = cj r g x * cj r g y := by
  unfold cj
  simp only [mul_assoc]
  rw [← mul_assoc (r g⁻¹).val (r g).val, rr', one_mul]

lemma conjAction_conjAction₃ (g h : Γ) (x : SquareMatrix₄ 2 K) : cj r g (cj r h x) = cj r (g * h) x := by
  unfold cj
  simp only [map_mul, mul_inv_rev, Units.val_mul, mul_assoc]

lemma conjAction_trace (g : Γ) (x : SquareMatrix₄ 2 K) : (cj r g x).trace = x.trace := by
  unfold cj
  rw [Matrix.trace_mul_comm, ← mul_assoc, rr', one_mul]

lemma key (i j z : SquareMatrix₄ 2 K) (a a' : K) (hi : i.trace = 0) (hj : j.trace = 0)
    (ha : i * i = a • (1 : SquareMatrix₄ 2 K)) (ha' : j * j = a' • (1 : SquareMatrix₄ 2 K)) (hij : i * j = -(j * i)) :
    ((a * a') • z + a' • (i * z * i) + a • (j * z * j) - (i * j) * z * (i * j)
      = (2 * a * a' * z.trace) • (1 : SquareMatrix₄ 2 K)) ∧
    (2 * a * a') • z = (a * a' * z.trace) • (1 : SquareMatrix₄ 2 K) + (a' * (z * i).trace) • i
      + (a * (z * j).trace) • j - (z * (i * j)).trace • (i * j) := by
  obtain ⟨p, q, r', rfl⟩ : ∃ p q r' : K, i = !![p, q; r', -p] :=
    ⟨i 0 0, i 0 1, i 1 0, by
      have : i 1 1 = - i 0 0 := by
        rw [Matrix.trace_fin_two] at hi; linear_combination hi
      rw [← this]; exact Matrix.eta_fin_two i⟩
  obtain ⟨s, t, w, rfl⟩ : ∃ s t w : K, j = !![s, t; w, -s] :=
    ⟨j 0 0, j 0 1, j 1 0, by
      have : j 1 1 = - j 0 0 := by
        rw [Matrix.trace_fin_two] at hj; linear_combination hj
      rw [← this]; exact Matrix.eta_fin_two j⟩
  obtain ⟨z1, z2, z3, z4, rfl⟩ : ∃ z1 z2 z3 z4 : K, z = !![z1, z2; z3, z4] :=
    ⟨z 0 0, z 0 1, z 1 0, z 1 1, Matrix.eta_fin_two z⟩
  have e1 := congrFun (congrFun ha 0) 0
  have e2 := congrFun (congrFun ha' 0) 0
  have e3 := congrFun (congrFun hij 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e1 e2 e3
  have h : 2 * p * s + q * w + r' * t = 0 := by linear_combination e3
  subst e1 e2
  constructor
  · ext x y
    fin_cases x <;> fin_cases y <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two]
    · linear_combination (-p*s*z4 + p*w*z2 + q*s*z3 - q*w*z1) * h
    · linear_combination (-p*s*z2 - p*t*z4 + q*s*z1 + q*t*z3) * h
    · linear_combination (-p*s*z3 + p*w*z1 - r'*s*z4 + r'*w*z2) * h
    · linear_combination (-p*s*z1 - p*t*z3 - r'*s*z2 - r'*t*z4) * h
  · ext x y
    fin_cases x <;> fin_cases y <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two]
    · linear_combination (p*s*z4 - p*w*z2 - q*s*z3 + q*w*z1) * h
    · linear_combination (p*s*z2 + p*t*z4 - q*s*z1 - q*t*z3) * h
    · linear_combination (p*s*z3 - p*w*z1 + r'*s*z4 - r'*w*z2) * h
    · linear_combination (p*s*z1 + p*t*z3 + r'*s*z2 + r'*t*z4) * h

lemma lift_id (R R' i j y : SquareMatrix₄ 2 K) (a a' c : K) (hR : R * R' = 1)
    (h : (a * a') • (R' * y) + a' • (i * (R' * y) * i) + a • (j * (R' * y) * j)
      - (i * j) * (R' * y) * (i * j) = c • (1 : SquareMatrix₄ 2 K)) :
    (a * a') • y + a' • ((R * i * R') * y * i) + a • ((R * j * R') * y * j)
      - (R * (i * j) * R') * y * (i * j) = c • R := by
  have e1 : R * (R' * y) = y := by rw [← mul_assoc, hR, one_mul]
  have := congrArg (R * ·) h
  simp only [mul_sub, mul_add, mul_smul_comm, mul_assoc, e1, mul_one] at this ⊢
  exact this

theorem lf : IsIntegralPureCoefficients.LF := by
  intro K Γ _ _ _ _ r Λ u b d j hj tj huj b' hb' hjj g
  have hb : (b : K) ≠ 0 := Int.cast_ne_zero.2 d.ne
  have hb2 : (b' : K) ≠ 0 := Int.cast_ne_zero.2 hb'
  have su : u * u = (b : K) • (1 : SquareMatrix₄ 2 K) := by rw [d.sq, ic]
  have sj : j * j = (b' : K) • (1 : SquareMatrix₄ 2 K) := by rw [hjj, ic]
  have k2 := fun z => key u j z (b : K) b' d.tr0 tj su sj huj
  have hz : ∀ m : ℤ, ∀ x ∈ Λ, (m : K) • x ∈ Λ := fun m x hx => by
    rw [Int.cast_smul_eq_zsmul]; exact zsmul_mem hx m
  have main : ∀ y ∈ Λ, (2 * b * b' * ((r g⁻¹).val * y).trace) • (r g).val ∈ Λ := fun y hy => by
    have e := lift_id _ _ u j y _ _ _ (rr r g) (k2 ((r g⁻¹).val * y)).1
    have hcu := d.stab g u d.mem
    have hcj := d.stab g j hj
    have hck := d.stab g (u * j) (mul_mem d.mem hj)
    unfold cj at hcu hcj hck
    have e' := e
    rw [← e']
    refine sub_mem (add_mem (add_mem ?_ ?_) ?_) (mul_mem (mul_mem hck hy) (mul_mem d.mem hj))
    · rw [mul_smul]; exact hz _ _ (hz _ _ hy)
    · exact hz _ _ (mul_mem (mul_mem hcu hy) d.mem)
    · exact hz _ _ (mul_mem (mul_mem hcj hy) hj)
  by_contra hn
  have van : ∀ y ∈ Λ, ((r g⁻¹).val * y).trace = 0 := fun y hy => by
    by_contra h0
    have : 2 * (b : K) * b' * ((r g⁻¹).val * y).trace ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hb) hb2) h0
    exact hn ⟨_, this, main y hy⟩
  have e := (k2 (r g⁻¹).val).2
  have v1 := van 1 (one_mem _)
  rw [mul_one] at v1
  rw [van u d.mem, van j hj, van (u * j) (mul_mem d.mem hj), v1] at e
  have h0 : (r g⁻¹).val = 0 := by
    have : 2 * (b : K) * b' ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hb) hb2
    simpa [this] using e
  have := rr r g
  rw [h0, mul_zero] at this
  exact zero_ne_one this

end AbelianSurfaceModularity.CliffordMatrixCases
end
end
section
open scoped Matrix
noncomputable section
namespace AbelianSurfaceModularity.CliffordMatrixCases
open AbelianSurfaceModularity.IsIntegralPureCoefficients
variable {K Γ : Type} [Field K] [Group Γ] (r : Γ →* GL (Fin 2) K)

lemma anti (x y : SquareMatrix₄ 2 K) (hx : x.trace = 0) (hy : y.trace = 0) :
    x * y + y * x = (x * y).trace • (1 : SquareMatrix₄ 2 K) := by
  have h1 : x 1 1 = - x 0 0 := by rw [Matrix.trace_fin_two] at hx; linear_combination hx
  have h2 : y 1 1 = - y 0 0 := by rw [Matrix.trace_fin_two] at hy; linear_combination hy
  ext a c
  fin_cases a <;> fin_cases c <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, h1, h2] <;> ring

lemma two_mem (Λ : Subring (SquareMatrix₄ 2 K)) {x : SquareMatrix₄ 2 K} (hx : x ∈ Λ) : (2 : K) • x ∈ Λ := by
  rw [two_smul]; exact add_mem hx hx

lemma case1 [CharZero K] (Λ : Subring (SquareMatrix₄ 2 K)) (u v : SquareMatrix₄ 2 K) (b : ℤ) (hu : u ∈ Λ) (hv : v ∈ Λ)
    (tu : u.trace = 0) (tv : v.trace = 0) (su : u * u = (b : K) • (1 : SquareMatrix₄ 2 K))
    (sv : v * v = (b : K) • (1 : SquareMatrix₄ 2 K)) (tr : ∀ x ∈ Λ, ∃ n : ℤ, 2 * x.trace = n)
    (hs : (u * v).trace ^ 2 ≠ 4 * (b : K) ^ 2) :
    ∃ j ∈ Λ, j.trace = 0 ∧ u * j = -(j * u) ∧ ∃ b' : ℤ, b' ≠ 0 ∧ j * j = b' := by
  obtain ⟨n, hn⟩ := tr _ (mul_mem hu hv)
  have hA := anti u v tu tv
  have e1 : u * (u * v) = (b : K) • v := by rw [← mul_assoc, su, smul_mul_assoc, one_mul]
  have e2 : v * u * u = (b : K) • v := by rw [mul_assoc, su, mul_smul_comm, mul_one]
  have e3 : u * v * (v * u) = ((b : K) * b) • (1 : SquareMatrix₄ 2 K) := by
    rw [mul_assoc, ← mul_assoc v v u, sv, smul_mul_assoc, one_mul, mul_smul_comm, su, smul_smul]
  have e4 : v * u * (u * v) = ((b : K) * b) • (1 : SquareMatrix₄ 2 K) := by
    rw [mul_assoc, ← mul_assoc u u v, su, smul_mul_assoc, one_mul, mul_smul_comm, sv, smul_smul]
  refine ⟨(2 : K) • (u * v - v * u), two_mem Λ (sub_mem (mul_mem hu hv) (mul_mem hv hu)), ?_, ?_,
    n ^ 2 - 16 * b ^ 2, ?_, ?_⟩
  · rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm u v, sub_self, smul_zero]
  · rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, ← mul_assoc u v u, e1, e2]
    module
  · intro h0
    apply hs
    have : ((n ^ 2 - 16 * b ^ 2 : ℤ) : K) = 0 := by rw [h0]; simp
    push_cast at this
    rw [← hn] at this
    linear_combination this / 4
  · have e5 : (u * v - v * u) * (u * v - v * u)
        = (u * v + v * u) * (u * v + v * u) - u * v * (v * u) - u * v * (v * u)
          - v * u * (u * v) - v * u * (u * v) := by noncomm_ring
    rw [smul_mul_smul_comm, e5, hA, e3, e4, smul_mul_smul_comm, mul_one, ic]
    push_cast
    rw [← hn]
    module

lemma case2 (Λ : Subring (SquareMatrix₄ 2 K)) (u n m : SquareMatrix₄ 2 K) (hn : n ∈ Λ) (hm : m ∈ Λ)
    (tu : u.trace = 0) (tn : n.trace = 0) (tm : m.trace = 0) (sn : n * n = 0) (sm : m * m = 0)
    (un : (u * n).trace = 0) (um : (u * m).trace = 0) (tr : ∀ x ∈ Λ, ∃ n : ℤ, 2 * x.trace = n)
    [CharZero K] (hs : (n * m).trace ≠ 0) :
    ∃ j ∈ Λ, j.trace = 0 ∧ u * j = -(j * u) ∧ ∃ b' : ℤ, b' ≠ 0 ∧ j * j = b' := by
  obtain ⟨N, hN⟩ := tr _ (mul_mem hn hm)
  have tj : ((2 : K) • (n + m)).trace = 0 := by
    rw [Matrix.trace_smul, Matrix.trace_add, tn, tm]; simp
  refine ⟨(2 : K) • (n + m), two_mem Λ (add_mem hn hm), tj, ?_, 2 * N, ?_, ?_⟩
  · have t0 : (u * ((2 : K) • (n + m))).trace = 0 := by
      rw [mul_smul_comm, Matrix.trace_smul, mul_add, Matrix.trace_add, un, um]; simp
    have := anti u _ tu tj
    rw [t0, zero_smul] at this
    exact eq_neg_of_add_eq_zero_left this
  · intro h0
    apply hs
    have : N = 0 := by omega
    rw [this] at hN
    simpa using hN
  · rw [smul_mul_smul_comm, mul_add, add_mul, add_mul, sn, sm, ic]
    have e : (0 : SquareMatrix₄ 2 K) + m * n + (n * m + 0) = (n * m).trace • (1 : SquareMatrix₄ 2 K) := by
      rw [zero_add, add_zero, add_comm]; exact anti n m tn tm
    rw [e]
    push_cast
    rw [← hN]
    module

lemma conjAction_smul (g : Γ) (c : K) (x : SquareMatrix₄ 2 K) : cj r g (c • x) = c • cj r g x := by
  unfold cj
  rw [mul_smul_comm, smul_mul_assoc]

lemma conjAction_smul_one (g : Γ) (c : K) : cj r g (c • (1 : SquareMatrix₄ 2 K)) = c • (1 : SquareMatrix₄ 2 K) := by
  rw [conjAction_smul]
  unfold cj
  rw [mul_one, rr]

lemma conjAction_sum {ι : Type} (s : Finset ι) (f : ι → SquareMatrix₄ 2 K) (g : Γ) :
    cj r g (∑ i ∈ s, f i) = ∑ i ∈ s, cj r g (f i) := by
  unfold cj
  rw [Finset.mul_sum, Finset.sum_mul]

lemma case3 [CharZero K] (Λ : Subring (SquareMatrix₄ 2 K)) (H : Subgroup Γ) [H.FiniteIndex] (w : Γ → SquareMatrix₄ 2 K)
    (ε : Γ → ℤ) (b : ℤ) (hb : b ≠ 0) (hw : ∀ g, w g ∈ Λ) (tw : ∀ g, (w g).trace = 0)
    (ww : ∀ g h, (w g * w h).trace = 2 * b) (hH : ∀ g, ∀ h ∈ H, w (g * h) = w g)
    (hc : ∀ k g, cj r k (w g) = (ε k : K) • w (k * g)) (he : ∀ k, ε k = 1 ∨ ε k = -1) :
    ∃ t, IsStableAxis r Λ t ∧ ∀ k, ε k = 1 → cj r k t = t := by
  classical
  have : Fintype (Γ ⧸ H) := Fintype.ofFinite _
  have hq : ∀ a c : Γ, (a : Γ ⧸ H) = c → w a = w c := fun a c h => by
    have := hH a _ (QuotientGroup.eq.1 h)
    rwa [mul_inv_cancel_left, eq_comm] at this
  set t : SquareMatrix₄ 2 K := ∑ q : Γ ⧸ H, w q.out with ht
  have tt : t.trace = 0 := by
    rw [ht, Matrix.trace_sum]; exact Finset.sum_eq_zero fun q _ => tw _
  have hk : ∀ k, cj r k t = (ε k : K) • t := fun k => by
    rw [ht, conjAction_sum, Finset.smul_sum]
    refine Fintype.sum_equiv (MulAction.toPerm k) _ _ fun q => ?_
    rw [hc, MulAction.toPerm_apply]
    congr 1
    apply hq
    have h : k • q = ((k * q.out : Γ) : Γ ⧸ H) := by
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      rfl
    rw [QuotientGroup.out_eq', h]
  have t2 : (t * t).trace = (Fintype.card (Γ ⧸ H) : K) ^ 2 * (2 * b) := by
    rw [ht, Finset.sum_mul_sum, Matrix.trace_sum]
    simp only [Matrix.trace_sum, ww]
    simp [pow_two, mul_assoc]
  have sq : t * t = (((Fintype.card (Γ ⧸ H) : ℤ) ^ 2 * b : ℤ) : SquareMatrix₄ 2 K) := by
    have := anti t t tt tt
    rw [t2] at this
    rw [ic]
    push_cast
    have e : (2 : K) • (t * t) = (2 : K) • (((Fintype.card (Γ ⧸ H) : K) ^ 2 * b) • (1 : SquareMatrix₄ 2 K)) := by
      rw [two_smul, this]; module
    exact smul_right_injective _ (two_ne_zero (α := K)) e
  refine ⟨t, ⟨sum_mem fun q _ => hw _, tt, ⟨_, ?_, sq⟩, fun g => ?_⟩, fun k h => ?_⟩
  · exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero)) hb
  · rcases he g with h | h <;> simp [hk, h]
  · simp [hk, h]

theorem bj : IsIntegralPureCoefficients.StableAxisAlternative := by
  intro K Γ _ _ _ _ r Λ u b d
  have hb : (b : K) ≠ 0 := Int.cast_ne_zero.2 d.ne
  have su : u * u = (b : K) • (1 : SquareMatrix₄ 2 K) := by rw [d.sq, ic]
  have hv : ∀ g, cj r g u ∈ Λ := fun g => d.stab g u d.mem
  have tv : ∀ g, (cj r g u).trace = 0 := fun g => by rw [conjAction_trace, d.tr0]
  have sv : ∀ g, cj r g u * cj r g u = (b : K) • (1 : SquareMatrix₄ 2 K) := fun g => by
    rw [← conjAction_map_mul, su, conjAction_smul_one]
  by_cases h1 : ∃ g, (u * cj r g u).trace ^ 2 ≠ 4 * (b : K) ^ 2
  · obtain ⟨g, hg⟩ := h1
    exact Or.inr (case1 Λ u _ b d.mem (hv g) d.tr0 (tv g) su (sv g) d.tr hg)
  push Not at h1
  classical
  obtain ⟨s, hs⟩ : ∃ s : Γ → K, ∀ g, s g = (u * cj r g u).trace := ⟨_, fun _ => rfl⟩
  have hs2 : ∀ g, s g = 2 * b ∨ s g = -(2 * b) := fun g =>
    sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [hs, h1 g]; ring)
  obtain ⟨ε, hε⟩ : ∃ ε : Γ → ℤ, ∀ g, ε g = if s g = 2 * b then 1 else -1 := ⟨_, fun _ => rfl⟩
  have he : ∀ g, ε g = 1 ∨ ε g = -1 := fun g => by rw [hε]; split_ifs <;> simp
  have hes : ∀ g, (ε g : K) * s g = 2 * b := fun g => by
    rw [hε]
    split_ifs with h
    · simp [h]
    · rcases hs2 g with h' | h'
      · exact absurd h' h
      · simp [h']
  have e1 : ∀ g, (ε g : K) * ε g = 1 := fun g => by rcases he g with h | h <;> simp [h]
  obtain ⟨w, hwd⟩ : ∃ w : Γ → SquareMatrix₄ 2 K, ∀ g, w g = (ε g : K) • cj r g u := ⟨_, fun _ => rfl⟩
  have hw : ∀ g, w g ∈ Λ := fun g => by
    rw [hwd, Int.cast_smul_eq_zsmul]; exact zsmul_mem (hv g) _
  have tw : ∀ g, (w g).trace = 0 := fun g => by rw [hwd, Matrix.trace_smul, tv, smul_zero]
  have uw : ∀ g, (u * w g).trace = 2 * b := fun g => by
    rw [hwd, mul_smul_comm, Matrix.trace_smul, smul_eq_mul, ← hs, hes]
  have sw : ∀ g, w g * w g = (b : K) • (1 : SquareMatrix₄ 2 K) := fun g => by
    rw [hwd, smul_mul_smul_comm, sv, smul_smul, e1, one_mul]
  have uu : (u * u).trace = 2 * b := by
    rw [su, Matrix.trace_smul, Matrix.trace_one]; simp; ring
  obtain ⟨n, hnd⟩ : ∃ n : Γ → SquareMatrix₄ 2 K, ∀ g, n g = w g - u := ⟨_, fun _ => rfl⟩
  have nm : ∀ g, n g ∈ Λ := fun g => by rw [hnd]; exact sub_mem (hw g) d.mem
  have nt : ∀ g, (n g).trace = 0 := fun g => by
    rw [hnd, Matrix.trace_sub, tw, d.tr0, sub_zero]
  have nn : ∀ g, n g * n g = 0 := fun g => by
    have e := anti u (w g) d.tr0 (tw g)
    rw [uw] at e
    have e' : n g * n g = w g * w g - (u * w g + w g * u) + u * u := by rw [hnd]; noncomm_ring
    rw [e', e, sw, su]
    module
  have un : ∀ g, (u * n g).trace = 0 := fun g => by
    rw [hnd, mul_sub, Matrix.trace_sub, uw, uu, sub_self]
  by_cases h2 : ∃ g h, (n g * n h).trace ≠ 0
  · obtain ⟨g, h, hh⟩ := h2
    exact Or.inr (case2 Λ u _ _ (nm g) (nm h) d.tr0 (nt g) (nt h) (nn g) (nn h) (un g) (un h) d.tr hh)
  push Not at h2
  have ww : ∀ g h, (w g * w h).trace = 2 * b := fun g h => by
    have := h2 g h
    rw [hnd, hnd, sub_mul, mul_sub, mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_mul_comm (w g) u, uw, uw, uu] at this
    linear_combination this
  obtain ⟨H, _, hf, hH⟩ := d.fin
  have cjH : ∀ h ∈ H, cj r h u = u := fun h hh => by
    obtain ⟨μ, hμ⟩ := hH h hh
    have e : (r h).val * u = u * (r h).val := by rw [hμ]; simp
    unfold cj
    rw [e, mul_assoc, rr, mul_one]
  have hvH : ∀ g, ∀ h ∈ H, cj r (g * h) u = cj r g u := fun g h hh => by
    rw [← conjAction_conjAction₃, cjH h hh]
  have hinv : ∀ g, ∀ h ∈ H, w (g * h) = w g := fun g h hh => by
    rw [hwd, hwd, hε, hε, hs (g * h), hs g, hvH g h hh]
  have hc : ∀ k g, cj r k (w g) = (ε k : K) • w (k * g) := fun k g => by
    rw [hwd, hwd, conjAction_smul, conjAction_conjAction₃, smul_smul]
    congr 1
    have t1 := ww k (k * g)
    rw [hwd, hwd, smul_mul_smul_comm, Matrix.trace_smul, ← conjAction_conjAction₃, ← conjAction_map_mul, conjAction_trace, ← hs,
      smul_eq_mul] at t1
    have h0 : s g ≠ 0 := by
      have : (2 : K) * b ≠ 0 := mul_ne_zero two_ne_zero hb
      rcases hs2 g with h | h <;> simp [h, this]
    exact mul_right_cancel₀ h0 ((hes g).trans t1.symm)
  obtain ⟨t, hA, ht⟩ := case3 r Λ H w ε b d.ne hw tw ww hinv hc he
  refine Or.inl ⟨t, hA, fun g hg => ht g ?_⟩
  rw [hε, hs, hg, if_pos uu]

end AbelianSurfaceModularity.CliffordMatrixCases
end
end
section
theorem AbelianSurfaceModularity.IsIntegralPureCoefficients.bj : AbelianSurfaceModularity.IsIntegralPureCoefficients.StableAxisAlternative := AbelianSurfaceModularity.CliffordMatrixCases.bj
theorem AbelianSurfaceModularity.IsIntegralPureCoefficients.lf : AbelianSurfaceModularity.IsIntegralPureCoefficients.LF := AbelianSurfaceModularity.CliffordMatrixCases.lf
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Matrix
noncomputable section
namespace AbelianSurfaceModularity.QuaternionOrderCases
variable {K : Type} [Field K]

theorem ch (x : SquareMatrix₄ 2 K) : x * x = x.trace • x - x.det • (1 : SquareMatrix₄ 2 K) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

theorem pol (x y : SquareMatrix₄ 2 K) (hx : x.trace = 0) (hy : y.trace = 0) :
    x * y + y * x = (x * y).trace • (1 : SquareMatrix₄ 2 K) := by
  have h1 : x 1 1 = - x 0 0 := by
    rw [Matrix.trace_fin_two] at hx; linear_combination hx
  have h2 : y 1 1 = - y 0 0 := by
    rw [Matrix.trace_fin_two] at hy; linear_combination hy
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, h1, h2] <;> ring

theorem intCast_eq_smul_one (b : ℤ) : ((b : ℤ) : SquareMatrix₄ 2 K) = (b : K) • (1 : SquareMatrix₄ 2 K) := by
  rw [← Algebra.algebraMap_eq_smul_one, map_intCast]

theorem eig (d : SquareMatrix₄ 2 K) [CharZero K] [IsAlgClosed K] (hd : d.det = 1) {N : ℕ} (hN : d ^ N = 1) (h0 : N ≠ 0) :
    ∃ l : K, l ^ N = 1 ∧ l + l⁻¹ = d.trace := by
  obtain ⟨l, hl⟩ : ∃ l : K, l * l - d.trace * l + 1 = 0 := by
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (d.trace ^ 2 - 4) (n := 2) (by norm_num)
    refine ⟨(d.trace + s) / 2, ?_⟩
    linear_combination (1 / 4 : K) * hs
  have hdet : (d - l • (1 : SquareMatrix₄ 2 K)).det = 0 := by
    have := hd
    rw [Matrix.det_fin_two] at this
    rw [Matrix.det_fin_two]
    simp [Matrix.trace_fin_two] at hl ⊢
    linear_combination hl + this
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hv1 : d *ᵥ v = l • v := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at hv0
    simpa [Matrix.smul_mulVec] using hv0
  have hp : ∀ k : ℕ, (d ^ k) *ᵥ v = (l ^ k) • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hv1, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  have hl1 : l ^ N = 1 := by
    have h := hp N
    rw [hN, Matrix.one_mulVec] at h
    have h2 : (l ^ N - 1) • v = 0 := by rw [sub_smul, ← h, one_smul, sub_self]
    rcases smul_eq_zero.mp h2 with h3 | h3
    · exact sub_eq_zero.mp h3
    · exact absurd h3 hv
  have hl0 : l ≠ 0 := by
    rintro rfl
    rw [zero_pow h0] at hl1
    exact zero_ne_one hl1
  refine ⟨l, hl1, ?_⟩
  field_simp
  linear_combination hl

theorem intTrace [CharZero K] [IsAlgClosed K] (d : SquareMatrix₄ 2 K) (hd : d.det = 1) {N : ℕ} (hN : d ^ N = 1)
    (h0 : N ≠ 0) {q : ℚ} (hq : d.trace = q) : ∃ n : ℤ, d.trace = n := by
  obtain ⟨l, hl, ht⟩ := eig d hd hN h0
  have hl0 : l ≠ 0 := by
    rintro rfl
    rw [zero_pow h0] at hl
    exact zero_ne_one hl
  have i1 : IsIntegral ℤ l := IsIntegral.of_pow (Nat.pos_of_ne_zero h0) (by rw [hl]; exact isIntegral_one)
  have i2 : IsIntegral ℤ l⁻¹ := by
    have : l⁻¹ = l ^ (N - 1) := by
      have : l ^ (N - 1) * l = 1 := by rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero h0), hl]
      field_simp
      linear_combination -this
    rw [this]; exact i1.pow _
  have i3 : IsIntegral ℤ (algebraMap ℚ K q) := by
    have : algebraMap ℚ K q = l + l⁻¹ := by rw [ht, hq]; simp
    rw [this]; exact i1.add i2
  have i4 : IsIntegral ℤ q := (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap ℚ K).injective).mp i3
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp i4
  refine ⟨y, ?_⟩
  rw [hq, ← hy]; simp

theorem grow (d : SquareMatrix₄ 2 K) [CharZero K] (hd : d.det = 1) {n : ℤ} (hn : d.trace = n) (h3 : 3 ≤ |n|) (k : ℕ) :
    ∃ a b : ℤ, (d ^ k).trace = a ∧ (d ^ (k + 1)).trace = b ∧ 2 ≤ |a| ∧ |a| < |b| := by
  induction k with
  | zero => exact ⟨2, n, by simp, by simpa using hn, by norm_num, by
      rw [abs_of_pos (by norm_num : (0:ℤ) < 2)]; omega⟩
  | succ k ih =>
    obtain ⟨a, b, ha, hb, h2, hlt⟩ := ih
    refine ⟨b, n * b - a, hb, ?_, by omega, ?_⟩
    · have : d ^ (k + 1 + 1) = (n : K) • d ^ (k + 1) - d ^ k := by
        rw [pow_succ, pow_succ, mul_assoc, ch d, hn, hd]
        simp [mul_sub]
      rw [this, Matrix.trace_sub, Matrix.trace_smul, ha, hb]
      simp
    · have e1 : |n * b| = |n| * |b| := abs_mul _ _
      have e2 : |n * b| - |a| ≤ |n * b - a| := abs_sub_abs_le_abs_sub _ _
      nlinarith [abs_nonneg b]

theorem smallTrace [CharZero K] (d : SquareMatrix₄ 2 K) (hd : d.det = 1) {N : ℕ} (hN : d ^ N = 1) (h0 : N ≠ 0)
    {n : ℤ} (hn : d.trace = n) : n = 0 ∨ n = 1 ∨ n = -1 ∨ n = 2 ∨ n = -2 := by
  by_contra hc
  have h3 : 3 ≤ |n| := by
    by_contra h
    have h' : |n| < 3 := by omega
    rw [abs_lt] at h'
    omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  obtain ⟨a, b, -, hb, h2, hlt⟩ := grow d hd hn h3 k
  rw [Nat.succ_eq_add_one, hN] at *
  have : b = 2 := by
    have h4 : ((b : ℤ) : K) = ((2 : ℤ) : K) := by rw [← hb]; simp [Matrix.trace_one]
    exact_mod_cast h4
  rw [this] at hlt
  simp at hlt
  omega

theorem eqOne [CharZero K] (d : SquareMatrix₄ 2 K) (hd : d.det = 1) {N : ℕ} (hN : d ^ N = 1) (h0 : N ≠ 0)
    (ht : d.trace = 2) : d = 1 := by
  have hsq : (d - 1) * (d - 1) = 0 := by
    have := ch d
    rw [ht, hd] at this
    rw [sub_mul, mul_sub, mul_sub, this]
    simp [two_smul]
    abel
  have hp : ∀ k : ℕ, d ^ k = 1 + (k : K) • (d - 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have key : ∀ n : SquareMatrix₄ 2 K, n * n = 0 → (1 + (k : K) • n) * (1 + n) = 1 + ((k + 1 : ℕ) : K) • n := by
        intro n hn
        rw [mul_add, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, hn]
        simp [add_smul]
        abel
      rw [pow_succ, ih, ← key _ hsq, add_sub_cancel]
  have h := hp N
  rw [hN] at h
  have h2 : (N : K) • (d - 1) = 0 := by simpa using h.symm
  rcases smul_eq_zero.mp h2 with h3 | h3
  · exact absurd (by exact_mod_cast h3) h0
  · exact sub_eq_zero.mp h3

theorem eqNegOne [CharZero K] (d : SquareMatrix₄ 2 K) (hd : d.det = 1) {N : ℕ} (hN : d ^ N = 1) (h0 : N ≠ 0)
    (ht : d.trace = -2) : d = -1 := by
  have h1 : (-d).det = 1 := by rw [Matrix.det_neg]; simp [hd]
  have h2 : (-d) ^ (2 * N) = 1 := by rw [pow_mul, neg_sq, ← pow_mul, mul_comm, pow_mul, hN, one_pow]
  have := eqOne (-d) h1 h2 (by omega) (by rw [Matrix.trace_neg, ht, neg_neg])
  rw [← this, neg_neg]
end AbelianSurfaceModularity.QuaternionOrderCases
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement AbelianSurfaceModularity.IsIntegralPureCoefficients
open scoped Matrix
noncomputable section
namespace AbelianSurfaceModularity.QuaternionOrderCases
variable {K Γ : Type} [Field K] [Group Γ]

structure InD (r : Γ →* GL (Fin 2) K) (Λ : Subring (SquareMatrix₄ 2 K)) (d : SquareMatrix₄ 2 K) : Prop where
  det : d.det = 1
  lat : ∃ m : ℤ, m ≠ 0 ∧ m • d ∈ Λ
  existsEqSmul : ∃ (g : Γ) (μ : K), d = μ • (r g).val

variable {r : Γ →* GL (Fin 2) K} {Λ : Subring (SquareMatrix₄ 2 K)} {u : SquareMatrix₄ 2 K} {b : ℤ} {x y : SquareMatrix₄ 2 K}

theorem rep_inv_mul_self_gl2 (r : Γ →* GL (Fin 2) K) (g : Γ) : (r g⁻¹).val * (r g).val = 1 := by
  rw [← Units.val_mul, ← map_mul]; simp

theorem rep_mul_inv_self (r : Γ →* GL (Fin 2) K) (g : Γ) : (r g).val * (r g⁻¹).val = 1 := by
  rw [← Units.val_mul, ← map_mul]; simp

theorem conjAction_mul_matrix (g : Γ) (x y : SquareMatrix₄ 2 K) : cj r g (x * y) = cj r g x * cj r g y := by
  simp only [cj, mul_assoc]
  rw [← mul_assoc (r g⁻¹).val (r g).val, rep_inv_mul_self_gl2, one_mul]

theorem conjAction_zsmul (g : Γ) (m : ℤ) (x : SquareMatrix₄ 2 K) : cj r g (m • x) = m • cj r g x := by
  simp only [cj, mul_smul_comm, smul_mul_assoc]

theorem conjAction_map_smul (g : Γ) (c : K) (x : SquareMatrix₄ 2 K) : cj r g (c • x) = c • cj r g x := by simp [cj]

theorem conjAction_one₃ (g : Γ) : cj r g (1 : SquareMatrix₄ 2 K) = 1 := by simp [cj]

theorem conjAction_sub (g : Γ) (x y : SquareMatrix₄ 2 K) : cj r g (x - y) = cj r g x - cj r g y := by
  simp [cj, mul_sub, sub_mul]

theorem trace_conjAction_eq (g : Γ) (x : SquareMatrix₄ 2 K) : (cj r g x).trace = x.trace := by
  rw [cj, Matrix.trace_mul_comm, ← mul_assoc, rep_inv_mul_self_gl2, one_mul]

theorem det_conjAction (g : Γ) (x : SquareMatrix₄ 2 K) : (cj r g x).det = x.det := by
  have h : (r g⁻¹).val.det * (r g).val.det = 1 := by rw [← Matrix.det_mul, rep_inv_mul_self_gl2, Matrix.det_one]
  rw [cj, Matrix.det_mul, Matrix.det_mul]
  linear_combination x.det * h

theorem conjAction_of_commute {g : Γ} (h : (r g).val * x = x * (r g).val) : cj r g x = x := by
  rw [cj, h, mul_assoc, rep_mul_inv_self, mul_one]

theorem conjAction_of_anticommute {g : Γ} (h : (r g).val * x = -(x * (r g).val)) : cj r g x = -x := by
  rw [cj, h, neg_mul, mul_assoc, rep_mul_inv_self, mul_one]

theorem InD.one : InD r Λ 1 :=
  ⟨by simp, ⟨1, one_ne_zero, by simp [Λ.one_mem]⟩, ⟨1, 1, by simp⟩⟩

theorem InD.mul (hx : InD r Λ x) (hy : InD r Λ y) : InD r Λ (x * y) := by
  obtain ⟨dx, ⟨m, hm, hmx⟩, g, μ, rfl⟩ := hx
  obtain ⟨dy, ⟨n, hn, hny⟩, g', ν, rfl⟩ := hy
  refine ⟨by rw [Matrix.det_mul, dx, dy, one_mul], ⟨m * n, mul_ne_zero hm hn, ?_⟩, g * g', μ * ν, ?_⟩
  · have := Λ.mul_mem hmx hny
    rwa [smul_mul_smul_comm] at this
  · rw [map_mul, Units.val_mul, smul_mul_smul_comm]

theorem InD.cj (D : Dat r Λ u b) (hx : InD r Λ x) (g : Γ) : InD r Λ (cj r g x) := by
  obtain ⟨dx, ⟨m, hm, hmx⟩, h, μ, rfl⟩ := hx
  refine ⟨by rw [det_conjAction, dx], ⟨m, hm, ?_⟩, g * h * g⁻¹, μ, ?_⟩
  · rw [← conjAction_zsmul]; exact D.stab g _ hmx
  · simp [AbelianSurfaceModularity.IsIntegralPureCoefficients.cj, mul_assoc]

theorem InD.fo (D : Dat r Λ u b) (hx : InD r Λ x) : ∃ N : ℕ, N ≠ 0 ∧ x ^ N = 1 := by
  obtain ⟨H, hn, hf, hH⟩ := D.fin
  obtain ⟨dx, -, g, μ, rfl⟩ := hx
  obtain ⟨ν, hν⟩ := hH _ (Subgroup.pow_index_mem H g)
  have h1 : (μ • (r g).val) ^ H.index = (μ ^ H.index * ν) • (1 : SquareMatrix₄ 2 K) := by
    rw [smul_pow, ← Units.val_pow_eq_pow_val, ← map_pow, hν, smul_smul]
  have h2 : (μ ^ H.index * ν) ^ 2 = 1 := by
    have := congrArg Matrix.det h1
    rw [Matrix.det_pow, dx, one_pow, Matrix.det_smul] at this
    simpa using this.symm
  refine ⟨H.index * 2, mul_ne_zero hf.index_ne_zero two_ne_zero, ?_⟩
  rw [pow_mul, h1, smul_pow, one_pow, h2, one_smul]

theorem InD.rat [CharZero K] (D : Dat r Λ u b) (hx : InD r Λ x) : ∃ q : ℚ, x.trace = q := by
  obtain ⟨m, hm, hmx⟩ := hx.lat
  obtain ⟨n, hn⟩ := D.tr _ hmx
  refine ⟨n / (2 * m), ?_⟩
  have hm' : (m : K) ≠ 0 := by exact_mod_cast hm
  rw [Matrix.trace_smul, zsmul_eq_mul] at hn
  push_cast
  field_simp
  linear_combination hn

theorem InD.small [CharZero K] [IsAlgClosed K] (D : Dat r Λ u b) (hx : InD r Λ x) :
    ∃ n : ℤ, x.trace = n ∧ (n = 0 ∨ n = 1 ∨ n = -1 ∨ n = 2 ∨ n = -2) := by
  obtain ⟨N, h0, hN⟩ := hx.fo D
  obtain ⟨q, hq⟩ := hx.rat D
  obtain ⟨n, hn⟩ := intTrace x hx.det hN h0 hq
  exact ⟨n, hn, smallTrace x hx.det hN h0 hn⟩

theorem InD.two [CharZero K] (D : Dat r Λ u b) (hx : InD r Λ x) (ht : x.trace = 2) : x = 1 := by
  obtain ⟨N, h0, hN⟩ := hx.fo D
  exact eqOne x hx.det hN h0 ht

theorem InD.eq_neg_one_of_trace_eq_neg_two [CharZero K] (D : Dat r Λ u b) (hx : InD r Λ x) (ht : x.trace = -2) : x = -1 := by
  obtain ⟨N, h0, hN⟩ := hx.fo D
  exact eqNegOne x hx.det hN h0 ht

theorem InD.sq0 (hx : InD r Λ x) (ht : x.trace = 0) : x * x = -1 := by
  have := ch x
  rw [ht, hx.det] at this
  simpa using this

theorem mul_inv' (hd : x.det = 1) (c : K) (ht : x.trace = c) : x * (c • (1 : SquareMatrix₄ 2 K) - x) = 1 := by
  rw [mul_sub, ch x, ht, hd]
  simp

theorem InD.inv (hx : InD r Λ x) {τ : ℤ} (ht : x.trace = τ) : InD r Λ ((τ : K) • (1 : SquareMatrix₄ 2 K) - x) := by
  have hm := mul_inv' hx.det _ ht
  obtain ⟨dx, ⟨m, hm0, hmx⟩, g, μ, rfl⟩ := hx
  have hμ : μ ≠ 0 := by
    rintro rfl
    simp at dx
  refine ⟨?_, ⟨m, hm0, ?_⟩, g⁻¹, μ⁻¹, ?_⟩
  · have := congrArg Matrix.det hm
    rwa [Matrix.det_mul, dx, one_mul, Matrix.det_one] at this
  · rw [smul_sub, ← intCast_eq_smul_one, zsmul_eq_mul, ← Int.cast_mul]
    exact Λ.sub_mem (intCast_mem Λ _) hmx
  · refine (left_inv_eq_right_inv ?_ hm).symm
    rw [smul_mul_smul_comm, rep_inv_mul_self_gl2, inv_mul_cancel₀ hμ, one_smul]
end AbelianSurfaceModularity.QuaternionOrderCases
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement AbelianSurfaceModularity.IsIntegralPureCoefficients
open scoped Matrix
noncomputable section
namespace AbelianSurfaceModularity.QuaternionOrderCases
variable {K Γ : Type} [Field K] [Group Γ]
variable {r : Γ →* GL (Fin 2) K} {Λ : Subring (SquareMatrix₄ 2 K)} {u : SquareMatrix₄ 2 K} {b : ℤ} {i j w : SquareMatrix₄ 2 K}

def HasAnticommutingPair (Λ : Subring (SquareMatrix₄ 2 K)) : Prop :=
  ∃ I ∈ Λ, ∃ J ∈ Λ, ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧ I * J = -(J * I) ∧
    I * I = ((-m ^ 2 : ℤ) : SquareMatrix₄ 2 K) ∧ (J * J = ((-n ^ 2 : ℤ) : SquareMatrix₄ 2 K) ∨ J * J = ((-3 * n ^ 2 : ℤ) : SquareMatrix₄ 2 K))

theorem sqz {x : SquareMatrix₄ 2 K} (m : ℤ) (h : x * x = -1) : (m • x) * (m • x) = ((-m ^ 2 : ℤ) : SquareMatrix₄ 2 K) := by
  rw [smul_mul_smul_comm, h]
  simp [zsmul_eq_mul, sq]

theorem commutator_sq_eq_neg_three_and_anticommute (c : K) (hc : c * c = 1) (hi : i * i = -1) (hj : j * j = -1)
    (h1 : i * j * (i * j) = c • (i * j) - 1) (h2 : j * i * (j * i) = c • (j * i) - 1)
    (hp : i * j + j * i = c • (1 : SquareMatrix₄ 2 K)) :
    (i * j - j * i) * (i * j - j * i) = -3 ∧ i * (i * j - j * i) = -((i * j - j * i) * i) := by
  have e3 : i * j * (j * i) = 1 := by
    rw [mul_assoc, ← mul_assoc j, hj]; simp [hi]
  have e4 : j * i * (i * j) = 1 := by
    rw [mul_assoc, ← mul_assoc i, hi]; simp [hj]
  constructor
  · have : (i * j - j * i) * (i * j - j * i) = c • (i * j + j * i) - (1 + 1 + 1 + 1) := by
      rw [sub_mul, mul_sub, mul_sub, h1, h2, e3, e4, smul_add]
      abel
    rw [this, hp, smul_smul, hc, one_smul]
    norm_num
  · have : i * (i * j) = -j := by rw [← mul_assoc, hi]; simp
    have h' : j * i * i = -j := by rw [mul_assoc, hi]; simp
    rw [mul_sub, sub_mul, this, h', ← mul_assoc]
    abel

theorem hasAnticommutingPair_of_trace_mul_sq_eq_one (hi : InD r Λ i) (hj : InD r Λ j) (ti : i.trace = 0) (tj : j.trace = 0) {c : K}
    (hc : c * c = 1) (hτ : (i * j).trace = c) {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hmi : m • i ∈ Λ) (hnj : n • j ∈ Λ) : HasAnticommutingPair Λ := by
  have hii := hi.sq0 ti
  have hjj := hj.sq0 tj
  have hp := pol i j ti tj
  rw [hτ] at hp
  have h1 := ch (i * j)
  rw [hτ, (hi.mul hj).det] at h1
  have h2 := ch (j * i)
  rw [Matrix.trace_mul_comm, hτ, (hj.mul hi).det] at h2
  obtain ⟨e1, e2⟩ := commutator_sq_eq_neg_three_and_anticommute c hc hii hjj (by simpa using h1) (by simpa using h2) hp
  have hE : (m • i) * (n • j) - (n • j) * (m • i) = (m * n) • (i * j - j * i) := by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm n m, smul_sub]
  refine ⟨m • i, hmi, (m * n) • (i * j - j * i), ?_, m, m * n, hm, mul_ne_zero hm hn, ?_, sqz m hii, Or.inr ?_⟩
  · rw [← hE]
    exact Λ.sub_mem (Λ.mul_mem hmi hnj) (Λ.mul_mem hnj hmi)
  · rw [smul_mul_smul_comm, smul_mul_smul_comm, e2, smul_neg, mul_comm m (m * n)]
  · rw [smul_mul_smul_comm, e1]
    simp [zsmul_eq_mul, sq]
    noncomm_ring

theorem caseA [CharZero K] [IsAlgClosed K] (D : Dat r Λ u b) (hi : InD r Λ i) (ti : i.trace = 0) :
    (∃ t, IsStableAxis r Λ t) ∨ HasAnticommutingPair Λ := by
  have hii := hi.sq0 ti
  obtain ⟨m, hm, hmi⟩ := hi.lat
  by_cases hj : ∃ j, InD r Λ j ∧ j.trace = 0 ∧ j ≠ i ∧ j ≠ -i
  · right
    obtain ⟨j, hj, tj, h1, h2⟩ := hj
    obtain ⟨n, hn, hnj⟩ := hj.lat
    have hjj := hj.sq0 tj
    obtain ⟨τ, hτ, hc⟩ := (hi.mul hj).small D
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · have hp := pol i j ti tj
      rw [hτ] at hp
      refine ⟨m • i, hmi, n • j, hnj, m, n, hm, hn, ?_, sqz m hii, Or.inl (sqz n hjj)⟩
      rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm n m, ← smul_neg]
      congr 1
      simp at hp
      exact eq_neg_of_add_eq_zero_left hp
    · exact hasAnticommutingPair_of_trace_mul_sq_eq_one hi hj ti tj (c := 1) (by simp) (by simpa using hτ) hm hn hmi hnj
    · exact hasAnticommutingPair_of_trace_mul_sq_eq_one hi hj ti tj (c := -1) (by simp) (by simpa using hτ) hm hn hmi hnj
    · have := (hi.mul hj).two D (by simpa using hτ)
      refine absurd ?_ h2
      have e : i * (i * j) = i := by rw [this, mul_one]
      rw [← mul_assoc, hii] at e
      simpa using congrArg Neg.neg e
    · have := (hi.mul hj).eq_neg_one_of_trace_eq_neg_two D (by simpa using hτ)
      refine absurd ?_ h1
      have e : i * (i * j) = -i := by rw [this]; simp
      rw [← mul_assoc, hii] at e
      simpa using e
  · left
    push Not at hj
    refine ⟨m • i, hmi, by rw [Matrix.trace_smul, ti, smul_zero], ⟨-m ^ 2, by simpa using hm, sqz m hii⟩, fun g => ?_⟩
    rw [conjAction_zsmul]
    by_cases h : cj r g i = i
    · left; rw [h]
    · right; rw [hj _ (hi.cj D g) (by rw [trace_conjAction_eq, ti]) h, smul_neg]

theorem two_smul_sub_sq_eq_neg_three {c : K} (hc : c * c = 1) (h : w * w = c • w - 1) :
    ((2 : K) • w - c • (1 : SquareMatrix₄ 2 K)) * ((2 : K) • w - c • (1 : SquareMatrix₄ 2 K)) = (-3 : K) • (1 : SquareMatrix₄ 2 K) := by
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h, smul_sub, smul_smul]
  match_scalars <;> first | ring1 | linear_combination hc

theorem caseB [CharZero K] [IsAlgClosed K] (D : Dat r Λ u b) (hw : InD r Λ w) {τ : ℤ} (ht : w.trace = τ)
    (hτ : τ = 1 ∨ τ = -1) (h0 : ∀ d, InD r Λ d → d.trace ≠ 0) : ∃ t, IsStableAxis r Λ t := by
  have hc : (τ : K) * τ = 1 := by rcases hτ with rfl | rfl <;> simp
  have hww : w * w = (τ : K) • w - 1 := by
    have := ch w
    rw [ht, hw.det] at this
    simpa using this
  obtain ⟨m, hm, hmw⟩ := hw.lat
  set v : SquareMatrix₄ 2 K := (2 : K) • w - (τ : K) • (1 : SquareMatrix₄ 2 K) with hv
  have hvv : v * v = (-3 : K) • (1 : SquareMatrix₄ 2 K) := two_smul_sub_sq_eq_neg_three hc hww
  have tv : v.trace = 0 := by
    rw [hv, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, ht, Matrix.trace_one]
    simp [mul_comm]
  have hcj : ∀ g, cj r g v = v ∨ cj r g v = -v := by
    intro g
    have hw' := hw.cj D g
    have hinv := hw.inv ht
    have hmi := mul_inv' hw.det _ ht
    have hmi' : ((τ : K) • (1 : SquareMatrix₄ 2 K) - w) * w = 1 := by
      rw [sub_mul, smul_mul_assoc, one_mul, hww]; simp
    have hcv : cj r g v = (2 : K) • cj r g w - (τ : K) • (1 : SquareMatrix₄ 2 K) := by
      rw [hv, conjAction_sub, conjAction_map_smul, conjAction_map_smul, conjAction_one₃]
    obtain ⟨a, ha, hca⟩ := (hw.mul hw').small D
    obtain ⟨e, he, hce⟩ := (hinv.mul hw').small D
    have hae : (a + e : ℤ) = 1 := by
      have : (((a + e : ℤ)) : K) = ((1 : ℤ) : K) := by
        push_cast
        rw [← ha, ← he, sub_mul, Matrix.trace_sub, smul_mul_assoc, one_mul, Matrix.trace_smul, trace_conjAction_eq, ht]
        simp [hc]
      exact_mod_cast this
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact h0 _ (hw.mul hw') (by simpa using ha)
    have he0 : e ≠ 0 := by
      rintro rfl
      exact h0 _ (hinv.mul hw') (by simpa using he)
    have hcase : a = 2 ∨ e = 2 := by omega
    rcases hcase with rfl | rfl
    · right
      have h1 := (hw.mul hw').two D (by simpa using ha)
      have h2 : cj r g w = (τ : K) • (1 : SquareMatrix₄ 2 K) - w := (left_inv_eq_right_inv hmi' h1).symm
      rw [hcv, h2, hv]
      match_scalars <;> ring
    · left
      have h1 := (hinv.mul hw').two D (by simpa using he)
      have h2 : cj r g w = w := (left_inv_eq_right_inv hmi h1).symm
      rw [hcv, h2, hv]
  refine ⟨m • v, ?_, ?_, ⟨-3 * m ^ 2, ?_, ?_⟩, fun g => ?_⟩
  · have : m • v = (2 : ℤ) • (m • w) - ((m * τ : ℤ) : SquareMatrix₄ 2 K) := by
      have e1 : (2 : K) • w = (2 : ℤ) • w := by rw [← Int.cast_smul_eq_zsmul K]; simp
      rw [hv, e1, ← intCast_eq_smul_one, smul_sub, smul_comm m (2 : ℤ), zsmul_eq_mul (τ : SquareMatrix₄ 2 K) m, Int.cast_mul]
    rw [this]
    exact Λ.sub_mem (Λ.zsmul_mem hmw _) (intCast_mem Λ _)
  · rw [Matrix.trace_smul, tv, smul_zero]
  · simpa using hm
  · rw [smul_mul_smul_comm, hvv, intCast_eq_smul_one, ← Int.cast_smul_eq_zsmul K, smul_smul]
    congr 1
    push_cast
    ring
  · rw [conjAction_zsmul]
    rcases hcj g with h | h
    · left; rw [h]
    · right; rw [h, smul_neg]
end AbelianSurfaceModularity.QuaternionOrderCases
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Matrix Kronecker
noncomputable section
namespace AbelianSurfaceModularity.TwoByTwoBlockMatrices
variable {K : Type} [Field K]

theorem span_all {S : Set (SquareMatrix₄ 2 K)} (hs : Submodule.span K S = ⊤) {P : SquareMatrix₄ 2 K → Prop} (h0 : P 0)
    (ha : ∀ x y, P x → P y → P (x + y)) (hc : ∀ (c : K) x, P x → P (c • x)) (hS : ∀ x ∈ S, P x)
    (m : SquareMatrix₄ 2 K) : P m := by
  have hm : m ∈ Submodule.span K S := hs ▸ Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem x h => exact hS x h
  | zero => exact h0
  | add x y _ _ hx hy => exact ha x y hx hy
  | smul c x _ hx => exact hc c x hx

theorem sandwich {a b : SquareMatrix₄ 2 K} (h : ∀ m : SquareMatrix₄ 2 K, a * m * b = 0) : a = 0 ∨ b = 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨ha, hb⟩ := hc
  obtain ⟨i, k, hik⟩ : ∃ i k, a i k ≠ 0 := by
    by_contra hh; push Not at hh; exact ha (Matrix.ext hh)
  obtain ⟨l, n, hln⟩ : ∃ l n, b l n ≠ 0 := by
    by_contra hh; push Not at hh; exact hb (Matrix.ext hh)
  have := congr_fun₂ (h (Matrix.single k l 1)) i n
  simp [Matrix.mul_apply, Matrix.single_apply] at this
  fin_cases k <;> fin_cases l <;> simp_all

theorem adj_zero {q : SquareMatrix₄ 2 K} (h : q.adjugate = 0) : q = 0 := by
  rw [Matrix.adjugate_fin_two] at h
  ext i k
  have h0 := congr_fun₂ h 0 0
  have h1 := congr_fun₂ h 0 1
  have h2 := congr_fun₂ h 1 0
  have h3 := congr_fun₂ h 1 1
  simp at h0 h1 h2 h3
  fin_cases i <;> fin_cases k <;> simp [*]

theorem central {p : SquareMatrix₄ 2 K} (h : ∀ m : SquareMatrix₄ 2 K, p * m = m * p) : ∃ c : K, p = c • (1 : SquareMatrix₄ 2 K) := by
  have h1 := h (Matrix.single 0 1 1)
  have h2 := h (Matrix.single 1 0 1)
  have e00 := congr_fun₂ h1 0 1
  have e01 := congr_fun₂ h1 0 0
  have e10 := congr_fun₂ h2 0 0
  simp [Matrix.mul_apply, Matrix.single_apply] at e00 e01 e10
  refine ⟨p 0 0, ?_⟩
  ext i k
  fin_cases i <;> fin_cases k <;> simp [e00, e10, e01.symm]

theorem unit_of {B : SquareMatrix₄ 2 K} (h : ∀ m : SquareMatrix₄ 2 K, ∃ m' : SquareMatrix₄ 2 K, B * m = m' * B) (hB : B ≠ 0) : B.det ≠ 0 := by
  intro hd
  have hz : B * B.adjugate = 0 := by rw [Matrix.mul_adjugate, hd, zero_smul]
  rcases sandwich (a := B) (b := B.adjugate) (fun m => by
    obtain ⟨m', e⟩ := h m
    rw [e, mul_assoc, hz, mul_zero]) with h0 | h0
  · exact hB h0
  · exact hB (adj_zero h0)

def blk (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) (a c : Fin 2) : SquareMatrix₄ 2 K :=
  Matrix.of fun b d => A (a, b) (c, d)

theorem blk_rel {A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K} {m m' : SquareMatrix₄ 2 K}
    (h : A * ((1 : SquareMatrix₄ 2 K) ⊗ₖ m) = ((1 : SquareMatrix₄ 2 K) ⊗ₖ m') * A) (a c : Fin 2) :
    blk A a c * m = m' * blk A a c := by
  ext b d
  have := congr_fun₂ h (a, b) (c, d)
  fin_cases a <;> fin_cases c <;>
  simpa [blk, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply, Matrix.one_apply] using this

theorem of_blk {A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K} {R w : SquareMatrix₄ 2 K}
    (h : ∀ a c, blk A a c = R a c • w) : A = R ⊗ₖ w := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simpa [blk, Matrix.kroneckerMap_apply] using congr_fun₂ (h a c) b d

theorem scalar_of_kronecker_eq_one_kronecker {r w m : SquareMatrix₄ 2 K} (hw : w ≠ 0) (h : r ⊗ₖ w = (1 : SquareMatrix₄ 2 K) ⊗ₖ m) :
    ∃ μ : K, r = μ • (1 : SquareMatrix₄ 2 K) := by
  obtain ⟨b, d, hbd⟩ : ∃ b d, w b d ≠ 0 := by
    by_contra hh; push Not at hh; exact hw (Matrix.ext hh)
  refine ⟨m b d / w b d, ?_⟩
  ext a c
  have := congr_fun₂ h (a, b) (c, d)
  simp only [Matrix.kroneckerMap_apply] at this
  simp only [Matrix.smul_apply, smul_eq_mul]
  field_simp
  rw [this]; ring

end AbelianSurfaceModularity.TwoByTwoBlockMatrices
end
end
