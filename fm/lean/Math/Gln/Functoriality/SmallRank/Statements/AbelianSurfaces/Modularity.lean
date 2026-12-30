import Mathlib
import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
open CategoryTheory Limits AlgebraicGeometry NumberField Filter Polynomial
open scoped MonObj Classical
noncomputable section
namespace AbelianSurfaceModularity
abbrev Qbar : Type := AlgebraicClosure ℚ
abbrev Γ : Type := Qbar ≃ₐ[ℚ] Qbar
abbrev pt (K : Type) [Field K] [Algebra ℚ K] : Over (Spec (.of ℚ)) := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℚ K)))
attribute [local instance] MvPolynomial.gradedAlgebra in
structure IsAbelianSurface (A : Over (Spec (.of ℚ))) [GrpObj A] : Prop where
  smooth : SmoothOfRelativeDimension 2 A.hom
  connected : GeometricallyConnected A.hom
  projective : ∃ (n : ℕ) (i : A.left ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℚ)), IsClosedImmersion i
variable (A : Over (Spec (.of ℚ))) [GrpObj A]
abbrev Pts : Type := pt Qbar ⟶ A
variable {A} in
def act (σ : Γ) (x : Pts A) : Pts A :=
  Over.homMk (V := pt Qbar) (Spec.map (CommRingCat.ofHom (σ : Qbar →+* Qbar)))
    ((Spec.map_comp _ _).symm.trans (congrArg _ (CommRingCat.hom_ext (RingHom.ext_rat _ _)))) ≫ x
def HasCharpoly (n : ℕ) (σ : Γ) (f : ℤ[X]) : Prop := ∃ (e : (Fin 4 → ZMod n) → Pts A) (M : Matrix (Fin 4) (Fin 4) (ZMod n)),
  Function.Injective e ∧ Set.range e = {x | x ^ n = 1} ∧ (∀ a b, e (a + b) = e a * e b) ∧
  (∀ a, act σ (e a) = e (M.mulVec a)) ∧ M.charpoly = f.map (Int.castRingHom _)
def Modular : Prop := ∃ S : RamanujanSelberg.RealIsobaricSum ℚ, S.rank = 4 ∧ S.Unitary ∧ ∀ᶠ v : RamanujanSelberg.Pl ℚ in cofinite, ∃ (a : Multiset ℂ) (f : ℤ[X]),
  S.HasIsobaricSatakeParameters v a ∧ f.map (Int.castRingHom ℂ) = (a.map fun z : ℂ => X - C (((√(RamanujanSelberg.q v) : ℝ) : ℂ) * z)).prod ∧
  ∀ (P : Ideal (𝓞 Qbar)) (σ : Γ) (n : ℕ), P.IsPrime → P.under (𝓞 ℚ) = v.asIdeal →
    (∀ x, σ • x - x ^ Ideal.absNorm v.asIdeal ∈ P) → (n : 𝓞 Qbar) ∉ P → HasCharpoly A n σ f
def PotentiallyAbelian : Prop := ∃ L : IntermediateField ℚ Qbar, FiniteDimensional ℚ L ∧
  ∀ σ ∈ L.fixingSubgroup, ∀ τ ∈ L.fixingSubgroup, ∀ x : Pts A, IsOfFinOrder x → act σ (act τ x) = act τ (act σ x)
def HasRealEndomorphism : Prop := ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : K →+* ℝ) (u : A ⨯ pt K ⟶ A),
  prod.lift 1 (𝟙 _) ≫ u = 1 ∧ ∀ n : ℤ, u ≠ prod.fst ^ n
def S3 : Prop := ∀ (A : Over (Spec (.of ℚ))) [GrpObj A], IsAbelianSurface A → PotentiallyAbelian A → Modular A
def RealEndomorphismSurfaceModularity : Prop := ∀ (A : Over (Spec (.of ℚ))) [GrpObj A], IsAbelianSurface A → HasRealEndomorphism A → Modular A
end AbelianSurfaceModularity
