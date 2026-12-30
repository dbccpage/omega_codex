import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.AdelicGeneralLinearGroup
import Gln.Functoriality.SmallRank.ClassFieldTheory.CMExtension.HermitianIdeles
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.HeckePolynomials
import Gln.Functoriality.SmallRank.Statements.Functoriality.MainTheorems
open scoped NumberField Quaternion Classical
open NumberField Matrix Filter
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP FiniteAdeles₄ finitePlaceEmbeddingGL Cusp Hecke)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands
section gen
variable {Γ : Type} [Group Γ] (Δ : Subgroup Γ) (R : Type) [CommRing R]
def FormsOfLevel₃ (K : Subgroup Γ) : Submodule R (Γ → R) where
  carrier := {f | (∀ γ ∈ Δ, ∀ x, f (γ * x) = f x) ∧ ∀ k ∈ K, ∀ x, f (x * k) = f x}
  add_mem' hf hg := ⟨fun γ h x => by simp [hf.1 γ h, hg.1 γ h], fun k h x => by simp [hf.2 k h, hg.2 k h]⟩
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  smul_mem' c f hf := ⟨fun γ h x => by simp [hf.1 γ h], fun k h x => by simp [hf.2 k h]⟩
variable [TopologicalSpace Γ]
def FormsOfOpenLevel : Submodule R (Γ → R) := ⨆ K ∈ {K : Subgroup Γ | IsOpen (K : Set Γ)}, FormsOfLevel₃ Δ R K
def Const (σ : Submodule ℂ (Γ → ℂ)) : Prop := σ ≤ FormsOfOpenLevel Δ ℂ ∧ σ ≠ ⊥ ∧ (∀ g, ∀ f ∈ σ, SymplecticTransfer.rt g f ∈ σ) ∧
  ∀ σ' ≤ σ, (∀ g, ∀ f ∈ σ', SymplecticTransfer.rt g f ∈ σ') → σ' = ⊥ ∨ σ' = σ
omit [TopologicalSpace Γ] in
def Has {H : Type} [Group H] (i : H →* Γ) (σ : Submodule ℂ (Γ → ℂ)) (ρ : Rp H) : Prop :=
  ∃ j : ρ.Y →ₗ[ℂ] (Γ → ℂ), j ≠ 0 ∧ (∀ y, j y ∈ σ) ∧ ∀ g y, j (ρ.π g y) = SymplecticTransfer.rt (i g) (j y)
omit [TopologicalSpace Γ] in
def IsIsotypic₂ {H : Type} [Group H] (i : H →* Γ) (σ : Submodule ℂ (Γ → ℂ)) (ρ : Rp H) : Prop :=
  σ ≤ Submodule.span ℂ {f | ∃ j : ρ.Y →ₗ[ℂ] (Γ → ℂ), (∀ y, j y ∈ σ) ∧
    (∀ g y, j (ρ.π g y) = SymplecticTransfer.rt (i g) (j y)) ∧ ∃ y, f = j y}
end gen
variable (F : Type) [Field F] [NumberField F]
abbrev FiniteAdelicGL2 : Type := GL (Fin 2) (FiniteAdeles₄ F)
structure Quat where
  D : Type
  [dr : DivisionRing D]
  [alg : Algebra F D]
  central : Algebra.IsCentral F D
  dim : Module.finrank F D = 4
  ι : D →ₐ[F] Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ F)
  span : Submodule.span (FiniteAdeles₄ F) (Set.range ι) = ⊤
  φ : RP F → (D →+* ℍ[ℝ])
  φ_alg : ∀ w a, φ w (algebraMap F D a) = (AutomorphicRepresentationsGL.reE w a : ℝ)
attribute [instance] Quat.dr Quat.alg
variable {F}
def Quat.u (Q : Quat F) : Q.Dˣ →* FiniteAdelicGL2 F := Units.map Q.ι.toRingHom.toMonoidHom
def Quat.Γ (Q : Quat F) : Subgroup (FiniteAdelicGL2 F) := Q.u.range
def localToFiniteAdelicGL2 (v : Pl F) : GLv (Fin 2) v →* FiniteAdelicGL2 F := Units.map (AutomorphicRepresentationsGL.jM v)
def productLevelSubgroup (K : ∀ v : Pl F, Subgroup (GLv (Fin 2) v)) : Subgroup (FiniteAdelicGL2 F) := ⨅ v, (K v ⊓ SymplecticTransfer.IntegralGLSubgroup v (Fin 2)).comap (SimpleTraceFormula.cp v)
def Lev (K : ∀ v : Pl F, Subgroup (GLv (Fin 2) v)) : Prop :=
  (∀ v, IsOpen (K v : Set (GLv (Fin 2) v)) ∧ K v ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) ∧ ∀ᶠ v in cofinite, K v = SymplecticTransfer.IntegralGLSubgroup v (Fin 2)
def Loc (σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)) (v : Pl F) (ρ : Rp (GLv (Fin 2) v)) : Prop := ρ.Good ∧ Has (localToFiniteAdelicGL2 v) σ ρ
def FactorsThroughDet (σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)) : Prop := ∀ f ∈ σ, ∀ g : FiniteAdelicGL2 F, g.val.det = 1 → SymplecticTransfer.rt g f = f
def IsWeightTwo (π : Cusp F (Fin 2)) : Prop := π.Unitary ∧ ∀ w, π.parR w = {(.inr (1, 0), 0)}
def IsJacquetLanglandsTransfer (σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)) (π : Cusp F (Fin 2)) : Prop := IsWeightTwo π ∧ ∀ v, Loc σ v (π.loc v)
section unitary
variable (F) (L : Type) [Field L] [NumberField L] [IsCMField L] [Algebra F L] (C : AutomorphyLiftingStatement.AdConj L)
def bc : FiniteAdelicGL2 F →* FiniteAdelicGL2 L := GeneralLinearGroup.map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L)
variable {F L}
def θ : FiniteAdelicGL2 L →* FiniteAdelicGL2 L where
  toFun g := GeneralLinearGroup.scalar _ (GeneralLinearGroup.det (GeneralLinearGroup.map C.c.toRingHom g))⁻¹ *
    GeneralLinearGroup.map C.c.toRingHom g
  map_one' := by simp
  map_mul' g h := by
    have hc : ∀ (z : (FiniteAdeles₄ L)ˣ) (x : FiniteAdelicGL2 L), x * GeneralLinearGroup.scalar _ z = GeneralLinearGroup.scalar _ z * x :=
      fun z x => Units.ext (Matrix.scalar_commute (z : FiniteAdeles₄ L) (fun _ => Commute.all _ _) x.val).symm.eq
    rw [map_mul, map_mul, mul_inv, map_mul, mul_assoc, mul_assoc, ← mul_assoc (GeneralLinearGroup.map _ g), hc, mul_assoc]
def U2 : Subgroup (FiniteAdelicGL2 L) := (θ C).eqLocus (MonoidHom.id _)
def Quat.ΔU (Q : Quat F) : Subgroup (U2 C) := Subgroup.closure {g | g.1.val ∈
  Submodule.span L (Set.range fun d : Q.D => (Q.ι d).map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L))}
def IntegralUnitaryLevel : Subgroup (U2 C) := (productLevelSubgroup fun w : Pl L => SymplecticTransfer.IntegralGLSubgroup w (Fin 2)).subgroupOf _
def pw (w : Pl L) : U2 C →* GLv (Fin 2) w := (SimpleTraceFormula.cp w).comp (U2 C).subtype
def IsSplitPlaceEmbedding (w : Pl L) (i : GLv (Fin 2) w →* U2 C) : Prop :=
  ∀ h, pw C w (i h) = h ∧ ∀ u, u ≠ w → u ≠ AutomorphyLiftingStatement.conjPlace L w → pw C u (i h) = 1
def LocalUnitarySubgroup (w : Pl L) : Subgroup (U2 C) := ⨅ u ∈ {u : Pl L | u ≠ w ∧ u ≠ AutomorphyLiftingStatement.conjPlace L w}, (pw C u).ker
variable (F) in
def Ext (χ : Hecke L) (f : FiniteAdelicGL2 F → ℂ) (Φ : U2 C → ℂ) : Prop := ∀ (g : U2 C) (d : FiniteAdelicGL2 F) (z : (FiniteAdeles₄ L)ˣ),
  g.1 = bc F L d * GeneralLinearGroup.scalar _ z → Φ g * χ.χ (1, C.u z) = f d
def Res (σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)) (χ : Hecke L) : Submodule ℂ (U2 C → ℂ) :=
  Submodule.span ℂ {Φ | ∃ f ∈ σ, Ext F C χ f Φ}
def Pair (σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)) (χ : Hecke L) : Prop := (∀ x, χ.χ (x, 1) = 1) ∧
  ∀ f ∈ σ, ∀ (t : (FiniteAdeles₄ F)ˣ) x, χ.χ (1, Units.map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L).toMonoidHom t) *
    f (x * GeneralLinearGroup.scalar _ t) = f x
end unitary
end QuaternionJacquetLanglands
