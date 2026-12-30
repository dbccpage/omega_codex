import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.SatoTateVarieties.Statement

open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open ModelCorollaries.Statement (HasMean Equidistributed CuspFormAnyRank)
open Subgroup (connectedComponentOfOne)
open GaussianFoundations.Motives (Qbar)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Link.SatoTateComponents
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)
open GeneralLinearForms.Link.ST (UnitaryGroupProduct₂ LawIn FiniteDet)

variable {K : Type} [Field K] [NumberField K] {J : Type} [Fintype J]

def Density (P : Pl K → Prop) (c : ℂ) : Prop := HasMean (fun v => if P v then 1 else 0) c
def Lacunary (a : Sys K) : Prop := ¬Density (fun v => (a v).sum = 0) 0
def IsClassFun {G : Type} [Group G] (F : G → ℂ) : Prop := ∀ x y, F (x * y * x⁻¹) = F y
def Splits (M : Type) [Field M] [NumberField M] [Algebra K M] (v : Pl K) : Prop := ModelCorollaries.Statement.IsArtin v (1 : Gal(M/K))
def ev (P : MvPolynomial (J × ℤ) ℂ) (a : J → Multiset ℂ) : ℂ := MvPolynomial.eval (fun p => ((a p.1).map (· ^ p.2)).sum) P
def spec {n : J → ℕ} (x : UnitaryGroupProduct₂ n) (i : J) : Multiset ℂ := (x i).1.charpoly.roots
def cutOut {X : Type} [Fintype X] (R : Set (X → ℤ)) : Set (X → Circle) := {c | ∀ k ∈ R, ∏ b, c b ^ k b = 1}

structure Data (n : J → ℕ) (α : J → Sys K) : Type 1 where
  G : Subgroup (UnitaryGroupProduct₂ n)
  [compact : CompactSpace G]
  g : Pl K → G
  roots : ∀ᶠ v in cofinite, ∀ i, spec (g v).1 i = α i v
  equidistributed₂ : Equidistributed g
  M : Type
  [fld : Field M]
  [nf : NumberField M]
  [alg : Algebra K M]
  [gal : IsGalois K M]
  κ : G →ₜ* Gal(M/K)
  onto : Function.Surjective κ
  ker : ∀ x, κ x = 1 ↔ x ∈ connectedComponentOfOne G
  artin : ∀ᶠ v in cofinite, ModelCorollaries.Statement.IsArtin v (κ (g v))
attribute [instance] Data.compact Data.fld Data.nf Data.alg Data.gal

namespace Data
variable {n : J → ℕ} {α : J → Sys K} (D : Data n α)

structure Laws : Prop where
  indep [MeasurableSpace D.G] [BorelSpace D.G] (μ : Measure D.G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] (N : Type) [Field N] [NumberField N] [Algebra K N] [IsGalois K N]
    (σ : Pl K → Gal(N/K)) (h : Gal(N/K) → ℂ) (F : D.G → ℂ) : (∀ᶠ v in cofinite, ModelCorollaries.Statement.IsArtin v (σ v)) → IsClassFun h → IsClassFun F → Continuous F →
      HasMean (fun v => (F (D.g v) - ⨍ y in connectedComponent (D.g v), F y ∂μ) * h (σ v)) 0
  field (N : Type) [Field N] [NumberField N] [Algebra K N] [IsGalois K N] : (∀ᶠ v : Pl K in cofinite, Splits D.M v → Splits N v) ↔
    ∃ ε > (0 : ℝ), ∀ᶠ v in cofinite, (∀ i, ∀ z ∈ α i v, ‖z - 1‖ < ε) → Splits N v
  level (P) : Density (fun v => ev P (α · v) = 0) (Nat.card {s // ∀ x, D.κ x = s → ev P (spec x.1) = 0} / Module.finrank K D.M)

def IsCM : Prop := ∀ x y : connectedComponentOfOne D.G, Commute x y

def Abelian (n : J → ℕ) (α : J → Sys K) (E : Type) [Field E] [NumberField E] [Algebra K E] (χ : (Σ i, Fin (n i)) → Pl E → ℂ) : Prop :=
  (∀ b, IsWeaklyAutomorphic fun w => {χ b w}) ∧ ∀ᶠ w in cofinite, ∀ i, SatakeSystemBackground.res E (α i) w = Finset.univ.val.map fun a => χ ⟨i, a⟩ w

structure Exact : Prop where
  unram (v : Pl K) (a : J → Multiset ℂ) : (∀ i, ∃ Y, Has Y (α i) ∧ Y.HasIsobaricSatakeParameters v (a i)) →
    (∀ (Q : Pl D.M) (σ : Gal(D.M/K)), Q.under (𝓞 K) = v → IsFr Q 1 σ → σ = 1) ∧ ∃ x ∈ D.G, spec x = a
  base (E : Type) [Field E] [NumberField E] [Algebra K E] : ∃ (j : D.M →+* Qbar) (e : E →+* Qbar) (H : Subgroup D.G), j.comp (algebraMap K _) = e.comp (algebraMap K _) ∧
    (∀ x, x ∈ H ↔ ∀ m, j m ∈ Set.range e → D.κ x m = m) ∧ LawIn n (fun i => SatakeSystemBackground.res E (α i)) (H.map D.G.subtype)
  hodge (l : J → (K →+* ℂ) → Multiset ℂ) : (∀ i, HasIsobaricInfinitesimalCharacter₂ (α i) (l i)) → ∃ h : (K →+* ℂ) → Multiplicative ℂ →ₜ* D.G,
    (∀ τ ζ i, spec (h τ (.ofAdd ζ)).1 i = (l i τ).map (LanglandsGroupStatements.ex · ζ)) ∧ (Subgroup.normalClosure (⋃ τ, Set.range (h τ))).topologicalClosure = connectedComponentOfOne D.G
  cm (E : Type) [Field E] [NumberField E] [Algebra K E] (χ) : Abelian n α E χ → D.IsCM
  torus : D.IsCM → ∃ (χ : _) (z : _ → (D.M →+* ℂ) → ℂ) (c : connectedComponentOfOne D.G →ₜ* ((Σ i, Fin (n i)) → Circle)), Abelian n α D.M χ ∧
    (∀ b, HasIsobaricInfinitesimalCharacter₂ (fun w => {χ b w}) fun τ => {z b τ}) ∧ Function.Injective c ∧ (∀ y i, spec y.1.1 i = Finset.univ.val.map fun a => (c y ⟨i, a⟩ : ℂ)) ∧
    Set.range c = cutOut {k | ∀ τ, ∑ b, k b * z b τ = 0}
end Data

def Normal (a : Sys K) : Prop :=
  (∃ π : CuspFormAnyRank K, a =ᶠ[cofinite] π.params ∧ (π.IsNormalised ∨ FiniteDet a)) ∨ IsWeaklyAutomorphic a ∧ ∀ᶠ v in cofinite, ∀ z ∈ a v, IsAlgebraic ℚ z

variable (K)
structure Free : Prop where
  forms (J : Type) [Fintype J] (f : J → RankTwoForms.Statement.Eigenform K) : ∃ t : J → ℝ, (∀ i, FiniteDet (FiniteCoverTheory.Statement.satake (f i)) → t i = 0) ∧
    ∃ D : Data (fun _ => 2) fun i => ST.tw (FiniteCoverTheory.Statement.satake (f i)) (t i), D.Laws
  varieties (J : Type) [Fintype J] (α : J → Sys K) : (∀ i, ST.OfVarietyAt (α i)) → ∃ (n : J → ℕ) (D : Data n α), D.Laws

structure AllRanks : Prop where
  data (J : Type) [Fintype J] (n : J → ℕ) (α : J → Sys K) : (∀ i, Normal (α i) ∧ ∀ᶠ v in cofinite, (α i v).card = n i) → ∃ D : Data n α, D.Laws ∧ D.Exact
  lacunary (π : CuspFormAnyRank K) : ¬Lacunary π.params ↔ ∀ (E : Type) [Field E] [NumberField E] [Algebra K E], ∃ π' : CuspFormAnyRank E, π'.params =ᶠ[cofinite] SatakeSystemBackground.res E π.params

def LevelOne : Prop := ∀ (J : Type) [Fintype J] (n : J → ℕ) (α : J → Sys ℚ) (D : Data n α), D.Exact → (∀ v i, ∃ Y a, Has Y (α i) ∧ Y.HasIsobaricSatakeParameters v a) → ConnectedSpace D.G

def End : Prop := LevelOne ∧ ∀ (K : Type) [Field K] [NumberField K], Free K ∧ (AdelicTransferComparison.Transfers → AllRanks K)

end GeneralLinearForms.Link.SatoTateComponents
