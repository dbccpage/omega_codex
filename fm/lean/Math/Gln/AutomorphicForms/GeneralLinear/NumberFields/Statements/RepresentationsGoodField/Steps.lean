import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.RepresentationsGoodField.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodField.SolubleTowers

open NumberField Filter RamanujanSelberg
open GeneralLinearForms.SatakeSystemBackground (Sys ten ch)
open GeneralLinearForms.LanglandsGroupStatements (IsWeaklyAutomorphic Param HasEig)
open GeneralLinearForms.Local (Has lr PlaceOf CompletionLanglandsSubgroup)
open GeneralLinearForms.GoodFieldModel (Model RealPlace)
open GeneralLinearForms.Cuspidal (IsCuspidalSystem Irred trc CuspidalMembershipRules)
open Automorphic.Curve (extend)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.MainStatements₂.GoodField₂
variable {K : Type} [Field K] [NumberField K]

def AllGood (Q : ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop := ∀ (F : Type) [Field F] [NumberField F], Good F → Q F

variable (K) in
structure GoodFieldProperties : Prop where
  form : FormProperties K
  level : CuspidalRepLevelProperties K
  shift : ShiftedIsobaricProperties K
  sum : IsobaricSumProperties K
  lifts : Lifts K
  completed : Completed K

structure Extra (M : Model) (P : RealPlace M) : Prop where
  dense : ∀ (K : Type) [Field K] [NumberField K] (φ ψ : M.H K → ℂ) d e, Automorphic.IsChar d φ → Automorphic.IsChar e ψ → (∀ᶠ v in cofinite, ∀ u, M.Fr K v u → φ u = ψ u) → φ = ψ
  finite : ∀ (K : Type) [Field K] [NumberField K] d (ρ : Param (M.H K) d), (∀ (x : M.Z) ζ (u : M.H K), u.1 = x⁻¹ * P.ι (Twisted.eW ζ) * x → ρ u = 1) → (Set.range ρ).Finite
  pos : ∀ (K : Type) [Field K] [NumberField K], ∀ᶠ v in cofinite, ∀ u, M.Fr K v u → M.Z.pos u = Real.log (Twisted.placeAbsNorm₂ v)
variable (K) in
structure GoodFieldCharacterCorrespondence (M : Model) : Prop where
  eq : ∀ φ ψ (γ δ : Sys K), M.Tr φ γ → M.Tr ψ δ → (φ = ψ ↔ γ =ᶠ[cofinite] δ) ∧ M.Tr (φ + ψ) (γ + δ)
  cu : ∀ φ (γ : Sys K), M.Tr φ γ → (IsCuspidalSystem γ ↔ Irred ⇑φ)
  eig : ∀ n (ρ : Param (M.H K) n) γ, HasEig (M.Fr K) ρ γ ↔ ∃ φ, M.Tr φ γ ∧ ⇑φ = trc ρ
  line : (∀ ξ : C(M.H K, ℂ), Automorphic.IsChar 1 ξ → ∃ e, M.Tr ξ (ch e) ∧ IsCuspidalSystem (ch e)) ∧ ∀ e : Pl K → ℂ, IsCuspidalSystem (ch e) → ∃ ξ, M.Tr ξ (ch e) ∧ Automorphic.IsChar 1 ξ

structure Stage : Type 1 where
  M : Model
  P : RealPlace M
  A : Twisted.ArchFamily
  extra : Extra M P
  liftingCondition : GoodFieldModel.GoodFieldModelHypotheses M
  natural : P.Natural
  gives : P.Gives A
  loc : AllGood fun F _ _ => GoodFieldModel.LocalAt F M.fam A
  c : Qbar →+* ℂ
  names : ∀ (F : Type) [Field F] [NumberField F] (x : M.Z) a, P.b F x a = c (M.gal x (M.ε F a))
  act : ∀ w a, c (M.gal (P.ι w) a) = if phase w = 0 then conj (c a) else c a
  split : ∃ C : Subgroup M.Z, IsCompact (C : Set M.Z) ∧ Nonempty (M.Z ≃ₜ* Multiplicative ℝ × C)
structure Scene : Type 1 extends Stage where
  allGoodFieldProperties : AllGood GoodFieldProperties
  dict : AllGood fun F _ _ => GoodFieldCharacterCorrespondence F M

namespace Scene
variable (S : Scene)
def Carries (x : S.M.Z) (ε : K →+* Qbar) : Prop := ∀ a, S.M.gal x (S.M.ε K a) = ε a
def chi (ε : K →+* Qbar) (P : Isobaric K) (z : S.M.Z) : ℂ :=
  if h : (∃ x, S.Carries x ε) ∧ ∃ φ, S.M.Tr φ P.roots then extend h.2.choose (h.1.choose⁻¹ * z * h.1.choose) else 0
abbrev L : MainStatements₂.Langlands where
  Z := S.M.Z
  separated := inferInstance
  split := S.split
  gal := S.M.gal
  onto := S.M.onto
  padic p _ := S.M.e ⟨p, Fact.out⟩
  fin p _ := S.M.j ⟨p, Fact.out⟩
  gal_fin p _ := S.M.usual ⟨p, Fact.out⟩
  complex := S.c
  inf := S.P.ι
  gal_inf := S.act
  χ := S.chi

structure GroupProperties (F : Type) [Field F] [NumberField F] : Prop where
  ex (ε : F →+* Qbar) : ∃ x, S.Carries x ε
  mem (ε : F →+* Qbar) (x z) : S.Carries x ε → (z ∈ S.L.sub ε ↔ x⁻¹ * z * x ∈ S.M.H F)
  eq (ε : F →+* Qbar) (P : Isobaric F) (x φ z) : S.Carries x ε → S.M.Tr φ P.roots → S.chi ε P z = extend φ (x⁻¹ * z * x)
  fin (ε : F →+* Qbar) (p g) : (S.M.j p g ∈ S.L.sub ε ↔ g ∈ CompletionLanglandsSubgroup ((S.M.e p).comp ε)) ∧ ∀ P : Isobaric F, S.chi ε P (S.M.j p g) = S.M.fam ((S.M.e p).comp ε) P.roots g
  inf (ε : F →+* Qbar) (P : Isobaric F) (w) : S.chi ε P (S.P.ι w) = S.A (S.c.comp ε) P.roots w
  sph (P : Isobaric F) (p : Nat.Primes) (t : F →+* PadicAlgCl p) (v a) : PlaceOf t v → (Satake P v a ↔ Local.Unr t v (S.M.fam t P.roots) a)
  bijection (ε : F →+* Qbar) : S.L.Bijection ε
end Scene

def St_stage : Prop := Nonempty Stage
def St_mem : Prop := AllGood fun F _ _ => CuspidalMembershipRules F ∧
  (∀ γ γ' : Sys F, IsCuspidalSystem γ → IsCuspidalSystem γ' → ((IsCuspidalSystem fun v => ten (γ v) (γ' v)) ↔ ∀ α, Cuspidal.Member α (Cuspidal.tensorDualSystem γ) → Cuspidal.Member α (Cuspidal.tensorDualSystem γ') → α =ᶠ[cofinite] ch 1)) ∧
  ∀ (E : Type) [Field E] [NumberField E] [Algebra F E], Good E → Cuspidal.AnyBase F E
def St_powers : Prop := ∀ S : Stage, AllGood fun F _ _ => CuspidalMembershipRules F → GoodFieldCharacterCorrespondence F S.M ∧ ∀ (f : Form F) γ, Cuspidal.HasSatakeSystem f γ → Cuspidal.Powers f.n γ
def St_group : Prop := ∀ S : Scene, AllGood S.GroupProperties
def St_places : Prop := ∀ S : Scene, AllGood S.GroupProperties → AllGood fun F _ _ => ∀ P : Isobaric F, S.L.AtInfinity P ∧
  ∀ (ε : F →+* Qbar) (p : ℕ) [Fact p.Prime] v, S.L.IsPlace ε p v → S.L.AtPrime ε p v P
def St_transfers : Prop := ∀ S : Scene, AllGood S.GroupProperties → AllGood fun F _ _ => S.L.GoodTransfers F
def St_variety : Prop := AllGood fun F _ _ => IsobaricSumProperties F → ∀ X : Variety F, ∃ P, X.IsAutomorphic P

end GeneralLinearForms.MainStatements₂.GoodField₂
