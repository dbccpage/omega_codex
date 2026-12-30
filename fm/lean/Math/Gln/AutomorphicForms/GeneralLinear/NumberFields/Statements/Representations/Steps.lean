import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Statement.EveryNumberField
import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquet.Theorem
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.FromTransfers
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Poles.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.BettiHodgeNumbers.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.LanglandsGroupLocalParameters.ComplexEmbeddings

open NumberField Filter RamanujanSelberg
open GeneralLinearForms.SatakeSystemBackground (Sys Eigen)
open GeneralLinearForms.LanglandsGroupStatements (IsWeaklyAutomorphic)
open GeneralLinearForms.Local (Has lr Model PlaceOf CompletionLanglandsSubgroup)
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)
open Automorphic.Curve (extend)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.MainStatements₂
variable {K : Type} [Field K] [NumberField K]

abbrev CuspidalRep.toForm (π : CuspidalRep K) (φ : π.vectors) : RamanujanSelberg.Form K := ⟨π.n, π.pos, φ.1, ((π.generates φ.1 φ.2).ge φ.2).1⟩
abbrev CuspidalRep.form (π : CuspidalRep K) : RamanujanSelberg.Form K := π.toForm (@Classical.epsilon _ π.nonempty.to_subtype fun φ => ExactTransfers.Mx (π.toForm φ))
def Shifted.toIsobaricSum₂ (P : Shifted K) : RealIsobaricSum K := ⟨P.toList.length, fun i => (P.toList.get i).1.form, fun i => (P.toList.get i).2⟩
def Isobaric.toIsobaricSumUnshifted (P : Isobaric K) : RealIsobaricSum K := Shifted.toIsobaricSum₂ (P.map fun π => (π, (0 : ℝ)))
def All (Q : ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop := ∀ (F : Type) [Field F] [NumberField F], Q F

section
variable (K)
structure FormProperties : Prop where
  gen (n : ℕ) (φ : G K n → ℂ) : generated φ = MultOne.generatedCuspForms φ
  max (π : CuspidalRep K) : ExactTransfers.Mx π.form
  cl (π : CuspidalRep K) (φ) : φ ∈ π.forms ↔ WhittakerRays.InCuspidalClass π.form φ
  ex (f : RamanujanSelberg.Form K) : Eigen f → ∃! π : CuspidalRep K, ConverseTheoremPreliminaries.Same π.form f
  inf (π : CuspidalRep K) (τ) : RamanujanSelberg.HasInfinitesimalCharacter τ π.form.φ (π.exponents τ)
structure FactorProperties : Prop where
  roots (π : CuspidalRep K) : π.roots = lr (LanglandsGroupStatements.FunctorialLifts₂.sat π.form)
  ne (π : CuspidalRep K) (v) : Nonempty (π.Component v)
  comp (π : CuspidalRep K) (v) (c : π.Component v) : GodementJacquetLocalFactors.IsComponent π.form c.σ c.i ∧ c.coefficients = GodementJacquetLocalFactors.coeffs c.σ
  same (v : Pl K) (n : ℕ) (C : Set (GeneralLinearAtPlace v n → ℂ)) (β) : (IsLFactor β C ↔ GodementJacquetLocalFactors.IsLFactor C β) ∧ ∀ a w, IsEpsilon β a w C ↔ GodementJacquetLocalFactors.IsEpsilon C β a w
structure CuspidalRepLevelProperties : Prop where
  data [RankinSelbergDefinitions.AdeleTopologyProperties K] (π : CuspidalRep K) (v) : EpsilonFactors₂.epsilonExponentAndRootNumber v π.form = ((π.conductor v : ℤ), π.rootNumber v)
  sat (π : CuspidalRep K) (v a) : Sat v π.form.φ a ↔ π.conductor v = 0 ∧ π.roots v = a
  invariants (π : CuspidalRep K) : π.Invariants
structure ShiftedIsobaricProperties : Prop where
  size (P : Shifted K) : P.toIsobaricSum₂.r = P.card ∧ P.toIsobaricSum₂.rank = (P.map (·.1.n)).sum
  sat (P : Shifted K) (v a) : P.toIsobaricSum₂.HasIsobaricSatakeParameters v a ↔ (∀ y ∈ P, y.1.conductor v = 0) ∧ P.roots v = a
  inf (P : Shifted K) (τ l) : P.toIsobaricSum₂.HasIsobaricInfinitesimalCharacter τ l ↔ l = P.bind fun y => (y.1.exponents τ).map fun z : ℂ => z + y.2
  ex (Y : RealIsobaricSum K) : (∀ᶠ v in cofinite, ∃ a, Y.HasIsobaricSatakeParameters v a) → ∃ P : Shifted K, (Y.Unitary → ∀ y ∈ P, y.2 = 0) ∧ P.card = Y.r ∧ P.toIsobaricSum₂.rank = Y.rank ∧
    (∀ v a, Y.HasIsobaricSatakeParameters v a → P.toIsobaricSum₂.HasIsobaricSatakeParameters v a) ∧ ∀ τ l, Y.HasIsobaricInfinitesimalCharacter τ l → P.toIsobaricSum₂.HasIsobaricInfinitesimalCharacter τ l
  unique (P Q : Shifted K) : P.roots =ᶠ[cofinite] Q.roots → P = Q
structure IsobaricSumProperties : Prop where
  has (P : Isobaric K) : Has P.toIsobaricSumUnshifted P.roots ∧ IsWeaklyAutomorphic P.roots ∧ HasIsobaricInfinitesimalCharacter₂ P.roots P.exponents
  sat (P : Isobaric K) (v a) : P.toIsobaricSumUnshifted.HasIsobaricSatakeParameters v a ↔ Satake P v a
  eps [RankinSelbergDefinitions.AdeleTopologyProperties K] (P : Isobaric K) (v) : EpsilonFactors₂.cond P.toIsobaricSumUnshifted v = P.conductor v ∧ EpsilonFactors₂.root P.toIsobaricSumUnshifted v = P.rootNumber v
  ex (γ : Sys K) : IsWeaklyAutomorphic γ → (ofRoots γ).roots =ᶠ[cofinite] γ
  max (P : Isobaric K) (Y γ) : Has Y γ → P.roots =ᶠ[cofinite] γ → Y.r = P.card ∧ Y.rank = P.rank ∧ lr γ = P.roots ∧ ∀ v a, Y.HasIsobaricSatakeParameters v a → Satake P v a
  cu (P : Isobaric K) (γ) : P.roots =ᶠ[cofinite] γ → (Cuspidal.IsCuspidalSystem γ ↔ P.card = 1) ∧ ∀ α, Cuspidal.Member α γ ↔ ∃ π ∈ P, π.roots =ᶠ[cofinite] α
  pole (P : Isobaric K) (γ l T) : P.roots =ᶠ[cofinite] γ → Link.Whole γ l T → ∀ u, T.count u = P.isobaricPoleOrder u
  foundations : Foundations K
def Completed : Prop := ∀ P : Isobaric K, ∃ μ T Λ, IsCompletion P μ T Λ ∧ ∀ μ', Twisted.Shifts P.roots μ' → μ' = μ
end

def St_form : Prop := All FormProperties
def St_factor : Prop := All FormProperties → All FactorProperties
def St_level : Prop := AdelicTransferComparison.Transfers → All FormProperties → All FactorProperties → All CuspidalRepLevelProperties
def St_shift : Prop := AdelicTransferComparison.Transfers → All FormProperties → All CuspidalRepLevelProperties → All ShiftedIsobaricProperties
def St_sum : Prop := AdelicTransferComparison.Transfers → All FormProperties → All FactorProperties → All CuspidalRepLevelProperties → All ShiftedIsobaricProperties → All IsobaricSumProperties

structure Scene : Type 1 where
  t : AdelicTransferComparison.Transfers
  form : All FormProperties
  level : All CuspidalRepLevelProperties
  shift : All ShiftedIsobaricProperties
  sum : All IsobaricSumProperties
  M : Model
  P : Twisted.RealPlace M
  A : Twisted.ArchFamily
  dict : All fun F _ _ => Cuspidal.CharacterSystemCorrespondence F M
  gives : P.Gives A
  par : MainTheorems₃.Parametric M.fam A
  c : Qbar →+* ℂ
  names : ∀ (F : Type) [Field F] [NumberField F] (x : M.Z) a, P.b F x a = c (M.gal x (M.ε F a))
  act : ∀ w a, c (M.gal (P.ι w) a) = if phase w = 0 then conj (c a) else c a
  split : ∃ C : Subgroup M.Z, IsCompact (C : Set M.Z) ∧ Nonempty (M.Z ≃ₜ* Multiplicative ℝ × C)
def SettingExists : Prop := AdelicTransferComparison.Transfers → All FormProperties → All CuspidalRepLevelProperties → All ShiftedIsobaricProperties → All IsobaricSumProperties → Nonempty Scene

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
def TwistedDatumParameter : Prop := Twisted.Always fun {F N} _ _ _ _ _ D => ∀ (P : ∀ i, Isobaric (D.E i)) (ε : N →+* Qbar), (∀ i, (P i).roots = D.δ i) →
  ∃ l : S.L.sub (ε.comp (algebraMap F N)) →* D.L, (∀ z a, ε ((l z).right a) = S.M.gal z.val (ε a)) ∧
    (∀ z i (x : D.X i), (l z).right • x = x → ((l z).left i x).val.trace = S.chi (ε.comp (D.em i x)) (P i) z.val) ∧
    ∀ (m : ℕ) (r : D.L →* ComplexUnitaryGroup₂ m), Twisted.IsContinuousOnDual r → ∃ Q : Isobaric F, D.SatLift r Q.toIsobaricSumUnshifted ∧ ∀ z, (r (l z)).val.trace = S.chi (ε.comp (algebraMap F N)) Q z.val
def ArtinIsobaricCorrespondence (F : Type) [Field F] [NumberField F] : Prop := ∀ r : Artin F, ∃ P, r.Gives P ∧
  (∀ Q : Isobaric F, r.Gives Q ∨ (∀ᶠ v in cofinite, LanglandsGroupStatements.Fits r.ρ v (Q.roots v)) → Q = P) ∧
  ∀ (ε : r.N →+* Qbar) z σ, (∀ a, ε (σ a) = S.M.gal z (ε a)) → S.chi (ε.comp (algebraMap F r.N)) P z = (r.ρ σ).val.trace
end Scene

def Extensions : Prop := All fun F _ _ => ∀ (E : Type) [Field E] [NumberField E] [Algebra F E], Extension F E
def St_group : Prop := ∀ S : Scene, All S.GroupProperties
def St_lifts : Prop := ∀ S : Scene, All S.GroupProperties → All Lifts ∧ All fun F _ _ => (∀ π : CuspidalRep F, Ramanujan π) ∧ Main.SelbergConj F
def St_extension : Prop := Scene → All Lifts → Extensions
def St_cuspidal : Prop := Scene → All Lifts → Extensions → All fun F _ _ => Mackey F ∧ ∀ π : CuspidalRep F, CuspidalityCriterion π
def St_riemann : Prop := Scene → All Lifts → All Riemann ∧ All Completed
def St_sato : Prop := Scene → All Lifts → All fun F _ _ => ∀ (s : ℕ) (π : Fin s → CuspidalRep F), ∃ t Γ, SatoTate π t Γ
def St_places : Prop := ∀ S : Scene, All S.GroupProperties → All Completed → All fun F _ _ => ∀ P : Isobaric F, S.L.AtInfinity P ∧
  ∀ (ε : F →+* Qbar) (p : ℕ) [Fact p.Prime] v, S.L.IsPlace ε p v → S.L.AtPrime ε p v P
def St_datum : Prop := ∀ S : Scene, All S.GroupProperties → S.TwistedDatumParameter
def St_artin : Prop := ∀ S : Scene, All S.GroupProperties → S.TwistedDatumParameter → All S.ArtinIsobaricCorrespondence
def St_transfers : Prop := ∀ S : Scene, All S.GroupProperties → S.TwistedDatumParameter → All S.ArtinIsobaricCorrespondence → All fun F _ _ => S.L.Transfers F
def St_maass : Prop := ∀ S : Scene, All S.ArtinIsobaricCorrespondence → (Quarter ∧ LeastEigenvalue) ∧
  All fun F _ _ => ∀ π : CuspidalRep F, (∀ τ, π.exponents τ = Multiset.replicate π.n 0) → ∃ r : Artin F, r.Gives {π}
def St_recip : Prop := Scene → All Riemann → All fun F _ _ => (∀ (π : CuspidalRep F) (x : ℝ), IsLAlgebraic₂ {(π, x)} → Algebraicity π x) ∧
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], Nonempty (PadicAlgCl ℓ ≃+* ℂ) ∧ ∀ j : PadicAlgCl ℓ ≃+* ℂ, MainStatements₂.Reciprocity F j
def St_variety : Prop := Scene → All fun F _ _ => ∀ X : Variety F, ∃ P, X.IsAutomorphic P

theorem glue (l1 : St_form) (l2 : St_factor) (l3 : St_level) (l4 : St_shift) (l5 : St_sum) (l6 : SettingExists) (l7 : St_group) (l8 : St_lifts) (l9 : St_extension)
    (l10 : St_cuspidal) (l11 : St_riemann) (l12 : St_sato) (l13 : St_places) (l14 : St_datum) (l15 : St_artin) (l16 : St_transfers) (l17 : St_maass)
    (l18 : St_recip) (l19 : St_variety) (t : AdelicTransferComparison.Transfers) : Result := by
  have lv := l3 t l1 (l2 l1)
  have sh := l4 t l1 lv
  obtain ⟨S⟩ := l6 t l1 lv sh (l5 t l1 (l2 l1) lv sh)
  have g := l7 S
  obtain ⟨li, ra⟩ := l8 S g
  have ex := l9 S li
  have cu := l10 S li ex
  obtain ⟨ri, co⟩ := l11 S li
  have pl := l13 S g co
  have da := l14 S g
  have ar := l15 S g da
  exact ⟨⟨S.L, fun F _ _ => ⟨(g F).bijection, fun ε p _ v P => (pl F P).2 ε p v, fun P => (pl F P).1, l16 S g da ar F⟩⟩,
    fun F _ _ => ⟨(S.sum F).foundations, ra F, ri F, ⟨ex F, (cu F).1⟩, fun r => (ar F r).imp fun _ h => ⟨h.1, fun Q k => h.2.1 Q (.inl k)⟩,
      (l18 S ri F).2, (l18 S ri F).1, ⟨li F, (cu F).2⟩, l12 S li F, (l17 S ar).2 F, l19 S F⟩,
    ⟨GeneralLinearForms.main.1.1, (MainTheorems₃.analytic t).selberg⟩, (l17 S ar).1⟩

end GeneralLinearForms.MainStatements₂
