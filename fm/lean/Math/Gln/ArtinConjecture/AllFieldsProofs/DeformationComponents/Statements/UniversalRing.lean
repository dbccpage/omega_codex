import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Families.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.Main
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.TorsionLimits
import Gln.Reciprocity.RegularWeight.Families.WeightChange.FramedBlocks
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CoefficientField.UnramifiedQuadraticExtension
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.RefinedPoints.CrystallineFibres
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.FramedLiftingRing.Ring
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.DilationRing.UniversalProperty
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.LiftingRingPoints.Points
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.FamilyAtPoint.Point
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.BaseRepresentation.DeRhamTypes
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.ExteriorPowerPeriods.Main
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.DerivationQuotient.Basic
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.ExactPoleOrder.Main
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.ExactPoleOrder.InvariantLine
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.AdjointPeriodVanishing.NoPeriod
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.AdjointPeriodVanishing.BasePointRoots
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.PrimeContainment.Height
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.LiftingRingQuotient.Quotient
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CharacterFamily.CrystallineData
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.BasePointPeriods.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
open scoped Matrix Classical
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal
variable {p : ℕ} [Fact p.Prime]

def kk (C : Const p) : ℕ := (C.h 0 - C.h (Fin.last _)).toNat

def IsEmbeddingFixingBase (C : Const p) (E : PField p) (σ : PadicHodge.Sg E) : Prop := ∀ a : E, (a : PadicAlgCl p) ∈ UnramifiedQuadraticBase C → σ a = a

open Classical in
def kB6 (C : Const p) (E : PField p) (i : ℕ) (σ : PadicHodge.Sg E) : ℕ := if i = C.N ∧ IsEmbeddingFixingBase C E σ then kk C else 0

def InvMovesBaseRoot (C : Const p) (δ : PadicHodge.Γ p) : Prop := δ⁻¹ (C.B.j C.B.root) ≠ C.B.j C.B.root

def weightBoxLower (C : Const p) (_δ : PadicHodge.Γ p) : ℤ := -C.h 0
def hi6 (C : Const p) (_δ : PadicHodge.Γ p) : ℤ := -C.h (Fin.last _)

def swapFirstLast₂ (C : Const p) : Fin C.N ≃ Fin C.N := Equiv.swap 0 (Fin.last _)

open Classical in
def htPsi (C : Const p) (w : ℕ) (j : Fin C.N) (δ : PadicHodge.Γ p) : ℤ :=
  -C.h j - (if j = Fin.last _ ∧ δ (C.B.j C.B.root) = C.B.j C.B.root then (w : ℤ) else 0)

def ew6 (C : Const p) (w : ℕ) (i : ℕ) (δ : PadicHodge.Γ p) : ℤ :=
  ∑ l : Fin C.N, if l.val < i then htPsi C w (swapFirstLast₂ C l) δ else 0

def wt6 (C : Const p) (w : ℕ) (δ : PadicHodge.Γ p) : Fin C.N → ℤ := hodge C w δ

open Classical in
def toIntegralUnit (E : PField p) (x : (PadicHodge.Qp p)ˣ) : (PadicHodge.OE E)ˣ :=
  if h : ∃ y : (PadicHodge.OE E)ˣ, (((y : PadicHodge.OE E) : PadicHodge.Qp p)) = x then h.choose else 1

open Classical in
def toIntegralGL₂ (E : PField p) {n : ℕ} (X : GL (Fin n) (PadicHodge.Qp p)) : GL (Fin n) (PadicHodge.OE E) :=
  if h : ∃ Y : GL (Fin n) (PadicHodge.OE E), Y.val.map Subtype.val = X.val then h.choose else 1

def basePointPartialProductChar (C : Const p) (E : PField p) (χ : PadicHodge.Γ p → (PadicHodge.Qp p)ˣ) (u : Fin C.N → PadicHodge.Γ p → (PadicHodge.Qp p)ˣ) (w : ℕ) (i : ℕ)
    (g : PadicHodge.Γ p) : (PadicHodge.OE E)ˣ :=
  toIntegralUnit E (∏ l : Fin C.N, if l.val < i then twistedOrdinaryCharacter C χ u w (swapFirstLast₂ C l) g else 1)

def basePointIntegralRep (C : Const p) (E : PField p) (V : PadicHodge.LRep p C.N) (g : PadicHodge.Γ p) : GL (Fin C.N) (PadicHodge.OE E) := toIntegralGL₂ E (V g)

open Classical in
def rootPsi (C : Const p) (𝒦 : PField p) (w : ℕ) (z : Fin C.N → PadicAlgCl p) (j : Fin C.N) : PadicAlgCl p :=
  if j = Fin.last _ then (p : PadicAlgCl p) ^ (-((resDeg 𝒦 : ℤ) * (C.h (Fin.last _) + ((w / 2 : ℕ) : ℤ)))) * z (Fin.last _)
  else (p : PadicAlgCl p) ^ (-((resDeg 𝒦 : ℤ) * C.h j)) * z j

structure CrystallineBasePoint₂ (C : Const p) (w₀ : ℕ) (V : PadicHodge.LRep p C.N) (χ : PadicHodge.Γ p → (PadicHodge.Qp p)ˣ)
    (u : Fin C.N → PadicHodge.Γ p → (PadicHodge.Qp p)ˣ) : Prop where
  coef : ∀ g ∈ H0 p, ∀ i j, (V g).val i j ∈ K0 p
  chi : IsChi χ
  unr : ∀ j, IsUnr (u j) ((1 + (p : PadicHodge.Qp p)) ^ 2 ^ (j.val + 1))
  sum : ∀ g ∈ H0 p, ∀ i j : Fin C.N, ((0 < i.val ∧ i.val < C.N - 1) ∨ (0 < j.val ∧ j.val < C.N - 1)) →
    (V g).val i j = if i = j then (twistedOrdinaryCharacter C χ u w₀ i g : PadicHodge.Qp p) else 0
  pole : ∃ x : Fin C.N → ArtinSoluble.P.BdRScalarExtension p, (∀ i, x i ∈ ArtinSoluble.P.DeRhamPeriods₂.ee p) ∧
    (∀ g ∈ H0 p, (((twistedOrdinaryCharacter C χ u w₀ (Fin.last _) g)⁻¹ : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p) •
      ((V g).val.map (algebraMap (PadicHodge.Qp p) (ArtinSoluble.P.BdRScalarExtension p)) *ᵥ fun i => ArtinSoluble.P.DeRhamPeriods₂.ga g (x i)) = x) ∧
    (∀ i, ArtinSoluble.P.DeRhamPeriods₂.cp 1 (x i) ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p (-(C.h 0 - C.h (Fin.last _)))) ∧
    ∃ i, ArtinSoluble.P.DeRhamPeriods₂.cp 1 (x i) ∉ ArtinSoluble.P.DeRhamPeriods₂.Fil p (-(C.h 0 - C.h (Fin.last _)) + 1)

theorem CrystallineBasePoint₂.of {C : Const p} {w₀ : ℕ} {V : PadicHodge.LRep p C.N} (h2 : SumAndPoleConditionAt C w₀ V) :
    ∃ χ u, CrystallineBasePoint₂ C w₀ V χ u := by
  obtain ⟨χ, hχ, u, hu, hs, hp⟩ := h2.chi
  exact ⟨χ, u, h2.coef, hχ, hu, hs, hp⟩

section Base
variable (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (E : PField p) [FiniteDimensional ℚ_[p] E]
  (w₀ : ℕ) (V : PadicHodge.LRep p C.N) (χ : PadicHodge.Γ p → (PadicHodge.Qp p)ˣ) (u : Fin C.N → PadicHodge.Γ p → (PadicHodge.Qp p)ˣ)

theorem basePoint_has_period (h𝒦 : Big C 𝒦) (hE : UnramifiedQuadraticBase C ≤ E) (hV : BaseRep C 𝒦 w₀ V) (A : CrystallineBasePoint₂ C w₀ V χ u) :
    ∀ i, 1 ≤ i → i ≤ C.N → PeriodModule.HasPer 𝒦.fixingSubgroup
      (PeriodModule.twistedExteriorPower₂ i (fun h => (basePointIntegralRep C E V h).val) (basePointPartialProductChar C E χ u w₀ i)) (AlgHom.id ℤ_[p] (PadicHodge.OE E)) (kk C) (kB6 C E i) := by
  exact fun i h1 hN => ArtinAllFieldsProofs.BasePointCharacterPeriods.main C 𝒦 E w₀ V χ u h𝒦 hE hV A.coef A.chi A.unr i h1 hN

theorem basePoint_period_exact_pole_order (h𝒦 : Big C 𝒦) (hE : UnramifiedQuadraticBase C ≤ E) (hV : BaseRep C 𝒦 w₀ V) (A : CrystallineBasePoint₂ C w₀ V χ u) :
    ∀ i σ, 1 ≤ i → i ≤ C.N → IsEmbeddingFixingBase C E σ → ¬ PeriodModule.HasPer 𝒦.fixingSubgroup
      (PeriodModule.twistedExteriorPower₂ i (fun h => (basePointIntegralRep C E V h).val) (basePointPartialProductChar C E χ u w₀ i)) (AlgHom.id ℤ_[p] (PadicHodge.OE E)) (kk C)
      (Function.update (kB6 C E i) σ (kB6 C E i σ + 1)) := by
  intro i σ hi1 hiN hB
  refine ArtinAllFieldsProofs.ExactPoleOrder.no_per C 𝒦 E h𝒦 hE hV A.chi A.unr A.coef A.sum A.pole hi1 hiN σ hB
    (fun hlt v v0 a b c => ArtinAllFieldsProofs.ExactPoleOrder.line C 𝒦 h𝒦 hV A.chi A.unr a b c) _ ?_
  simp [kB6, kk, hB]

theorem wedge_no_jordan_block (h𝒦 : Big C 𝒦) (hE : UnramifiedQuadraticBase C ≤ E) (hV : BaseRep C 𝒦 w₀ V) (A : CrystallineBasePoint₂ C w₀ V χ u) :
    ∀ i, 1 ≤ i → i ≤ C.N →
      ¬ PeriodModule.IsFrobeniusJordanBlock 𝒦.fixingSubgroup (PeriodModule.twistedExteriorPower₂ i (fun h => (basePointIntegralRep C E V h).val) (basePointPartialProductChar C E χ u w₀ i)) (kk C) := by
  intro i hi1 hiN
  obtain ⟨d⟩ := ArtinAllFieldsProofs.CrystallinePeriodCharacters.mkDat C 𝒦 E w₀ V χ u h𝒦 hE hV A.coef A.chi A.unr (swapFirstLast₂ C) i hiN
    (fun h => (basePointIntegralRep C E V h).val) (basePointPartialProductChar C E χ u w₀ i)
    (fun g hg => by simp only [basePointIntegralRep, toIntegralGL₂]; rw [dif_pos hg]; exact hg.choose_spec)
    (fun g hg => by simp only [basePointPartialProductChar, toIntegralUnit]; rw [dif_pos hg]; exact hg.choose_spec)
  exact ArtinAllFieldsProofs.CrystallinePeriodCharacters.not_jordan_wedge d (kk C)

theorem basePoint_periods_form_line (h𝒦 : Big C 𝒦) (hE : UnramifiedQuadraticBase C ≤ E) (hV : BaseRep C 𝒦 w₀ V) (A : CrystallineBasePoint₂ C w₀ V χ u) :
    ∀ i, 1 ≤ i → i ≤ C.N → ∀ x x', PeriodModule.Per 𝒦.fixingSubgroup
      (PeriodModule.twistedExteriorPower₂ i (fun h => (basePointIntegralRep C E V h).val) (basePointPartialProductChar C E χ u w₀ i)) (AlgHom.id ℤ_[p] (PadicHodge.OE E)) (kk C) 0 x →
      PeriodModule.Per 𝒦.fixingSubgroup (PeriodModule.twistedExteriorPower₂ i (fun h => (basePointIntegralRep C E V h).val) (basePointPartialProductChar C E χ u w₀ i))
        (AlgHom.id ℤ_[p] (PadicHodge.OE E)) (kk C) 0 x' →
      ∃ a b : PadicHodge.OE E, (a ≠ 0 ∨ b ≠ 0) ∧ (fun l => BreuilKisin.aB _ a * x l) = fun l => BreuilKisin.aB _ b * x' l := by
  intro i hi1 hiN
  obtain ⟨d⟩ := ArtinAllFieldsProofs.CrystallinePeriodCharacters.mkDat C 𝒦 E w₀ V χ u h𝒦 hE hV A.coef A.chi A.unr (swapFirstLast₂ C) i hiN
    (fun h => (basePointIntegralRep C E V h).val) (basePointPartialProductChar C E χ u w₀ i)
    (fun g hg => by simp only [basePointIntegralRep, toIntegralGL₂]; rw [dif_pos hg]; exact hg.choose_spec)
    (fun g hg => by simp only [basePointPartialProductChar, toIntegralUnit]; rw [dif_pos hg]; exact hg.choose_spec)
  rintro x x' ⟨hx, hx', -⟩ ⟨hy, hy', -⟩
  exact ArtinAllFieldsProofs.CrystallinePeriodCharacters.line d (kk C) x x' hx hx' hy hy'

theorem basePoint_adjoint_twist_no_period (h𝒦 : Big C 𝒦) (hE : UnramifiedQuadraticBase C ≤ E) (hV : BaseRep C 𝒦 w₀ V) (A : CrystallineBasePoint₂ C w₀ V χ u) :
    ∀ g' : ℕ, ¬ PeriodModule.HasPer 𝒦.fixingSubgroup (PeriodModule.cyclotomicTwist₂ 1 (PeriodModule.adR (basePointIntegralRep C E V))) (AlgHom.id ℤ_[p] (PadicHodge.OE E)) g' 0 := by
  obtain ⟨M, hFm, hM⟩ := hV.roots
  have hR := ArtinAllFieldsProofs.AdjointTwistPeriodVanishing₂.rd 𝒦
  have hY := ArtinAllFieldsProofs.AdjointTwistPeriodVanishing₂.exists_integral_matrix_eq_on_fixingSubgroup hV.crys.1.1 hE h𝒦.1 A.coef hV.one
  refine ArtinAllFieldsProofs.AdjointTwistPeriodVanishing₂.no_per (EichlerShimuraIwahori.fixPhi p) (basePointIntegralRep C E V) (fun g hg => ?_) 𝒦.fixingSubgroup_isOpen hR hFm _ hM
    (ArtinAllFieldsProofs.AdjointTwistPeriodVanishing₂.roots_ne hV.wt.1 hR.1)
  have hu : IsUnit (V g).val.det := (Matrix.isUnit_iff_isUnit_det _).1 (V g).isUnit
  rw [show basePointIntegralRep C E V g = (hY g hg).choose by simp only [basePointIntegralRep, toIntegralGL₂, dif_pos (hY g hg)], (hY g hg).choose_spec]
  simp only [toL, dif_pos hg, dif_pos hu]
  rfl

theorem basePoint_deRham_and_weights (h𝒦 : Big C 𝒦) (hE : UnramifiedQuadraticBase C ≤ E) (hV : BaseRep C 𝒦 w₀ V) (A : CrystallineBasePoint₂ C w₀ V χ u)
    (hper : ∀ i, 1 ≤ i → i ≤ C.N → PeriodModule.HasPer 𝒦.fixingSubgroup
      (PeriodModule.twistedExteriorPower₂ i (fun h => (basePointIntegralRep C E V h).val) (basePointPartialProductChar C E χ u w₀ i)) (AlgHom.id ℤ_[p] (PadicHodge.OE E)) (kk C) (kB6 C E i))
    (hex : ∀ i σ, 1 ≤ i → i ≤ C.N → IsEmbeddingFixingBase C E σ → ¬ PeriodModule.HasPer 𝒦.fixingSubgroup
      (PeriodModule.twistedExteriorPower₂ i (fun h => (basePointIntegralRep C E V h).val) (basePointPartialProductChar C E χ u w₀ i)) (AlgHom.id ℤ_[p] (PadicHodge.OE E)) (kk C)
      (Function.update (kB6 C E i) σ (kB6 C E i σ + 1)))
    (hjo : ∀ i, 1 ≤ i → i ≤ C.N →
      ¬ PeriodModule.IsFrobeniusJordanBlock 𝒦.fixingSubgroup (PeriodModule.twistedExteriorPower₂ i (fun h => (basePointIntegralRep C E V h).val) (basePointPartialProductChar C E χ u w₀ i)) (kk C))
    (hli : ∀ i, 1 ≤ i → i ≤ C.N → ∀ x x', PeriodModule.Per 𝒦.fixingSubgroup
      (PeriodModule.twistedExteriorPower₂ i (fun h => (basePointIntegralRep C E V h).val) (basePointPartialProductChar C E χ u w₀ i)) (AlgHom.id ℤ_[p] (PadicHodge.OE E)) (kk C) 0 x →
      PeriodModule.Per 𝒦.fixingSubgroup (PeriodModule.twistedExteriorPower₂ i (fun h => (basePointIntegralRep C E V h).val) (basePointPartialProductChar C E χ u w₀ i))
        (AlgHom.id ℤ_[p] (PadicHodge.OE E)) (kk C) 0 x' →
      ∃ a b : PadicHodge.OE E, (a ≠ 0 ∨ b ≠ 0) ∧ (fun l => BreuilKisin.aB _ a * x l) = fun l => BreuilKisin.aB _ b * x' l)
    (had : ∀ g' : ℕ, ¬ PeriodModule.HasPer 𝒦.fixingSubgroup (PeriodModule.cyclotomicTwist₂ 1 (PeriodModule.adR (basePointIntegralRep C E V))) (AlgHom.id ℤ_[p] (PadicHodge.OE E)) g' 0) :
    PeriodModule.BasePointHypotheses 𝒦.fixingSubgroup C.N (kk C) (IsEmbeddingFixingBase C E) (kB6 C E) (InvMovesBaseRoot C) (weightBoxLower C) (hi6 C) (basePointIntegralRep C E V)
      (basePointPartialProductChar C E χ u w₀) (wt6 C w₀) (ew6 C w₀) := by
  classical
  have hK0 : K0 p ≤ E := (ArtinAllFieldsProofs.BaseRepresentationDeRham.UnramifiedQuadraticCyclotomic.k0_eq C).le.trans hE
  have hH : (𝒦.fixingSubgroup : Subgroup (PadicHodge.Γ p)) ≤ H0 p := ArtinAllFieldsProofs.BaseRepresentationDeRham.Soft.le_h0 h𝒦.1
  have hop : IsOpen ((𝒦.fixingSubgroup : Subgroup (PadicHodge.Γ p)) : Set (PadicHodge.Γ p)) :=
    IntermediateField.fixingSubgroup_isOpen _
  have hVr : PadicHodge.IsRepL 𝒦.fixingSubgroup V := hV.crys.1.1
  have hρ := fun g (hg : g ∈ 𝒦.fixingSubgroup) =>
    ArtinAllFieldsProofs.BaseRepresentationDeRham.Soft.rho_spec (E := E) hVr (fun x hx i j => hK0 (A.coef x (hH hx) i j)) hV.one hg
  have heq : ∀ g ∈ 𝒦.fixingSubgroup, PadicHodge.toL (basePointIntegralRep C E V) g = V g := fun g hg => (hρ g hg).1
  have hR : PadicHodge.IsRepL 𝒦.fixingSubgroup (PadicHodge.toL (basePointIntegralRep C E V)) :=
    PeriodModule.DeRhamBoxCongruence.isRepL_congr _ (fun g hg => (heq g hg).symm) hVr
  have hDB : ∀ δ, PhiModuleTheory.T.DBs (PadicHodge.toL (basePointIntegralRep C E V)) δ (wt6 C w₀ δ) := fun δ =>
    PeriodModule.PeriodDataCongruence.deRhamBasis_of_eqOn_open _ hop _ _ δ _ heq (ArtinAllFieldsProofs.BaseRepresentationDeRham.Soft.deRhamType_of_hasHT hV.crys.1 δ _ (hV.crys.2 δ))
  have hcmp : ∀ (δ : PadicHodge.Γ p) (σ : PadicHodge.Sg E), PeriodModule.Cmp δ σ →
      (IsEmbeddingFixingBase C E σ ↔ δ (C.B.j C.B.root) = C.B.j C.B.root) := by
    intro δ σ hc
    let r : E := ⟨C.B.j C.B.root, hE (IntermediateField.mem_adjoin_simple_self _ _)⟩
    constructor
    · intro h
      have e := (hc r).symm.trans (h r (IntermediateField.mem_adjoin_simple_self _ _))
      have e' : δ⁻¹ (C.B.j C.B.root) = C.B.j C.B.root := e
      conv_lhs => rw [← e']
      exact δ.apply_symm_apply _
    · intro h a ha
      have hi : δ⁻¹ ∈ (UnramifiedQuadraticBase C).fixingSubgroup := Subgroup.inv_mem _ ((ArtinAllFieldsProofs.BaseRepresentationDeRham.UnramifiedQuadraticCyclotomic.mem_fixingSubgroup_quadraticField_iff_fixes_sqrtNegD C).2 h)
      exact (hc a).trans ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hi _ ha)
  have hA6 : ∀ δ : PadicHodge.Γ p, InvMovesBaseRoot C δ ↔ ¬ δ (C.B.j C.B.root) = C.B.j C.B.root := fun δ =>
    not_congr ⟨fun h => by conv_lhs => rw [← h]
                           exact δ.apply_symm_apply _,
      fun h => by conv_lhs => rw [← h]
                  exact δ.symm_apply_apply _⟩
  have hκ : (0 : ℤ) < C.κ := by exact_mod_cast C.κ_pos
  have hh : ∀ a c : Fin C.N, a < c → C.h c < C.h a := fun a c h => by
    have : (a.val : ℤ) < c.val := by exact_mod_cast h
    simp only [Const.h]; nlinarith
  have h0 : ∀ a : Fin C.N, C.h a ≤ C.h 0 := fun a => by
    rcases eq_or_ne a 0 with rfl | h
    · exact le_rfl
    · exact (hh 0 a (Fin.pos_of_ne_zero h)).le
  have hl : ∀ a : Fin C.N, C.h (Fin.last _) ≤ C.h a := fun a => by
    rcases eq_or_ne a (Fin.last _) with rfl | h
    · exact le_rfl
    · exact (hh a _ (lt_of_le_of_ne (Fin.le_last a) h)).le
  have hk : (kk C : ℤ) = C.h 0 - C.h (Fin.last _) := Int.toNat_of_nonneg (by linarith [hl 0])
  have hoff : ∀ δ : PadicHodge.Γ p, ¬ δ (C.B.j C.B.root) = C.B.j C.B.root → ∀ l, wt6 C w₀ δ l = -C.h l := fun δ h l => by
    show hodge C w₀ δ l = _
    unfold hodge
    rw [if_neg fun h' => h h'.2, sub_zero]
  refine ⟨(PhiModuleTheory.T.deRhamBasis_laws p).dR _ _ _ |>.2 ⟨hR, fun δ => ⟨_, hDB δ⟩⟩, fun g hg => (hρ g hg).2, fun g hg => ?_, hDB,
    fun i δ => ?_, fun δ σ hc => ⟨fun hB => ?_, fun hB => ?_⟩, fun δ σ hc => (hA6 δ).trans (not_congr (hcmp δ σ hc)).symm,
    fun δ hδ => ⟨hR, wt6 C w₀ δ, fun l => ?_, hDB δ⟩, fun i σ hσ => ?_, fun i δ σ h1 h2 hc hσ => ?_,
    hper, hex, hjo, hli, had⟩
  · exact h𝒦.2 g hg
  · exact ArtinAllFieldsProofs.BaseRepresentationDeRham.Soft.deRhamType_character_prod C hK0 A.chi A.unr w₀ i δ
  · intro a c hac
    have hd := (hcmp δ σ hc).1 hB
    have hc0 : c ≠ 0 := (lt_of_le_of_lt (Fin.zero_le a) hac).ne'
    show hodge C w₀ δ a < hodge C w₀ δ c
    unfold hodge
    rw [if_neg (fun h : c = 0 ∧ δ (C.B.j C.B.root) = C.B.j C.B.root => hc0 h.1)]
    have := hh a c hac
    split_ifs <;> push_cast <;> linarith [Int.natCast_nonneg w₀]
  · intro a c e
    have hd := fun h => hB ((hcmp δ σ hc).2 h)
    rw [hoff δ hd, hoff δ hd] at e
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · linarith [hh _ _ h]
    · linarith [hh _ _ h]
  · rw [hoff δ ((hA6 δ).1 hδ)]
    exact ⟨neg_le_neg (h0 l), neg_le_neg (hl l)⟩
  · exact if_neg fun h => hσ h.2
  · have hd := (hcmp δ σ hc).1 hσ
    have hlast : (0 : Fin C.N) ≠ Fin.last _ := by
      intro h
      have h' := congrArg Fin.val h
      have := C.two_le
      have e : (0 : ℕ) = 2 * C.b := h' 
      omega
    have term : ∀ l : Fin C.N, wt6 C w₀ δ l - htPsi C w₀ (swapFirstLast₂ C l) δ =
        (if l = 0 then -(kk C : ℤ) else 0) + (if l = Fin.last _ then (kk C : ℤ) else 0) := by
      intro l
      show hodge C w₀ δ l - _ = _
      unfold hodge htPsi swapFirstLast₂
      rcases eq_or_ne l 0 with rfl | hl0
      · rw [Equiv.swap_apply_left, if_pos ⟨rfl, hd⟩, if_pos ⟨rfl, hd⟩, if_pos rfl, if_neg hlast, hk]; ring
      rcases eq_or_ne l (Fin.last _) with rfl | hll
      · rw [Equiv.swap_apply_right, if_neg (fun h => hl0 h.1), if_neg (fun h => hlast h.1), if_neg hl0,
          if_pos rfl, hk]; ring
      · rw [Equiv.swap_apply_of_ne_of_ne hl0 hll, if_neg (fun h => hl0 h.1), if_neg (fun h => hll h.1),
          if_neg hl0, if_neg hll]; ring
    have hsum : PeriodModule.partialWeightSum (wt6 C w₀ δ) i - ew6 C w₀ i δ =
        (if (0 : Fin C.N).val < i then -(kk C : ℤ) else 0) + (if (Fin.last (2 * C.b)).val < i then (kk C : ℤ) else 0) := by
      unfold PeriodModule.partialWeightSum ew6
      rw [← Finset.sum_sub_distrib]
      have e : ∀ l : Fin C.N, ((if l.val < i then wt6 C w₀ δ l else 0) -
          if l.val < i then htPsi C w₀ (swapFirstLast₂ C l) δ else 0) =
          (if l = 0 then (if (0 : Fin C.N).val < i then -(kk C : ℤ) else 0) else 0) +
            (if l = Fin.last _ then (if (Fin.last (2 * C.b)).val < i then (kk C : ℤ) else 0) else 0) := by
        intro l
        by_cases hli' : l.val < i
        · rw [if_pos hli', if_pos hli', term l]
          congr 1
          · by_cases hz : l = 0
            · subst hz; rw [if_pos rfl, if_pos rfl, if_pos hli']
            · rw [if_neg hz, if_neg hz]
          · by_cases hz : l = Fin.last _
            · subst hz; rw [if_pos rfl, if_pos rfl, if_pos hli']
            · rw [if_neg hz, if_neg hz]
        · rw [if_neg hli', if_neg hli']
          by_cases hz : l = 0
          · subst hz; rw [if_neg hli', if_neg hlast]; simp
          by_cases hz' : l = Fin.last _
          · subst hz'; rw [if_neg hli', if_neg hz]; simp
          · rw [if_neg hz, if_neg hz']; simp
      rw [Finset.sum_congr rfl fun l _ => e l, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.sum_ite_eq', if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)]
    rw [add_sub_assoc, hsum]
    unfold kB6
    have hN : C.N = 2 * C.b + 1 := rfl
    rw [if_pos (show (0 : Fin C.N).val < i from h1), Fin.val_last]
    by_cases hi : i = C.N
    · rw [if_pos ⟨hi, hσ⟩, if_pos (by omega)]; ring
    · rw [if_neg (fun h => hi h.1), if_neg (by omega)]; simp

theorem basePoint_conditions (h𝒦 : Big C 𝒦) (hE : UnramifiedQuadraticBase C ≤ E) (hV : BaseRep C 𝒦 w₀ V) (A : CrystallineBasePoint₂ C w₀ V χ u) :
    PeriodModule.BasePointHypotheses 𝒦.fixingSubgroup C.N (kk C) (IsEmbeddingFixingBase C E) (kB6 C E) (InvMovesBaseRoot C) (weightBoxLower C) (hi6 C) (basePointIntegralRep C E V)
      (basePointPartialProductChar C E χ u w₀) (wt6 C w₀) (ew6 C w₀) :=
  basePoint_deRham_and_weights C 𝒦 E w₀ V χ u h𝒦 hE hV A (basePoint_has_period C 𝒦 E w₀ V χ u h𝒦 hE hV A) (basePoint_period_exact_pole_order C 𝒦 E w₀ V χ u h𝒦 hE hV A)
    (wedge_no_jordan_block C 𝒦 E w₀ V χ u h𝒦 hE hV A) (basePoint_periods_form_line C 𝒦 E w₀ V χ u h𝒦 hE hV A) (basePoint_adjoint_twist_no_period C 𝒦 E w₀ V χ u h𝒦 hE hV A)

end Base

section S
variable {C : Const p} {𝒦 : PField p} {E : PField p} {I : Type}

def IsIntegerLinear {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {Z : Dom E} (f : R.R →+* Z) : Prop :=
  ∀ (a : LocalLiftingRing.OE E) (a' : IntegerSubring₂ E), (a : PadicAlgCl p) = a' → f (algebraMap (LocalLiftingRing.OE E) R.R a) = algebraMap (IntegerSubring₂ E) Z a'

def DataMap {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {Z : Dom E} (f : R.R →+* Z) (wS : R.R) (ρS : I → 𝒦.fixingSubgroup → Mat (2 * C.b) R.R)
    (zS : I → Fin C.N → R.R) (w : Z) (ρ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) Z) (z : I → Fin C.N → Z) : Prop :=
  IsIntegerLinear f ∧ f wS = w ∧ (∀ u s, (ρS u s).map f = ρ u s) ∧ ∀ u i, f (zS u i) = z u i

def IsUniversalFamilyRing (C : Const p) (𝒦 : PField p) (ϖ : IntegerSubring₂ E) (I : Type) (R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (wS : R.R)
    (ρS : I → 𝒦.fixingSubgroup → Mat (2 * C.b) R.R) (zS : I → Fin C.N → R.R) : Prop :=
  ∀ (Z : Dom E) (w : Z) (ρ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) Z) (z : I → Fin C.N → Z), DilationQuotientFamily C 𝒦 ϖ Z w ρ z →
    ∃ f : R.R →+* Z, Function.Surjective f ∧ DataMap f wS ρS zS w ρ z

def AtY {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (wS : R.R) (ρS : I → 𝒦.fixingSubgroup → Mat (2 * C.b) R.R) (zS : I → Fin C.N → R.R)
    (yR : FramedDeformation.OPt R) (w₀ : PadicAlgCl p) (V : PadicHodge.LRep p C.N) (z₀ : Fin C.N → PadicAlgCl p) : Prop :=
  ((yR wS : LocalLiftingRing.OE E) : PadicAlgCl p) = w₀ ∧ (∀ u s i j, ((yR ((ρS u s) i j) : LocalLiftingRing.OE E) : PadicAlgCl p) = (V s.1).val i j) ∧
    ∀ u i, ((yR (zS u i) : LocalLiftingRing.OE E) : PadicAlgCl p) = z₀ i
end S

def ptR {E : PField p} {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {Z : Dom E} (f : R.R →+* Z) (b : Z.Pt)
    (h : ∀ a : LocalLiftingRing.OE E, b.f (f (algebraMap (LocalLiftingRing.OE E) R.R a)) = (a : PadicAlgCl p)) : PolarisedDeformation.Pt R where
  toRingHom := b.f.comp f
  commutes' a := h a

theorem point_comp_algebraMap_of_isIntegerLinear {E : PField p} {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {Z : Dom E} {f : R.R →+* Z} (hf : IsIntegerLinear f) (b : Z.Pt) :
    ∀ a : LocalLiftingRing.OE E, b.f (f (algebraMap (LocalLiftingRing.OE E) R.R a)) = (a : PadicAlgCl p) := by
  intro a
  rw [hf a ⟨(a : PadicAlgCl p), a.2.1, by simpa [← NNReal.coe_le_coe] using a.2.2⟩ rfl]
  exact b.lin _

def IsUniversalFramedLift₂ (C : Const p) (𝒦 : PField p) {E : PField p} (I : Type) (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (wA : A.R)
    (ρA : I → 𝒦.fixingSubgroup → Mat (2 * C.b) A.R) (zA : I → Fin C.N → A.R) : Prop :=
  (∀ u, IsLift (ρA u)) ∧ wA ∈ IsLocalRing.maximalIdeal A.R ∧ (∀ u i, zA u i - 1 ∈ IsLocalRing.maximalIdeal A.R) ∧
  ∀ (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (w : B.R) (ρ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) B.R) (z : I → Fin C.N → B.R),
    (∀ u, IsLift (ρ u)) → w ∈ IsLocalRing.maximalIdeal B.R → (∀ u i, z u i - 1 ∈ IsLocalRing.maximalIdeal B.R) →
    ∃! v : A.R →ₐ[LocalLiftingRing.OE E] B.R, v wA = w ∧ (∀ u s, (ρA u s).map v = ρ u s) ∧ ∀ u i, v (zA u i) = z u i

def IsUniversalDilation₂ (C : Const p) (𝒦 : PField p) {E : PField p} (I : Type) (ϖo : LocalLiftingRing.OE E) (R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (wS : R.R)
    (ρS : I → 𝒦.fixingSubgroup → Mat (2 * C.b) R.R) (zS : I → Fin C.N → R.R) : Prop :=
  (∀ u, IsLift (ρS u)) ∧ wS ∈ FramedDeformation.spanAlgebraMapPow ϖo 1 R.R * IsLocalRing.maximalIdeal R.R ∧
  (∀ u i, zS u i - 1 ∈ FramedDeformation.spanAlgebraMapPow ϖo 1 R.R * IsLocalRing.maximalIdeal R.R) ∧
  (∀ u s i j, (ρS u s - 1) i j ∈ FramedDeformation.spanAlgebraMapPow ϖo 1 R.R * IsLocalRing.maximalIdeal R.R) ∧
  ∀ (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (w : B.R) (ρ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) B.R) (z : I → Fin C.N → B.R),
    (∀ b : B.R, (p : B.R) * b = 0 → b = 0) → (∀ u, IsLift (ρ u)) →
    w ∈ FramedDeformation.spanAlgebraMapPow ϖo 1 B.R * IsLocalRing.maximalIdeal B.R →
    (∀ u i, z u i - 1 ∈ FramedDeformation.spanAlgebraMapPow ϖo 1 B.R * IsLocalRing.maximalIdeal B.R) →
    (∀ u s i j, (ρ u s - 1) i j ∈ FramedDeformation.spanAlgebraMapPow ϖo 1 B.R * IsLocalRing.maximalIdeal B.R) →
    ∃! v : R.R →ₐ[LocalLiftingRing.OE E] B.R, v wS = w ∧ (∀ u s, (ρS u s).map v = ρ u s) ∧ ∀ u i, v (zS u i) = z u i

theorem exists_isUniversalFramedLift (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (I : Type) [Finite I] (E : PField p)
    [FiniteDimensional ℚ_[p] E] :
    ∃ (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (wA : A.R) (ρA : I → 𝒦.fixingSubgroup → Mat (2 * C.b) A.R) (zA : I → Fin C.N → A.R),
      IsUniversalFramedLift₂ C 𝒦 I A wA ρA zA := by
  exact FramedLiftingRing.exists_family 𝒦 (2 * C.b) C.N I E

theorem exists_isUniversalDilation (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (I : Type) [Finite I] (E : PField p)
    [FiniteDimensional ℚ_[p] E] (ϖo : LocalLiftingRing.OE E) (hϖ : FramedDeformation.Unif ϖo) {A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {wA : A.R}
    {ρA : I → 𝒦.fixingSubgroup → Mat (2 * C.b) A.R} {zA : I → Fin C.N → A.R} (hA : IsUniversalFramedLift₂ C 𝒦 I A wA ρA zA) :
    ∃ (R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (wS : R.R) (ρS : I → 𝒦.fixingSubgroup → Mat (2 * C.b) R.R) (zS : I → Fin C.N → R.R),
      IsUniversalDilation₂ C 𝒦 I ϖo R wS ρS zS := by
  obtain ⟨hL, hw, hz, hU⟩ := hA
  have hS : ∀ x ∈ ArtinAllFieldsProofs.LiftingRingDilation.dilationSet wA ρA zA, x ∈ IsLocalRing.maximalIdeal A.R := by
    rintro x (rfl | ⟨q, rfl⟩ | ⟨⟨u, s, i, j⟩, rfl⟩)
    · exact hw
    · exact hz _ _
    · exact (hL u).res s i j
  obtain ⟨n, a, R, ι, X, ξ, hspan, haS, hξ, hξm, -, huni, hex⟩ :=
    PeriodModule.rsExHolds p E A (ArtinAllFieldsProofs.LiftingRingDilation.dilationSet wA ρA zA) Empty ϖo 1 hϖ hS
  simp only [pow_one] at hξ hex
  have hιS : ∀ x ∈ ArtinAllFieldsProofs.LiftingRingDilation.dilationSet wA ρA zA, ι x ∈ FramedDeformation.spanAlgebraMapPow ϖo 1 R.R * IsLocalRing.maximalIdeal R.R := by
    intro x hx
    have h : x ∈ Ideal.span (Set.range a) := hspan ▸ Ideal.subset_span hx
    refine (Ideal.span_le (I := (FramedDeformation.spanAlgebraMapPow ϖo 1 R.R * IsLocalRing.maximalIdeal R.R).comap ι.toRingHom)).2 ?_ h
    rintro _ ⟨i, rfl⟩
    exact ArtinAllFieldsProofs.LiftingRingDilation.mem_spanAlgebraMapPow_mul_maximalIdeal_iff.2 ⟨ξ i, hξm i, hξ i⟩
  refine ⟨R, ι wA, fun u s => (ρA u s).map ι, fun u i => ι (zA u i),
    fun u => ArtinAllFieldsProofs.LiftingRingDilation.isLift_map ι (hL u), hιS wA (Set.mem_insert _ _), fun u i => ?_, fun u s i j => ?_, ?_⟩
  · simpa using hιS (zA u i - 1) (Or.inr (Or.inl ⟨(u, i), rfl⟩))
  · rw [← ArtinAllFieldsProofs.LiftingRingDilation.map_sub_one ι]
    exact hιS _ (Or.inr (Or.inr ⟨(u, s, i, j), rfl⟩))
  intro B w ρ z tf hρ hwB hzB hρB
  have hle : FramedDeformation.spanAlgebraMapPow ϖo 1 B.R * IsLocalRing.maximalIdeal B.R ≤ IsLocalRing.maximalIdeal B.R := Ideal.mul_le_right
  obtain ⟨φ, ⟨h1, h2, h3⟩, hφu⟩ := hU B w ρ z hρ (hle hwB) (fun u i => hle (hzB u i))
  have hφS : ∀ x ∈ ArtinAllFieldsProofs.LiftingRingDilation.dilationSet wA ρA zA, φ x ∈ FramedDeformation.spanAlgebraMapPow ϖo 1 B.R * IsLocalRing.maximalIdeal B.R := by
    rintro x (rfl | ⟨q, rfl⟩ | ⟨⟨u, s, i, j⟩, rfl⟩)
    · rwa [h1]
    · simpa [h3] using hzB q.1 q.2
    · rw [ArtinAllFieldsProofs.LiftingRingDilation.map_sub_one φ, h2]
      exact hρB u s i j
  choose b hbm hb using fun i => ArtinAllFieldsProofs.LiftingRingDilation.mem_spanAlgebraMapPow_mul_maximalIdeal_iff.1 (hφS (a i) (haS i))
  obtain ⟨v, hv, -, hvξ⟩ := hex B φ (fun k => k.elim) b (fun k => k.elim) hbm (fun i => (hb i).symm)
  refine ⟨v, ⟨?_, fun u s => ?_, fun u i => ?_⟩, ?_⟩
  · exact (AlgHom.congr_fun hv wA).trans h1
  · rw [← h2 u s, ← hv, Matrix.map_map]
    rfl
  · exact (AlgHom.congr_fun hv (zA u i)).trans (h3 u i)
  · rintro v' ⟨g1, g2, g3⟩
    have hv' : v'.comp ι = φ := hφu _ ⟨g1, fun u s => (by rw [← g2 u s, Matrix.map_map]; rfl), g3⟩
    refine huni B v' v (hv'.trans hv.symm) (fun k => k.elim) fun i => ?_
    refine ArtinAllFieldsProofs.LiftingRingDilation.unif_cancel hϖ tf ?_
    rw [hvξ i, hb i, ← AlgHom.commutes v', ← map_mul, hξ i]
    exact AlgHom.congr_fun hv' (a i)

theorem isUniversalFamilyRing_of_isUniversalDilation {C : Const p} {𝒦 : PField p} {I : Type} {E : PField p} [FiniteDimensional ℚ_[p] E] {ϖ : IntegerSubring₂ E}
    (hϖ0 : ϖ ≠ 0) {ϖo : LocalLiftingRing.OE E} (hϖo : (ϖo : PadicAlgCl p) = ϖ) {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {wS : R.R}
    {ρS : I → 𝒦.fixingSubgroup → Mat (2 * C.b) R.R} {zS : I → Fin C.N → R.R} (hD : IsUniversalDilation₂ C 𝒦 I ϖo R wS ρS zS) :
    IsUniversalFamilyRing C 𝒦 ϖ I R wS ρS zS := by
  intro Z w ρ z hF
  obtain ⟨hlS, hwS, hzS, hρS, huniv⟩ := hD
  have hne : algebraMap (IntegerSubring₂ E) Z ϖ ≠ 0 := ArtinAllFieldsProofs.LiftingRingQuotient.Quot.alg_ne_zero Z hϖ0
  have hoe : ArtinAllFieldsProofs.LiftingRingQuotient.Quot.oe E ϖo = ϖ := Subtype.ext hϖo
  let S : Set Z := {c : Z | algebraMap (IntegerSubring₂ E) Z ϖ * c = w ∨ (∃ u i, algebraMap (IntegerSubring₂ E) Z ϖ * c = z u i - 1) ∨
    (∃ u s i j, algebraMap (IntegerSubring₂ E) Z ϖ * c = (ρ u s - 1) i j)}
  have hcancel : ∀ c, algebraMap (IntegerSubring₂ E) Z ϖ * c ∈ piM ϖ Z → c ∈ IsLocalRing.maximalIdeal Z := by
    intro c hc
    obtain ⟨m, hm, he⟩ := Ideal.mem_span_singleton_mul.1 hc
    exact mul_left_cancel₀ hne he ▸ hm
  have hS : S ⊆ (IsLocalRing.maximalIdeal Z : Set Z) := by
    rintro c (hc | ⟨u, i, hc⟩ | ⟨u, s, i, j, hc⟩)
    · exact hcancel c (hc.symm ▸ hF.hw)
    · exact hcancel c (hc.symm ▸ hF.hz u i)
    · exact hcancel c (hc.symm ▸ hF.hrep u s i j)
  have gen : ∀ (a : Z) (k : ℕ), ∃ q ∈ Algebra.adjoin (IntegerSubring₂ E) S, a - q ∈ IsLocalRing.maximalIdeal Z ^ k := hF.gen
  let B := ArtinAllFieldsProofs.LiftingRingQuotient.Quot.domainAsCompleteLocalRing Z (ArtinAllFieldsProofs.LiftingRingQuotient.Quot.res_of_gen Z hS gen)
  have hI : FramedDeformation.spanAlgebraMapPow ϖo 1 B.R * IsLocalRing.maximalIdeal B.R = piM ϖ Z := by
    show Ideal.span {algebraMap (IntegerSubring₂ E) Z (ArtinAllFieldsProofs.LiftingRingQuotient.Quot.oe E ϖo) ^ 1} * IsLocalRing.maximalIdeal Z = piM ϖ Z
    rw [hoe]
    exact congrArg (fun t : Z => Ideal.span {t} * IsLocalRing.maximalIdeal Z) (pow_one _)
  have htf : ∀ b : Z, (p : Z) * b = 0 → b = 0 := fun b hb =>
    (mul_eq_zero.1 hb).resolve_left (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨v, ⟨hvw, hvρ, hvz⟩, -⟩ := huniv B w ρ z htf hF.lift (hI.symm ▸ hF.hw) (fun u i => hI.symm ▸ hF.hz u i)
    (fun u s i j => hI.symm ▸ hF.hrep u s i j)
  let f : R.R →+* Z := v.toRingHom
  have hf : ∀ o : LocalLiftingRing.OE E, f (algebraMap (LocalLiftingRing.OE E) R.R o) = algebraMap (IntegerSubring₂ E) Z (ArtinAllFieldsProofs.LiftingRingQuotient.Quot.oe E o) :=
    fun o => v.commutes o
  have hdiv : ∀ x ∈ FramedDeformation.spanAlgebraMapPow ϖo 1 R.R * IsLocalRing.maximalIdeal R.R, ∀ c,
      algebraMap (IntegerSubring₂ E) Z ϖ * c = f x → ∃ r, f r = c := by
    intro x hx c hc
    rw [FramedDeformation.spanAlgebraMapPow, pow_one] at hx
    obtain ⟨m, -, rfl⟩ := Ideal.mem_span_singleton_mul.1 hx
    rw [map_mul, hf, hoe] at hc
    exact ⟨m, (mul_left_cancel₀ hne hc).symm⟩
  refine ⟨f, ArtinAllFieldsProofs.LiftingRingQuotient.Quot.surj hS gen f hf ?_, ?_, hvw, hvρ, hvz⟩
  · rintro c (hc | ⟨u, i, hc⟩ | ⟨u, s, i, j, hc⟩)
    · exact hdiv wS hwS c (hc.trans hvw.symm)
    · refine hdiv _ (hzS u i) c (hc.trans ?_)
      rw [map_sub, map_one]
      exact congrArg (· - 1) (hvz u i).symm
    · refine hdiv _ (hρS u s i j) c (hc.trans ?_)
      have h : f (ρS u s i j) = ρ u s i j := congrFun (congrFun (hvρ u s) i) j
      rw [Matrix.sub_apply, Matrix.sub_apply, map_sub, h, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
  · intro a a' ha
    rw [hf]
    exact congrArg _ (Subtype.ext ha)

theorem exists_basePoint_of_dilation (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (h𝒦 : Big C 𝒦) {I : Type} {E : PField p}
    [FiniteDimensional ℚ_[p] E] (ϖ : IntegerSubring₂ E) (hϖ : IsLargeCoefficientField C 𝒦 ϖ) {ϖo : LocalLiftingRing.OE E} (hϖo : (ϖo : PadicAlgCl p) = ϖ)
    {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {wS : R.R} {ρS : I → 𝒦.fixingSubgroup → Mat (2 * C.b) R.R} {zS : I → Fin C.N → R.R}
    (hD : IsUniversalDilation₂ C 𝒦 I ϖo R wS ρS zS) (w₀ : ℕ) (V : PadicHodge.LRep p C.N) (hV : BaseRep C 𝒦 w₀ V)
    (hc : ∀ s ∈ 𝒦.fixingSubgroup, ∀ i j, (V s).val i j ∈ E) :
    ∃ yR : FramedDeformation.OPt R, AtY wS ρS zS yR (w₀ : PadicAlgCl p) V (basePointMarks C 𝒦) := by
  obtain ⟨hw1, hw2, hw3⟩ := hV.wt
  obtain ⟨hm1, hm2, hm3⟩ := hϖ.2.2.2
  have hp0 : (p : PadicAlgCl p) ≠ 0 := LocalLiftingRing.l_ne
  have hp1 : ‖(p : PadicAlgCl p)‖ < 1 := LocalLiftingRing.norm_l
  have hlt : ‖(p : PadicAlgCl p)‖ < ‖(ϖo : PadicAlgCl p)‖ := by
    obtain ⟨c, hc'⟩ := hm3
    have e : (p : PadicAlgCl p) = (ϖ : PadicAlgCl p) ^ 3 * c := by simpa using congrArg Subtype.val hc'
    have h0 : 0 < ‖(ϖ : PadicAlgCl p)‖ := norm_pos_iff.2 fun h => hp0 (by rw [e, h]; simp)
    rw [hϖo, e, norm_mul, norm_pow]
    calc ‖(ϖ : PadicAlgCl p)‖ ^ 3 * ‖(c : PadicAlgCl p)‖
        ≤ ‖(ϖ : PadicAlgCl p)‖ ^ 3 * 1 := mul_le_mul_of_nonneg_left c.2.2 (by positivity)
      _ < ‖(ϖ : PadicAlgCl p)‖ := by
        rw [mul_one]
        calc ‖(ϖ : PadicAlgCl p)‖ ^ 3 ≤ ‖(ϖ : PadicAlgCl p)‖ ^ 2 := pow_le_pow_of_le_one h0.le hm1.le (by norm_num)
          _ < ‖(ϖ : PadicAlgCl p)‖ := by rw [sq]; exact mul_lt_of_lt_one_left h0 hm1
  have h0o : (ϖo : PadicAlgCl p) ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt hlt)
  have small : ∀ x : LocalLiftingRing.OE E, ‖(x : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p)‖ →
      x ∈ FramedDeformation.spanAlgebraMapPow ϖo 1 (LocalLiftingRing.OE E) * IsLocalRing.maximalIdeal (LocalLiftingRing.OE E) :=
    fun x hx => ArtinAllFieldsProofs.LiftsAlongSurjection.mem_spanAlgebraMapPow_mul_maximalIdeal_of_norm_lt h0o (hx.trans_lt hlt)
  have hV1 : ∀ (s : 𝒦.fixingSubgroup) (i j : Fin C.N), ‖(V s.1).val i j‖ ≤ 1 := fun s i j => by
    have h1 : ‖((V s.1).val - 1) i j‖ ≤ 1 := (hV.one s.1 s.2 i j).trans hp1.le
    rw [← sub_add_cancel (V s.1).val 1, Matrix.add_apply]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 ?_)
    rw [Matrix.one_apply]; split <;> simp
  let x : 𝒦.fixingSubgroup → Mat (2 * C.b) (LocalLiftingRing.OE E) :=
    fun s => Matrix.of fun i j => ⟨(V s.1).val i j, LocalLiftingRing.mem_coefficientRing_iff.2 ⟨hc s.1 s.2 i j, hV1 s i j⟩⟩
  obtain ⟨-, hmul, hcont⟩ := hV.crys.1.1
  have hx1 : ∀ s i j, (((x s - 1) i j : LocalLiftingRing.OE E) : PadicAlgCl p) = ((V s.1).val - 1) i j := fun s i j => by
    rw [Matrix.sub_apply, Matrix.sub_apply, AddSubgroupClass.coe_sub, Matrix.one_apply, Matrix.one_apply]
    simp only [x, Matrix.of_apply]
    split <;> simp
  have hlift : IsLift x := ArtinAllFieldsProofs.LiftsAlongSurjection.isLift_ringOfIntegers_of_continuous inferInstance x (fun g h => by
      refine Matrix.ext fun i j => Subtype.ext ?_
      have e := congrArg (fun M : GL (Fin C.N) (PadicHodge.Qp p) => M.val i j) (hmul g.1 g.2 h.1 h.2)
      simpa [x, Matrix.mul_apply] using e)
    (fun i j => (continuous_apply j).comp ((continuous_apply i).comp
      (continuousOn_iff_continuous_restrict.1 hcont)))
    fun g i j => by rw [hx1]; exact (hV.one g.1 g.2 i j).trans_lt hp1
  let zO : I → Fin C.N → LocalLiftingRing.OE E := fun _ i => ((1 + (p : LocalLiftingRing.OE E)) ^ 2 ^ (i.val + 1)) ^ (resDeg 𝒦 / 2)
  have hzO : ∀ u i, ((zO u i : LocalLiftingRing.OE E) : PadicAlgCl p) = basePointMarks C 𝒦 i := fun u i => by simp [zO, basePointMarks, zs]
  have hzp : ∀ u i, ‖((zO u i - 1 : LocalLiftingRing.OE E) : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p)‖ := fun u i => by
    have h1 : (p : LocalLiftingRing.OE E) ∣ zO u i - 1 := by
      have h2 := sub_one_dvd_pow_sub_one (1 + (p : LocalLiftingRing.OE E)) (2 ^ (i.val + 1) * (resDeg 𝒦 / 2))
      rw [add_sub_cancel_left, pow_mul] at h2
      exact h2
    simpa using LocalLiftingRing.norm_of_dvd h1
  have hwp : ‖((w₀ : LocalLiftingRing.OE E) : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p)‖ := by
    obtain ⟨c, rfl⟩ := (dvd_pow_self p two_ne_zero).trans hw3
    simpa using LocalLiftingRing.norm_of_dvd (E := E) (a := (p : LocalLiftingRing.OE E)) (b := ((p * c : ℕ) : LocalLiftingRing.OE E)) ⟨c, by simp⟩
  have htf : ∀ b : LocalLiftingRing.OE E, (p : LocalLiftingRing.OE E) * b = 0 → b = 0 := fun b hb => by
    have := congrArg Subtype.val hb
    simp [hp0] at this
    exact this
  obtain ⟨v, ⟨hvw, hvρ, hvz⟩, -⟩ := hD.2.2.2.2 (LocalLiftingRing.integersCompleteLocal E inferInstance) (w₀ : LocalLiftingRing.OE E) (fun _ => x) zO htf
    (fun _ => hlift) (small _ hwp) (fun u i => small _ (hzp u i))
    (fun u s i j => small ((x s - 1) i j) ((congrArg norm (hx1 s i j)).trans_le (hV.one s.1 s.2 i j)))
  refine ⟨v, ?_, fun u s i j => ?_, fun u i => ?_⟩
  · exact (congrArg Subtype.val hvw).trans (by simp)
  · exact congrArg Subtype.val (congrFun (congrFun (hvρ u s) i) j)
  · exact (congrArg Subtype.val (hvz u i)).trans (hzO u i)

theorem pt_ker {C : Const p} {𝒦 : PField p} {I : Type} {E : PField p} [FiniteDimensional ℚ_[p] E] {ϖ : IntegerSubring₂ E}
    {ϖo : LocalLiftingRing.OE E} {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {wS : R.R} {ρS : I → 𝒦.fixingSubgroup → Mat (2 * C.b) R.R} {zS : I → Fin C.N → R.R}
    (hD : IsUniversalDilation₂ C 𝒦 I ϖo R wS ρS zS) {w₀ : ℕ} {V : PadicHodge.LRep p C.N} {yR : FramedDeformation.OPt R}
    (hy : AtY wS ρS zS yR (w₀ : PadicAlgCl p) V (basePointMarks C 𝒦)) (Z : Dom E) (w : Z)
    (ρ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) Z) (z : I → Fin C.N → Z) (f : R.R →+* Z) (hS : DilationQuotientFamily C 𝒦 ϖ Z w ρ z)
    (hd : DataMap f wS ρS zS w ρ z) (hT : ThroughV C w ρ z w₀ V (basePointMarks C 𝒦)) :
    RingHom.ker f ≤ RingHom.ker (FramedDeformation.OPt.pt yR) := by
  obtain ⟨b, hbw, hbρ, hbz⟩ := hT
  obtain ⟨hlin, hfw, hfρ, hfz⟩ := hd
  let g : PolarisedDeformation.Pt R := ptR f b fun a => by
    rw [hlin a ⟨a.1, LocalLiftingRing.mem_coefficientRing_iff.1 a.2⟩ rfl, b.lin]
  have hg : ∀ r, g r = b.f (f r) := fun _ => rfl
  have hP : RingHom.ker g ≤ IsLocalRing.maximalIdeal R.R :=
    IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top g)
  let B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E := LocalLiftingRing.A.quotientCompleteLocal R (RingHom.ker g) hP
  let q : R.R →ₐ[LocalLiftingRing.OE E] B.R := Ideal.Quotient.mkₐ (LocalLiftingRing.OE E) (RingHom.ker g)
  let y' : R.R →ₐ[LocalLiftingRing.OE E] B.R := (Algebra.ofId (LocalLiftingRing.OE E) B.R).comp yR
  have hqs : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hiff : ∀ r, g r = ((yR r : LocalLiftingRing.OE E) : PadicAlgCl p) → y' r = q r := fun r hr => by
    refine (Ideal.Quotient.eq.2 ?_).symm
    rw [RingHom.mem_ker, map_sub, AlgHom.commutes, sub_eq_zero]
    exact hr
  obtain ⟨hl, hw, hz, hρ, hU⟩ := hD
  have hu := hU B (q wS) (fun u s => (ρS u s).map q) (fun u i => q (zS u i)) (fun c hc => by
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
      refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
      have h1 : g ((p : R.R) * c) = 0 := by
        rw [← RingHom.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_natCast]
        exact hc
      rw [map_mul, map_natCast] at h1
      exact RingHom.mem_ker.2 ((mul_eq_zero.1 h1).resolve_left LocalLiftingRing.l_ne))
    (fun u => ArtinAllFieldsProofs.LiftsAlongSurjection.isLift_map (hl u) (q : R.R →+* B.R) hqs)
    (ArtinAllFieldsProofs.LiftsAlongSurjection.map_mem_spanAlgebraMapPow_mul_maximalIdeal₂ q hqs ϖo hw)
    (fun u i => by simpa using ArtinAllFieldsProofs.LiftsAlongSurjection.map_mem_spanAlgebraMapPow_mul_maximalIdeal₂ q hqs ϖo (hz u i))
    (fun u s i j => by
      have h1 := ArtinAllFieldsProofs.LiftsAlongSurjection.map_mem_spanAlgebraMapPow_mul_maximalIdeal₂ q hqs ϖo (hρ u s i j)
      simpa [Matrix.one_apply, apply_ite q] using h1)
  have hy' : y' wS = q wS ∧ (∀ u s, (ρS u s).map y' = (ρS u s).map q) ∧ ∀ u i, y' (zS u i) = q (zS u i) := by
    refine ⟨hiff _ ?_, fun u s => Matrix.ext fun i j => hiff _ ?_, fun u i => hiff _ ?_⟩
    · rw [hg, hfw, hbw, hy.1]
    · have h1 := congrFun (congrFun (congrFun (congrFun hbρ u) s) i) j
      exact (congrArg b.f (congrFun (congrFun (hfρ u s) i) j)).trans (h1.trans (hy.2.1 u s i j).symm)
    · rw [hg, hfz, hbz, hy.2.2]
  have heq : q = y' := hu.unique ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩ hy'
  intro r hr
  rw [RingHom.mem_ker] at hr
  have h1 : r - algebraMap (LocalLiftingRing.OE E) R.R (yR r) ∈ RingHom.ker g :=
    Ideal.Quotient.eq.1 (AlgHom.congr_fun heq r)
  rw [RingHom.mem_ker, map_sub, AlgHom.commutes, sub_eq_zero, hg, hr, map_zero] at h1
  rw [RingHom.mem_ker]
  exact h1.symm

theorem exists_integer_coe_eq {E : PField p} (a : IntegerSubring₂ E) : ∃ a' : LocalLiftingRing.OE E, (a' : PadicAlgCl p) = a := by
  exact ⟨⟨(a : PadicAlgCl p), a.2.1, by simpa [← NNReal.coe_le_coe] using a.2.2⟩, rfl⟩

theorem unifOf (C : Const p) (𝒦 : PField p) {E : PField p} (ϖ : IntegerSubring₂ E) (hϖ : IsLargeCoefficientField C 𝒦 ϖ) (ϖo : LocalLiftingRing.OE E)
    (h : (ϖo : PadicAlgCl p) = ϖ) : FramedDeformation.Unif ϖo := by
  obtain ⟨-, -, -, h1, h2, -⟩ := hϖ
  refine ⟨by rw [h]; exact h1, fun o ho => ?_⟩
  obtain ⟨c, hc⟩ := h2 ⟨(o : PadicAlgCl p), o.2.1, by simpa [← NNReal.coe_le_coe] using o.2.2⟩ ho
  obtain ⟨c', hc'⟩ := exists_integer_coe_eq c
  refine ⟨c', Subtype.ext ?_⟩
  have := congrArg (Subtype.val : IntegerSubring₂ E → PadicAlgCl p) hc
  simpa [h, hc'] using this

theorem exists_universalRing (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (h𝒦 : Big C 𝒦) (I : Type) [Finite I]
    (E : PField p) (ϖ : IntegerSubring₂ E) (hϖ : IsLargeCoefficientField C 𝒦 ϖ) :
    ∃ (ϖo : LocalLiftingRing.OE E) (R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (wS : R.R) (ρS : I → 𝒦.fixingSubgroup → Mat (2 * C.b) R.R)
      (zS : I → Fin C.N → R.R), (ϖo : PadicAlgCl p) = ϖ ∧ IsUniversalDilation₂ C 𝒦 I ϖo R wS ρS zS ∧ IsUniversalFamilyRing C 𝒦 ϖ I R wS ρS zS ∧
      ∀ (w₀ : ℕ) (V : PadicHodge.LRep p C.N), BaseRep C 𝒦 w₀ V → (∀ s ∈ 𝒦.fixingSubgroup, ∀ i j, (V s).val i j ∈ E) →
        ∃ yR : FramedDeformation.OPt R, AtY wS ρS zS yR (w₀ : PadicAlgCl p) V (basePointMarks C 𝒦) ∧
          ∀ (Z : Dom E) (w : Z) (ρ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) Z) (z : I → Fin C.N → Z) (f : R.R →+* Z),
            DilationQuotientFamily C 𝒦 ϖ Z w ρ z → DataMap f wS ρS zS w ρ z → ThroughV C w ρ z w₀ V (basePointMarks C 𝒦) →
            RingHom.ker f ≤ RingHom.ker (FramedDeformation.OPt.pt yR) := by
  have : FiniteDimensional ℚ_[p] E := hϖ.1
  obtain ⟨ϖo, hϖo⟩ := exists_integer_coe_eq ϖ
  obtain ⟨A, wA, ρA, zA, hA⟩ := exists_isUniversalFramedLift C 𝒦 I E
  obtain ⟨R, wS, ρS, zS, hD⟩ := exists_isUniversalDilation C 𝒦 I E ϖo (unifOf C 𝒦 ϖ hϖ ϖo hϖo) hA
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl
    obtain ⟨c, hc⟩ := hϖ.2.2.2.2.2
    have h1 : ((p : IntegerSubring₂ E) : PadicAlgCl p) = 0 := by rw [hc]; simp
    exact (Fact.out : p.Prime).ne_zero (by simpa using h1)
  refine ⟨ϖo, R, wS, ρS, zS, hϖo, hD, isUniversalFamilyRing_of_isUniversalDilation hϖ0 hϖo hD, fun w₀ V hV hc => ?_⟩
  obtain ⟨yR, hy⟩ := exists_basePoint_of_dilation C 𝒦 h𝒦 ϖ hϖ hϖo hD w₀ V hV hc
  exact ⟨yR, hy, fun Z w ρ z f hS hd hT => pt_ker hD hy Z w ρ z f hS hd hT⟩

theorem basePoint_entries_mem (C : Const p) (𝒦 : PField p) (h𝒦 : Big C 𝒦) (E : PField p) (hE : UnramifiedQuadraticBase C ≤ E) (V : PadicHodge.LRep p C.N)
    (hc : ∀ g ∈ H0 p, ∀ i j, (V g).val i j ∈ K0 p) : ∀ s ∈ 𝒦.fixingSubgroup, ∀ i j, (V s).val i j ∈ E := by
  intro s hs i j
  have hK : K0 p ≤ UnramifiedQuadraticBase C := IntermediateField.adjoin_le_iff.mpr fun x hx =>
    ArtinAllFieldsProofs.UnramifiedQuadraticGenerator.root_mem C.B.odd C.B.d₀ C.B.inert _
      (by rw [← map_pow, C.B.root_sq, map_neg, map_natCast]) x hx
  exact hK.trans hE (hc s (IntermediateField.fixingSubgroup_le (hK.trans h𝒦.1) hs) i j)

theorem exists_numberField_decompGroup_eq (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] :
    ∃ (k : CharactersWithLocalConditions.Fld) (P : Ideal CharactersWithLocalConditions.Zb) (j : CharactersWithLocalConditions.Qb →+* PadicHodge.Qp p), FiniteDimensional ℚ k ∧ PadicHodge.Ind j P ∧
      PadicHodge.localGaloisComap j k P = 𝒦.fixingSubgroup := by
  obtain ⟨j, P, -, -, hj⟩ := PadicHodge.exists_place (p := p)
  obtain ⟨k, hk, h⟩ := PadicHodge.every_local_field hj 𝒦 inferInstance
  exact ⟨k, P, j, hk, hj, h⟩

theorem crystalline_point_refined (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (h𝒦 : Big C 𝒦) {I : Type} [Finite I]
    {E : PField p} (ϖ : IntegerSubring₂ E) (hϖ : IsLargeCoefficientField C 𝒦 ϖ) (Z : Dom E) (w : Z) (ρ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) Z)
    (z : I → Fin C.N → Z) (hS : DilationQuotientFamily C 𝒦 ϖ Z w ρ z) (b : Z.Pt) (hb : CrysPt w ρ z b) :
    ∃ w' : ℕ, b.f w = w' ∧ ∀ u, Classicality.IsRefinedCrystallinePoint 𝒦.fixingSubgroup (resDeg 𝒦) (wt6 C w')
      (fun l => rootPsi C 𝒦 w' (fun i => b.f (z u i)) (swapFirstLast₂ C l)) (toL (pt (ρ u) b)) := by
  obtain ⟨w', hw, hd, hw', hu⟩ := hb
  refine ⟨w', hw, fun u => ?_⟩
  obtain ⟨hc, hR⟩ := hu u
  have hinj : Function.Injective fun l => rootPsi C 𝒦 w' (fun i => b.f (z u i)) (swapFirstLast₂ C l) := by
    suffices h : Function.Injective (rootPsi C 𝒦 w' (fun i => b.f (z u i))) from h.comp (swapFirstLast₂ C).injective
    have := ArtinAllFieldsProofs.RefinedCrystallinePoints.roots_inj (ArtinAllFieldsProofs.RefinedCrystallinePoints.resDeg_pos 𝒦)
      (ArtinAllFieldsProofs.RefinedCrystallinePoints.slope_inj C hd hw') (z := fun i => b.f (z u i))
      (fun i => ArtinAllFieldsProofs.RefinedCrystallinePoints.norm_point_principalUnit_eq_one (c := z u i) (I := piM ϖ Z) (Ideal.mul_le.2 fun r _ s hs => Ideal.mul_mem_left (IsLocalRing.maximalIdeal Z) r hs) (hS.hz u i) b)
    refine fun i j e => this ?_
    have h1 : ∀ j, rootPsi C 𝒦 w' (fun i => b.f (z u i)) j = (p : PadicAlgCl p) ^
        (-((resDeg 𝒦 : ℤ) * (C.h j + if j = Fin.last _ then ((w' / 2 : ℕ) : ℤ) else 0))) * b.f (z u j) := fun j => by
      by_cases hj : j = Fin.last _
      · simp [rootPsi, hj]
      · simp [rootPsi, hj]
    simpa only [h1] using e
  have hprod : (∏ i, (Polynomial.X - Polynomial.C (psiRoots C 𝒦 w' (fun i => b.f (z u i)) i))) =
      ∏ l, (Polynomial.X - Polynomial.C (rootPsi C 𝒦 w' (fun i => b.f (z u i)) (swapFirstLast₂ C l))) := by
    rw [Equiv.prod_comp (swapFirstLast₂ C) (fun j => Polynomial.X - Polynomial.C (rootPsi C 𝒦 w' (fun i => b.f (z u i)) j)),
      Fin.prod_univ_succ, Fin.prod_univ_castSucc, mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp only [psiRoots, rootPsi, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false,
        if_neg (Fin.castSucc_lt_last i).ne, Nat.add_sub_cancel]
      rfl
    · simp [psiRoots, rootPsi]
  exact ArtinAllFieldsProofs.RefinedCrystallinePoints.refPt (hS.lift u) b hc (ArtinAllFieldsProofs.RefinedCrystallinePoints.hodge_mono C w') hinj hprod hR

open Classical in
def toG (j : CharactersWithLocalConditions.Qb →+* PadicHodge.Qp p) {𝒦 : PField p} {n : ℕ} {Rt : Type} [CommRing Rt] (ρ : 𝒦.fixingSubgroup → Mat n Rt)
    (g : CharactersWithLocalConditions.G) : Matrix (Fin (n + 1)) (Fin (n + 1)) Rt :=
  if h : ∃ γ : 𝒦.fixingSubgroup, PadicHodge.res j γ.1 = g then ρ h.choose else 1

section StepData
variable (C : Const p) (𝒦 : PField p) (I : Type) {E : PField p} (R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (wS : R.R)
  (ρS : I → 𝒦.fixingSubgroup → Mat (2 * C.b) R.R) (zS : I → Fin C.N → R.R) (k : CharactersWithLocalConditions.Fld) (P : Ideal CharactersWithLocalConditions.Zb)
  (j : CharactersWithLocalConditions.Qb →+* PadicHodge.Qp p) (ηG : I → ℕ → CharactersWithLocalConditions.G → R.Rˣ) (ϖo : LocalLiftingRing.OE E) (yR : FramedDeformation.OPt R)

def HypRho : Prop :=
  (∀ i : I, ∀ a ∈ AutomorphyLiftingStatement.loc k P, ∀ b ∈ AutomorphyLiftingStatement.loc k P, toG j (ρS i) (a * b) = toG j (ρS i) a * toG j (ρS i) b) ∧
  (∀ i : I, toG j (ρS i) 1 = 1) ∧
  (∀ i : I, ∀ K : ℕ, ∃ N : CharactersWithLocalConditions.Fld, FiniteDimensional ℚ N ∧ ∀ h ∈ AutomorphyLiftingStatement.loc k P, h ∈ CharactersWithLocalConditions.Gal N → ∀ a b,
    (toG j (ρS i) h - 1) a b ∈ IsLocalRing.maximalIdeal R.R ^ K) ∧
  ∀ i : I, ∀ h ∈ AutomorphyLiftingStatement.loc k P, ∀ a b, (toG j (ρS i) h - 1) a b ∈ Ideal.span {algebraMap (LocalLiftingRing.OE E) R.R ϖo ^ 1}

def HypEta : Prop :=
  (∀ (i : I) l, ∀ a ∈ AutomorphyLiftingStatement.loc k P, ∀ b ∈ AutomorphyLiftingStatement.loc k P, ηG i l (a * b) = ηG i l a * ηG i l b) ∧
  (∀ (i : I) l, ∀ K : ℕ, ∃ N : CharactersWithLocalConditions.Fld, FiniteDimensional ℚ N ∧ ∀ h ∈ AutomorphyLiftingStatement.loc k P, h ∈ CharactersWithLocalConditions.Gal N →
    ((ηG i l h : R.Rˣ) : R.R) - 1 ∈ IsLocalRing.maximalIdeal R.R ^ K) ∧
  ∀ (i : I) l h, h ∈ AutomorphyLiftingStatement.loc k P → ((ηG i l h : R.Rˣ) : R.R) - 1 ∈ Ideal.span {algebraMap (LocalLiftingRing.OE E) R.R ϖo ^ 1}

def HypDer : Prop :=
  (∀ (D : R.R →ₗ[LocalLiftingRing.OE E] PadicHodge.Qp p), (∀ a b, D (a * b) = (yR a : PadicHodge.Qp p) * D b + (yR b : PadicHodge.Qp p) * D a) →
    D wS = 0 → ∀ (i : I) l, ∀ h ∈ AutomorphyLiftingStatement.loc k P ⊓ CharactersWithLocalConditions.Ine P, D ((ηG i l h : R.Rˣ) : R.R) = 0) ∧
  ∀ (D : R.R →ₗ[LocalLiftingRing.OE E] PadicHodge.Qp p), (∀ a b, D (a * b) = (yR a : PadicHodge.Qp p) * D b + (yR b : PadicHodge.Qp p) * D a) →
    (∀ i : I, ∀ h ∈ AutomorphyLiftingStatement.loc k P, ∀ a b, D (toG j (ρS i) h a b) = 0) → D wS = 0 →
    (∀ (i : I) l, 1 ≤ l → l ≤ C.N → ∀ h ∈ AutomorphyLiftingStatement.loc k P, D ((ηG i l h : R.Rˣ) : R.R) = 0) → D = 0

def HypPt (w₀ : ℕ) (V : PadicHodge.LRep p C.N) (χ : PadicHodge.Γ p → (PadicHodge.Qp p)ˣ) (u : Fin C.N → PadicHodge.Γ p → (PadicHodge.Qp p)ˣ) : Prop :=
  (∀ i : I, ∀ γ ∈ PadicHodge.localGaloisComap j k P, ∀ a b, (((basePointIntegralRep C E V γ).val a b : PadicHodge.OE E) : PadicHodge.Qp p) =
    yR (toG j (ρS i) (PadicHodge.res j γ) a b)) ∧
  ∀ (i : I) l, ∀ γ ∈ PadicHodge.localGaloisComap j k P, (((basePointPartialProductChar C E χ u w₀ l γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : PadicHodge.Qp p) =
    yR ((ηG i l (PadicHodge.res j γ) : R.Rˣ) : R.R)
end StepData

theorem exists_family_partialProductChar (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (h𝒦 : Big C 𝒦) (I : Type) [Finite I]
    (E : PField p) [FiniteDimensional ℚ_[p] E] (ϖ : IntegerSubring₂ E) (hϖ : IsLargeCoefficientField C 𝒦 ϖ) (ϖo : LocalLiftingRing.OE E)
    (hϖo : (ϖo : PadicAlgCl p) = ϖ) (R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (wS : R.R) (ρS : I → 𝒦.fixingSubgroup → Mat (2 * C.b) R.R)
    (zS : I → Fin C.N → R.R) (hD : IsUniversalDilation₂ C 𝒦 I ϖo R wS ρS zS) (k : CharactersWithLocalConditions.Fld) (P : Ideal CharactersWithLocalConditions.Zb) (j : CharactersWithLocalConditions.Qb →+* PadicHodge.Qp p)
    (hk : FiniteDimensional ℚ k) (hI : PadicHodge.Ind j P) (hl : PadicHodge.localGaloisComap j k P = 𝒦.fixingSubgroup)
    (w₀ : ℕ) (hw₀ : p ^ 2 - 1 ∣ w₀) (V : PadicHodge.LRep p C.N) (χ : PadicHodge.Γ p → (PadicHodge.Qp p)ˣ)
    (u : Fin C.N → PadicHodge.Γ p → (PadicHodge.Qp p)ˣ) (A : CrystallineBasePoint₂ C w₀ V χ u) (yR : FramedDeformation.OPt R)
    (hy : AtY wS ρS zS yR (w₀ : PadicAlgCl p) V (basePointMarks C 𝒦)) :
    ∃ ηG : I → ℕ → CharactersWithLocalConditions.G → R.Rˣ, HypEta I R k P ηG ϖo ∧
      (∀ (i : I) l, ∀ γ ∈ PadicHodge.localGaloisComap j k P, (((basePointPartialProductChar C E χ u w₀ l γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : PadicHodge.Qp p) =
        yR ((ηG i l (PadicHodge.res j γ) : R.Rˣ) : R.R)) ∧
      (∀ (D : R.R →ₗ[LocalLiftingRing.OE E] PadicHodge.Qp p), (∀ a b, D (a * b) = (yR a : PadicHodge.Qp p) * D b + (yR b : PadicHodge.Qp p) * D a) →
        D wS = 0 → ∀ (i : I) l, ∀ h ∈ AutomorphyLiftingStatement.loc k P ⊓ CharactersWithLocalConditions.Ine P, D ((ηG i l h : R.Rˣ) : R.R) = 0) ∧
      (∀ (D : R.R →ₗ[LocalLiftingRing.OE E] PadicHodge.Qp p), (∀ a b, D (a * b) = (yR a : PadicHodge.Qp p) * D b + (yR b : PadicHodge.Qp p) * D a) →
        D wS = 0 → (∀ (i : I) l, 1 ≤ l → l ≤ C.N → ∀ h ∈ AutomorphyLiftingStatement.loc k P, D ((ηG i l h : R.Rˣ) : R.R) = 0) →
        ∀ (i : I) m, D (zS i m) = 0) ∧
      ∀ (Z : Dom E) (w : Z) (ρ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) Z) (z : I → Fin C.N → Z) (f : R.R →+* Z),
        DilationQuotientFamily C 𝒦 ϖ Z w ρ z → DataMap f wS ρS zS w ρ z → ∀ b : Z.Pt, CrysPt w ρ z b → ∃ w' : ℕ, b.f w = w' ∧
          ∀ (i : I) l, 1 ≤ l → l ≤ C.N →
            PadicHodge.Crys 𝒦.fixingSubgroup (PadicHodge.dgL fun _ : Fin 1 => fun γ => Units.map (b.f.comp f).toMonoidHom (ηG i l (PadicHodge.res j γ))) ∧
            EichlerShimuraIwahori.HasFrobeniusMatrix 𝒦.fixingSubgroup (PadicHodge.dgL fun _ : Fin 1 => fun γ => Units.map (b.f.comp f).toMonoidHom (ηG i l (PadicHodge.res j γ)))
              (resDeg 𝒦) (Matrix.scalar (Fin 1)
                (∏ m : Fin C.N, if m.val < l then rootPsi C 𝒦 w' (fun i' => b.f (z i i')) (swapFirstLast₂ C m) else 1)) ∧
            ∀ δ, PhiModuleTheory.T.DBs (PadicHodge.dgL fun _ : Fin 1 => fun γ => Units.map (b.f.comp f).toMonoidHom (ηG i l (PadicHodge.res j γ))) δ
              ![ew6 C w' l δ] := by
  classical
  obtain ⟨-, hwm, hzm, -, -⟩ := hD
  have hop : IsOpen (𝒦.fixingSubgroup : Set (PadicHodge.Γ p)) := IntermediateField.fixingSubgroup_isOpen 𝒦
  have hKE : UnramifiedQuadraticBase C ≤ E := hϖ.2.1
  have hu : PeriodModule.IsIntegerUniformiser ϖo := by
    refine ⟨by rw [hϖo]; exact hϖ.2.2.2.1, fun o ho => ?_⟩
    obtain ⟨c, hc⟩ := hϖ.2.2.2.2.1 ⟨(o : PadicAlgCl p), o.2.1, AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 o.2.2⟩ ho
    refine ⟨⟨(c : PadicAlgCl p), c.2.1, AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.2 c.2.2⟩, Subtype.ext ?_⟩
    have := congrArg (fun y : IntegerSubring₂ E => (y : PadicAlgCl p)) hc
    simp only [MulMemClass.coe_mul] at this ⊢
    rw [hϖo]; exact this
  have dv : ∀ a : R.R, a ∈ FramedDeformation.spanAlgebraMapPow ϖo 1 R.R * IsLocalRing.maximalIdeal R.R → algebraMap (LocalLiftingRing.OE E) R.R ϖo ∣ a := by
    intro a ha
    have := Ideal.mem_span_singleton.1 (show a ∈ Ideal.span {algebraMap (LocalLiftingRing.OE E) R.R ϖo ^ 1} from Ideal.mul_le_left ha)
    rwa [pow_one] at this
  have hε : ∀ γ ∈ 𝒦.fixingSubgroup, ‖(PadicHodge.epsL γ : PadicHodge.Qp p) - 1‖ ≤ ‖(p : PadicHodge.Qp p)‖ := by
    intro γ hγ
    obtain ⟨c, hc⟩ := h𝒦.2 γ hγ
    rw [show (PadicHodge.epsL γ : PadicHodge.Qp p) = algebraMap ℤ_[p] (PadicHodge.Qp p) ((ArtinAllFields.EF.EveryFieldAutomorphy.epsL γ : ℤ_[p]ˣ) : ℤ_[p]) from rfl,
      ← map_one (algebraMap ℤ_[p] (PadicHodge.Qp p)), ← map_sub, hc, map_mul, map_natCast, norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (PadicHodge.Qp p), norm_algebraMap']
    exact c.2
  obtain ⟨η, em, ec, es, ed, ep⟩ := ArtinAllFieldsProofs.CrystallineUnitCharacters.family (swapFirstLast₂ C) (Fin.last (2 * C.b)) C h𝒦.1 hε E hKE k P j hI hk
    hl ϖo hu R wS (dv _ hwm) I C.h zS (fun i m => dv _ (hzm i m)) A.chi
  have aty : ∀ (i : I) (l : ℕ), ∀ γ ∈ 𝒦.fixingSubgroup,
      ((yR ((η i l (PadicHodge.res j γ) : R.Rˣ) : R.R) : LocalLiftingRing.OE E) : PadicHodge.Qp p) =
        ∏ m : Fin C.N, if m.val < l then ((twistedOrdinaryCharacter C χ u w₀ (swapFirstLast₂ C m) γ : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p) else 1 := by
    intro i l γ hγ
    let x : R.R →+* PadicHodge.OE E := (PeriodModule.PadicLogarithmUnits.integerRingComparison E).comp (yR : R.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E).toRingHom
    obtain ⟨v, v1, v2⟩ := ep E x w₀ le_rfl inferInstance
      (fun o => congrArg (fun y : LocalLiftingRing.OE E => (y : PadicHodge.Qp p)) (yR.commutes o)) hw₀ hy.1 i l
    refine (v2 γ hγ).trans ?_
    rw [ArtinAllFieldsProofs.CrystallineUnitCharacters.value_eq (swapFirstLast₂ C) (Fin.last (2 * C.b)) h𝒦.1 hop hKE C.h w₀
      (u := u) (zz := zs C) A.unr l v ?_ hγ]
    · refine Finset.prod_congr rfl fun m _ => ?_
      split_ifs with hm h2
      · simp [twistedOrdinaryCharacter, h2]; rfl
      · simp [twistedOrdinaryCharacter, h2]; rfl
      · rfl
    · convert v1 using 1
      exact Finset.prod_congr rfl fun m _ => (hy.2.2 i (swapFirstLast₂ C m)).symm
  refine ⟨η, ⟨em, ec, es⟩, fun i l γ hγ => ?_, fun D hD h0 => (ed yR D hD h0).1, fun D hD h0 => (ed yR D hD h0).2,
    fun Z w ρ z f hS hf b hb => ?_⟩
  · rw [hl] at hγ
    have he : ∃ y : (PadicHodge.OE E)ˣ, ((y : PadicHodge.OE E) : PadicHodge.Qp p) =
        ((∏ m, if m.val < l then twistedOrdinaryCharacter C χ u w₀ (swapFirstLast₂ C m) γ else 1 : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p) := by
      refine ⟨Units.map ((PeriodModule.PadicLogarithmUnits.integerRingComparison E).comp (yR : R.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E).toRingHom).toMonoidHom (η i l (PadicHodge.res j γ)), ?_⟩
      rw [Units.coe_prod]
      refine (aty i l γ hγ).trans (Finset.prod_congr rfl fun m _ => ?_)
      split_ifs <;> simp
    rw [basePointPartialProductChar, toIntegralUnit, dif_pos he, he.choose_spec, Units.coe_prod, aty i l γ hγ]
    refine Finset.prod_congr rfl fun m _ => ?_
    split_ifs <;> simp
  · obtain ⟨w', hw', hdiv, -, -⟩ := hb
    refine ⟨w', hw', fun i l h1 h2 => ?_⟩
    have hf' : IsIntegerLinear f ∧ _ := hf
    obtain ⟨hfi, hfw, -, hfz⟩ := hf'
    obtain ⟨E', x, hEE', ⟨hfd, hx1⟩, hx2⟩ := PeriodModule.finPtExM p E R (ptR f b (fun a => by
      rw [hfi a ⟨(a : PadicAlgCl p), a.2.1, AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 a.2.2⟩ rfl]; exact b.lin _))
    have hx : ∀ a, ((x a : PadicHodge.OE E') : PadicHodge.Qp p) = b.f (f a) := hx1
    have := hfd
    obtain ⟨v, v1, v2⟩ := ep E' x w' hEE' hfd hx2 hdiv (by rw [hx, hfw, hw']) i l
    have hev : 2 ∣ w' := by
      refine dvd_trans ?_ hdiv
      have hodd := ((Fact.out : p.Prime).odd_of_ne_two C.B.odd).pow (n := 2)
      obtain ⟨t, ht⟩ := hodd
      exact ⟨t, by omega⟩
    have hc := ArtinAllFieldsProofs.CrystallineUnitCharacters.crys_data (swapFirstLast₂ C) (Fin.last (2 * C.b)) h𝒦.1 hop (hKE.trans hEE') C.h A.chi w'
      (fun m => b.f (z i m)) l v (by
        convert v1 using 1
        exact Finset.prod_congr rfl fun m _ => by rw [hx, hfz])
      (fun γ => Units.map (b.f.comp f).toMonoidHom (η i l (PadicHodge.res j γ)))
      (fun γ hγ => by rw [← v2 γ hγ, hx]; rfl) hev
    obtain ⟨c1, c2, c3⟩ := hc
    refine ⟨c1, ?_, fun δ => ?_⟩
    · simp only [rootPsi]
      exact c2
    · simp only [ew6, htPsi]
      exact c3 δ

theorem family_rep_at_basePoint (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (I : Type) [Finite I] (E : PField p)
    [FiniteDimensional ℚ_[p] E] (ϖo : LocalLiftingRing.OE E) (R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (wS : R.R) (ρS : I → 𝒦.fixingSubgroup → Mat (2 * C.b) R.R)
    (zS : I → Fin C.N → R.R) (hD : IsUniversalDilation₂ C 𝒦 I ϖo R wS ρS zS) (k : CharactersWithLocalConditions.Fld) (P : Ideal CharactersWithLocalConditions.Zb) (j : CharactersWithLocalConditions.Qb →+* PadicHodge.Qp p)
    (hk : FiniteDimensional ℚ k) (hI : PadicHodge.Ind j P) (hl : PadicHodge.localGaloisComap j k P = 𝒦.fixingSubgroup) (w₀ : ℕ) (V : PadicHodge.LRep p C.N)
    (hV : BaseRep C 𝒦 w₀ V) (yR : FramedDeformation.OPt R) (hy : AtY wS ρS zS yR (w₀ : PadicAlgCl p) V (basePointMarks C 𝒦)) :
    HypRho C 𝒦 I R ρS k P j ϖo ∧ ∀ i : I, ∀ γ ∈ PadicHodge.localGaloisComap j k P, ∀ a b,
      (((basePointIntegralRep C E V γ).val a b : PadicHodge.OE E) : PadicHodge.Qp p) = yR (toG j (ρS i) (PadicHodge.res j γ) a b) := by
  have hres := ArtinAllFieldsProofs.DerivationQuotient.res_inj (p := p) j
  have htoG : ∀ (u : I) (s : 𝒦.fixingSubgroup), toG j (ρS u) (PadicHodge.res j s.1) = ρS u s := fun u s => by
    have h : ∃ γ : 𝒦.fixingSubgroup, PadicHodge.res j γ.1 = PadicHodge.res j s.1 := ⟨s, rfl⟩
    rw [toG, dif_pos h, Subtype.ext (hres h.choose_spec)]
  have hsurj : ∀ g ∈ AutomorphyLiftingStatement.loc k P, ∃ s : 𝒦.fixingSubgroup, PadicHodge.res j s.1 = g := fun g hg => by
    have h1 : g ∈ (PadicHodge.res j).range := by
      rw [(PadicHodge.res_homeo hI).2]
      exact hg.1
    obtain ⟨γ, rfl⟩ := h1
    exact ⟨⟨γ, hl ▸ (Subgroup.mem_comap.2 hg : γ ∈ PadicHodge.localGaloisComap j k P)⟩, rfl⟩
  obtain ⟨hL, -, -, hR, -⟩ := hD
  have h1 : ∀ u, toG j (ρS u) 1 = 1 := fun u => by
    have := htoG u 1
    rw [OneMemClass.coe_one, map_one, ArtinAllFieldsProofs.DerivationQuotient.lift_one (hL u)] at this
    exact this
  refine ⟨⟨fun u a ha b hb => ?_, h1, fun u K => ?_, fun u g hg a b => ?_⟩, fun u γ hγ a b => ?_⟩
  · obtain ⟨s, rfl⟩ := hsurj a ha
    obtain ⟨t, rfl⟩ := hsurj b hb
    rw [← map_mul, ← Subgroup.coe_mul, htoG, htoG, htoG, (hL u).mul]
  · let U : Subgroup 𝒦.fixingSubgroup :=
      { carrier := {s | (ρS u s).map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R.R ^ K)) = 1}
        one_mem' := by
          simp only [Set.mem_ofPred_eq, ArtinAllFieldsProofs.DerivationQuotient.lift_one (hL u)]
          exact Matrix.map_one _ (map_zero _) (map_one _)
        mul_mem' := fun {s t} hs ht => by
          simp only [Set.mem_ofPred_eq, (hL u).mul, Matrix.map_mul] at hs ht ⊢
          rw [hs, ht, mul_one]
        inv_mem' := fun {s} hs => by
          simp only [Set.mem_ofPred_eq] at hs ⊢
          have h := congrArg (fun M : Mat (2 * C.b) R.R => M.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R.R ^ K)))
            ((hL u).mul s s⁻¹)
          simpa [Matrix.map_mul, hs, ArtinAllFieldsProofs.DerivationQuotient.lift_one (hL u)] using h.symm }
    have hU : IsOpen (U : Set 𝒦.fixingSubgroup) := by
      refine U.isOpen_of_mem_nhds (g := 1) ?_
      filter_upwards [ArtinAllFieldsProofs.DerivationQuotient.cont_entry (hL u) K] with s hs
      show (ρS u s).map _ = 1
      ext a b
      have e := Ideal.Quotient.eq_zero_iff_mem.2 (hs a b)
      rw [Matrix.sub_apply, map_sub, sub_eq_zero] at e
      rw [Matrix.map_apply, e]
      rcases eq_or_ne a b with rfl | hab <;> simp [*]
    have hU' : IsOpen ((U.map 𝒦.fixingSubgroup.subtype : Subgroup (PadicHodge.Γ p)) : Set (PadicHodge.Γ p)) := by
      rw [Subgroup.coe_map]
      exact 𝒦.fixingSubgroup_isOpen.isOpenMap_subtype_val _ hU
    obtain ⟨N, -, hN, hNU⟩ := ((PadicHodge.trans p).op P j k hI hk).2.2 _ hU'
    refine ⟨N, hN, fun g hg hgN a b => ?_⟩
    obtain ⟨s, rfl⟩ := hsurj g hg
    obtain ⟨t, ht, hts⟩ := hNU (show s.1 ∈ PadicHodge.localGaloisComap j N P from Subgroup.mem_comap.2 ⟨hg.1, hgN⟩)
    rw [Subtype.ext hts] at ht
    have e := congrFun (congrFun (show (ρS u s).map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R.R ^ K)) = 1 from ht) a) b
    rw [htoG, ← Ideal.Quotient.eq_zero_iff_mem, Matrix.sub_apply, map_sub, sub_eq_zero, ← Matrix.map_apply (f := Ideal.Quotient.mk _), e]
    rcases eq_or_ne a b with rfl | hab <;> simp [*]
  · obtain ⟨s, rfl⟩ := hsurj g hg
    rw [htoG]
    exact (Ideal.mul_le_inf (hR u s a b)).1
  · let s : 𝒦.fixingSubgroup := ⟨γ, hl ▸ hγ⟩
    show _ = ((yR (toG j (ρS u) (PadicHodge.res j s.1) a b) : LocalLiftingRing.OE E) : PadicHodge.Qp p)
    rw [htoG u s]
    let f : R.R →+* PadicHodge.OE E :=
      { toFun := fun x => ⟨((yR x : LocalLiftingRing.OE E) : PadicHodge.Qp p), SetLike.coe_mem (yR x)⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun x y => Subtype.ext (by simp)
        map_zero' := Subtype.ext (by simp)
        map_add' := fun x y => Subtype.ext (by simp) }
    let Y : GL (Fin C.N) (PadicHodge.OE E) := Matrix.GeneralLinearGroup.map f
      ⟨ρS u s, ρS u s⁻¹, by rw [← (hL u).mul, mul_inv_cancel, ArtinAllFieldsProofs.DerivationQuotient.lift_one (hL u)],
        by rw [← (hL u).mul, inv_mul_cancel, ArtinAllFieldsProofs.DerivationQuotient.lift_one (hL u)]⟩
    have hY : ∃ Y : GL (Fin C.N) (PadicHodge.OE E), Y.val.map Subtype.val = (V γ).val := by
      refine ⟨Y, ?_⟩
      ext a b
      exact hy.2.1 u s a b
    rw [basePointIntegralRep, toIntegralGL₂, dif_pos hY]
    exact (congrFun (congrFun hY.choose_spec a) b).trans (hy.2.1 u s a b).symm

theorem derivation_eq_zero_of_local_data (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (I : Type) [Finite I] (E : PField p)
    [FiniteDimensional ℚ_[p] E] (ϖo : LocalLiftingRing.OE E) (R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (wS : R.R) (ρS : I → 𝒦.fixingSubgroup → Mat (2 * C.b) R.R)
    (zS : I → Fin C.N → R.R) (hD : IsUniversalDilation₂ C 𝒦 I ϖo R wS ρS zS) (k : CharactersWithLocalConditions.Fld) (P : Ideal CharactersWithLocalConditions.Zb) (j : CharactersWithLocalConditions.Qb →+* PadicHodge.Qp p)
    (hl : PadicHodge.localGaloisComap j k P = 𝒦.fixingSubgroup) (ηG : I → ℕ → CharactersWithLocalConditions.G → R.Rˣ) (yR : FramedDeformation.OPt R)
    (hz : ∀ (D : R.R →ₗ[LocalLiftingRing.OE E] PadicHodge.Qp p), (∀ a b, D (a * b) = (yR a : PadicHodge.Qp p) * D b + (yR b : PadicHodge.Qp p) * D a) →
      D wS = 0 → (∀ (i : I) l, 1 ≤ l → l ≤ C.N → ∀ h ∈ AutomorphyLiftingStatement.loc k P, D ((ηG i l h : R.Rˣ) : R.R) = 0) →
      ∀ (i : I) m, D (zS i m) = 0) :
    ∀ (D : R.R →ₗ[LocalLiftingRing.OE E] PadicHodge.Qp p), (∀ a b, D (a * b) = (yR a : PadicHodge.Qp p) * D b + (yR b : PadicHodge.Qp p) * D a) →
      (∀ i : I, ∀ h ∈ AutomorphyLiftingStatement.loc k P, ∀ a b, D (toG j (ρS i) h a b) = 0) → D wS = 0 →
      (∀ (i : I) l, 1 ≤ l → l ≤ C.N → ∀ h ∈ AutomorphyLiftingStatement.loc k P, D ((ηG i l h : R.Rˣ) : R.R) = 0) → D = 0 := by
  intro D hder hρD hw hη
  have hres := ArtinAllFieldsProofs.DerivationQuotient.res_inj (p := p) j
  have htoG : ∀ (u : I) (s : 𝒦.fixingSubgroup), toG j (ρS u) (PadicHodge.res j s.1) = ρS u s := fun u s => by
    have h : ∃ γ : 𝒦.fixingSubgroup, PadicHodge.res j γ.1 = PadicHodge.res j s.1 := ⟨s, rfl⟩
    rw [toG, dif_pos h, Subtype.ext (hres h.choose_spec)]
  obtain ⟨hL, hWm, hZm, hRm, huniv⟩ := hD
  have hρ0 : ∀ u (s : 𝒦.fixingSubgroup) a b, D (ρS u s a b) = 0 := fun u s a b => by
    have h := hρD u (PadicHodge.res j s.1) (Subgroup.mem_comap.1 (by rw [← PadicHodge.localGaloisComap, hl]; exact s.2)) a b
    rwa [htoG] at h
  have hz0 := hz D hder hw hη
  obtain ⟨B, v₁, v₂, htf, hiff⟩ := ArtinAllFieldsProofs.DerivationQuotient.der_quot R yR D hder
  have hmax : (IsLocalRing.maximalIdeal R.R).map v₁.toRingHom ≤ IsLocalRing.maximalIdeal B.R :=
    Ideal.map_le_iff_le_comap.2 fun r hr => LocalLiftingRing.A.map_max v₁ hr
  have hp : ∀ r ∈ FramedDeformation.spanAlgebraMapPow ϖo 1 R.R * IsLocalRing.maximalIdeal R.R,
      v₁ r ∈ FramedDeformation.spanAlgebraMapPow ϖo 1 B.R * IsLocalRing.maximalIdeal B.R := fun r hr => by
    have := Ideal.mem_map_of_mem v₁.toRingHom hr
    rw [Ideal.map_mul] at this
    refine Ideal.mul_mono ?_ hmax this
    simp [FramedDeformation.spanAlgebraMapPow, Ideal.map_span]
  obtain ⟨v, -, hv⟩ := huniv B (v₁ wS) (fun u s => (ρS u s).map v₁) (fun u i => v₁ (zS u i)) htf
    (fun u => ArtinAllFieldsProofs.DerivationQuotient.lift_map (hL u) v₁.toRingHom hmax) (hp _ hWm)
    (fun u i => by simpa using hp _ (hZm u i))
    (fun u s a b => by
      have := hp _ (hRm u s a b)
      simpa [Matrix.one_apply, apply_ite v₁] using this)
  have e1 := hv v₁ ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have e2 := hv v₂ ⟨((hiff wS).2 hw).symm, fun u s => by ext a b; exact ((hiff _).2 (hρ0 u s a b)).symm,
    fun u i => ((hiff _).2 (hz0 u i)).symm⟩
  ext a
  exact (hiff a).1 (by rw [e1, e2])

theorem x_point_of_crystalline_point (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (h𝒦 : Big C 𝒦) (I : Type) [Finite I]
    (E : PField p) [FiniteDimensional ℚ_[p] E] (ϖ : IntegerSubring₂ E) (hϖ : IsLargeCoefficientField C 𝒦 ϖ) (R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (wS : R.R)
    (ρS : I → 𝒦.fixingSubgroup → Mat (2 * C.b) R.R) (zS : I → Fin C.N → R.R) (k : CharactersWithLocalConditions.Fld) (P : Ideal CharactersWithLocalConditions.Zb)
    (j : CharactersWithLocalConditions.Qb →+* PadicHodge.Qp p) (hk : FiniteDimensional ℚ k) (hI : PadicHodge.Ind j P) (hl : PadicHodge.localGaloisComap j k P = 𝒦.fixingSubgroup)
    (ηG : I → ℕ → CharactersWithLocalConditions.G → R.Rˣ)
    (hc : ∀ (Z : Dom E) (w : Z) (ρ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) Z) (z : I → Fin C.N → Z) (f : R.R →+* Z),
      DilationQuotientFamily C 𝒦 ϖ Z w ρ z → DataMap f wS ρS zS w ρ z → ∀ b : Z.Pt, CrysPt w ρ z b → ∃ w' : ℕ, b.f w = w' ∧
        ∀ (i : I) l, 1 ≤ l → l ≤ C.N →
          PadicHodge.Crys 𝒦.fixingSubgroup (PadicHodge.dgL fun _ : Fin 1 => fun γ => Units.map (b.f.comp f).toMonoidHom (ηG i l (PadicHodge.res j γ))) ∧
          EichlerShimuraIwahori.HasFrobeniusMatrix 𝒦.fixingSubgroup (PadicHodge.dgL fun _ : Fin 1 => fun γ => Units.map (b.f.comp f).toMonoidHom (ηG i l (PadicHodge.res j γ)))
            (resDeg 𝒦) (Matrix.scalar (Fin 1)
              (∏ m : Fin C.N, if m.val < l then rootPsi C 𝒦 w' (fun i' => b.f (z i i')) (swapFirstLast₂ C m) else 1)) ∧
          ∀ δ, PhiModuleTheory.T.DBs (PadicHodge.dgL fun _ : Fin 1 => fun γ => Units.map (b.f.comp f).toMonoidHom (ηG i l (PadicHodge.res j γ))) δ
            ![ew6 C w' l δ])
    (hX : ∀ (Z : Dom E) (w : Z) (ρ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) Z) (z : I → Fin C.N → Z),
      DilationQuotientFamily C 𝒦 ϖ Z w ρ z → ∀ b : Z.Pt, CrysPt w ρ z b → ∃ w' : ℕ, b.f w = w' ∧ ∀ u, Classicality.IsRefinedCrystallinePoint 𝒦.fixingSubgroup
        (resDeg 𝒦) (wt6 C w') (fun l => rootPsi C 𝒦 w' (fun i => b.f (z u i)) (swapFirstLast₂ C l)) (toL (pt (ρ u) b))) :
    ∀ (Z : Dom E) (w : Z) (ρ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) Z) (z : I → Fin C.N → Z) (f : R.R →+* Z)
      (hS : DilationQuotientFamily C 𝒦 ϖ Z w ρ z) (hd : DataMap f wS ρS zS w ρ z) (b : Z.Pt), CrysPt w ρ z b → ∀ i : I,
      PeriodModule.IsPeriodDeRhamPoint R k P j (toG j (ρS i)) (ηG i) (kk C) (kB6 C E) (InvMovesBaseRoot C) (weightBoxLower C) (hi6 C) (ptR f b (point_comp_algebraMap_of_isIntegerLinear hd.1 b)) := by
  classical
  intro Z w ρ z f hS hd b hb i
  obtain ⟨w', hw', hC⟩ := hc Z w ρ z f hS hd b hb
  obtain ⟨w'', hw'', hR'⟩ := hX Z w ρ z hS b hb
  obtain rfl : w'' = w' := Nat.cast_injective (R := PadicAlgCl p) (hw''.symm.trans hw')
  obtain ⟨E', x, hEE', hFin, -⟩ := PeriodModule.finPtEx p E R (ptR f b (point_comp_algebraMap_of_isIntegerLinear hd.1 b))
  have hxv : ∀ a, ((x a : PadicHodge.OE E') : PadicHodge.Qp p) = b.f (f a) := fun a => hFin.2 a
  have inj : Function.Injective (PadicHodge.res j) := ((PadicHodge.trans p).inj j).1
  have hT : ∀ s : 𝒦.fixingSubgroup, toG j (ρS i) (PadicHodge.res j s.1) = ρS i s := fun s => by
    have h : ∃ γ : 𝒦.fixingSubgroup, PadicHodge.res j γ.1 = PadicHodge.res j s.1 := ⟨s, rfl⟩
    simp only [toG, dif_pos h]
    exact congrArg _ (Subtype.ext (inj h.choose_spec))
  have h1 : ∀ γ, γ ∉ 𝒦.fixingSubgroup → toG j (ρS i) (PadicHodge.res j γ) = (1 : Matrix _ _ R.R) := fun γ hγ => by
    have h : ¬∃ γ' : 𝒦.fixingSubgroup, PadicHodge.res j γ'.1 = PadicHodge.res j γ := fun ⟨γ', e⟩ => hγ (inj e ▸ γ'.2)
    simp only [toG, dif_neg h]
  have hx : ∀ s : 𝒦.fixingSubgroup,
      ((toG j (ρS i) (PadicHodge.res j s.1)).map x).map (PadicHodge.OE E').val = pt (ρ i) b s := fun s => by
    ext a c
    change ((x _ : PadicHodge.OE E') : PadicHodge.Qp p) = b.f (ρ i s a c)
    rw [hxv, hT, ← hd.2.2.1 i s]
    rfl
  have hdet : ∀ γ ∈ PadicHodge.localGaloisComap j k P, IsUnit ((toG j (ρS i) (PadicHodge.res j γ)).map x).det := fun γ hγ =>
    ArtinAllFieldsProofs.FamilyAtPoint.unit_T b x hx (hl ▸ hγ) (hS.lift i)
  have hRef : Classicality.IsRefinedCrystallinePoint (PadicHodge.localGaloisComap j k P) (resDeg 𝒦) (wt6 C w'') (fun l => rootPsi C 𝒦 w'' (fun i' => b.f (z i i')) (swapFirstLast₂ C l))
      (PeriodModule.mL fun γ => (toG j (ρS i) (PadicHodge.res j γ)).map x) := by
    rw [ArtinAllFieldsProofs.FamilyAtPoint.mL_at_point_eq_toL b x hx h1 (hS.lift i), hl]
    exact hR' i
  have hBig : PeriodModule.Big (PadicHodge.localGaloisComap j k P) E := by
    rw [hl]; exact fun a ha γ => hϖ.2.2.1 a ha γ
  have hη : ∀ l, PeriodModule.chL (fun γ => Units.map x.toMonoidHom (ηG i l (PadicHodge.res j γ))) =
      PadicHodge.dgL fun _ : Fin 1 => fun γ => Units.map (b.f.comp f).toMonoidHom (ηG i l (PadicHodge.res j γ)) := fun l => by
    refine congrArg PadicHodge.dgL (funext fun _ => funext fun γ => Units.ext ?_)
    exact hxv _
  have hD : (0 : ℤ) ≤ C.h 0 - C.h (Fin.last _) := by
    simp only [Const.h, Fin.val_zero, Fin.val_last]; push_cast; nlinarith
  have hkk : (kk C : ℤ) = C.h 0 - C.h (Fin.last _) := Int.toNat_of_nonneg hD
  have hne : (0 : Fin C.N) ≠ Fin.last _ := fun e => by
    have := congrArg Fin.val e; simp only [Fin.val_zero, Fin.val_last] at this; have := C.two_le; omega
  have hroot : ∀ δ : PadicHodge.Γ p, ∀ l, wt6 C w'' δ l = -C.h l - if l = 0 ∧ δ (C.B.j C.B.root) = C.B.j C.B.root then (w'' : ℤ) else 0 :=
    fun δ l => rfl
  have hsum : ∀ (m : ℕ) (δ : PadicHodge.Γ p), ew6 C w'' m δ - PeriodModule.partialWeightSum (wt6 C w'' δ) m =
      (if 0 < m then C.h 0 - C.h (Fin.last _) else 0) - (if 2 * C.b < m then C.h 0 - C.h (Fin.last _) else 0) := by
    intro m δ
    rw [ew6, PeriodModule.partialWeightSum, ← Finset.sum_sub_distrib]
    trans ∑ l : Fin C.N, ((if l = 0 then (if 0 < m then C.h 0 - C.h (Fin.last _) else 0) else 0) -
      (if l = Fin.last _ then (if 2 * C.b < m then C.h 0 - C.h (Fin.last _) else 0) else 0))
    · refine Finset.sum_congr rfl fun l _ => ?_
      simp only [hroot, htPsi, swapFirstLast₂]
      by_cases h0 : l = 0
      · subst h0
        simp only [Equiv.swap_apply_left, Fin.val_zero, hne, if_false, if_true, true_and, sub_zero]
        split_ifs <;> ring
      · by_cases hlast : l = Fin.last _
        · subst hlast
          simp only [Equiv.swap_apply_right, Fin.val_last, hne, hne.symm, if_false, if_true, false_and, sub_zero, zero_sub]
          split_ifs <;> ring
        · simp [Equiv.swap_apply_of_ne_of_ne h0 hlast, h0, hlast]
    · simp [Finset.sum_sub_distrib]
  have hle : ∀ (m : ℕ) (δ : PadicHodge.Γ p), ew6 C w'' m δ - PeriodModule.partialWeightSum (wt6 C w'' δ) m ≤ kk C := fun m δ => by
    rw [hsum, hkk]; split_ifs <;> linarith
  refine ArtinAllFieldsProofs.FamilyAtPoint.refined_of_isUnit_at_point hEE' x hFin hBig (hl ▸ ArtinAllFieldsProofs.FamilyAtPoint.resDeg_exactResidueDegree 𝒦) hdet (wt6 C w'')
    (fun l => rootPsi C 𝒦 w'' (fun i' => b.f (z i i')) (swapFirstLast₂ C l)) (ew6 C w'') hRef (fun l h1 h2 => ?_)
    (fun m δ _ _ => by have := hle m δ; linarith) (fun m δ σ h1 h2 _ => ?_) (fun δ hA l => ?_)
  · rw [hη l, hl]
    exact hC i l h1 h2
  · unfold kB6
    split_ifs with h
    · have := hsum m δ
      rw [if_pos (by omega : 0 < m), if_pos (by have := h.1; simp only [Const.N] at this; omega : 2 * C.b < m), sub_self] at this
      linarith
    · have := hle m δ
      push_cast; linarith
  · have hr : ¬ δ (C.B.j C.B.root) = C.B.j C.B.root := fun e => hA (by
      conv_lhs => rw [← e]
      exact δ.symm_apply_apply _)
    have hk0 : (0 : ℤ) ≤ C.κ := Int.natCast_nonneg _
    have hl0 : ((l : ℕ) : ℤ) ≤ 2 * C.b := by have := l.isLt; omega
    change -C.h 0 ≤ wt6 C w'' δ l ∧ wt6 C w'' δ l ≤ -C.h (Fin.last _)
    simp only [hroot, hr, and_false, if_false, sub_zero, Const.h, Fin.val_zero, Fin.val_last]
    push_cast
    have h1 := mul_nonneg hk0 (Int.natCast_nonneg (l : ℕ))
    have h2 := mul_nonneg hk0 (sub_nonneg.2 hl0)
    constructor <;> linarith

theorem applyJ (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (h𝒦 : Big C 𝒦) (I : Type) [Finite I]
    (E : PField p) [FiniteDimensional ℚ_[p] E] (ϖ : IntegerSubring₂ E) (hϖ : IsLargeCoefficientField C 𝒦 ϖ) (ϖo : LocalLiftingRing.OE E)
    (hϖo : (ϖo : PadicAlgCl p) = ϖ) (R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (wS : R.R) (ρS : I → 𝒦.fixingSubgroup → Mat (2 * C.b) R.R)
    (zS : I → Fin C.N → R.R) (hD : IsUniversalDilation₂ C 𝒦 I ϖo R wS ρS zS) (hR : IsUniversalFamilyRing C 𝒦 ϖ I R wS ρS zS) (w₀ : ℕ)
    (V : PadicHodge.LRep p C.N) (χ : PadicHodge.Γ p → (PadicHodge.Qp p)ˣ) (u : Fin C.N → PadicHodge.Γ p → (PadicHodge.Qp p)ˣ) (yR : FramedDeformation.OPt R)
    (k : CharactersWithLocalConditions.Fld) (P : Ideal CharactersWithLocalConditions.Zb) (j : CharactersWithLocalConditions.Qb →+* PadicHodge.Qp p) (hk : FiniteDimensional ℚ k) (hI : PadicHodge.Ind j P)
    (hl : PadicHodge.localGaloisComap j k P = 𝒦.fixingSubgroup) (ηG : I → ℕ → CharactersWithLocalConditions.G → R.Rˣ)
    (h1 : HypRho C 𝒦 I R ρS k P j ϖo) (h2 : HypEta I R k P ηG ϖo) (h3 : HypDer C 𝒦 I R wS ρS k P j ηG yR)
    (h4 : HypPt C 𝒦 I R ρS k P j ηG yR w₀ V χ u)
    (hB : PeriodModule.BasePointHypotheses 𝒦.fixingSubgroup C.N (kk C) (IsEmbeddingFixingBase C E) (kB6 C E) (InvMovesBaseRoot C) (weightBoxLower C) (hi6 C) (basePointIntegralRep C E V)
      (basePointPartialProductChar C E χ u w₀) (wt6 C w₀) (ew6 C w₀))
    (hx : ∀ (Z : Dom E) (w : Z) (ρ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) Z) (z : I → Fin C.N → Z) (f : R.R →+* Z)
      (hS : DilationQuotientFamily C 𝒦 ϖ Z w ρ z) (hd : DataMap f wS ρS zS w ρ z) (b : Z.Pt), CrysPt w ρ z b → ∀ i : I,
      PeriodModule.IsPeriodDeRhamPoint R k P j (toG j (ρS i)) (ηG i) (kk C) (kB6 C E) (InvMovesBaseRoot C) (weightBoxLower C) (hi6 C) (ptR f b (point_comp_algebraMap_of_isIntegerLinear hd.1 b))) :
    ∃ J : Ideal R.R, FramedDeformation.TanLe J (crystallineFamilyDimension C 𝒦 I + 1) yR ∧
      ∀ (Z : Dom E) (w : Z) (ρ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) Z) (z : I → Fin C.N → Z) (f : R.R →+* Z),
        DilationQuotientFamily C 𝒦 ϖ Z w ρ z → IsCrysFam w ρ z → DataMap f wS ρS zS w ρ z → J ≤ RingHom.ker f := by
  classical
  have : Fintype I := Fintype.ofFinite I
  have hBig : PeriodModule.Big (PadicHodge.localGaloisComap j k P) E := by
    rw [hl]; exact hϖ.2.2.1
  have hU : FramedDeformation.Unif ϖo := unifOf C 𝒦 ϖ hϖ ϖo hϖo
  have hB' : PeriodModule.BasePointHypotheses (PadicHodge.localGaloisComap j k P) C.N (kk C) (IsEmbeddingFixingBase C E) (kB6 C E) (InvMovesBaseRoot C) (weightBoxLower C) (hi6 C) (basePointIntegralRep C E V)
      (basePointPartialProductChar C E χ u w₀) (wt6 C w₀) (ew6 C w₀) := by
    rw [hl]; exact hB
  obtain ⟨J₁, hT1, -, hKer⟩ := PeriodModule.stepLocM p E C.N (kk C) 1 I R k (fun _ => P) (fun _ => j)
    (fun i => toG j (ρS i)) ηG 1 (fun _ => wS) ϖo (fun _ => IsEmbeddingFixingBase C E) (fun _ => kB6 C E) (fun _ => InvMovesBaseRoot C)
    (fun _ => weightBoxLower C) (fun _ => hi6 C) (fun _ => yR) (fun _ _ => basePointIntegralRep C E V) (fun _ _ => basePointPartialProductChar C E χ u w₀)
    (fun _ _ => wt6 C w₀) (fun _ _ => ew6 C w₀)
    hk (fun _ => hI) (fun _ => hBig) le_rfl hU
    h1.1 h1.2.1 h1.2.2.1 h1.2.2.2 h2.1 h2.2.1 h2.2.2
    (fun _ D hDer hσ => h3.1 D hDer (hσ 0))
    (fun _ D hDer hρ hσ hη => h3.2 D hDer hρ (hσ 0) hη)
    (fun _ => h4.1) (fun _ => h4.2) (fun _ _ => hB')
  have hnum : Fintype.card I * C.N ^ 2 + (∑ _i : I, (PadicHodge.localGaloisComap j k P).index * (C.N * (C.N - 1) / 2)) + 1
      = crystallineFamilyDimension C 𝒦 I + 1 := by
    rw [hl, ← IntermediateField.finrank_eq_fixingSubgroup_index, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    unfold crystallineFamilyDimension
    rw [Nat.card_eq_fintype_card]
    ring
  refine ⟨J₁, ?_, ?_⟩
  · have h0 := hT1 0
    unfold FramedDeformation.TanLe at h0 ⊢
    rw [← hnum]
    exact h0
  · intro Z w ρ z f hS hC hd
    have hmax : RingHom.ker f ≤ IsLocalRing.maximalIdeal R.R :=
      IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top f)
    have hPr : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
    let B := LocalLiftingRing.A.quotientCompleteLocal R (RingHom.ker f) hmax
    have hBd : IsDomain B.R := Ideal.Quotient.isDomain (RingHom.ker f)
    let q : R.R →ₐ[LocalLiftingRing.OE E] B.R := Ideal.Quotient.mkₐ (LocalLiftingRing.OE E) (RingHom.ker f)
    have hJq := hKer B q hBd (by
      intro b hb
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := RingHom.ker f) b
      have hfa : f a ≠ 0 := fun h => hb (Ideal.Quotient.eq_zero_iff_mem.2 (RingHom.mem_ker.2 h))
      have hex : ∃ b' : Z.Pt, CrysPt w ρ z b' ∧ b'.f (f a) ≠ 0 := by
        by_contra hcon
        exact hfa (hC (f a) fun b' hb' => by_contra fun hne => hcon ⟨b', hb', hne⟩)
      obtain ⟨b', hcr, hne⟩ := hex
      let y0 : PolarisedDeformation.Pt R := ptR f b' (point_comp_algebraMap_of_isIntegerLinear hd.1 b')
      have hy0 : ∀ a ∈ RingHom.ker f, y0 a = 0 := fun a ha => by
        show b'.f (f a) = 0
        rw [RingHom.mem_ker.1 ha, map_zero]
      let y : PolarisedDeformation.Pt B := Ideal.Quotient.liftₐ (RingHom.ker f) y0 hy0
      have hyq : y.comp q = y0 := AlgHom.ext fun x => rfl
      refine ⟨y, ?_, fun i => ?_⟩
      · exact hne
      · rw [hyq]
        exact hx Z w ρ z f hS hd b' hcr i)
    intro x hxJ
    have hx0 := hJq hxJ
    rw [RingHom.mem_ker] at hx0
    exact Ideal.Quotient.eq_zero_iff_mem.1 hx0

theorem exists_ideal_tangentSpace_dimension (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (h𝒦 : Big C 𝒦) (I : Type) [Finite I]
    (E : PField p) [FiniteDimensional ℚ_[p] E] (ϖ : IntegerSubring₂ E) (hϖ : IsLargeCoefficientField C 𝒦 ϖ) (ϖo : LocalLiftingRing.OE E)
    (hϖo : (ϖo : PadicAlgCl p) = ϖ) (R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (wS : R.R) (ρS : I → 𝒦.fixingSubgroup → Mat (2 * C.b) R.R)
    (zS : I → Fin C.N → R.R) (hD : IsUniversalDilation₂ C 𝒦 I ϖo R wS ρS zS) (hR : IsUniversalFamilyRing C 𝒦 ϖ I R wS ρS zS)
    (w₀ : ℕ) (V : PadicHodge.LRep p C.N) (hV : BaseRep C 𝒦 w₀ V) (χ : PadicHodge.Γ p → (PadicHodge.Qp p)ˣ) (u : Fin C.N → PadicHodge.Γ p → (PadicHodge.Qp p)ˣ)
    (A : CrystallineBasePoint₂ C w₀ V χ u) (yR : FramedDeformation.OPt R) (hy : AtY wS ρS zS yR (w₀ : PadicAlgCl p) V (basePointMarks C 𝒦))
    (hB : PeriodModule.BasePointHypotheses 𝒦.fixingSubgroup C.N (kk C) (IsEmbeddingFixingBase C E) (kB6 C E) (InvMovesBaseRoot C) (weightBoxLower C) (hi6 C) (basePointIntegralRep C E V)
      (basePointPartialProductChar C E χ u w₀) (wt6 C w₀) (ew6 C w₀))
    (hL : ∃ (k : CharactersWithLocalConditions.Fld) (P : Ideal CharactersWithLocalConditions.Zb) (j : CharactersWithLocalConditions.Qb →+* PadicHodge.Qp p), FiniteDimensional ℚ k ∧ PadicHodge.Ind j P ∧
      PadicHodge.localGaloisComap j k P = 𝒦.fixingSubgroup)
    (hX : ∀ (Z : Dom E) (w : Z) (ρ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) Z) (z : I → Fin C.N → Z),
      DilationQuotientFamily C 𝒦 ϖ Z w ρ z → ∀ b : Z.Pt, CrysPt w ρ z b → ∃ w' : ℕ, b.f w = w' ∧ ∀ u, Classicality.IsRefinedCrystallinePoint 𝒦.fixingSubgroup
        (resDeg 𝒦) (wt6 C w') (fun l => rootPsi C 𝒦 w' (fun i => b.f (z u i)) (swapFirstLast₂ C l)) (toL (pt (ρ u) b))) :
    ∃ J : Ideal R.R, FramedDeformation.TanLe J (crystallineFamilyDimension C 𝒦 I + 1) yR ∧
      ∀ (Z : Dom E) (w : Z) (ρ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) Z) (z : I → Fin C.N → Z) (f : R.R →+* Z),
        DilationQuotientFamily C 𝒦 ϖ Z w ρ z → IsCrysFam w ρ z → DataMap f wS ρS zS w ρ z → J ≤ RingHom.ker f := by
  obtain ⟨k, P, j, hk, hI, hl⟩ := hL
  obtain ⟨ηG, hE, hEpt, hEder, hEz, hEc⟩ :=
    exists_family_partialProductChar C 𝒦 h𝒦 I E ϖ hϖ ϖo hϖo R wS ρS zS hD k P j hk hI hl w₀ hV.wt.1 V χ u A yR hy
  obtain ⟨hρ, hρpt⟩ := family_rep_at_basePoint C 𝒦 I E ϖo R wS ρS zS hD k P j hk hI hl w₀ V hV yR hy
  have hder := derivation_eq_zero_of_local_data C 𝒦 I E ϖo R wS ρS zS hD k P j hl ηG yR hEz
  have hx := x_point_of_crystalline_point C 𝒦 h𝒦 I E ϖ hϖ R wS ρS zS k P j hk hI hl ηG hEc hX
  exact applyJ C 𝒦 h𝒦 I E ϖ hϖ ϖo hϖo R wS ρS zS hD hR w₀ V χ u yR k P j hk hI hl ηG hρ hE ⟨hEder, hder⟩
    ⟨hρpt, hEpt⟩ hB hx

theorem le_height_of_crystalline_family (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (I : Type) [Finite I] {E : PField p}
    [FiniteDimensional ℚ_[p] E] (ϖ : IntegerSubring₂ E) (R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (wS : R.R) (ρS : I → 𝒦.fixingSubgroup → Mat (2 * C.b) R.R)
    (zS : I → Fin C.N → R.R) (yR : FramedDeformation.OPt R) (Z : Dom E) (w : Z) (ρ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) Z)
    (z : I → Fin C.N → Z) (f : R.R →+* Z) (hf : Function.Surjective f) (hd : DataMap f wS ρS zS w ρ z)
    (hS : DilationQuotientFamily C 𝒦 ϖ Z w ρ z) (hy : RingHom.ker f ≤ RingHom.ker (FramedDeformation.OPt.pt yR))
    (hdim : ((crystallineFamilyDimension C 𝒦 I + 2 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim Z) :
    ((crystallineFamilyDimension C 𝒦 I + 1 : ℕ) : ℕ∞) ≤ ((RingHom.ker (FramedDeformation.OPt.pt yR)).map (Ideal.Quotient.mk (RingHom.ker f))).height := by
  refine (FramedDeformation.htPt_holds p E R (RingHom.ker f) (FramedDeformation.OPt.pt yR) _ inferInstance (RingHom.ker_isPrime f) hy).1 ?_
  rw [PolarisedDeformation.quotientKrullDim, ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hf)]
  exact hdim

theorem kill_Z {E : PField p} [FiniteDimensional ℚ_[p] E] (R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (yR : FramedDeformation.OPt R) (J 𝔮 𝔮' : Ideal R.R) (D : ℕ)
    (hJ : FramedDeformation.TanLe J (D + 1) yR) (h𝔮 : 𝔮.IsPrime) (h𝔮' : 𝔮'.IsPrime) (hJ𝔮 : J ≤ 𝔮) (hJ𝔮' : J ≤ 𝔮')
    (hy : 𝔮 ≤ RingHom.ker (FramedDeformation.OPt.pt yR)) (hy' : 𝔮' ≤ RingHom.ker (FramedDeformation.OPt.pt yR))
    (hp : ∀ a : R.R, (p : R.R) * a ∈ 𝔮' → a ∈ 𝔮')
    (hh : ((D + 1 : ℕ) : ℕ∞) ≤ ((RingHom.ker (FramedDeformation.OPt.pt yR)).map (Ideal.Quotient.mk 𝔮)).height) : 𝔮 ≤ 𝔮' := by
  exact ArtinAllFieldsProofs.PrimeContainmentHeight.kill R yR J 𝔮 𝔮' D hJ h𝔮 h𝔮' hJ𝔮 hJ𝔮' hy hy' hh

theorem factor {C : Const p} {𝒦 : PField p} {E : PField p} {I : Type} {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {wS : R.R}
    {ρS : I → 𝒦.fixingSubgroup → Mat (2 * C.b) R.R} {zS : I → Fin C.N → R.R} {Z Z' : Dom E} {w : Z}
    {ρ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) Z} {z : I → Fin C.N → Z} {w' : Z'}
    {ρ' : I → 𝒦.fixingSubgroup → Mat (2 * C.b) Z'} {z' : I → Fin C.N → Z'} {f : R.R →+* Z} {f' : R.R →+* Z'}
    (hf : Function.Surjective f) (hf' : Function.Surjective f') (hd : DataMap f wS ρS zS w ρ z)
    (hd' : DataMap f' wS ρS zS w' ρ' z') (hk : RingHom.ker f ≤ RingHom.ker f') :
    ∃ g : Z →+* Z', IsMap g ∧ g w = w' ∧ (∀ u s, (ρ u s).map g = ρ' u s) ∧ ∀ u i, g (z u i) = z' u i := by
  obtain ⟨hlin, hw, hρ, hz⟩ := hd
  obtain ⟨hlin', hw', hρ', hz'⟩ := hd'
  let g : Z →+* Z' := RingHom.liftOfSurjective f hf ⟨f', hk⟩
  have hg : ∀ x, g (f x) = f' x := fun x => RingHom.liftOfRightInverse_comp_apply f _ _ ⟨f', hk⟩ x
  have hsurj : Function.Surjective g := fun x => by
    obtain ⟨r, rfl⟩ := hf' x
    exact ⟨f r, hg r⟩
  refine ⟨g, ⟨fun a => ?_, Function.Surjective.isLocalHom g hsurj⟩, ?_, fun u s => ?_, fun u i => ?_⟩
  · let a' : LocalLiftingRing.OE E := ⟨(a : PadicAlgCl p), a.2.1, a.2.2⟩
    rw [← hlin a' a rfl, hg, hlin' a' a rfl]
  · rw [← hw, hg, hw']
  · rw [← hρ u s, ← hρ' u s, Matrix.map_map]
    exact congrArg (fun φ => Matrix.map (ρS u s) φ) (funext hg)
  · rw [← hz u i, hg, hz']

theorem lemma6_cut (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (h𝒦 : Big C 𝒦) (w₀ : ℕ)
    (V : PadicHodge.LRep p C.N) (hV : BaseRep C 𝒦 w₀ V) (h2 : SumAndPoleConditionAt C w₀ V) : TwoCrystallineFamiliesAt C 𝒦 w₀ V := by
  intro I _ E ϖ hϖ Z Z' w ρ z w' ρ' z' hS hS' hC hC' hT hT' hdim
  have : FiniteDimensional ℚ_[p] E := hϖ.1
  have hE : UnramifiedQuadraticBase C ≤ E := hϖ.2.1
  obtain ⟨χ, u, A⟩ := CrystallineBasePoint₂.of h2
  obtain ⟨ϖo, R, wS, ρS, zS, hϖo, hD, hR, hY⟩ := exists_universalRing C 𝒦 h𝒦 I E ϖ hϖ
  obtain ⟨yR, hyR, hyK⟩ := hY w₀ V hV (basePoint_entries_mem C 𝒦 h𝒦 E hE V A.coef)
  obtain ⟨f, hf, df⟩ := hR Z w ρ z hS
  obtain ⟨f', hf', df'⟩ := hR Z' w' ρ' z' hS'
  obtain ⟨J, hJ, hJk⟩ := exists_ideal_tangentSpace_dimension C 𝒦 h𝒦 I E ϖ hϖ ϖo hϖo R wS ρS zS hD hR w₀ V hV χ u A yR hyR (basePoint_conditions C 𝒦 E w₀ V χ u h𝒦 hE hV A)
    (exists_numberField_decompGroup_eq 𝒦) (fun Z w ρ z hS b hb => crystalline_point_refined C 𝒦 h𝒦 ϖ hϖ Z w ρ z hS b hb)
  have k1 := hyK Z w ρ z f hS df hT
  have k2 := hyK Z' w' ρ' z' f' hS' df' hT'
  have hh := le_height_of_crystalline_family C 𝒦 I ϖ R wS ρS zS yR Z w ρ z f hf df hS k1 hdim
  have hsub : RingHom.ker f ≤ RingHom.ker f' :=
    kill_Z R yR J (RingHom.ker f) (RingHom.ker f') (crystallineFamilyDimension C 𝒦 I) hJ (RingHom.ker_isPrime f) (RingHom.ker_isPrime f')
      (hJk Z w ρ z f hS hC df) (hJk Z' w' ρ' z' f' hS' hC' df') k1 k2
      (fun a ha => by
        rw [RingHom.mem_ker] at ha ⊢
        rw [map_mul, map_natCast] at ha
        exact (mul_eq_zero.1 ha).resolve_left (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
      hh
  exact factor hf hf' df df' hsub

end ArtinAllFieldsProofs.CrystallinePath
