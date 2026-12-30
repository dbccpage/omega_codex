import Gln.Functoriality.AdmissibleClasses.CuspidalityCriteria.Basic
import Gln.Functoriality.AdmissibleClasses.CuspidalityCriteria.Descent
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.ArchimedeanPlaces
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Statement
import Gln.Functoriality.Statements.Assembly.LocalGlobal.RegularParameters
import Gln.Functoriality.Statements.AutomorphicForms.BaseChangeCuspidality.GaloisConjugate
import Gln.Functoriality.Statements.GaloisRepresentations.ArtinFamilies.Descent
import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.FamilyComparison
import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.UnitarySums
import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.PoleCriterion
import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.TensorSelfTwist
import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.PolyhedralTypes
import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.BaseChangeInduction
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.LocalComponent
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Main
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.TemperednessRigidity
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.ParameterExistence
import Gln.Functoriality.Statements.ArchimedeanParameters.ContinuousCharacters
namespace AdmissibleClasses.P.CuspidalityCriteria₃.R.RepPolyhedralTypes
end AdmissibleClasses.P.CuspidalityCriteria₃.R.RepPolyhedralTypes
namespace AdmissibleClasses.P.CuspidalityCriteria₃
export _root_.TransferCuspidality (sym two tensorSatake bc automorphicInductionSatake HasChr Aut IsCuspidalConstituent triv IsDihedral₂ IsTetrahedral IsOctahedral Rank IsQuasiIcosahedral SelfTw CuspidalityInputs tw sing IsUnitaryHeckeCharacter₂ ad TransfersOverField BasedRingDictionary IsTemperedAutomorphic)
end AdmissibleClasses.P.CuspidalityCriteria₃
namespace AdmissibleClasses.P.CuspidalityCriteria₃.R
export _root_.TransferCuspidality.R (IsUnitaryCuspidal Par SymOf USum Eig TenOf ResOf IndOf IsSym HasChar Fixes IsCuspidalTensorProduct IsCuspidalBaseChange₂ IsOne Member IsCuspidalAutomorphicInduction SelfTwist IsTetrahedralType IsOctahedralType IsQuasiIcosahedralType SymCrit TensorRepresentationCriterion SelfCrit BaseChangeCuspidalityCriterion BaseChangeCuspidalOfSymSixCuspidal AutomorphicInductionCriterion SatakeFamilyBasics ParameterFamilyComparison UnitarySumMembersCuspidality SatakeFamilyBasicsOver ParameterFamilyComparisonOver TwistCriterion Twist)
end AdmissibleClasses.P.CuspidalityCriteria₃.R
namespace AdmissibleClasses.P.CuspidalityCriteria₃.R.RepPolyhedralTypes
export _root_.TransferCuspidality.R.RepPolyhedralTypes (self_iff chi_par tensorSatake_twist_left tw_mul tw_one selfTw_iff)
end AdmissibleClasses.P.CuspidalityCriteria₃.R.RepPolyhedralTypes
namespace AdmissibleClasses.P.CuspidalityCriteria₃.R.RepTensorSelfTwistCriteria
export _root_.TransferCuspidality.R.RepTensorSelfTwistCriteria (cr adjoint_automorphic_tempered occurs_tensor_iff_occurs_adjoint exists_form_parameter temperedAE_of_tempered_param twBack chrDown twMul chrUp twistIff)
end AdmissibleClasses.P.CuspidalityCriteria₃.R.RepTensorSelfTwistCriteria
namespace AdmissibleClasses.P.CuspidalityCriteria₃.R.RepBaseChangeInductionCriteria
export _root_.TransferCuspidality.R.RepBaseChangeInductionCriteria (constituent_zeta_iff_triv_constituent_baseChange tempered_of_occ_zeta cusp_triv rank_triv par_cusp)
end AdmissibleClasses.P.CuspidalityCriteria₃.R.RepBaseChangeInductionCriteria
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [ClassCuspidalityHypotheses]
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
section
open NumberField
open Matrix
open Filter
open _root_.RamanujanSelberg
open _root_.AutomorphicRepresentation
open scoped Classical
noncomputable section
namespace CuspidalityCriteria₃.R
structure LiftEigenvalueComparison (rec : LocalCorrespondence.Rec) (F : Type) [Field F] [NumberField F] : Prop where
  sym : ∀ (π : AutomorphicRepresentation.Rep F 2) α β k, IsUnitaryCuspidal π → Par π (two α β) → (∃ ψ, SymOf rec k π ψ ∧ USum rec ψ) ∧
    ∀ ψ, SymOf rec k π ψ → Eig ψ (TransferCuspidality.sym α β k)
  tensorEigenvalueCondition : ∀ n n' (π : AutomorphicRepresentation.Rep F n) (π' : AutomorphicRepresentation.Rep F n'), IsUnitaryCuspidal π → IsUnitaryCuspidal π' → n ≤ 6 ∨ n' ≤ 6 ∨ π.RepTemperedAlmostEverywhere ∨ π'.RepTemperedAlmostEverywhere →
    ∃ ψ, TenOf rec π π' ψ ∧ USum rec ψ
  res : ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], SO.Admissible K → ∀ n (π : AutomorphicRepresentation.Rep F n) a, IsUnitaryCuspidal π → Par π a →
    (∃ ψ : AutomorphicRepresentation.Fam K n, ResOf rec π ψ ∧ USum rec ψ) ∧ ∀ ψ : AutomorphicRepresentation.Fam K n, ResOf rec π ψ → Eig ψ (bc K a)
  ind : ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], SO.Admissible K → ∀ n (π : AutomorphicRepresentation.Rep K n) b, IsUnitaryCuspidal π → Par π b →
    (∃ ψ : AutomorphicRepresentation.Fam F (n * Module.finrank F K), IndOf rec π ψ ∧ USum rec ψ) ∧
    ∀ l (ψ : AutomorphicRepresentation.Fam F l), IndOf rec π ψ → Eig ψ (automorphicInductionSatake F b)
def AllLiftEigenvalueComparison : Prop := DihedralCuspidalityModels.ForAllAdmissibleNumberFields LiftEigenvalueComparison
structure LiftCuspidalityComparison (rec : LocalCorrespondence.Rec) (F : Type) [Field F] [NumberField F] : Prop where
  sym : ∀ (π : AutomorphicRepresentation.Rep F 2) α β k, IsUnitaryCuspidal π → Par π (two α β) → (∀ P p, IsUnitaryCuspidal P → Par P p → (IsSym rec k π P ↔ TransferCuspidality.Iso p (TransferCuspidality.sym α β k))) ∧
    ((∃ P, IsSym rec k π P) ↔ TransferCuspidality.IsCuspidalFamily (TransferCuspidality.sym α β k)) ∧ (HasChar rec π k ↔ HasChr α β k)
  tensorCuspidalityCondition : ∀ n n' (π : AutomorphicRepresentation.Rep F n) (π' : AutomorphicRepresentation.Rep F n') a a', IsUnitaryCuspidal π → IsUnitaryCuspidal π' → Par π a → Par π' a' →
    (Fixes rec π' π → Aut (TransferCuspidality.tensorSatake a a') ∧ IsCuspidalConstituent a (TransferCuspidality.tensorSatake a a')) ∧ (n ≤ 6 ∨ n' ≤ 6 ∨ π.RepTemperedAlmostEverywhere ∨ π'.RepTemperedAlmostEverywhere →
      (∀ P p, IsUnitaryCuspidal P → Par P p → (IsCuspidalTensorProduct rec π π' P ↔ TransferCuspidality.Iso p (TransferCuspidality.tensorSatake a a'))) ∧
      ((∃ P, IsCuspidalTensorProduct rec π π' P) ↔ TransferCuspidality.IsCuspidalFamily (TransferCuspidality.tensorSatake a a')) ∧ (Fixes rec π' π ↔ IsCuspidalConstituent a (TransferCuspidality.tensorSatake a a')))
  res : ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], SO.Admissible K → ∀ n (π : AutomorphicRepresentation.Rep F n) a, IsUnitaryCuspidal π → Par π a →
    Aut (bc K a) ∧ (∀ (P : AutomorphicRepresentation.Rep K n) p, IsUnitaryCuspidal P → Par P p → (IsCuspidalBaseChange₂ rec π P ↔ TransferCuspidality.Iso p (bc K a))) ∧
    ((∃ P : AutomorphicRepresentation.Rep K n, IsCuspidalBaseChange₂ rec π P) ↔ TransferCuspidality.IsCuspidalFamily (bc K a)) ∧
    ((∃ (ψ : AutomorphicRepresentation.Fam K n) (o : AutomorphicRepresentation.Rep K 1), ResOf rec π ψ ∧ IsOne o ∧ Member rec o ψ) ↔ IsCuspidalConstituent triv (bc K a))
  ind : ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], SO.Admissible K → ∀ n (π : AutomorphicRepresentation.Rep K n) b, IsUnitaryCuspidal π → Par π b →
    Aut (automorphicInductionSatake F b) ∧ (∀ l (P : AutomorphicRepresentation.Rep F l) p, IsUnitaryCuspidal P → Par P p → (IsCuspidalAutomorphicInduction rec π P ↔ TransferCuspidality.Iso p (automorphicInductionSatake F b))) ∧
    ((∃ P : AutomorphicRepresentation.Rep F (n * Module.finrank F K), IsCuspidalAutomorphicInduction rec π P) ↔ TransferCuspidality.IsCuspidalFamily (automorphicInductionSatake F b))
def AllLiftCuspidalityComparison : Prop := DihedralCuspidalityModels.ForAllAdmissibleNumberFields LiftCuspidalityComparison
def NonDihedralTetrahedralOctahedralCase : Prop := GL2 fun _ _ _ _ α β => ¬ IsDihedral₂ α β → ¬ IsTetrahedral α β → ¬ IsOctahedral α β →
  (∃ D, TransferCuspidality.IsCuspidalFamily D ∧ Rank D 3 ∧ TransferCuspidality.Iso (TransferCuspidality.sym α β 5) (TransferCuspidality.tensorSatake D (two α β))) → IsQuasiIcosahedral α β
def SelfTwistTypeComparison₂ : Prop := DihedralCuspidalityModels.ForAllAdmissibleNumberFields fun rec F _ _ => (∀ n (π : AutomorphicRepresentation.Rep F n) a, IsUnitaryCuspidal π → Par π a → (SelfTwist π ↔ SelfTw a)) ∧
  ∀ (π : AutomorphicRepresentation.Rep F 2) α β, IsUnitaryCuspidal π → Par π (two α β) →
    (IsTetrahedralType rec π ↔ IsTetrahedral α β) ∧ (IsOctahedralType rec π ↔ IsOctahedral α β) ∧ (IsQuasiIcosahedralType rec π ↔ IsQuasiIcosahedral α β)
def SymmetricPowerCriterionForAll₂ : Prop := DihedralCuspidalityModels.ForAllAdmissibleNumberFields fun rec F _ _ => SymCrit F rec
def TensorCriterionAdmissible : Prop := DihedralCuspidalityModels.ForAllAdmissibleNumberFields fun rec F _ _ => TensorRepresentationCriterion F rec
def SelfTwistCriterionForAll₂ : Prop := DihedralCuspidalityModels.ForAllAdmissibleNumberFields fun rec F _ _ => SelfCrit F rec
def ExtensionCriteriaForAll₂ : Prop := DihedralCuspidalityModels.ForAllAdmissibleNumberFields fun rec F _ _ => ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], SO.Admissible K →
  BaseChangeCuspidalityCriterion F rec K ∧ BaseChangeCuspidalOfSymSixCuspidal F rec K ∧ AutomorphicInductionCriterion F rec K
end CuspidalityCriteria₃.R
end
end
section
open NumberField
open Matrix
open Filter
open _root_.RamanujanSelberg
open _root_.AutomorphicRepresentation
open scoped Classical
noncomputable section
namespace CuspidalityCriteria₃.R
open _root_.TransferCuspidality.R.UnitarySumMembers
theorem rd4 : TransferCuspidality.CuspidalityInputs → SatakeFamilyBasics → ParameterFamilyComparison → AllLiftEigenvalueComparison → UnitarySumMembersCuspidality → AllLiftCuspidalityComparison := fun kit h0 h1 h2 h3 a ε rec hL F _ _ hF => by
  have r0 : SatakeFamilyBasicsOver F := h0 F
  have r1 : ParameterFamilyComparisonOver rec F := h1 a ε rec hL F
  have r2 : LiftEigenvalueComparison rec F := h2 a ε rec hL F hF
  have r3 : R3 rec F := h3 a ε rec hL F
  have d := kit.dec F
  have l := kit.l0 F
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro π α β k u p
    obtain ⟨hex, hE⟩ := r2.sym π α β k u p
    have g := gen d r0 r1 r3 (fun ψ => SymOf rec k π ψ) (TransferCuspidality.sym α β k) hE hex ((kit.l3 F).rank α β k)
    refine ⟨g.2.1, g.2.2.1, ?_, ?_⟩
    · rintro ⟨χ, ψ, hS, hM⟩
      obtain ⟨D', x, _, _, px, ho⟩ := g.2.2.2.2 _ χ ⟨ψ, hS, hM⟩
      obtain ⟨c, _, hc⟩ := d.rank1 x (d.ofCusp _ ho.1) (par_rank px)
      exact ⟨c, isCuspidalConstituent_of_iso_left d l ho hc⟩
    · rintro ⟨c, ho⟩
      obtain ⟨χ, uχ, pχ⟩ := r0.up 1 (TransferCuspidality.sing c) ho.1 (l.rankS c)
      obtain ⟨ψ, hS, hM⟩ := (g.2.2.2.1 _ χ (TransferCuspidality.sing c) uχ pχ).2 ho
      exact ⟨χ, ψ, hS, hM⟩
  · intro n n' π π' x x' u u' p p'
    have hE : ∀ ψ, TenOf rec π π' ψ → Eig ψ (TransferCuspidality.tensorSatake x x') := by
      rintro ψ ⟨φ, φ', hR, hR', hT⟩
      exact r1.eigT _ _ φ φ' ψ x x' hT (r1.eigR _ π φ x u hR p) (r1.eigR _ π' φ' x' u' hR' p')
    refine ⟨?_, fun hc => ?_⟩
    · rintro ⟨ψ, hT, hM⟩
      have R := r3 _ ψ _ (unitarySum_of_member hM) (hE ψ hT)
      exact ⟨R.1, (R.2.2.1 _ π x u p).1 hM⟩
    · have g := gen d r0 r1 r3 (fun ψ => TenOf rec π π' ψ) (TransferCuspidality.tensorSatake x x') hE (r2.tensorEigenvalueCondition n n' π π' u u' hc)
        (l.rank_tensorSatake _ _ _ _ (par_rank p) (par_rank p'))
      exact ⟨g.2.1, g.2.2.1, g.2.2.2.1 _ π x u p⟩
  · intro K _ _ _ hK n π x u p
    have r0K : SatakeFamilyBasicsOver K := h0 K
    have r1K : ParameterFamilyComparisonOver rec K := h1 a ε rec hL K
    have r3K : R3 rec K := h3 a ε rec hL K
    have dK := kit.dec K
    obtain ⟨hex, hE⟩ := r2.res K hK n π x u p
    have g := gen dK r0K r1K r3K (fun ψ => ResOf rec π ψ) (TransferCuspidality.bc K x) hE hex ((kit.l1 F K).rank_baseChangeSatake _ _ (par_rank p))
    refine ⟨g.1, g.2.1, g.2.2.1, ?_, ?_⟩
    · rintro ⟨ψ, o, hR, ho1, hM⟩
      obtain ⟨D', y, u', hV, py, ho⟩ := g.2.2.2.2 _ o ⟨ψ, hR, hM⟩
      have hone : IsOne D' := ⟨rfl, hV ▸ ho1.2⟩
      exact isCuspidalConstituent_of_iso_left dK (kit.l0 K) ho ((r0K.one _ D' y u' py).1 hone)
    · intro ho
      have hr : TransferCuspidality.Rank (TransferCuspidality.triv : TransferCuspidality.Fam K) 1 := Filter.Eventually.of_forall fun v => by simp [TransferCuspidality.triv]
      obtain ⟨o, uo, po⟩ := r0K.up 1 TransferCuspidality.triv ho.1 hr
      obtain ⟨ψ, hR, hM⟩ := (g.2.2.2.1 _ o TransferCuspidality.triv uo po).2 ho
      exact ⟨ψ, o, hR, (r0K.one _ o TransferCuspidality.triv uo po).2 ((kit.l0 K).refl _), hM⟩
  · intro K _ _ _ hK n π x u p
    obtain ⟨hex, hE⟩ := r2.ind K hK n π x u p
    have hr : TransferCuspidality.Rank (TransferCuspidality.automorphicInductionSatake F x) (n * Module.finrank F K) := (kit.l1 F K).rank_induction _ _ (par_rank ((h0 K).uniq _ π x x u p |>.2 ((kit.l0 K).refl _)))
    have g := gen d r0 r1 r3 (fun ψ => IndOf rec π ψ) (TransferCuspidality.automorphicInductionSatake F x) (hE _) hex hr
    refine ⟨g.1, ?_, g.2.2.1⟩
    intro l' P y uP pP
    constructor
    · rintro ⟨ψ, hI, _, hR⟩
      exact (r1.eigU _ ψ _ _ (r1.eigR _ P ψ y uP hR pP)).1 (hE _ ψ hI)
    · intro hi
      have e : l' = n * Module.finrank F K := d.rankU y _ _ (par_rank pP) (l.rankI _ _ _ (l.symm _ _ hi) hr)
      subst e
      exact (g.2.1 P y uP pP).2 hi
end CuspidalityCriteria₃.R
end
end
section
open NumberField
open Filter
open _root_.RamanujanSelberg
open scoped Classical
noncomputable section
namespace CuspidalityCriteria₃.R.RepPolyhedralTypes
variable {F : Type} [Field F] [NumberField F]
variable {rec : LocalCorrespondence.Rec}
theorem sym_self (hk : CuspidalityInputs) (h0 : SatakeFamilyBasicsOver F) (hw : TwistCriterion) (r4 : LiftCuspidalityComparison rec F) {π : AutomorphicRepresentation.Rep F 2} {α β : Pl F → ℂ} (k : ℕ) (hπ : IsUnitaryCuspidal π)
    (hp : Par π (two α β)) {P : AutomorphicRepresentation.Rep F (k + 1)} (hP : IsSym rec k π P) : SelfTwist P ↔ SelfTw (sym α β k) := by
  have hU : IsUnitaryCuspidal P := by
    obtain ⟨ψ, -, h⟩ := hP
    exact h.1
  obtain ⟨p, pp, -, -⟩ := h0.ex _ P hU
  have e : TransferCuspidality.Iso p (sym α β k) := ((r4.sym π α β k hπ hp).1 P p hU pp).1 hP
  exact self_iff hk h0 hw P _ hU ((h0.uniq _ P p _ hU pp).2 e)
theorem ico_d (hk : CuspidalityInputs) (h0 : SatakeFamilyBasicsOver F) (hw : TwistCriterion) (r4 : LiftCuspidalityComparison rec F) {π : AutomorphicRepresentation.Rep F 2} {α β : Pl F → ℂ} (hπ : IsUnitaryCuspidal π)
    (hp : Par π (two α β))
    (h : ∃ (π' : AutomorphicRepresentation.Rep F 2) (A : AutomorphicRepresentation.Rep F 3) (T P : AutomorphicRepresentation.Rep F 6) (χ : AutomorphicRepresentation.Rep F 1), IsUnitaryCuspidal π' ∧ IsSym rec 2 π' A ∧ IsCuspidalTensorProduct rec A π T ∧
      IsSym rec 5 π P ∧ Twist T χ P) :
    ∃ D, TransferCuspidality.IsCuspidalFamily D ∧ Rank D 3 ∧ TransferCuspidality.Iso (sym α β 5) (tensorSatake D (two α β)) := by
  obtain ⟨π', A, T, P, χ, h', hA, hT, hP, ht⟩ := h
  have l0 := hk.l0 F
  have uA : IsUnitaryCuspidal A := by
    obtain ⟨ψ, -, h⟩ := hA
    exact h.1
  have uT : IsUnitaryCuspidal T := by
    obtain ⟨ψ, -, h⟩ := hT
    exact h.1
  have uP : IsUnitaryCuspidal P := by
    obtain ⟨ψ, -, h⟩ := hP
    exact h.1
  obtain ⟨pA, ppA, cA, rA⟩ := h0.ex _ A uA
  obtain ⟨pT, ppT, -, -⟩ := h0.ex _ T uT
  obtain ⟨pP, ppP, -, -⟩ := h0.ex _ P uP
  obtain ⟨c, hc, pc⟩ := chi_par hk h0 χ ht.1
  have e1 : TransferCuspidality.Iso pP (tw c pT) := ((hw F) 6 T P χ pT pP c uT uP ht.1 ppT ppP pc).1 ht
  have e2 : TransferCuspidality.Iso pP (sym α β 5) := ((r4.sym π α β 5 hπ hp).1 P pP uP ppP).1 hP
  have e3 : TransferCuspidality.Iso pT (tensorSatake pA (two α β)) :=
    (((r4.tensorCuspidalityCondition 3 2 A π pA _ uA hπ ppA hp).2 (Or.inl (by norm_num))).1 T pT uT ppT).1 hT
  refine ⟨tw c pA, ((hk.ops F).2.2 pA cA).2.2.1 c hc, ?_, ?_⟩
  · have := l0.rank_tensorSatake (sing c) pA 1 3 (l0.rankS c) rA
    rw [← l0.twE] at this
    simpa using this
  · rw [tensorSatake_twist_left l0]
    exact l0.trans _ _ _ (l0.symm _ _ e2) (l0.trans _ _ _ e1 (l0.twI _ _ _ e3))
theorem ico_e (hk : CuspidalityInputs) (h0 : SatakeFamilyBasicsOver F) (hw : TwistCriterion) (r4 : LiftCuspidalityComparison rec F) {π : AutomorphicRepresentation.Rep F 2} {α β : Pl F → ℂ} (hπ : IsUnitaryCuspidal π)
    (hp : Par π (two α β)) (ho : IsUnitaryHeckeCharacter₂ (α * β)) (c5 : TransferCuspidality.IsCuspidalFamily (sym α β 5)) {b : TransferCuspidality.Fam F} (hb : TransferCuspidality.IsCuspidalFamily b)
    (hbc : ∀ v, (b v).card = 2 ∧ (b v).prod = α v * β v) (had : TransferCuspidality.IsCuspidalFamily (ad b))
    (he : TransferCuspidality.Iso (sym α β 5) (tw ((α * β) ^ 2) (tensorSatake (ad b) (two α β)))) :
    ∃ (π' : AutomorphicRepresentation.Rep F 2) (A : AutomorphicRepresentation.Rep F 3) (T P : AutomorphicRepresentation.Rep F 6) (χ : AutomorphicRepresentation.Rep F 1), IsUnitaryCuspidal π' ∧ IsSym rec 2 π' A ∧ IsCuspidalTensorProduct rec A π T ∧
      IsSym rec 5 π P ∧ Twist T χ P := by
  have l0 := hk.l0 F
  have dc := hk.dec F
  have rb : Rank b 2 := Eventually.of_forall fun v => (hbc v).1
  obtain ⟨π', h', p0⟩ := h0.up 2 b hb rb
  obtain ⟨α', β', e'⟩ := (hk.l3 F).two b rb
  have p' : Par π' (two α' β') := (h0.uniq 2 π' b _ h' p0).2 e'
  have cu' : TransferCuspidality.IsCuspidalFamily (two α' β') := dc.isoC _ _ e' hb
  have nz' : ∀ᶠ v in cofinite, 0 ∉ two α' β' v := by
    filter_upwards [dc.nz _ (dc.ofCusp _ cu')] with v hv using hv.1
  have a1 : TransferCuspidality.Iso (ad (two α' β')) (tw (α' * β')⁻¹ (sym α' β' 2)) := ((hk.l3 F).adj α' β' nz').1
  have a2 : TransferCuspidality.Iso (ad b) (tw (α' * β')⁻¹ (sym α' β' 2)) := l0.trans _ _ _ (l0.adI _ _ e') a1
  have hone : ∀ᶠ v in cofinite, ((α * β) * (α' * β')⁻¹) v = 1 := by
    filter_upwards [e', nz'] with v hv hz
    have hx : α' v ≠ 0 := fun h => hz (by simp [two, h])
    have hy : β' v ≠ 0 := fun h => hz (by simp [two, h])
    have : α v * β v = α' v * β' v := by
      rw [← (hbc v).2, hv]
      simp [two]
    simp only [Pi.mul_apply, Pi.inv_apply, this]
    field_simp
  have e4 : TransferCuspidality.Iso (sym α' β' 2) (tw (α * β) (ad b)) := by
    have := l0.twI (α * β) _ _ a2
    rw [tw_mul] at this
    exact l0.symm _ _ (l0.trans _ _ _ this (tw_one hone _))
  have cs : TransferCuspidality.IsCuspidalFamily (sym α' β' 2) := dc.isoC _ _ (l0.symm _ _ e4) (((hk.ops F).2.2 _ had).2.2.1 _ ho)
  obtain ⟨A, uA, pA⟩ := h0.up (2 + 1) _ cs ((hk.l3 F).rank α' β' 2)
  have hA : IsSym rec 2 π' A := ((r4.sym π' α' β' 2 h' p').1 A _ uA pA).2 (l0.refl _)
  have e5 : TransferCuspidality.Iso (sym α β 5) (tw (α * β) (tensorSatake (sym α' β' 2) (two α β))) := by
    have e6 := l0.twI (α * β) _ _ (l0.tensorIso₂ _ _ _ _ e4 (l0.refl (two α β)))
    rw [tensorSatake_twist_left l0, tw_mul, ← pow_two] at e6
    exact l0.trans _ _ _ he (l0.symm _ _ e6)
  have hoi : IsUnitaryHeckeCharacter₂ (α * β)⁻¹ := (dc.chr _ ho).2.1
  have hoz : ∀ᶠ v in cofinite, (α * β) v ≠ 0 := by
    have hz := dc.nz _ (dc.ofCusp _ ho)
    filter_upwards [hz] with v hv
    intro h
    exact hv.1 (by simp [h])
  have cx : TransferCuspidality.IsCuspidalFamily (tensorSatake (sym α' β' 2) (two α β)) := by
    have e7 := l0.twI (α * β)⁻¹ _ _ e5
    rw [tw_mul] at e7
    have e8 := l0.trans _ _ _ e7 (tw_one (by
      filter_upwards [hoz] with v hv
      rw [Pi.mul_apply, Pi.inv_apply]
      exact inv_mul_cancel₀ hv) _)
    exact dc.isoC _ _ e8 (((hk.ops F).2.2 _ c5).2.2.1 _ hoi)
  have rx : Rank (tensorSatake (sym α' β' 2) (two α β)) 6 := by
    have r2 : Rank (two α β) 2 := Eventually.of_forall fun v => by simp [two]
    exact l0.rank_tensorSatake _ _ 3 2 ((hk.l3 F).rank α' β' 2) r2
  obtain ⟨T, uT, pT⟩ := h0.up 6 _ cx rx
  have hT : IsCuspidalTensorProduct rec A π T := (((r4.tensorCuspidalityCondition 3 2 A π _ _ uA hπ pA hp).2 (Or.inl (by norm_num))).1 T _ uT pT).2 (l0.refl _)
  obtain ⟨P, uP, pP⟩ := h0.up (5 + 1) _ c5 ((hk.l3 F).rank α β 5)
  have hP : IsSym rec 5 π P := ((r4.sym π α β 5 hπ hp).1 P _ uP pP).2 (l0.refl _)
  obtain ⟨χ, uχ, pχ⟩ := h0.up 1 (sing (α * β)) ho (l0.rankS _)
  exact ⟨π', A, T, P, χ, h', hA, hT, hP, ((hw F) 6 T P χ _ _ _ uT uP uχ pT pP pχ).2 e5⟩
theorem types (hk : CuspidalityInputs) (h0 : SatakeFamilyBasicsOver F) (hw : TwistCriterion) (r4 : LiftCuspidalityComparison rec F) (hi : NonDihedralTetrahedralOctahedralCase) (hc : CuspidalityCriteria₃.SymCrit) (hd : CuspidalityCriteria₃.SymDec)
    (adm : SO.Admissible F) (π : AutomorphicRepresentation.Rep F 2) (α β : Pl F → ℂ) (hπ : IsUnitaryCuspidal π) (hp : Par π (two α β)) :
    (IsTetrahedralType rec π ↔ IsTetrahedral α β) ∧ (IsOctahedralType rec π ↔ IsOctahedral α β) ∧ (IsQuasiIcosahedralType rec π ↔ IsQuasiIcosahedral α β) := by
  have l0 := hk.l0 F
  have dc := hk.dec F
  obtain ⟨f, -, hs⟩ := h0.form 2 π hπ
  have hf : TransferCuspidality.Par f (two α β) := hp.mono fun v h => hs v _ h
  have hcu : TransferCuspidality.IsCuspidalFamily (two α β) := ⟨f, hf⟩
  have crit := fun k => ((hc F adm f α β hf).1 k).2.1
  have sD : SelfTwist π ↔ IsDihedral₂ α β := self_iff hk h0 hw π _ hπ hp
  have ho : IsUnitaryHeckeCharacter₂ (α * β) := by
    have := ((hk.ops F).2.2 _ hcu).2.1
    have e : (fun v => (two α β v).prod) = α * β := by
      funext v
      simp [two]
    rwa [e] at this
  have nz : ∀ᶠ v in cofinite, 0 ∉ two α β v := by
    filter_upwards [dc.nz _ (dc.ofCusp _ hcu)] with v hv using hv.1
  have hoz : ∀ᶠ v in cofinite, (α * β)⁻¹ v ≠ 0 := by
    filter_upwards [nz] with v hv
    have hx : α v ≠ 0 := fun h => hv (by simp [two, h])
    have hy : β v ≠ 0 := fun h => hv (by simp [two, h])
    simp [hx, hy]
  have sad : SelfTw (ad (two α β)) ↔ SelfTw (sym α β 2) := selfTw_iff l0 hoz ((hk.l3 F).adj α β nz).1
  have ex : ∀ k, TransferCuspidality.IsCuspidalFamily (sym α β k) → ∃ P, IsSym rec k π P := fun k h => (r4.sym π α β k hπ hp).2.1.2 h
  have c2 : ¬ IsDihedral₂ α β → TransferCuspidality.IsCuspidalFamily (sym α β 2) := fun nd =>
    (crit 2).2 ⟨fun h => absurd h nd, fun _ => by norm_num, fun _ => by norm_num, fun _ => by norm_num⟩
  have hTet : IsTetrahedralType rec π ↔ IsTetrahedral α β := by
    constructor
    · rintro ⟨n1, P, hP, h2⟩
      exact ⟨fun h => n1 (sD.2 h), sad.2 ((sym_self hk h0 hw r4 2 hπ hp hP).1 h2)⟩
    · rintro ⟨n1, h2⟩
      obtain ⟨P, hP⟩ := ex 2 (c2 n1)
      exact ⟨fun h => n1 (sD.1 h), P, hP, (sym_self hk h0 hw r4 2 hπ hp hP).2 (sad.1 h2)⟩
  have c3 : ¬ IsDihedral₂ α β → ¬ IsTetrahedral α β → TransferCuspidality.IsCuspidalFamily (sym α β 3) := fun nd nt =>
    (crit 3).2 ⟨fun h => absurd h nd, fun h => absurd h nt, fun _ => by norm_num, fun _ => by norm_num⟩
  have hOct : IsOctahedralType rec π ↔ IsOctahedral α β := by
    constructor
    · rintro ⟨n1, n2, P, hP, h2⟩
      exact ⟨fun h => n1 (sD.2 h), fun h => n2 (hTet.2 h), (sym_self hk h0 hw r4 3 hπ hp hP).1 h2⟩
    · rintro ⟨n1, n2, h2⟩
      obtain ⟨P, hP⟩ := ex 3 (c3 n1 n2)
      exact ⟨fun h => n1 (sD.1 h), fun h => n2 (hTet.1 h), P, hP, (sym_self hk h0 hw r4 3 hπ hp hP).2 h2⟩
  refine ⟨hTet, hOct, ?_⟩
  constructor
  · rintro ⟨n1, n2, n3, h⟩
    have m1 : ¬ IsDihedral₂ α β := fun h => n1 (sD.2 h)
    have m2 : ¬ IsTetrahedral α β := fun h => n2 (hTet.2 h)
    have m3 : ¬ IsOctahedral α β := fun h => n3 (hOct.2 h)
    exact hi F adm f α β hf m1 m2 m3 (ico_d hk h0 hw r4 hπ hp h)
  · intro h
    have h' := h
    obtain ⟨n1, n2, n3, -⟩ := h'
    obtain ⟨b, hb, hbc, had, -, he, -⟩ := (hd F adm f α β hf).2.2 h
    have c5 : TransferCuspidality.IsCuspidalFamily (sym α β 5) := (crit 5).2 ⟨fun h => absurd h n1, fun h => absurd h n2, fun h => absurd h n3, fun _ => by norm_num⟩
    exact ⟨fun h => n1 (sD.1 h), fun h => n2 (hTet.1 h), fun h => n3 (hOct.1 h), ico_e hk h0 hw r4 hπ hp ho c5 hb hbc had he⟩
end CuspidalityCriteria₃.R.RepPolyhedralTypes
namespace CuspidalityCriteria₃.R
open _root_.TransferCuspidality.R.RepPolyhedralTypes hiding types ico_e ico_d sym_self
open _root_.AdmissibleClasses.P.CuspidalityCriteria₃.R.RepPolyhedralTypes
theorem nonDihedralTetrahedralOctahedralCase_holds : TransferCuspidality.CuspidalityInputs → CuspidalityCriteria₃.AdmissibleTransfers₂ → TransferCuspidality.MOD → TransferCuspidality.BasedRingDictionaryHolds → TransferCuspidality.Core → CuspidalityCriteria₃.SymM → NonDihedralTetrahedralOctahedralCase := by
  intro hk htr hm hd hcore hsm F _ _ adm f α β hf nD nT nO hD
  obtain ⟨Dd, hDc, hDr, hDi⟩ := hD
  have tr : TransfersOverField F := htr.1 F adm
  obtain ⟨R, _, ⟨M⟩⟩ := hm F tr
  have D : BasedRingDictionary M := hd F tr R M
  have hcu : TransferCuspidality.IsCuspidalFamily (two α β) := ⟨f, hf⟩
  obtain ⟨hchr, hta, tow⟩ := D.tow α β hcu
  have hts : ∀ k, IsTemperedAutomorphic (sym α β k) := fun k => (hk.tena F tr).2.2.2.2.2 α β k hcu
  have core := hcore R M.B _ _ _ tow
  beta_reduce at core
  obtain ⟨m, h1, -, -, -, -, -, h7, -⟩ := core
  obtain ⟨m', g1, -, g3, gD, gT, gO, gI, -⟩ := hsm F adm f α β hf
  have hmm : ∀ k : ℕ, (k : ℕ∞) < m ↔ (k : ℕ∞) < m' := fun k => by
    rw [← h1, D.cusp _ (hts k), g1]
  have n2 : m' ≠ 2 := fun h => nD (gD.2 h)
  have n3 : m' ≠ 3 := fun h => nT (gT.2 h)
  have n4 : m' ≠ 4 := fun h => nO (gO.2 h)
  have l4 : (4 : ℕ∞) < m' := by
    rcases g3 with h | h | h | h | h
    · exact absurd h n2
    · exact absurd h n3
    · exact absurd h n4
    · rw [h]; norm_num
    · rw [h]; exact_mod_cast ENat.natCast_lt_top 4
  have l4' : (4 : ℕ∞) < m := by exact_mod_cast (hmm 4).2 (by exact_mod_cast l4)
  have hDt : IsTemperedAutomorphic Dd := ⟨(hk.dec F).ofCusp _ hDc, (hk.tena F tr).2.2.2.2.1 Dd 3 hDc hDr (by norm_num)⟩
  have hten := ((hk.tena F tr).2.1 _ _ hDt hta).1
  have m6 : m = 6 := (h7 l4').1 ⟨M.g Dd, D.pos _ hDt, by
    rw [(M.inj _ _ (hts 5) hten).2 hDi, M.mul _ _ hDt hta, mul_comm]⟩
  refine gI.2 ?_
  rcases g3 with h | h | h | h | h
  · exact absurd h n2
  · exact absurd h n3
  · exact absurd h n4
  · exact h
  · have := (hmm 6).2 (by rw [h]; exact ENat.natCast_lt_top 6)
    rw [m6] at this
    exact absurd this (by norm_num)
theorem typ : TransferCuspidality.CuspidalityInputs → SatakeFamilyBasics → TwistCriterion → AllLiftCuspidalityComparison → NonDihedralTetrahedralOctahedralCase → CuspidalityCriteria₃.SymCrit → CuspidalityCriteria₃.SymDec → SelfTwistTypeComparison₂ := by
  intro hk h0 hw h4 hi hc hd a ε rec hL F _ _ adm
  have r0 : SatakeFamilyBasicsOver F := h0 F
  have r4 : LiftCuspidalityComparison rec F := h4 a ε rec hL F adm
  exact ⟨fun n π b hπ hb => self_iff hk r0 hw π b hπ hb, fun π α β hπ hp => types hk r0 hw r4 hi hc hd adm π α β hπ hp⟩
end CuspidalityCriteria₃.R
end
end
section
open NumberField
open Matrix
open Filter
open _root_.RamanujanSelberg
open _root_.AutomorphicRepresentation
open scoped Classical
noncomputable section
namespace CuspidalityCriteria₃.R
open _root_.TransferCuspidality.R.RepPoleCriterion
theorem eSym (K : TransferCuspidality.CuspidalityInputs) (R0 : SatakeFamilyBasics) (R4 : AllLiftCuspidalityComparison) (T : SelfTwistTypeComparison₂) (SC : CuspidalityCriteria₃.SymCrit) (CH : CuspidalityCriteria₃.SymChr) : SymmetricPowerCriterionForAll₂ := by
  intro a0 ε rec hL F _ _ adm π u
  obtain ⟨a, pa, ca, ra⟩ := (R0 F).ex 2 π u
  obtain ⟨α, β, e⟩ := (K.l3 F).two a ra
  have pt : Par π (TransferCuspidality.two α β) := by
    filter_upwards [pa, e] with v x y
    rw [← y]; exact x
  obtain ⟨f, pf⟩ : TransferCuspidality.IsCuspidalFamily (TransferCuspidality.two α β) := (K.dec F).isoC _ _ e ca
  obtain ⟨S1, S2, S3, -, -⟩ := SC F adm f α β pf
  obtain ⟨C1, C2, C3, C4⟩ := CH F adm f α β pf
  have D := R4 a0 ε rec hL F adm
  obtain ⟨T1, T2⟩ := T a0 ε rec hL F adm
  have st : SelfTwist π ↔ TransferCuspidality.IsDihedral₂ α β := T1 2 π _ u pt
  obtain ⟨tt, tq, ti⟩ := T2 π α β u pt
  have ex : ∀ k, (∃ P, IsSym rec k π P) ↔ TransferCuspidality.IsCuspidalFamily (TransferCuspidality.sym α β k) := fun k => (D.sym π α β k u pt).2.1
  have hc : ∀ k, HasChar rec π k ↔ TransferCuspidality.HasChr α β k := fun k => (D.sym π α β k u pt).2.2
  have hs : {j | 0 < j ∧ HasChar rec π j} = {j | 0 < j ∧ TransferCuspidality.HasChr α β j} :=
    Set.ext fun j => and_congr_right fun _ => hc j
  have S1b := fun k => (S1 k).2.1
  have all : (∀ k, ∃ P, IsSym rec k π P) ↔ ∀ k, TransferCuspidality.IsCuspidalFamily (TransferCuspidality.sym α β k) := forall_congr' ex
  have all2 : (∀ k, TransferCuspidality.IsCuspidalFamily (TransferCuspidality.sym α β k)) ↔
      ¬ TransferCuspidality.IsDihedral₂ α β ∧ ¬ TransferCuspidality.IsTetrahedral α β ∧ ¬ TransferCuspidality.IsOctahedral α β ∧ ¬ TransferCuspidality.IsQuasiIcosahedral α β := by
    constructor
    · intro h
      obtain ⟨a1, a2, a3, a4⟩ := (S1b 6).1 (h 6)
      exact ⟨fun d => by have := a1 d; omega, fun d => by have := a2 d; omega,
        fun d => by have := a3 d; omega, fun d => by have := a4 d; omega⟩
    · rintro ⟨a1, a2, a3, a4⟩ k
      exact (S1b k).2 ⟨fun d => absurd d a1, fun d => absurd d a2, fun d => absurd d a3, fun d => absurd d a4⟩
  refine ⟨fun k => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ex k, S1b k, st, tt, tq, ti]
  · rw [all, all2, st, tt, tq, ti]
  · rw [all, ex 6]; exact S2
  · rw [all, S3]; simp only [hc]
  · intro h; rw [hs]; exact C1 (st.1 h)
  · intro h; rw [hs]; exact C2 (tt.1 h)
  · intro h; rw [hs]; exact C3 (tq.1 h)
  · intro h; rw [hs]; exact C4 (ti.1 h)
end CuspidalityCriteria₃.R
end
end
section
open NumberField
open Matrix
open Filter
open _root_.RamanujanSelberg
open _root_.AutomorphicRepresentation
open scoped Classical
noncomputable section
namespace CuspidalityCriteria₃.R.RepTensorSelfTwistCriteria
variable {F : Type} [Field F] [NumberField F] {n n' : ℕ}
variable {rec : LocalCorrespondence.Rec}
theorem fixCrit (k : TransferCuspidality.CuspidalityInputs) (hT : TransferCuspidality.TransfersOverField F) (h0 : SatakeFamilyBasicsOver F) (h4 : LiftCuspidalityComparison rec F) {π : AutomorphicRepresentation.Rep F n} {π' : AutomorphicRepresentation.Rep F n'}
    {a a' : TransferCuspidality.Fam F} (hu : IsUnitaryCuspidal π) (hu' : IsUnitaryCuspidal π') (pa : Par π a) (pa' : Par π' a') (ta' : TransferCuspidality.IsTemperedFamily₂ a') :
    (∀ d, TransferCuspidality.IsCuspidalConstituent d (TransferCuspidality.ad a') → ¬ TransferCuspidality.IsCuspidalConstituent a (TransferCuspidality.tensorSatake a d)) ↔
      ¬ ∃ (l : ℕ) (D : AutomorphicRepresentation.Rep F l), IsUnitaryCuspidal D ∧ ¬ IsOne D ∧ Fixes rec D π ∧ Fixes rec D π' := by
  have P := k.pr F
  have Dc := k.dec F
  have tn := k.tena F hT
  have ca' := (cr k h0 hu' pa').1
  obtain ⟨aA, tA, i0⟩ := adjoint_automorphic_tempered k hT ca' ta'
  constructor
  · rintro h ⟨l, D, uD, nD, f1, f2⟩
    obtain ⟨d, pd, cd, _⟩ := h0.ex l D uD
    have nd : ¬ TransferCuspidality.Iso d TransferCuspidality.triv := fun i => nD ((h0.one l D d uD pd).2 i)
    have o1 := ((h4.tensorCuspidalityCondition n l π D a d hu uD pa pd).1 f1).2
    have o2 := (h4.tensorCuspidalityCondition n' l π' D a' d hu' uD pa' pd).1 f2
    exact h d ((occurs_tensor_iff_occurs_adjoint k hT ca' ta' cd nd o2.1).1 o2.2) o1
  · intro h d od o1
    have cd := od.1
    have td : TransferCuspidality.IsTemperedFamily₂ d := tn.2.2.1 d _ od tA
    obtain ⟨l, _, rd⟩ := Dc.rankC d cd
    obtain ⟨D, uD, pd⟩ := h0.up l d cd rd
    have tD : D.RepTemperedAlmostEverywhere := (h0.temp l D d uD pd).2 td
    have nd : ¬ TransferCuspidality.Iso d TransferCuspidality.triv := by
      intro i
      have := (P.occ d _ cd aA).1 od
      rw [P.iso d _ TransferCuspidality.triv _ i ((k.l0 F).refl _), i0] at this
      exact lt_irrefl _ this
    have A' : TransferCuspidality.Aut (TransferCuspidality.tensorSatake a' d) := tn.1 a' d (Dc.ofCusp _ ca') ⟨Dc.ofCusp _ cd, td⟩
    refine h ⟨l, D, uD, fun e => nd ((h0.one l D d uD pd).1 e), ?_, ?_⟩
    · exact (((h4.tensorCuspidalityCondition n l π D a d hu uD pa pd).2 (Or.inr (Or.inr (Or.inr tD)))).2.2).2 o1
    · refine (((h4.tensorCuspidalityCondition n' l π' D a' d hu' uD pa' pd).2 (Or.inr (Or.inr (Or.inr tD)))).2.2).2 ?_
      exact (occurs_tensor_iff_occurs_adjoint k hT ca' ta' cd nd A').2 od
theorem tc (k : TransferCuspidality.CuspidalityInputs) (hT : TransferCuspidality.TransfersOverField F) (h0 : SatakeFamilyBasicsOver F) (h4 : LiftCuspidalityComparison rec F) (hA : SO.Admissible F) (C : CuspidalityCriteria₃.TensorCuspidalityCriterion)
    {π : AutomorphicRepresentation.Rep F n} {π' : AutomorphicRepresentation.Rep F n'} {a a' : TransferCuspidality.Fam F} (hu : IsUnitaryCuspidal π) (hu' : IsUnitaryCuspidal π') (pa : Par π a) (pa' : Par π' a')
    (ta' : TransferCuspidality.IsTemperedFamily₂ a') : (TransferCuspidality.IsCuspidalFamily (TransferCuspidality.tensorSatake a a') ↔ TransferCuspidality.Pole (TransferCuspidality.hom (TransferCuspidality.tensorSatake a a') (TransferCuspidality.tensorSatake a a')) 1) ∧
      (TransferCuspidality.IsCuspidalFamily (TransferCuspidality.tensorSatake a a') ↔ ¬ ∃ (l : ℕ) (D : AutomorphicRepresentation.Rep F l), IsUnitaryCuspidal D ∧ ¬ IsOne D ∧ Fixes rec D π ∧ Fixes rec D π') := by
  obtain ⟨f, _, pf⟩ := exists_form_parameter h0 hu pa
  obtain ⟨f', _, pf'⟩ := exists_form_parameter h0 hu' pa'
  obtain ⟨_, c1, _, c2, _⟩ := C F hA f f' a a' pf pf' (Or.inl (temperedAE_of_tempered_param pf' ta'))
  exact ⟨c1, c2.trans (fixCrit k hT h0 h4 hu hu' pa pa' ta')⟩
theorem part1 (k : TransferCuspidality.CuspidalityInputs) (hT : TransferCuspidality.TransfersOverField F) (h0 : SatakeFamilyBasicsOver F) (h4 : LiftCuspidalityComparison rec F) (hA : SO.Admissible F) (C : CuspidalityCriteria₃.TensorCuspidalityCriterion)
    {π : AutomorphicRepresentation.Rep F n} {π' : AutomorphicRepresentation.Rep F n'} {a a' : TransferCuspidality.Fam F} (hu : IsUnitaryCuspidal π) (hu' : IsUnitaryCuspidal π') (pa : Par π a) (pa' : Par π' a')
    (hc : n ≤ 6 ∨ n' ≤ 6 ∨ π.RepTemperedAlmostEverywhere ∨ π'.RepTemperedAlmostEverywhere) :
    ((∃ P, IsCuspidalTensorProduct rec π π' P) ↔ TransferCuspidality.Pole (TransferCuspidality.hom (TransferCuspidality.tensorSatake a a') (TransferCuspidality.tensorSatake a a')) 1) ∧
    ((∃ P, IsCuspidalTensorProduct rec π π' P) ↔ ¬ ∃ (l : ℕ) (D : AutomorphicRepresentation.Rep F l), IsUnitaryCuspidal D ∧ ¬ IsOne D ∧ Fixes rec D π ∧ Fixes rec D π') := by
  have e := ((h4.tensorCuspidalityCondition n n' π π' a a' hu hu' pa pa').2 hc).2.1
  have tn := k.tena F hT
  obtain ⟨ca, ra⟩ := cr k h0 hu pa
  obtain ⟨ca', ra'⟩ := cr k h0 hu' pa'
  have ht : TransferCuspidality.IsTemperedFamily₂ a ∨ TransferCuspidality.IsTemperedFamily₂ a' := by
    rcases hc with h | h | h | h
    · exact Or.inl (tn.2.2.2.2.1 a n ca ra h)
    · exact Or.inr (tn.2.2.2.2.1 a' n' ca' ra' h)
    · exact Or.inl ((h0.temp n π a hu pa).1 h)
    · exact Or.inr ((h0.temp n' π' a' hu' pa').1 h)
  rcases ht with t | t
  · have := tc k hT h0 h4 hA C hu' hu pa' pa t
    rw [(k.l0 F).comm a' a] at this
    refine ⟨e.trans this.1, e.trans (this.2.trans ?_)⟩
    refine not_congr ⟨?_, ?_⟩ <;> exact fun ⟨l, D, u, o, f1, f2⟩ => ⟨l, D, u, o, f2, f1⟩
  · have := tc k hT h0 h4 hA C hu hu' pa pa' t
    exact ⟨e.trans this.1, e.trans this.2⟩
theorem symPar (h0 : SatakeFamilyBasicsOver F) (h4 : LiftCuspidalityComparison rec F) {π : AutomorphicRepresentation.Rep F 2} {α β : Pl F → ℂ} (hu : IsUnitaryCuspidal π) (pa : Par π (TransferCuspidality.two α β))
    {A : AutomorphicRepresentation.Rep F 3} (h : IsSym rec 2 π A) : IsUnitaryCuspidal A ∧ Par A (TransferCuspidality.sym α β 2) := by
  have uA : IsUnitaryCuspidal A := by
    obtain ⟨ψ, _, hI⟩ := h
    exact hI.1
  obtain ⟨p, pp, _, _⟩ := h0.ex 3 A uA
  exact ⟨uA, (h0.uniq 3 A p _ uA pp).2 (((h4.sym π α β 2 hu pa).1 A p uA pp).1 h)⟩
theorem symIff (k : TransferCuspidality.CuspidalityInputs) (h0 : SatakeFamilyBasicsOver F) (W : TwistCriterion) (h4 : LiftCuspidalityComparison rec F) {π : AutomorphicRepresentation.Rep F 2} {π' : AutomorphicRepresentation.Rep F 3} {α β : Pl F → ℂ}
    {a' : TransferCuspidality.Fam F} (hu : IsUnitaryCuspidal π) (hu' : IsUnitaryCuspidal π') (pa : Par π (TransferCuspidality.two α β)) (pa' : Par π' a') :
    (∃ A χ, IsSym rec 2 π A ∧ Twist A χ π') ↔ ∃ c, TransferCuspidality.IsUnitaryHeckeCharacter₂ c ∧ TransferCuspidality.Iso a' (TransferCuspidality.tw c (TransferCuspidality.ad (TransferCuspidality.two α β))) := by
  have L := k.l0 F
  have D := k.dec F
  have ca := (cr k h0 hu pa).1
  have ca' := (cr k h0 hu' pa').1
  obtain ⟨_, hw, hcu, hnz⟩ := (k.ops F).2.2 _ ca
  have hω : TransferCuspidality.IsUnitaryHeckeCharacter₂ (α * β) := by
    convert hw using 1
    funext v
    simp [TransferCuspidality.two]
  have ad1 := ((k.l3 F).adj α β (hnz.mono fun v h => h.1)).1
  have ad2 : TransferCuspidality.Iso (TransferCuspidality.tw (α * β) (TransferCuspidality.ad (TransferCuspidality.two α β))) (TransferCuspidality.sym α β 2) := by
    have := twBack k ((D.chr _ hω).2.1) ad1
    rwa [inv_inv] at this
  constructor
  · rintro ⟨A, χ, hS, hT⟩
    obtain ⟨uA, pS⟩ := symPar h0 h4 hu pa hS
    obtain ⟨c, hc, pc⟩ := chrDown k h0 hT.1
    have i := (W F 3 A π' χ _ a' c uA hu' hT.1 pS pa' pc).1 hT
    refine ⟨c * (α * β), (D.chr c hc).2.2.1 _ hω, L.trans _ _ _ i ?_⟩
    rw [← twMul k]
    exact L.twI _ _ _ (L.symm _ _ ad2)
  · rintro ⟨c, hc, i⟩
    have he : TransferCuspidality.IsUnitaryHeckeCharacter₂ (c * (α * β)⁻¹) := (D.chr c hc).2.2.1 _ ((D.chr _ hω).2.1)
    have i2 : TransferCuspidality.Iso a' (TransferCuspidality.tw (c * (α * β)⁻¹) (TransferCuspidality.sym α β 2)) := by
      rw [← twMul k]
      exact L.trans _ _ _ i (L.twI _ _ _ ad1)
    have cs : TransferCuspidality.IsCuspidalFamily (TransferCuspidality.sym α β 2) :=
      D.isoC _ _ (twBack k he i2) (((k.ops F).2.2 _ ca').2.2.1 _ ((D.chr _ he).2.1))
    obtain ⟨A, hA⟩ := ((h4.sym π α β 2 hu pa).2.1).2 cs
    obtain ⟨uA, pS⟩ := symPar h0 h4 hu pa hA
    obtain ⟨χ, uχ, pc⟩ := chrUp k h0 he
    exact ⟨A, χ, hA, (W F 3 A π' χ _ a' _ uA hu' uχ pS pa' pc).2 i2⟩
end CuspidalityCriteria₃.R.RepTensorSelfTwistCriteria
namespace CuspidalityCriteria₃.R
theorem eTen : TransferCuspidality.CuspidalityInputs → CuspidalityCriteria₃.AdmissibleTransfers₂ → SatakeFamilyBasics → TwistCriterion → AllLiftCuspidalityComparison → SelfTwistTypeComparison₂ → CuspidalityCriteria₃.TensorCuspidalityCriterion → CuspidalityCriteria₃.RamakrishnanWangTensorCuspCriterion → TensorCriterionAdmissible := by
  intro k tr R0 W R4 Y C T2 x ε rec hL F _ _ hA
  have hT := tr.1 F hA
  have h0 := R0 F
  have h4 := R4 x ε rec hL F hA
  have Y1 := (Y x ε rec hL F hA).1
  refine ⟨fun n n' π π' a a' hu hu' pa pa' hc => RepTensorSelfTwistCriteria.part1 k hT h0 h4 hA C hu hu' pa pa' hc, fun π hu hs => ?_⟩
  obtain ⟨a0, p0, _, r0⟩ := h0.ex 2 π hu
  obtain ⟨α, β, i⟩ := (k.l3 F).two a0 r0
  have pa : Par π (TransferCuspidality.two α β) := (h0.uniq 2 π a0 _ hu p0).2 i
  obtain ⟨f, hf, pf⟩ := RepTensorSelfTwistCriteria.exists_form_parameter h0 hu pa
  have sT : ¬ TransferCuspidality.SelfTw (TransferCuspidality.two α β) := fun h => hs ((Y1 2 π _ hu pa).2 h)
  constructor
  · intro π' hu'
    obtain ⟨a', p', _, _⟩ := h0.ex 2 π' hu'
    obtain ⟨f', hf', pf'⟩ := RepTensorSelfTwistCriteria.exists_form_parameter h0 hu' p'
    have t := ((T2 F hA f f' _ a' pf pf' hf sT).1 hf').1
    have e := ((h4.tensorCuspidalityCondition 2 2 π π' _ a' hu hu' pa p').2 (Or.inl (by norm_num))).2.1
    rw [e, t, RepTensorSelfTwistCriteria.twistIff k h0 W hu hu' pa p']
  · intro π' hu'
    obtain ⟨a', p', _, _⟩ := h0.ex 3 π' hu'
    obtain ⟨f', hf', pf'⟩ := RepTensorSelfTwistCriteria.exists_form_parameter h0 hu' p'
    have t := (T2 F hA f f' _ a' pf pf' hf sT).2 hf'
    have e := ((h4.tensorCuspidalityCondition 2 3 π π' _ a' hu hu' pa p').2 (Or.inl (by norm_num))).2.1
    rw [e, t, RepTensorSelfTwistCriteria.symIff k h0 W h4 hu hu' pa p']
theorem eSelf : TransferCuspidality.CuspidalityInputs → CuspidalityCriteria₃.AdmissiblePrimeCyclicExtension → SatakeFamilyBasics → AllLiftCuspidalityComparison → SelfTwistTypeComparison₂ → CuspidalityCriteria₃.SelfInd → SelfTwistCriterionForAll₂ := by
  intro k M R0 R4 Y S x ε rec hL F _ _ hA n π hu
  have h0 := R0 F
  have h4 := R4 x ε rec hL F hA
  obtain ⟨a, pa, _, _⟩ := h0.ex n π hu
  obtain ⟨f, _, pf⟩ := RepTensorSelfTwistCriteria.exists_form_parameter h0 hu pa
  rw [(Y x ε rec hL F hA).1 n π a hu pa, S F hA f a pf]
  constructor
  · rintro ⟨K, _, _, _, g, hG, hp, b, hb, hs⟩
    have hK : SO.Admissible K := M F K hG hp hA
    have pb : TransferCuspidality.Par g b := hb
    obtain ⟨σ, uσ, pσ⟩ := (R0 K).up g.n b ⟨g, pb⟩ ((k.dec K).rankP g b pb)
    refine ⟨K, _, _, _, g.n, σ, hG, hp, uσ, ?_⟩
    refine ((h4.ind K hK g.n σ b uσ pσ).2.1 n π a hu pa).2 ?_
    filter_upwards [pf, hs] with v h1 h2
    exact (k.ops F).2.1 f v _ _ h1 h2
  · rintro ⟨K, _, _, _, m, σ, hG, hp, uσ, hI⟩
    have hK : SO.Admissible K := M F K hG hp hA
    obtain ⟨b, pb, _, _⟩ := (R0 K).ex m σ uσ
    obtain ⟨g, _, pg⟩ := RepTensorSelfTwistCriteria.exists_form_parameter (R0 K) uσ pb
    have i := ((h4.ind K hK m σ b uσ pb).2.1 n π a hu pa).1 hI
    refine ⟨K, _, _, _, g, hG, hp, b, pg, ?_⟩
    filter_upwards [pf, i] with v h1 h2
    rw [h2] at h1
    exact h1
end CuspidalityCriteria₃.R
end
end
section
open NumberField
open Matrix
open Filter
open _root_.RamanujanSelberg
open _root_.AutomorphicRepresentation
open scoped Classical
noncomputable section
namespace CuspidalityCriteria₃.R.RepBaseChangeInductionCriteria
variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
theorem baseChange_exists_fixing_cusp_iff {rec : LocalCorrespondence.Rec} (kit : TransferCuspidality.CuspidalityInputs) (adj : TransferCuspidality.AdjunctionInExtensions) (r0 : SatakeFamilyBasicsOver F) (r4 : LiftCuspidalityComparison rec F) (hK : SO.Admissible K)
    (az : TransferCuspidality.Aut (TransferCuspidality.zeta F K)) {n : ℕ} {π : AutomorphicRepresentation.Rep F n} {a : TransferCuspidality.Fam F} (u : IsUnitaryCuspidal π) (p : Par π a) :
    (∀ d, TransferCuspidality.IsCuspidalConstituent d (TransferCuspidality.zeta F K) → ¬ TransferCuspidality.Iso d (fun _ => {1}) → ¬ TransferCuspidality.IsCuspidalConstituent a (TransferCuspidality.tensorSatake a d)) ↔
      ¬ ∃ (l : ℕ) (D : AutomorphicRepresentation.Rep F l) (ψ : AutomorphicRepresentation.Fam K l) (o : AutomorphicRepresentation.Rep K 1), IsUnitaryCuspidal D ∧ ¬ IsOne D ∧ Fixes rec D π ∧
        ResOf rec D ψ ∧ IsOne o ∧ Member rec o ψ := by
  constructor
  · rintro h ⟨l, D, ψ, o, uD, nD, fx, rs, oo, mm⟩
    obtain ⟨d, pd, cd, _⟩ := r0.ex l D uD
    have res := r4.res K hK l D d uD pd
    have oz := (constituent_zeta_iff_triv_constituent_baseChange kit adj cd az res.1).2 (res.2.2.2.1 ⟨ψ, o, rs, oo, mm⟩)
    exact h d oz (fun e => nD ((r0.one l D d uD pd).2 e)) ((r4.tensorCuspidalityCondition n l π D a d u uD p pd).1 fx).2
  · intro h d oz nd oa
    obtain ⟨l, _, kd⟩ := (kit.dec F).rankC d oz.1
    obtain ⟨D, uD, pd⟩ := r0.up l d oz.1 kd
    have res := r4.res K hK l D d uD pd
    obtain ⟨ψ, o, rs, oo, mm⟩ := res.2.2.2.2 ((constituent_zeta_iff_triv_constituent_baseChange kit adj oz.1 az res.1).1 oz)
    have tD : D.RepTemperedAlmostEverywhere := (r0.temp l D d uD pd).2 (tempered_of_occ_zeta kit oz)
    have fx := (((r4.tensorCuspidalityCondition n l π D a d u uD p pd).2 (Or.inr (Or.inr (Or.inr tD)))).2.2).2 oa
    exact h ⟨l, D, ψ, o, uD, fun e => nd ((r0.one l D d uD pd).1 e), fx, rs, oo, mm⟩
theorem baseChange_abelian_iff_not_exists_selfTwist {rec : LocalCorrespondence.Rec} (kit : TransferCuspidality.CuspidalityInputs) (r0 : SatakeFamilyBasicsOver F) (r0K : SatakeFamilyBasicsOver K) (tw : TwistCriterion) (r4 : LiftCuspidalityComparison rec F) (hK : SO.Admissible K)
    {n : ℕ} {π : AutomorphicRepresentation.Rep F n} {a : TransferCuspidality.Fam F} (u : IsUnitaryCuspidal π) (p : Par π a) :
    (¬ ∃ c, TransferCuspidality.IsNontrivialHeckeCharacter c ∧ TransferCuspidality.Iso (TransferCuspidality.bc K fun v => {c v}) (fun _ => {1}) ∧ TransferCuspidality.Iso (TransferCuspidality.tw c a) a) ↔
      ¬ ∃ (χ : AutomorphicRepresentation.Rep F 1) (o : AutomorphicRepresentation.Rep K 1), ¬ IsOne χ ∧ Twist π χ π ∧ IsCuspidalBaseChange₂ rec χ o ∧ IsOne o := by
  constructor
  · rintro h ⟨χ, o, nχ, t, b, oo⟩
    have uχ : IsUnitaryCuspidal χ := t.1
    obtain ⟨c0, p0, cc0, k0⟩ := r0.ex 1 χ uχ
    obtain ⟨c, hc, e⟩ := (kit.dec F).rank1 c0 ((kit.dec F).ofCusp _ cc0) k0
    have pc : Par χ (TransferCuspidality.sing c) := (r0.uniq 1 χ c0 _ uχ p0).2 e
    have nt : TransferCuspidality.IsNontrivialHeckeCharacter c := ⟨hc, fun h1 => nχ ((r0.one 1 χ _ uχ pc).2 (h1.mono fun v e => by simp [TransferCuspidality.sing, TransferCuspidality.triv, e]))⟩
    have i1 : TransferCuspidality.Iso a (TransferCuspidality.tw c a) := (tw F n π π χ a a c u u uχ p p pc).1 t
    obtain ⟨ψ, _, uo, _⟩ := id b
    obtain ⟨po, ppo, _, _⟩ := r0K.ex 1 o uo
    have res := r4.res K hK 1 χ (TransferCuspidality.sing c) uχ pc
    have e1 := (res.2.1 o po uo ppo).1 b
    have e2 := (r0K.one 1 o po uo ppo).1 oo
    exact h ⟨c, nt, (kit.l0 K).trans _ _ _ ((kit.l0 K).symm _ _ e1) e2, (kit.l0 F).symm _ _ i1⟩
  · rintro h ⟨c, hc, eb, et⟩
    obtain ⟨χ, uχ, pc⟩ := r0.up 1 (TransferCuspidality.sing c) hc.1 ((kit.l0 F).rankS c)
    obtain ⟨o, uo, po⟩ := r0K.up 1 TransferCuspidality.triv (cusp_triv kit) (rank_triv kit)
    have res := r4.res K hK 1 χ (TransferCuspidality.sing c) uχ pc
    refine h ⟨χ, o, fun e => hc.2 ?_, (tw F n π π χ a a c u u uχ p p pc).2 ((kit.l0 F).symm _ _ et),
      (res.2.1 o _ uo po).2 ((kit.l0 K).symm _ _ eb), (r0K.one 1 o _ uo po).2 ((kit.l0 K).refl _)⟩
    exact ((r0.one 1 χ _ uχ pc).1 e).mono fun v x => by simpa [TransferCuspidality.sing, TransferCuspidality.triv] using x
theorem baseChangeCriterion_of_admissible {rec : LocalCorrespondence.Rec} (kit : TransferCuspidality.CuspidalityInputs) (adj : TransferCuspidality.AdjunctionInExtensions) (r0 : SatakeFamilyBasicsOver F) (r0K : SatakeFamilyBasicsOver K) (tw : TwistCriterion) (r4 : LiftCuspidalityComparison rec F)
    (hF : SO.Admissible F) (hK : SO.Admissible K) (cr : TransferCuspidality.TransferCuspidalityCriteria) (ba : CuspidalityCriteria₃.BaseChangeInductionCriteria) : BaseChangeCuspidalityCriterion F rec K := by
  intro n π a u p
  have res := r4.res K hK n π a u p
  have ca := (par_cusp kit r0 u p).1
  obtain ⟨f, _, hf⟩ := r0.form n π u
  have pf : TransferCuspidality.Par f a := p.mono fun v e => hf v _ e
  have b := ba F K ⟨hF, hK⟩
  have c1 := ((cr F K).1 a ca res.1)
  refine ⟨res.2.2.1.trans c1.1, ?_, fun hA => ?_⟩
  · exact res.2.2.1.trans (((b.2.1 f a pf).2.2.1).trans (baseChange_exists_fixing_cusp_iff kit adj r0 r4 hK b.1 u p))
  · exact res.2.2.1.trans ((c1.2 hA).trans (baseChange_abelian_iff_not_exists_selfTwist kit r0 r0K tw r4 hK u p))
theorem baseChangeRankTwo_of_admissible {rec : LocalCorrespondence.Rec} (kit : TransferCuspidality.CuspidalityInputs) (r0 : SatakeFamilyBasicsOver F) (r4 : LiftCuspidalityComparison rec F) (hF : SO.Admissible F) (hK : SO.Admissible K)
    (ba : CuspidalityCriteria₃.BaseChangeInductionCriteria) (sc : CuspidalityCriteria₃.SymCrit) : BaseChangeCuspidalOfSymSixCuspidal F rec K := by
  intro π u h
  obtain ⟨a, p, ca, ka⟩ := r0.ex 2 π u
  obtain ⟨α, β, e⟩ := (kit.l3 F).two a ka
  have p2 : Par π (TransferCuspidality.two α β) := (r0.uniq 2 π a _ u p).2 e
  obtain ⟨f, fn, hf⟩ := r0.form 2 π u
  have pf : TransferCuspidality.Par f (TransferCuspidality.two α β) := p2.mono fun v e => hf v _ e
  have s := sc F hF f α β pf
  have c6 := ((r4.sym π α β 6 u p2).2.1).1 h
  have all := s.2.1.2 c6
  obtain ⟨nd, nb⟩ := s.2.2.2.1.1 all
  have b := (ba F K ⟨hF, hK⟩).2.1 f _ pf
  exact ((r4.res K hK 2 π _ u p2).2.2.1).2 (b.2.2.2.2 fn nd nb)
theorem automorphicInductionCriterion_of_admissible {rec : LocalCorrespondence.Rec} (kit : TransferCuspidality.CuspidalityInputs) (r0K : SatakeFamilyBasicsOver K) (r4 : LiftCuspidalityComparison rec F) (hK : SO.Admissible K) (cr : TransferCuspidality.TransferCuspidalityCriteria) :
    AutomorphicInductionCriterion F rec K := by
  intro n π b u p
  have ind := r4.ind K hK n π b u p
  have c := (cr F K).2 b (par_cusp kit r0K u p).1 ind.1
  exact ⟨ind.2.2.trans c.1, fun g => ind.2.2.trans (c.2 g)⟩
end CuspidalityCriteria₃.R.RepBaseChangeInductionCriteria
namespace CuspidalityCriteria₃.R
theorem eExt : TransferCuspidality.CuspidalityInputs → TransferCuspidality.AdjunctionInExtensions → SatakeFamilyBasics → TwistCriterion → AllLiftCuspidalityComparison → TransferCuspidality.TransferCuspidalityCriteria → CuspidalityCriteria₃.BaseChangeInductionCriteria → CuspidalityCriteria₃.SymCrit → ExtensionCriteriaForAll₂ := by
  intro kit adj r0 tw r4 cr ba sc a ε rec hL F _ _ hF K _ _ _ hK
  have r := r4 a ε rec hL F hF
  exact ⟨RepBaseChangeInductionCriteria.baseChangeCriterion_of_admissible kit adj (r0 F) (r0 K) tw r hF hK cr ba, RepBaseChangeInductionCriteria.baseChangeRankTwo_of_admissible kit (r0 F) r hF hK ba sc,
    RepBaseChangeInductionCriteria.automorphicInductionCriterion_of_admissible kit (r0 K) r hK cr⟩
end CuspidalityCriteria₃.R
end
end
end
end AdmissibleClasses.P
