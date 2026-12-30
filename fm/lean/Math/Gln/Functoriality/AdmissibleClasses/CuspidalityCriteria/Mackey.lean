import Gln.Functoriality.AdmissibleClasses.CuspidalityCriteria.Basic
import Gln.Functoriality.AdmissibleClasses.CuspidalityCriteria.InductionCriterion
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.ArchimedeanPlaces
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Statement
import Gln.Functoriality.Statements.Assembly.LocalGlobal.RegularParameters
import Gln.Functoriality.Statements.RepresentationTheory.FiniteGroups.ArtinPoleFormula
import Gln.Functoriality.Statements.AutomorphicForms.BaseChangeCuspidality.GaloisConjugate
import Gln.Functoriality.Statements.AutomorphicForms.BaseChangeCuspidality.RankOneNotCuspidal
import Gln.Functoriality.Statements.GaloisRepresentations.ArtinFamilies.Descent
import Gln.Functoriality.Statements.GaloisRepresentations.ArtinFamilies.DihedralCriterion
import Gln.Functoriality.Statements.NumberFields.AdmissibleFields.Composites
import Gln.Functoriality.Statements.AutomorphicForms.BaseChangeCuspidality.MackeyPairing
import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.FamilyComparison
import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.UnitarySums
import Gln.Functoriality.Statements.ClassFieldTheory.HeckeCharacters.FiniteOrderReciprocity
import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.PoleCriterion
import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.ContragredientFrobenius
import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.SymmetricPowerGalois
import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.PolyhedralTypes
import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.CyclicMackey
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.LocalComponent
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Main
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.TemperednessRigidity
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.ParameterExistence
import Gln.Functoriality.Statements.ArchimedeanParameters.ContinuousCharacters
namespace AdmissibleClasses.P.CuspidalityCriteria₃.R
export _root_.TransferCuspidality.R (SymmetricPowerPoleCriterion GalCheck CycCrit MackeyCrit)
end AdmissibleClasses.P.CuspidalityCriteria₃.R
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
def FurtherSymmetricPowerCriteriaForAll : Prop := DihedralCuspidalityModels.ForAllAdmissibleNumberFields fun rec F _ _ => SymmetricPowerPoleCriterion F rec
def GaloisCriterionForAll : Prop := DihedralCuspidalityModels.ForAllAdmissibleNumberFields fun rec F _ _ => GalCheck F rec
def CyclicMackeyCriteriaForAll₂ : Prop := DihedralCuspidalityModels.ForAllAdmissibleNumberFields fun rec F _ _ => ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], SO.Admissible K →
  CycCrit F rec K ∧ MackeyCrit F rec K
end CuspidalityCriteria₃.R
end
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.CuspidalityCriteria₃.R.RepSymPowerGaloisComparison
end AdmissibleClasses.P.CuspidalityCriteria₃.R.RepSymPowerGaloisComparison
namespace AdmissibleClasses.P.CuspidalityCriteria₃.R
export _root_.TransferCuspidality.R (SatakeFamilyBasicsOver IsUnitaryCuspidal Par Fixes SatakeFamilyBasics TwistCriterion INFL ParameterFamilyComparison ContragredientArithFrobenius Eig)
end AdmissibleClasses.P.CuspidalityCriteria₃.R
namespace AdmissibleClasses.P.CuspidalityCriteria₃.R.RepTensorSelfTwistCriteria
export _root_.TransferCuspidality.R.RepTensorSelfTwistCriteria (cr exists_form_parameter twistIff)
end AdmissibleClasses.P.CuspidalityCriteria₃.R.RepTensorSelfTwistCriteria
namespace AdmissibleClasses.P.CuspidalityCriteria₃.R.RepSymPowerGaloisComparison
export _root_.TransferCuspidality.R.RepSymPowerGaloisComparison (mulOne)
end AdmissibleClasses.P.CuspidalityCriteria₃.R.RepSymPowerGaloisComparison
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
namespace CuspidalityCriteria₃.R.RepSymPowerGaloisComparison
variable {G : Type} [Group G]
variable {F : Type} [Field F] [NumberField F] {rec : LocalCorrespondence.Rec}
theorem fixIff (k : TransferCuspidality.CuspidalityInputs) (hT : TransferCuspidality.TransfersOverField F) (h0 : SatakeFamilyBasicsOver F) (h4 : LiftCuspidalityComparison rec F) {l : ℕ} {π : AutomorphicRepresentation.Rep F 2} {D : AutomorphicRepresentation.Rep F l}
    {a d : TransferCuspidality.Fam F} (hu : IsUnitaryCuspidal π) (uD : IsUnitaryCuspidal D) (pa : Par π a) (pd : Par D d) :
    Fixes rec D π ↔ 0 < TransferCuspidality.homPoleOrder d (TransferCuspidality.hom a a) := by
  have P := k.pr F
  have Dc := k.dec F
  have L := k.l0 F
  have tn := k.tena F hT
  obtain ⟨ca, ra⟩ := RepTensorSelfTwistCriteria.cr k h0 hu pa
  have ta : TransferCuspidality.IsTemperedFamily₂ a := tn.2.2.2.2.1 a 2 ca ra (by norm_num)
  have cd := (RepTensorSelfTwistCriteria.cr k h0 uD pd).1
  have Aa := Dc.ofCusp a ca
  have Ad := Dc.ofCusp d cd
  have tH := (tn.2.1 a a ⟨Aa, ta⟩ ⟨Aa, ta⟩).2
  have A : TransferCuspidality.Aut (TransferCuspidality.tensorSatake a d) := by
    rw [L.comm]
    exact tn.1 d a Ad ⟨Aa, ta⟩
  have e1 : TransferCuspidality.hom a (TransferCuspidality.tensorSatake a d) = TransferCuspidality.hom (TransferCuspidality.hom a a) d := by
    simp only [L.homE, L.dualT, L.assoc]
  rw [((h4.tensorCuspidalityCondition 2 l π D a d hu uD pa pd).2 (Or.inl (by norm_num))).2.2, P.occ a _ ca A,
    P.congr a (TransferCuspidality.tensorSatake a d) (TransferCuspidality.hom a a) d (by rw [e1]; exact L.refl _), P.symm _ _ tH.1 Ad]
theorem adIff (k : TransferCuspidality.CuspidalityInputs) (hT : TransferCuspidality.TransfersOverField F) (h0 : SatakeFamilyBasicsOver F) (h4 : LiftCuspidalityComparison rec F) {π π' : AutomorphicRepresentation.Rep F 2} {a a' : TransferCuspidality.Fam F}
    (hu : IsUnitaryCuspidal π) (hu' : IsUnitaryCuspidal π') (pa : Par π a) (pa' : Par π' a') :
    (∀ l (D : AutomorphicRepresentation.Rep F l), IsUnitaryCuspidal D → (Fixes rec D π ↔ Fixes rec D π')) ↔ TransferCuspidality.Iso (TransferCuspidality.ad a) (TransferCuspidality.ad a') := by
  have P := k.pr F
  have Dc := k.dec F
  have L := k.l0 F
  have tn := k.tena F hT
  obtain ⟨ca, ra⟩ := RepTensorSelfTwistCriteria.cr k h0 hu pa
  obtain ⟨ca', ra'⟩ := RepTensorSelfTwistCriteria.cr k h0 hu' pa'
  have ta : TransferCuspidality.IsTemperedFamily₂ a := tn.2.2.2.2.1 a 2 ca ra (by norm_num)
  have ta' : TransferCuspidality.IsTemperedFamily₂ a' := tn.2.2.2.2.1 a' 2 ca' ra' (by norm_num)
  have Aa := Dc.ofCusp a ca
  have Aa' := Dc.ofCusp a' ca'
  have tH := (tn.2.1 a a ⟨Aa, ta⟩ ⟨Aa, ta⟩).2
  have tH' := (tn.2.1 a' a' ⟨Aa', ta'⟩ ⟨Aa', ta'⟩).2
  obtain ⟨_, iH, _⟩ := P.adj a ca tH.1
  obtain ⟨_, iH', _⟩ := P.adj a' ca' tH'.1
  constructor
  · intro h
    have e : ∀ d, TransferCuspidality.IsCuspidalFamily d → TransferCuspidality.homPoleOrder d (TransferCuspidality.hom a a) = TransferCuspidality.homPoleOrder d (TransferCuspidality.hom a' a') := by
      intro d cd
      obtain ⟨l, _, rd⟩ := Dc.rankC d cd
      obtain ⟨D, uD, pd⟩ := h0.up l d cd rd
      have := (fixIff k hT h0 h4 hu uD pa pd).symm.trans ((h l D uD).trans (fixIff k hT h0 h4 hu' uD pa' pd))
      have m1 := mulOne k hT ca ta ra cd
      have m2 := mulOne k hT ca' ta' ra' cd
      omega
    have i := P.smo _ _ tH.1 tH'.1 e
    exact L.cancel _ _ _ (L.trans _ _ _ (L.symm _ _ iH) (L.trans _ _ _ i iH'))
  · intro h l D uD
    obtain ⟨d, pd, _, _⟩ := h0.ex l D uD
    have i : TransferCuspidality.Iso (TransferCuspidality.hom a a) (TransferCuspidality.hom a' a') :=
      L.trans _ _ _ iH (L.trans _ _ _ (L.addI _ _ _ _ (L.refl _) h) (L.symm _ _ iH'))
    rw [fixIff k hT h0 h4 hu uD pa pd, fixIff k hT h0 h4 hu' uD pa' pd, P.iso d _ d _ (L.refl d) i]
end CuspidalityCriteria₃.R.RepSymPowerGaloisComparison
namespace CuspidalityCriteria₃.R
open _root_.TransferCuspidality.R.RepSymPowerGaloisComparison hiding adIff fixIff
open _root_.AdmissibleClasses.P.CuspidalityCriteria₃.R.RepSymPowerGaloisComparison
theorem eMore : TransferCuspidality.CuspidalityInputs → CuspidalityCriteria₃.AdmissibleTransfers₂ → SatakeFamilyBasics → TwistCriterion → AllLiftCuspidalityComparison → SelfTwistTypeComparison₂ → INFL → CuspidalityCriteria₃.SymCrit → CuspidalityCriteria₃.AdTwist → FurtherSymmetricPowerCriteriaForAll := by
  intro k tr R0 W R4 Y I SC AT x ε rec hL F _ _ hA π hu
  have hT := tr.1 F hA
  have h0 := R0 F
  have h4 := R4 x ε rec hL F hA
  have Y1 := (Y x ε rec hL F hA).1
  obtain ⟨a0, p0, _, r0⟩ := h0.ex 2 π hu
  obtain ⟨α, β, i⟩ := (k.l3 F).two a0 r0
  have pa : Par π (TransferCuspidality.two α β) := (h0.uniq 2 π a0 _ hu p0).2 i
  obtain ⟨f, hf, pf⟩ := RepTensorSelfTwistCriteria.exists_form_parameter h0 hu pa
  refine ⟨?_, ?_, ?_⟩
  · intro α' β' m p'
    obtain ⟨f', _, pf'⟩ := RepTensorSelfTwistCriteria.exists_form_parameter h0 hu p'
    rw [(h4.sym π α' β' m hu p').2.1]
    exact ((SC F hA f' α' β' pf').1 m).2.2
  · rintro hs ⟨φ, τ, b, l, s, hR, hW, hne⟩ m
    obtain ⟨g, τ', hn, hsat, hinf⟩ := I x ε rec hL F 2 π φ τ b l s hu hR hW
    have pg : TransferCuspidality.Par g (TransferCuspidality.two α β) := pa.mono fun v h => hsat v _ h
    have hd : ¬ TransferCuspidality.IsDihedral₂ α β := fun h => hs ((Y1 2 π _ hu pa).2 h)
    have hinf' : RamanujanSelberg.HasInfinitesimalCharacter τ' g.φ {s 0 + l 0 / 2, s 1 + l 1 / 2} := hinf
    have hx := (SC F hA g α β pg).2.2.2.2 hd ⟨τ', _, _, hinf', hne⟩ m
    exact (h4.sym π α β m hu pa).2.1.2 (((SC F hA g α β pg).1 m).1.1 hx)
  · intro π' hu'
    obtain ⟨a', p', _, _⟩ := h0.ex 2 π' hu'
    obtain ⟨f', hf', pf'⟩ := RepTensorSelfTwistCriteria.exists_form_parameter h0 hu' p'
    rw [adIff k hT h0 h4 hu hu' pa p', RepTensorSelfTwistCriteria.twistIff k h0 W hu hu' pa p']
    exact AT F hA f f' _ a' pf pf' hf hf'
theorem eGal : TransferCuspidality.CuspidalityInputs → SatakeFamilyBasics → ParameterFamilyComparison → SelfTwistTypeComparison₂ → ContragredientArithFrobenius → CuspidalityCriteria₃.GalType → GaloisCriterionForAll := by
  intro k R0 R1 Y RG GT x ε rec hL F _ _ hA π φ ρ hu hc hR hG
  have h0 := R0 F
  have h1 := R1 x ε rec hL F
  obtain ⟨a0, p0, _, r0⟩ := h0.ex 2 π hu
  obtain ⟨α, β, i⟩ := (k.l3 F).two a0 r0
  have pa : Par π (TransferCuspidality.two α β) := (h0.uniq 2 π a0 _ hu p0).2 i
  obtain ⟨f, hf, pf⟩ := RepTensorSelfTwistCriteria.exists_form_parameter h0 hu pa
  have he : Eig φ (TransferCuspidality.two α β) := h1.eigR 2 π φ _ hu hR pa
  have ho : TransferCuspidality.OfGal (tI.toMonoidHom.comp ρ) (TransferCuspidality.two α β) :=
    RG F 2 φ ρ _ _ hc (fun g => by simp [transposeInverse_val₂]) hG he
  obtain ⟨g1, g2, g3⟩ := GT F hA f α β pf _ ho
  obtain ⟨T1, T2⟩ := Y x ε rec hL F hA
  have st := T1 2 π _ hu pa
  obtain ⟨tt, tq, tc⟩ := T2 π α β hu pa
  have ab : (∃ H : Subgroup (tI.toMonoidHom.comp ρ).range, H.index = 2 ∧ ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) ↔
      ∃ H : Subgroup ρ.range, H.index = 2 ∧ ∀ x ∈ H, ∀ y ∈ H, x * y = y * x :=
    ⟨abIdx (rangeEquivTransposeInverse ρ).symm, abIdx (rangeEquivTransposeInverse ρ)⟩
  refine ⟨st.trans (g1.trans ab), fun hs => ?_, ?_⟩
  · rw [tt, tq, tc]
    have := g2 fun d => hs (st.2 d)
    rwa [proj_eq] at this
  · rw [st, tt, tq, tc]
    exact g3
end CuspidalityCriteria₃.R
end
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.CuspidalityCriteria₃.R.RepCyclicMackeyCriteria
end AdmissibleClasses.P.CuspidalityCriteria₃.R.RepCyclicMackeyCriteria
namespace AdmissibleClasses.P.CuspidalityCriteria₃.R
export _root_.TransferCuspidality.R (IsUnitaryCuspidal Par FixedBy cjb SatakeFamilyBasicsOver IsCuspidalAutomorphicInduction TwistCriterion IsOne Twist IsCuspidalBaseChange₂ IsCuspidalTensorProduct UnitarySumMembersCuspidality ResOf Member USum SatakeFamilyBasics ParameterFamilyComparison BaseChangeAutEqConj)
end AdmissibleClasses.P.CuspidalityCriteria₃.R
namespace AdmissibleClasses.P.CuspidalityCriteria₃
export _root_.TransferCuspidality (tw)
end AdmissibleClasses.P.CuspidalityCriteria₃
namespace AdmissibleClasses.P.CuspidalityCriteria₃.R.RepCyclicMackeyCriteria
export _root_.TransferCuspidality.R.RepCyclicMackeyCriteria (exists_form_baseChange_iff_cuspidal rank_tw member_V)
end AdmissibleClasses.P.CuspidalityCriteria₃.R.RepCyclicMackeyCriteria
namespace AdmissibleClasses.P.CuspidalityCriteria₃.SelfTwistInduction
export _root_.TransferCuspidality.SelfTwistInduction (cuspTw)
end AdmissibleClasses.P.CuspidalityCriteria₃.SelfTwistInduction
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
open scoped Classical Pointwise
noncomputable section
namespace CuspidalityCriteria₃.R.RepCyclicMackeyCriteria
variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K] {rec : LocalCorrespondence.Rec}
theorem fix_iff (kit : TransferCuspidality.CuspidalityInputs) (r4 : LiftCuspidalityComparison rec K) (hK : SO.Admissible K) (σ : Gal(K/F)) {n : ℕ} {π : AutomorphicRepresentation.Rep K n}
    {b : TransferCuspidality.Fam K} (u : IsUnitaryCuspidal π) (p : Par π b) : FixedBy rec σ.toRingEquiv π ↔ TransferCuspidality.IsGaloisConjugate σ b b := by
  let alg : Algebra K K := (σ.toRingEquiv : K →+* K).toAlgebra
  have h := (@LiftCuspidalityComparison.res _ rec K _ _ r4 K _ _ alg hK n π b u p).2.1 π b u p
  have c := cjb F K σ b
  have l2 := kit.l2 F K
  refine h.trans ?_
  constructor
  · intro e
    have c' := l2.inv _ _ _ c
    rw [inv_inv] at c'
    exact l2.isoL σ _ _ _ ((kit.l0 K).symm _ _ e) c'
  · intro h1
    exact (l2.uniq σ⁻¹ b b _ (l2.inv _ _ _ h1)).1 c
theorem predicate_iff_characterization (kit : TransferCuspidality.CuspidalityInputs) (r0K : SatakeFamilyBasicsOver K) (r4 : LiftCuspidalityComparison rec F) (hK : SO.Admissible K) {n : ℕ} {π : AutomorphicRepresentation.Rep F n}
    {a : TransferCuspidality.Fam F} {f : Form F} (u : IsUnitaryCuspidal π) (p : Par π a) (pf : TransferCuspidality.Par f a) :
    (∃ (m : ℕ) (σ : AutomorphicRepresentation.Rep K m), IsUnitaryCuspidal σ ∧ IsCuspidalAutomorphicInduction rec σ π) ↔ ∃ g : Form K, SolubleTowers.IsWeakAutomorphicInduction₂ g f := by
  constructor
  · rintro ⟨m, σ, uσ, h⟩
    obtain ⟨b, pb, _, _⟩ := r0K.ex m σ uσ
    obtain ⟨g, _, hg⟩ := r0K.form m σ uσ
    have e := ((r4.ind K hK m σ b uσ pb).2.1 n π a u p).1 h
    refine ⟨g, b, pb.mono fun w x => hg w _ x, ?_⟩
    filter_upwards [pf, e] with v x y
    rw [y] at x
    exact x
  · rintro ⟨g, hg⟩
    obtain ⟨b, pg, e⟩ := TransferCuspidality.SelfTwistInduction.exists_iso_induction_of_isAI kit f a pf g hg
    have cb : TransferCuspidality.IsCuspidalFamily b := ⟨g, pg⟩
    obtain ⟨m, _, kb⟩ := (kit.dec K).rankC b cb
    obtain ⟨σ, uσ, pb⟩ := r0K.up m b cb kb
    exact ⟨m, σ, uσ, ((r4.ind K hK m σ b uσ pb).2.1 n π a u p).2 e⟩
theorem isAutomorphicInduction_iff_exists_selfTwist (kit : TransferCuspidality.CuspidalityInputs) (yc : CuspidalityCriteria₃.PrimeDegreeTransferCriteria) (r0 : SatakeFamilyBasicsOver F) (r0K : SatakeFamilyBasicsOver K) (tw : TwistCriterion) (r4 : LiftCuspidalityComparison rec F) (cr : TransferCuspidality.TransferCuspidalityCriteria)
    (hF : SO.Admissible F) (hK : SO.Admissible K) (hG : IsGalois F K) (hp : (Module.finrank F K).Prime)
    {n : ℕ} (π : AutomorphicRepresentation.Rep F n) (u : IsUnitaryCuspidal π) : (∃ (m : ℕ) (σ : AutomorphicRepresentation.Rep K m), IsUnitaryCuspidal σ ∧ IsCuspidalAutomorphicInduction rec σ π) ↔
      ∃ (χ : AutomorphicRepresentation.Rep F 1) (o : AutomorphicRepresentation.Rep K 1), ¬ IsOne χ ∧ Twist π χ π ∧ IsCuspidalBaseChange₂ rec χ o ∧ IsOne o := by
  obtain ⟨a, p, ca, _⟩ := r0.ex n π u
  obtain ⟨f, _, hf⟩ := r0.form n π u
  have pf : TransferCuspidality.Par f a := p.mono fun v e => hf v _ e
  have res := r4.res K hK n π a u p
  have c1 := (((cr F K).1 a ca res.1).2 (TransferCuspidality.SelfTwistInduction.abel hG hp)).trans (RepBaseChangeInductionCriteria.baseChange_abelian_iff_not_exists_selfTwist kit r0 r0K tw r4 hK u p)
  obtain ⟨-, -, hCr, -⟩ := yc F K hF hG hp
  have hU : SolubleTowers.IsAlmostEverywhereUnramifiedForm f := pf.mono fun v hv => ⟨_, hv⟩
  have hb := exists_form_baseChange_iff_cuspidal (K := K) kit pf
  rw [predicate_iff_characterization kit r0K r4 hK u p pf]
  by_cases hc : TransferCuspidality.IsCuspidalFamily (TransferCuspidality.bc K a)
  · have h1 := c1.1 hc
    rcases hCr.1 f hU with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact ⟨fun h => absurd h h2, fun h => absurd h h1⟩
    · exact absurd (hb.2 hc) h2
  · have h1 : ∃ (χ : AutomorphicRepresentation.Rep F 1) (o : AutomorphicRepresentation.Rep K 1), ¬ IsOne χ ∧ Twist π χ π ∧ IsCuspidalBaseChange₂ rec χ o ∧ IsOne o :=
      by_contra fun h => hc (c1.2 h)
    rcases hCr.1 f hU with ⟨h2, _⟩ | ⟨h2, _⟩
    · exact absurd (hb.1 h2) hc
    · exact ⟨fun _ => h1, fun _ => h2⟩
theorem exists_tensor_induced_iff_twist_not_fixed (kit : TransferCuspidality.CuspidalityInputs) (r0 : SatakeFamilyBasicsOver F) (r0K : SatakeFamilyBasicsOver K) (tw : TwistCriterion) (r4 : LiftCuspidalityComparison rec F) (r4K : LiftCuspidalityComparison rec K) (td : CuspidalityCriteria₃.DihedralTensorCuspCriterion)
    (hF : SO.Admissible F) (hK : SO.Admissible K) (h2 : Module.finrank F K = 2) {n : ℕ} (π : AutomorphicRepresentation.Rep F n) (u : IsUnitaryCuspidal π)
    (σ : Gal(K/F)) (hσ : σ ≠ 1) (μ : AutomorphicRepresentation.Rep K 1) (π' : AutomorphicRepresentation.Rep F 2) (uμ : IsUnitaryCuspidal μ) (hI : IsCuspidalAutomorphicInduction rec μ π') :
    (∃ P, IsCuspidalTensorProduct rec π π' P) ↔ ∃ B T : AutomorphicRepresentation.Rep K n, IsCuspidalBaseChange₂ rec π B ∧ IsUnitaryCuspidal T ∧ Twist B μ T ∧
      ¬ FixedBy rec σ.toRingEquiv T := by
  obtain ⟨a, p, ca, ka⟩ := r0.ex n π u
  obtain ⟨c0, p0, cc0, k0⟩ := r0K.ex 1 μ uμ
  obtain ⟨m, hm, e0⟩ := (kit.dec K).rank1 c0 ((kit.dec K).ofCusp _ cc0) k0
  have pm : Par μ (TransferCuspidality.sing m) := (r0K.uniq 1 μ c0 _ uμ p0).2 e0
  have u' : IsUnitaryCuspidal π' := by
    obtain ⟨ψ, _, h, _⟩ := hI
    exact h
  obtain ⟨a', p', _, _⟩ := r0.ex 2 π' u'
  have ei := ((r4.ind K hK 1 μ _ uμ pm).2.1 2 π' a' u' p').1 hI
  have pi' : Par π' (TransferCuspidality.automorphicInductionSatake F (TransferCuspidality.sing m)) := (r0.uniq 2 π' a' _ u' p').2 ei
  have t1 := ((r4.tensorCuspidalityCondition n 2 π π' a _ u u' p pi').2 (Or.inr (Or.inl (by norm_num)))).2.1
  have t2 := td F K hF h2 σ hσ a m ca hm
  have res := r4.res K hK n π a u p
  refine t1.trans (Iff.trans t2 ?_)
  constructor
  · rintro ⟨cb, nc⟩
    obtain ⟨B, hB⟩ := res.2.2.1.2 cb
    have uB : IsUnitaryCuspidal B := by
      obtain ⟨ψ, _, h, _⟩ := hB
      exact h
    obtain ⟨β, pβ, _, _⟩ := r0K.ex n B uB
    have pB : Par B (TransferCuspidality.bc K a) := (r0K.uniq n B β _ uB pβ).2 ((res.2.1 B β uB pβ).1 hB)
    have ct := SelfTwistInduction.cuspTw kit _ cb m hm
    obtain ⟨T, uT, pT⟩ := r0K.up n _ ct (rank_tw kit m ((kit.l1 F K).rank_baseChangeSatake a n ka))
    exact ⟨B, T, hB, uT, (tw K n B T μ _ _ m uB uT uμ pB pT pm).2 ((kit.l0 K).refl _),
      fun h => nc ((fix_iff kit r4K hK σ uT pT).1 h)⟩
  · rintro ⟨B, T, hB, uT, hT, nf⟩
    have uB : IsUnitaryCuspidal B := by
      obtain ⟨ψ, _, h, _⟩ := hB
      exact h
    obtain ⟨β, pβ, _, _⟩ := r0K.ex n B uB
    have pB : Par B (TransferCuspidality.bc K a) := (r0K.uniq n B β _ uB pβ).2 ((res.2.1 B β uB pβ).1 hB)
    obtain ⟨t, pt, _, _⟩ := r0K.ex n T uT
    have et := (tw K n B T μ _ t m uB uT uμ pB pt pm).1 hT
    have pT : Par T (TransferCuspidality.tw m (TransferCuspidality.bc K a)) := (r0K.uniq n T t _ uT pt).2 et
    exact ⟨res.2.2.1.1 ⟨B, hB⟩, fun h => nf ((fix_iff kit r4K hK σ uT pT).2 h)⟩
theorem mackey_common_constituent {a0 ε} (hL : LocalCorrespondence.IsLocalLanglandsData a0 ε rec) (kit : TransferCuspidality.CuspidalityInputs) (R3 : UnitarySumMembersCuspidality) {M : Type} [Field M] [NumberField M]
    (r0M : SatakeFamilyBasicsOver M) (r2 : LiftEigenvalueComparison rec K) (hM : SO.Admissible M) (A₁ A₂ : Algebra K M) {n : ℕ} {π : AutomorphicRepresentation.Rep K n} {b : TransferCuspidality.Fam K}
    (u : IsUnitaryCuspidal π) (p : Par π b) :
    TransferCuspidality.NoCommonConstituent (@TransferCuspidality.bc K _ _ M _ _ A₁ b) (@TransferCuspidality.bc K _ _ M _ _ A₂ b) ↔ ¬ ∃ (l : ℕ) (D : AutomorphicRepresentation.Rep M l) (ψ ψ' : AutomorphicRepresentation.Fam M n),
      @ResOf K _ _ n rec M _ _ A₁ π ψ ∧ @ResOf K _ _ n rec M _ _ A₂ π ψ' ∧ Member rec D ψ ∧ Member rec D ψ' := by
  have e1 := @LiftEigenvalueComparison.res _ rec K _ _ r2 M _ _ A₁ hM n π b u p
  have e2 := @LiftEigenvalueComparison.res _ rec K _ _ r2 M _ _ A₂ hM n π b u p
  have h3 := R3 a0 ε rec hL M
  constructor
  · rintro h ⟨l, D, ψ, ψ', s1, s2, m1, m2⟩
    have us1 : USum rec ψ := by
      obtain ⟨r, m, τ, hi, _⟩ := m1
      exact ⟨r, m, τ, hi⟩
    have us2 : USum rec ψ' := by
      obtain ⟨r, m, τ, hi, _⟩ := m2
      exact ⟨r, m, τ, hi⟩
    have q1 := h3 n ψ _ us1 (e1.2 ψ s1)
    have q2 := h3 n ψ' _ us2 (e2.2 ψ' s2)
    obtain ⟨D', uD, hv, m1'⟩ := q1.2.2.2.1 l D m1
    have m2' : Member rec D' ψ' := member_V hv m2
    obtain ⟨d, pd, _, _⟩ := r0M.ex l D' uD
    exact h ⟨d, (q1.2.2.1 l D' d uD pd).1 m1', (q2.2.2.1 l D' d uD pd).1 m2'⟩
  · rintro h ⟨d, o1, o2⟩
    obtain ⟨l, _, kd⟩ := (kit.dec M).rankC d o1.1
    obtain ⟨D, uD, pd⟩ := r0M.up l d o1.1 kd
    obtain ⟨ψ, s1, us1⟩ := e1.1
    obtain ⟨ψ', s2, us2⟩ := e2.1
    have q1 := h3 n ψ _ us1 (e1.2 ψ s1)
    have q2 := h3 n ψ' _ us2 (e2.2 ψ' s2)
    exact h ⟨l, D, ψ, ψ', s1, s2, (q1.2.2.1 l D d uD pd).2 o1, (q2.2.2.1 l D d uD pd).2 o2⟩
end CuspidalityCriteria₃.R.RepCyclicMackeyCriteria
namespace CuspidalityCriteria₃.R
open _root_.TransferCuspidality.R.RepCyclicMackeyCriteria hiding mackey_induction_criterion fix_iff cuspidal_tensor_iff_twist_not_fixed induced_iff_exists_selfTwist predicate_iff_characterization
open _root_.AdmissibleClasses.P.CuspidalityCriteria₃.R.RepCyclicMackeyCriteria
theorem eCyc : TransferCuspidality.CuspidalityInputs → TransferCuspidality.AdjunctionInExtensions → CuspidalityCriteria₃.PrimeDegreeTransferCriteria → CuspidalityCriteria₃.CompositeAdmissible₂ → SatakeFamilyBasics → TwistCriterion → ParameterFamilyComparison → AllLiftEigenvalueComparison → UnitarySumMembersCuspidality → AllLiftCuspidalityComparison → BaseChangeAutEqConj → TransferCuspidality.TransferCuspidalityCriteria → CuspidalityCriteria₃.DihedralTensorCuspCriterion →
    CuspidalityCriteria₃.MackeyAdm → CyclicMackeyCriteriaForAll₂ := by
  intro kit _ yc aj r0 tw _ r2 r3 r4 _ cr td ma a0 ε rec hL F _ _ hF K _ _ _ hK
  have h4 := r4 a0 ε rec hL F hF
  have h4K := r4 a0 ε rec hL K hK
  have h2K := r2 a0 ε rec hL K hK
  refine ⟨fun hG hp n π u => ⟨isAutomorphicInduction_iff_exists_selfTwist kit yc (r0 F) (r0 K) tw h4 cr hF hK hG hp π u, fun h2 σ hσ μ π' uμ hI =>
    exists_tensor_induced_iff_twist_not_fixed kit (r0 F) (r0 K) tw h4 h4K td hF hK h2 π u σ hσ μ π' uμ hI⟩, fun n π u => ?_⟩
  obtain ⟨b, p, cb, _⟩ := (r0 K).ex n π u
  have ind := h4.ind K hK n π b u p
  refine ⟨fun hG => ?_, ?_⟩
  · refine ind.2.2.trans ((((cr F K).2 b cb ind.1).2 hG).trans ?_)
    exact forall₂_congr fun σ _ => not_congr (fix_iff kit h4K hK σ u p).symm
  · refine ind.2.2.trans ((ma F K ⟨hF, hK⟩ b cb).trans ?_)
    constructor
    · intro h M _ _ _ i j hij hs
      exact (mackey_common_constituent hL kit r3 (r0 M) h2K (aj F K hK M i j hs) _ _ u p).1 (h M i j hij hs)
    · intro h M _ _ _ i j hij hs
      exact (mackey_common_constituent hL kit r3 (r0 M) h2K (aj F K hK M i j hs) _ _ u p).2 (h M i j hij hs)
end CuspidalityCriteria₃.R
end
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.CuspidalityCriteria₃
export _root_.TransferCuspidality (CuspidalityInputs AdjunctionInExtensions Mackey ad Aut)
end AdmissibleClasses.P.CuspidalityCriteria₃
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [ClassCuspidalityHypotheses]
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
section
open NumberField
open IntermediateField
noncomputable section
namespace CuspidalityCriteria₃
theorem mackeyAdm : CuspidalityInputs → AdjunctionInExtensions → AdmissibleTransfers₂ → CompositeAdmissible₂ → Mackey → MackeyAdm := by
  intro k ad tr aj mk F K _ _ _ _ _ hG b hb
  have hAb : Aut b := (k.dec K).ofCusp b hb
  refine mk F K b hb ((ad F K).ai (tr.2 F K hG).1 b hAb) ?_
  intro M _ _ _ i j hij
  have hM : SO.Admissible M := aj F K hG.2 M i j hij
  let _ : Algebra K M := i.toRingHom.toAlgebra
  exact (ad K M).bc (tr.2 K M ⟨hG.2, hM⟩).2 b hAb
end CuspidalityCriteria₃
end
end
end
end AdmissibleClasses.P
