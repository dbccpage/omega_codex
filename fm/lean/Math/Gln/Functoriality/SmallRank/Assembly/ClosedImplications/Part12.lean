import Gln.Functoriality.SmallRank.Assembly.EndTheorems.Part03
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part07
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part09
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part10
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part11
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb isobaricInfinitesimalCharacter ipI)
open WeilDeligneTheory (ptV chQ)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphyLifting.E.IsobaricFrobeniusEigenvalues
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil
open PolarisedDeformation.hv hiding tI tw_stab hasFrobenius_of_weakBaseChange isobaricInner_tower_eq_relIndex_mul frobeniusEigenvalues_isobaric_sum dec frobeniusEigenvalues_isobaric_singleton hasFrobenius_of_isAttachedIntegerExponent frobeniusEigenvalues_eq_sum_of_eq_map attached_of_twist harrisField_normal_over_quadratic rel_c tr_W isUnitaryConjSelfDual_of_twist_conjHecke comm_cc regularAlgebraic_of_infChar_int_nodup
open HalfExponentBaseChange (sq tF sq_ne sq_add sq_two sq_pow isAttachedHalfExponent_iff)
open AutomorphyLifting.BaseChangeDistinctCuspForms (inf_C)
open AutomorphyLifting.OddAbelianUninduction (ap_nodup)
variable {c n : ℕ} {L M : Fld} [NumberField L] [NumberField M] {σ : Fin c → G}
  {l : ℕ} [Fact l.Prime] {θ : G → (Ol l)ˣ} {ι : Ql l ≃+* ℂ} {e' : ℕ} {w : Fin c → ℤ} {Φ : Set (Ideal Zb)}
  {W : Rep c (Ol l)} {χ : Cusp M (Fin 1)} {B : Cusp L (Fin (n * c))} {ρ : Rep n (Ol l)}
include hGA1 in
theorem _root_.FurtherClosedImplications.LF.E.IsobaricFrobeniusEigenvalues.exists_unitary_attached_conjSelfDual_twist₂ (S : da.Sp) (hD : BaseChangeAndInduction.Desc) (hG : GaloisRepresentationExistsEveryRank) (har : HarrisFieldsEveryRank c L M M L σ) (I : TensorProductLifting.IsInd L M σ θ W)
    (hn : 0 < n) (hnc : 0 < n * c) (ee : n + 2 * e' = n * c) (w0 : W0 B) (att : IsAttachedHalfExponent B ι (hf (n * c)) (tn ρ W))
    (rep : IsRep (Gal L) ρ) (iM : Irr (Gal M) (gen ρ)) (h : L ≤ M)
    (tLM : FieldTower₃ L M) {C : Isob M} (uC : AutomorphicTensorProduct.Unit C) (bC : WBC h {cf B hnc} C) {κ : Hecke M} (uκ : BaseChangeAndInduction.UH κ)
    (aκ : PolarisedDeformation.IsAttachedIntegerExponent κ.cusp ι e' (c1 θ)) : ∃ (Ψ : Cusp M (Fin n)) (i : Fin c), Ψ.Unitary ∧ IsAttachedHalfExponent Ψ ι (hf n) ρ ∧
      cf (Ψ.tw (kj κ σ i)) hn ∈ C ∧ IsUnitaryConjSelfDual (Ψ.tw (kj κ σ i)) := by
  have ez : hf n + 2 * (e' : ℤ) = hf (n * c) := by simp only [hf]; omega
  have hc : 0 < c := har.pos
  have fM := har.fdM
  obtain ⟨nC, cC, rk⟩ := countE S hD har I hnc w0 att h tLM uC bC
  obtain ⟨p, ep⟩ := enum cC
  have mp : ∀ j, p j ∈ C := fun j => ep ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val j)
  choose q hq using fun j => form_of (rk _ (mp j)) hn
  obtain ⟨_, -⟩ := fd_cm M fM
  have mem : ∀ j, cf (q j) hn ∈ C := fun j => hq j ▸ mp j
  have cs : ∀ j, IsUnitaryConjSelfDual (q j) := fun j => ⟨uC _ (mem j), inferInstance,
    (FurtherClosedImplications.LF.E.IsobaricFrobeniusEigenvalues.conj_selfDual_of_mem_baseChange hGA1) S hnc w0.1 h uC bC (inf_C S hnc w0 h tLM uC bC) (mem j)⟩
  have G := fun j => (hG l n M ι (q j) hn fM (cs j)
    (regularAlgebraic_of_mem_of_infI_eq_apM fM hn ee (inf_C S hnc w0 h tLM uC bC) (mem j))).1
  choose R aR sR using G
  set a : ℤ := -(e' : ℤ) with ha
  have fR := fun j => (isAttachedHalfExponent_iff.1 (aR j)).2.2
  have rR := fun j => AutomorphicRepresentationsGL.isRep_genericFibre (aR j).1
  have Fj := fun j => (AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps n l M ι _ _ inferInstance (rR j) (fR j)).2.2.2.2.1 a
  have fU : ∀ j, AutomorphicRepresentationsGL.HasFr M ι (AutomorphicRepresentationsGL.twE (gen (R j)) a) (tF (q j) (hf n + 2 * e')) := fun j =>
    (AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps n l M ι _ _ inferInstance (Fj j).1 (Fj j).2.2).2.1 _ ⟨∅, fun P _ _ => by
      have := congrFun (HalfExponentBaseChange.tF_map_mul_zpow_neg (q j) (hf n) a) P
      rwa [show hf n - 2 * a = hf n + 2 * e' by rw [ha]; ring] at this⟩
  have fT : AutomorphicRepresentationsGL.HasFr M ι (gen (tn ρ W)) (tI C (hf n + 2 * e')) := by
    have := hasFr_of_weakBaseChange h (AutomorphicRepresentationsGL.isRep_genericFibre att.1) (hasFr_of_isAttachedHalfExponent hnc att) bC
    rwa [← ez] at this
  have rT : IsRep (Gal M) (tn ρ W) := hu.isRep_mono (Gal_anti h) att.1
  have dn : ∀ g ∈ Gal M, (gen (tn ρ W) g).val.trace = ∑ j, (AutomorphicRepresentationsGL.twE (gen (R j)) a g).val.trace := fun g hg => by
    refine AutomorphicRepresentationsGL.GaloisRepresentationBasics.dense_frob ka.cheb inferInstance (f := fun g => (gen (tn ρ W) g).val.trace)
      (f' := fun g => ∑ j, (AutomorphicRepresentationsGL.twE (gen (R j)) a g).val.trace)
      (continuous_id.matrix_trace.comp_continuousOn (AutomorphicRepresentationsGL.isRep_genericFibre rT).2)
      (continuousOn_finset_sum _ fun j _ => continuous_id.matrix_trace.comp_continuousOn (Fj j).1.2)
      (((AutomorphicRepresentationsGL.ForAlmostAllPrimes₂.and fT (AutomorphicRepresentationsGL.ForAlmostAllPrimes₂.all Finset.univ fun j => fU j))).mono fun P hP' H φ hφ => ?_) hg
    obtain ⟨a1, a2⟩ := H
    apply ι.injective
    have t1 := ka.trace_pow_eq_sum_of_charpoly ι.toRingHom (a1.2 φ hφ) 1
    rw [tI_eq_sum_tF hn ep hq _ hP', da.multiset_map_finset_sum₂₃, Multiset.sum_sum, pow_one] at t1
    refine t1.trans ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have t2 := ka.trace_pow_eq_sum_of_charpoly ι.toRingHom ((a2 j (Finset.mem_univ _)).2 φ hφ) 1
    rw [pow_one] at t2
    exact t2.symm
  have hθ : IsHom (Gal M) θ := c1_hom aκ.1
  have N := normal_of_harrisFields har
  have hσ := fun j => (har.mem j).1
  have rρ : IsRep (Gal M) ρ := hu.isRep_mono (Gal_anti h) rep
  have hTh := fun i => θj_hom N hσ hθ i
  have hT := fun i => tw_hom (hTh i) rρ
  have iT := fun i => hu.irr_tw (θj θ σ i) iM
  have le2 : L ≤ M := h
  have hs : ∀ g ∈ Gal M, ∑ i, (gen (TensorProductLifting.tw ρ (θj θ σ i)) g).val.trace = (gen (tn ρ W) g).val.trace := fun g hg => by
    rw [kf.generic_tensorRep, ka.tensorRep_val₃, ka.trace_kr₂, da.ind_diag N le2 hσ har.rep I hg, Matrix.trace_diagonal,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hu.gen_tw_val, Matrix.trace_smul, smul_eq_mul, mul_comm]
    rfl
  obtain ⟨j, hj⟩ := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.pick (ρ := fun i => AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH (hT i)) (ρ' := fun j => AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH (Fj j).1.1)
    (fun i => ⟨hn, fun V hV => iT i V fun g hg v hv => hV ⟨g, hg⟩ v hv⟩)
    (fun j U hU => ((Fj j).2.1 (sR j) U fun g hg => hU ⟨g, hg⟩).imp fun _ h => ⟨fun g => h.1 g g.2, h.2⟩)
    (fun g => (hs g g.2).trans (dn g g.2)) ⟨0, hc⟩
  set i : Fin c := ⟨0, hc⟩ with hi0
  have tr : ∀ g ∈ Gal M, (AutomorphicRepresentationsGL.twE (gen (R j)) a g).val.trace = (gen (TensorProductLifting.tw ρ (θj θ σ i)) g).val.trace := fun g hg =>
    (congrFun hj ⟨g, hg⟩).symm
  have at₁ := attached_untwist_of_trace_eq S hn (Fj j).1 (fU j) rρ (c1_hom' (hTh i)) (iT i) (hT i) tr (hasFr_kj S N hσ aκ i)
  have uj : BaseChangeAndInduction.UH (kj κ σ i) := fun x => uκ _
  refine ⟨(q j).tw ((kj κ σ i).pow (-1)), i, BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ _ (fun y => ?_) (cs j).1, at₁, ?_, ?_⟩
  · simp [AutomorphicRepresentationsGL.Hecke.pow, uj y]
  · rw [tw_inv_tw]; exact mem j
  · rw [tw_inv_tw]; exact cs j
include hGA1 in
theorem _root_.FurtherClosedImplications.LF.E.IsobaricFrobeniusEigenvalues.unindG' (S : da.Sp) (hD : BaseChangeAndInduction.Desc) (hG : GaloisRepresentationExistsEveryRank) : T.UninducingAbelianExtension := by
  intro l n c e' _ L M _ _ σ ι Φ w θ W χ B ρ har fil hn ee w0 att rep _ iM
  obtain ⟨κ, rfl⟩ := AutomorphicRepresentationsGL.exists_hecke χ
  have ez : hf n + 2 * (e' : ℤ) = hf (n * c) := by simp only [hf]; omega
  have hnc : 0 < n * c := Nat.mul_pos hn har.pos
  have h := har.le
  have tLM : FieldTower₃ L M := har.twr
  have uκ := κ.unitary_iff.1 fil.conjSelfDual₂.1
  obtain ⟨C, uC, bC⟩ := da.exists_weakBaseChange_of_fieldTower S tLM h _ (kb3.unitary_singleton_of_unitary hnc w0.1.1)
  obtain ⟨Ψ, i, uΨ, attΨ, -, csi⟩ := (FurtherClosedImplications.LF.E.IsobaricFrobeniusEigenvalues.exists_unitary_attached_conjSelfDual_twist₂ hGA1) S hD hG har fil.ind hn hnc ee w0 att rep iM h tLM uC bC uκ fil.att
  have fT : AutomorphicRepresentationsGL.HasFr M ι (gen (tn ρ W)) (tI C (hf n + 2 * e')) := by
    have := hasFr_of_weakBaseChange h (AutomorphicRepresentationsGL.isRep_genericFibre att.1) (hasFr_of_isAttachedHalfExponent hnc att) bC
    rwa [← ez] at this
  have eC : C = ∑ j, AutomorphicTensorProduct.twI (kj κ σ j) {cf Ψ hn} := dec (e := hf n) (e' := e') S (normal_of_harrisFields har) (fun j => (har.mem j).1) har.rep
    fil.ind h (hu.isRep_mono (Gal_anti h) rep) (hu.isRep_mono (Gal_anti h) fil.rep) uκ fil.att
    (kb3.unitary_singleton_of_unitary hn uΨ) uC (hasFr_of_isAttachedHalfExponent hn attΨ) fT
  exact ⟨Ψ, conjSelfDual_of_conjSelfDual_twist har fil.conjSelfDual₂ uΨ i csi, attΨ, sumM_inf_wC_eq_apM har fil hn (inf_C S hnc w0 h tLM uC bC) eC⟩
end AutomorphyLifting.E.IsobaricFrobeniusEigenvalues
namespace AutomorphyLifting.E.T
include hGA1 in
set_option linter.unusedVariables false in
theorem _root_.FurtherClosedImplications.LF.E.T.unindG (I : PolarisedDeformation.IsobaricInputs) (hG : E.GaloisRepresentationExistsEveryRank) (hAt : E.At) : AutomorphyLifting.E.T.UninducingAbelianExtension := (FurtherClosedImplications.LF.E.IsobaricFrobeniusEigenvalues.unindG' hGA1) I.sp I.desc hG
end AutomorphyLifting.E.T
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace AutomorphyLifting.E
open AutomorphicTensorProduct.TensorProductFromCohomology
variable (s : SpectralCrystallineHypotheses)
include s
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.LF.E.hsGS : T.HsG := T.hsG ((FurtherClosedImplications.LF.E.first_lifting_theorem_of_spectral hGA1 hCRe) s)
  (T.crystallineExpectedWeightsEveryRank_of_attached ((FurtherClosedImplications.LF.E.first_lifting_theorem_of_spectral hGA1 hCRe) s) fiG inG AutomorphyLifting.T.adT bf ((FurtherClosedImplications.LF.E.galS hGA1) s) at' lifting_auxiliary_third_holds lifting_auxiliary_first_holds PolarisedDeformation.K.sim PolarisedDeformation.H.imUp fieldConstructions_unconditional)
  (T.harrisInducedPairEveryRank_of_inducedUnramified fieldConstructions_unconditional PolarisedDeformation.K.sim fiG AutomorphyLifting.T.adT PolarisedDeformation.H.imUp) inG ((FurtherClosedImplications.LF.E.T.unindG hGA1) lifting_first_hypotheses_hold ((FurtherClosedImplications.LF.E.galS hGA1) s) at') bf ((FurtherClosedImplications.LF.E.galS hGA1) s) at' lifting_auxiliary_third_holds lifting_auxiliary_first_holds
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.LF.E.liftGS : LiftG :=
  liftG_of_attachedPropertiesHalfExponent ((FurtherClosedImplications.LF.E.w2 hGA1) s) ((FurtherClosedImplications.LF.E.hsGS hGA1 hCRe) s) ((FurtherClosedImplications.LF.E.tower_descent hGA1) s) (FurtherClosedImplications.LF.potentiallyIwahoriLevel_holds₂ hGA1) bf tw at' lifting_auxiliary_third_holds lifting_auxiliary_first_holds lifting_first_hypotheses_hold.kill fieldConstructions_unconditional PolarisedDeformation.H.imUp
end AutomorphyLifting.E
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Crystallinity
namespace TwistedDualForm
variable {p : ℕ} [Fact p.Prime]
open ResidualFieldFrobenius
section
variable {ι : Ql p ≃+* ℂ} {n : ℕ} {r : Rep (n + 1) (Ol p)} {T : Finset ℕ} {Q : Ideal Zb}
include hGA1 in
theorem _root_.FurtherClosedImplications.Crystallinity₂.CrystallineAuxiliary.exists_real_quadratic_extension_splitAt₂ {N : ℕ} (hL : PlaceSplittingProperties) (hQF : QuadraticStepExistence) (hT : ∀ l ∈ T, l.Prime) {k E₀ : Fld} [NumberField k] [IsCMField k]
    {Pi : Cusp k (Fin (n + 1))} (S : TowerStageData₂ ι n r T Q Pi) (hG : Gd k E₀ N p) (hS : SphIn Pi) (hQ : Q.IsMaximal)
    (hp : (p : Zb) ∈ Q) :
    ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k') (Pi' : Cusp k' (Fin (n + 1))) (h : k ≤ k'),
      TowerStageData₂ ι n r T Q Pi' ∧ Gd k' E₀ N p ∧ SphIn Pi' ∧ Module.finrank ℚ k' = 2 * Module.finrank ℚ k ∧
      (∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ k' ∧ x ^ 2 = m) ∧ SplitAt Q k k' ∧ ∃ σ ∈ Gal k, σ ∉ Gal k' := by
  obtain ⟨X, fX, gX, hX⟩ := exY S.rep
  obtain ⟨k', i1, i2, m, δ, η, q, hU⟩ := (hQF k).1 {p} T X fX gX hG.unr
  obtain ⟨hle, Pi', S', sp⟩ := (FurtherClosedImplications.Crystallinity₂.WeightZeroBaseChange.st_step hGA1) hL hT S q gX.1 hX
  have hsa : SplitAt Q k k' := q.at' _ (q.spl p (by simp) Fact.out Q hQ hp)
  refine ⟨k', i1, i2, Pi', hle, S', ⟨hG.iq, hG.le.trans hle, hG.two, hU, hG.spl⟩, ?_, q.deg,
    ⟨m, δ, q.pr.1.prime.irreducible.not_isSquare, q.mem, by
      have := q.sq
      simpa using this⟩, hsa, ?_⟩
  · exact fun w hw => sp w (hS _ ((hL.2.2.2 k k' hle w (Classical.choice ((hL.2.2.1 k').2.2.1 w))).2.2.1 hw))
  · by_contra hc
    push Not at hc
    have e := q.idx
    rw [Subgroup.relIndex_eq_one.2 hc] at e
    omega
include hGA1 in
theorem _root_.FurtherClosedImplications.Crystallinity₂.CrystallineAuxiliary.cl (hL : PlaceSplittingProperties) (hQF : QuadraticStepExistence) (hC : CrB) (hT : ∀ l ∈ T, l.Prime) {E₀ : Fld}
    (hQ : Q.IsMaximal) (hp : (p : Zb) ∈ Q) (od : Odd n) (j : ℕ) :
    ∀ (k : Fld) [NumberField k] [IsCMField k] (Pi : Cusp k (Fin (n + 1))), TowerStageData₂ ι n r T Q Pi → Gd k E₀ (n + 1) p → SphIn Pi →
      2 * (n + 1) + 8 ≤ 2 ^ (j + 1) * Module.finrank ℚ k → UnitarySimilitudeShimura.CrisBox n k Q r := by
  induction j with
  | zero =>
    intro k _ _ Pi S hG hS hd
    obtain ⟨k', i1, i2, Pi', h, S', G', s', dg, rq, sa, σ, hσ, hn⟩ := (FurtherClosedImplications.Crystallinity₂.CrystallineAuxiliary.exists_real_quadratic_extension_splitAt₂ hGA1) hL hQF hT S hG hS hQ hp
    have := last hL hC hT h hG.le S' G' s' rq (by rw [dg]; simpa using hd) hQ hp sa hσ hn od
    exact (UnitarySimilitudeShimura.FromSplitPrimes.cris_iff (UnitarySimilitudeShimura.FromSplitPrimes.loc_eq h sa)).2 this
  | succ j ih =>
    intro k _ _ Pi S hG hS hd
    obtain ⟨k', i1, i2, Pi', h, S', G', s', dg, rq, sa, σ, hσ, hn⟩ := (FurtherClosedImplications.Crystallinity₂.CrystallineAuxiliary.exists_real_quadratic_extension_splitAt₂ hGA1) hL hQF hT S hG hS hQ hp
    have := ih k' Pi' S' G' s' (by
      rw [dg]
      rw [pow_succ] at hd
      linarith)
    exact (UnitarySimilitudeShimura.FromSplitPrimes.cris_iff (UnitarySimilitudeShimura.FromSplitPrimes.loc_eq h sa)).2 this
end
end TwistedDualForm
include hGA1 in
open ResidualFieldFrobenius TwistedDualForm in
theorem _root_.FurtherClosedImplications.Crystallinity₂.tOW : TOW := by
  intro hQF hL hCS hC k _ _ p _ ι n Pi r od rc wt rep irr fr w v hw hsph
  have hfin := (hCS k p ι (n + 1) Pi (fun _ => 1) (Nat.succ_pos n) rc).1
  have hb := hfin.and fr
  obtain ⟨T, hT1, -, hT3⟩ := (hL.2.2.1 k).2.2.2.2 _ (Filter.eventually_cofinite.1 hb)
  have hpv : (p : Zb) ∈ v.P := ((hL.2.2.1 k).2.2.2.1 w v p).1 hw
  have S : TowerStageData₂ ι n r T v.P Pi := by
    refine ⟨rc, wt, rep, irr, fun w' v' ho => ?_, fun w' v' e => ?_⟩
    · have := not_not.1 (hT3 w' v' ho)
      exact ⟨this.1, this.2 v'⟩
    · obtain rfl := (hL.2.2.1 k).2.1 _ _ v' v e
      exact hsph
  obtain ⟨R₀, hR₀⟩ := (hQF k).2
  obtain ⟨X, fX, gX, hX⟩ := exY rep
  obtain ⟨k', i1, i2, m, δ, η, q, h7, hU⟩ := hR₀ (R₀ ∪ insert p (Finset.range (n + 4)) ∪ T) T X
    (by intro x hx; simp [hx]) fX gX
  obtain ⟨hle, Pi', S', sp⟩ := (FurtherClosedImplications.Crystallinity₂.WeightZeroBaseChange.st_step hGA1) hL hT1 S q gX.1 hX
  have hm0 : 0 < m := q.pr.1.pos
  have hsq : δ ^ 2 = -(m : Qb) := by
    have := q.sq
    simpa using this
  have hE0 : IntermediateField.adjoin ℚ {δ} ≤ k' := IntermediateField.adjoin_le_iff.2 (by
    intro x hx
    rw [Set.mem_singleton_iff.1 hx]
    exact q.mem)
  have iq : ImaginaryQuadratic (IntermediateField.adjoin ℚ {δ}) := ⟨m, δ, hm0, hsq, rfl⟩
  have gd : Gd k' (IntermediateField.adjoin ℚ {δ}) (n + 1) p := by
    refine ⟨iq, hE0, ⟨m, δ, h7, IntermediateField.mem_adjoin_simple_self ℚ δ, hsq⟩, hU, ?_⟩
    intro l hl hor Q hQ' hlQ
    refine q.spl l ?_ hl Q hQ' hlQ
    rcases hor with h | h
    · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_range]
      left; right; right; omega
    · simp [h]
  have sph : SphIn Pi' := by
    intro w' hw'
    refine sp w' ?_
    by_contra hn
    obtain ⟨l, hl, hlw⟩ := S.cov hL _ hn
    let v' : UnitarySimilitudeShimura.Over k' w' := Classical.choice ((hL.2.2.1 k').2.2.1 w')
    obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k k' hle w' v'
    have hlv : (l : Zb) ∈ v'.P := hu ▸ ((hL.2.2.1 k).2.2.2.1 _ u l).1 hlw
    have h8 := q.spl l (by simp [hl]) (hT1 l hl) v'.P v'.max hlv
    have h9 := hL.2.1 k' _ w' v' iq hE0
    exact h9.2 (h9.1 h8) hw'
  have sa : SplitAt v.P k k' := q.at' _ (q.spl p (by simp) Fact.out v.P v.max hpv)
  have hf : 0 < Module.finrank ℚ k' := Module.finrank_pos
  have hd : 2 * (n + 1) + 8 ≤ 2 ^ (2 * (n + 1) + 8 + 1) * Module.finrank ℚ k' := by
    have h1 : 2 * (n + 1) + 8 < 2 ^ (2 * (n + 1) + 8) := Nat.lt_two_pow_self
    have h2 : 2 ^ (2 * (n + 1) + 8) ≤ 2 ^ (2 * (n + 1) + 8 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 2 * (n + 1) + 8 ≤ 2 ^ (2 * (n + 1) + 8 + 1) * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ hf
  exact (UnitarySimilitudeShimura.FromSplitPrimes.cris_iff (UnitarySimilitudeShimura.FromSplitPrimes.loc_eq hle sa)).2
    ((FurtherClosedImplications.Crystallinity₂.CrystallineAuxiliary.cl hGA1) hL hQF hC hT1 v.max hpv od (2 * (n + 1) + 8) k' Pi' S' gd sph hd)
end Crystallinity
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace Crystallinity
open UnitaryTraceFormula
namespace CrystallinityAssembly
variable (s : TwistedSpectralExpansion)
include s
include hGA1 in
theorem _root_.FurtherClosedImplications.Crystallinity₂.CrystallinityVariant.ev1 : EvenRankOnePlaceProgression := eV1 ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.in1 hGA1) s) ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.key hGA1) s) ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.up hGA1) s) ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.down hGA1) s) (FurtherClosedImplications.GaloisRepImplications.locc' hGA1)
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.Crystallinity₂.CrystallinityVariant.crT : CrT := cRT ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.in1 hGA1) s) ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.up hGA1) s) ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.down hGA1) s) (FurtherClosedImplications.GaloisRepImplications.locc' hGA1) ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.galC hGA1) s) galoisAlgebraicCharacter_holds eXC ((FurtherClosedImplications.Crystallinity₂.CrystallinityVariant.ev1 hGA1) s) fsK placeOfEmbeddingExists_holds (FurtherClosedImplications.Crystallinity₂.crystalline_of_supercuspidal_place hGA1 hCRe)
  crystallineLimitIrreducible_holds crystallineLimitWithCharacter_holds
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.Crystallinity₂.CrystallinityVariant.crB : CrB := cRB ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.in1 hGA1) s) mU2 twBox ((FurtherClosedImplications.Crystallinity₂.CrystallinityVariant.crT hGA1 hCRe) s)
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.Crystallinity₂.CrystallinityVariant.crystallineEvenRankCM_holds₂ : CrystallineEvenRankCM := (FurtherClosedImplications.Crystallinity₂.tOW hGA1) qF pLC (FurtherClosedImplications.GaloisRepImplications.conjugateSelfDualPolarisation_holds hGA1) ((FurtherClosedImplications.Crystallinity₂.CrystallinityVariant.crB hGA1 hCRe) s)
end CrystallinityAssembly
end Crystallinity
end
