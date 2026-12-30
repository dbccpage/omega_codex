import Gln.Functoriality.SmallRank.Assembly.EndTheorems.Part03
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part02
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part07
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part10
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part11
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part13
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part15
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb isobaricInfinitesimalCharacter ipI)
open WeilDeligneTheory (ptV chQ)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphyLifting.X.BaseChangeMembersRegular
open AutomorphyLifting.E AutomorphyLifting.E.IsobaricFrobeniusEigenvalues
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil
open PolarisedDeformation.hv hiding tI tw_stab hasFrobenius_of_weakBaseChange isobaricInner_tower_eq_relIndex_mul frobeniusEigenvalues_isobaric_sum dec frobeniusEigenvalues_isobaric_singleton hasFrobenius_of_isAttachedIntegerExponent frobeniusEigenvalues_eq_sum_of_eq_map attached_of_twist harrisField_normal_over_quadratic rel_c tr_W isUnitaryConjSelfDual_of_twist_conjHecke comm_cc regularAlgebraic_of_infChar_int_nodup
open HalfExponentBaseChange (sq tF sq_ne sq_add sq_two sq_pow isAttachedHalfExponent_iff)
open AutomorphyLifting.OddAbelianUninduction (ap_nodup)
open AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers (hcj)
variable {c n : ℕ} {L M : Fld} [NumberField L] [NumberField M] {σ : Fin c → G}
  {l : ℕ} [Fact l.Prime] {θ : G → (Ol l)ˣ} {ι : Ql l ≃+* ℂ} {e' : ℕ} {w : HodgeTateWeightFamily l}
  {W : Rep c (Ol l)} {χ : Cusp M (Fin 1)} {B : Cusp L (Fin (n * c))} {ρ : Rep n (Ol l)}
include hGA1 in
theorem _root_.FurtherClosedImplications.LF.X.BaseChangeMembersRegular.conj_eq_dual_of_mem (S : da.Sp) (hnc : 0 < n * c) (cB : IsUnitaryConjSelfDual B) (h : L ≤ M)
    {C : Isob M} (uC : AutomorphicTensorProduct.Unit C) (bC : WBC h {cf B hnc} C) (hC : ∀ τ, IsRegularAlgebraicExponents (n * c) (isobaricInfinitesimalCharacter C τ)) [IsCMField M] {π : AutomorphicTensorProduct.CF M}
    (hπ : π ∈ C) : π.f.cj (IsCMField.complexConj M).toRingEquiv = π.f.dual := by
  obtain ⟨uB, _, eB⟩ := cB
  set cc := (IsCMField.complexConj M).toRingEquiv with hcc
  obtain ⟨c₀, hc₀⟩ := ke.conj_ex
  obtain ⟨-, -, d, -, cjb, -⟩ := (S.wops L M h _ 0 _ 0).2 bC
  have cb := cjb (IsCMField.complexConj L).toRingEquiv cc fun x => Subtype.ext
    ((AutomorphicRepresentationsGL.La.cc_eq hc₀ _).trans (AutomorphicRepresentationsGL.La.cc_eq hc₀ x).symm)
  have e0 : cjI (IsCMField.complexConj L).toRingEquiv {cf B hnc} = AutomorphicTensorProduct.dualI {cf B hnc} :=
    congrArg (fun x => ({cf x hnc} : Isob L)) eB
  rw [e0] at cb
  have e1 : cjI cc C = AutomorphicTensorProduct.dualI C := da.weakBaseChange_unique₃ S (da.unitary_isobaricConj _ uC) (BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricDual uC) cb d
  have cl : ∀ π ∈ C, dF (cjF cc π) ∈ C := fun π m => by
    have : cjF cc π ∈ AutomorphicTensorProduct.dualI C := e1 ▸ Multiset.mem_map_of_mem _ m
    obtain ⟨π₁, m₁, e⟩ := Multiset.mem_map.1 this
    have e' : dF π₁ = cjF cc π := e
    rw [← e', cuspFormDual_dual]; exact m₁
  obtain ⟨φ₀⟩ : Nonempty (M →+* ℂ) := inferInstance
  let i : AutomorphicRepresentationsGL.CP M := ⟨InfinitePlace.mk φ₀, IsTotallyComplex.isComplex _⟩
  have ap : ∀ x ∈ π.f.inf (AutomorphicRepresentationsGL.coE i), ∃ k : ℤ, x = k - (((n * c : ℕ) : ℂ) - 1) / 2 := fun x hx =>
    (hC _).2 x (Multiset.mem_of_le (le_inf hπ _) hx)
  have t := (ClosedImplications.AutomorphicImplications.Top.pInf hGA1) M (.inr inferInstance) ⟨π.1, π.2, uC π hπ⟩ ⟨AutomorphicRepresentationsGL.coE i, fun a ha b hb => by
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hb
    obtain ⟨k, rfl⟩ := ap x hx
    obtain ⟨k', rfl⟩ := ap y hy
    exact ⟨k - k', by simp⟩⟩
  have tc := UnitaryTraceFormula.TwistInfinitesimalCharacter.infinitesimalCharacter_conjugate_eq_neg π.f t.2.2 i fun x hx => by
    obtain ⟨k, rfl⟩ := ap x hx
    simp
  have fx : dF (cjF cc π) = π := by
    refine eq_of_inf (τ := AutomorphicRepresentationsGL.coE i) (hC _).1 hπ (cl π hπ) ?_
    refine (UnitaryTraceFormula.TwistInfinitesimalCharacter.infinitesimalCharacter_conjugateDual π _).trans ?_
    rw [tc, Multiset.map_map]
    simp
  have t' : (π.f.cj cc).dual = π.f := eq_form_of_cuspForm_mk_eq (π := π) (x := (π.f.cj cc).dual) fx
  have e2 := congrArg Cusp.dual t'
  rwa [Cusp.dual_dual] at e2
include hGA1 in
theorem _root_.FurtherClosedImplications.LF.X.BaseChangeMembersRegular.exists_unitary_attached_conjSelfDual_twist₃ (S : da.Sp) (hD : BaseChangeAndInduction.Desc) (hG : E.GaloisRepresentationExistsEveryRank) (har : HarrisFieldsEveryRank c L M M L σ) (I : TensorProductLifting.IsInd L M σ θ W)
    (hn : 0 < n) (hnc : 0 < n * c) (ee : n + 2 * e' = n * c) (cB : IsUnitaryConjSelfDual B) (att : IsAttachedHalfExponent B ι (hf (n * c)) (tn ρ W))
    (rep : IsRep (Gal L) ρ) (iM : Irr (Gal M) (gen ρ)) (h : L ≤ M)
    (tLM : FieldTower₃ L M) {C : Isob M} (uC : AutomorphicTensorProduct.Unit C) (bC : WBC h {cf B hnc} C) (hC : ∀ τ, IsRegularAlgebraicExponents (n * c) (isobaricInfinitesimalCharacter C τ)) {κ : Hecke M} (uκ : BaseChangeAndInduction.UH κ)
    (aκ : PolarisedDeformation.IsAttachedIntegerExponent κ.cusp ι e' (c1 θ)) : ∃ (Ψ : Cusp M (Fin n)) (i : Fin c), Ψ.Unitary ∧ IsAttachedHalfExponent Ψ ι (hf n) ρ ∧
      cf (Ψ.tw (kj κ σ i)) hn ∈ C ∧ IsUnitaryConjSelfDual (Ψ.tw (kj κ σ i)) := by
  have ez : hf n + 2 * (e' : ℤ) = hf (n * c) := by simp only [hf]; omega
  have hc : 0 < c := har.pos
  have fM := har.fdM
  obtain ⟨nC, cC, rk⟩ := countW S hD har I hnc cB att h tLM uC bC hC
  obtain ⟨p, ep⟩ := enum cC
  have mp : ∀ j, p j ∈ C := fun j => ep ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val j)
  choose q hq using fun j => form_of (rk _ (mp j)) hn
  obtain ⟨_, -⟩ := fd_cm M fM
  have mem : ∀ j, cf (q j) hn ∈ C := fun j => hq j ▸ mp j
  have cs : ∀ j, IsUnitaryConjSelfDual (q j) := fun j => ⟨uC _ (mem j), inferInstance,
    (FurtherClosedImplications.LF.X.BaseChangeMembersRegular.conj_eq_dual_of_mem hGA1) S hnc cB h uC bC hC (mem j)⟩
  have G := fun j => (hG l n M ι (q j) hn fM (cs j)
    (regularAlgebraic_of_mem_of_regularAlgebraicExponents fM hn ee hC (mem j))).1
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
theorem _root_.FurtherClosedImplications.LF.X.BaseChangeMembersRegular.unindW' (S : da.Sp) (hD : BaseChangeAndInduction.Desc) (hG : E.GaloisRepresentationExistsEveryRank) : AutomorphyLifting.X.UninductionAnyWeight := by
  intro l n c e' _ L M _ _ σ ι w θ W χ B ρ har fil hn ee cB raB att rep _ iM
  obtain ⟨κ, rfl⟩ := AutomorphicRepresentationsGL.exists_hecke χ
  have ez : hf n + 2 * (e' : ℤ) = hf (n * c) := by simp only [hf]; omega
  have hnc : 0 < n * c := Nat.mul_pos hn har.pos
  have h := har.le
  have tLM : FieldTower₃ L M := har.twr
  have uκ := κ.unitary_iff.1 fil.conjSelfDual₂.1
  obtain ⟨C, uC, bC⟩ := da.exists_weakBaseChange_of_fieldTower S tLM h _ (kb3.unitary_singleton_of_unitary hnc cB.1)
  have hC : ∀ τ, IsRegularAlgebraicExponents (n * c) (isobaricInfinitesimalCharacter C τ) := fun τ => by
    rw [infI_eq_inf_comp_of_weakBaseChange S hnc cB h tLM uC bC]
    exact nodup_inf_of_regularAlgebraic raB _
  obtain ⟨Ψ, i, uΨ, attΨ, -, csi⟩ := (FurtherClosedImplications.LF.X.BaseChangeMembersRegular.exists_unitary_attached_conjSelfDual_twist₃ hGA1) S hD hG har fil.ind hn hnc ee cB att rep iM h tLM uC bC hC uκ fil.att
  have fT : AutomorphicRepresentationsGL.HasFr M ι (gen (tn ρ W)) (tI C (hf n + 2 * e')) := by
    have := hasFr_of_weakBaseChange h (AutomorphicRepresentationsGL.isRep_genericFibre att.1) (hasFr_of_isAttachedHalfExponent hnc att) bC
    rwa [← ez] at this
  have eC : C = ∑ j, AutomorphicTensorProduct.twI (kj κ σ j) {cf Ψ hn} := dec (e := hf n) (e' := e') S (normal_of_harrisFields har) (fun j => (har.mem j).1) har.rep
    fil.ind h (hu.isRep_mono (Gal_anti h) rep) (hu.isRep_mono (Gal_anti h) fil.rep) uκ fil.att
    (kb3.unitary_singleton_of_unitary hn uΨ) uC (hasFr_of_isAttachedHalfExponent hn attΨ) fT
  have tl : ∀ φ : Qb →+* ℂ, multisetSumset (Ψ.inf (rsC M φ)) (wD ι e' w φ) = B.inf (rsC L φ) := fun φ => by
    rw [sumM_inf_wD_eq_infI har fil hn eC φ, infI_eq_inf_comp_of_weakBaseChange S hnc cB h tLM uC bC]
    exact congrArg B.inf (RingHom.ext fun x => rfl)
  obtain ⟨_, -⟩ := fd_cm M har.fdM
  have raΨ : Ψ.IsRegularAlgebraic := by
    refine regularAlgebraic_of_nodup_inf Ψ fun τ => ?_
    obtain ⟨Φ, hΦ⟩ := AutomorphicRepresentationsGL.La.ext_emb (τ)
    have e1 : rsC M Φ = τ := RingHom.ext hΦ
    rw [← e1]
    have H := nodup_inf_of_regularAlgebraic raB (rsC L Φ)
    rw [← tl Φ] at H
    obtain ⟨bb, hbb⟩ := fil.inf
    obtain ⟨b, hb⟩ : ∃ b, b ∈ wD ι e' w Φ := by
      rw [← (hbb Φ).2]
      exact ⟨_, Multiset.mem_map_of_mem _ (Finset.mem_univ_val (⟨0, har.pos⟩ : Fin c))⟩
    refine ⟨nodup_left_of_nodup_sumM H.1 hb, fun x hx => ?_⟩
    obtain ⟨k, hk⟩ := H.2 (x + b) (mem_sumM.2 ⟨x, hx, b, hb, rfl⟩)
    obtain ⟨k', rfl⟩ := exists_intCast_of_mem_wD hb
    refine ⟨k - k' - e', ?_⟩
    have : ((n * c : ℕ) : ℂ) = (n : ℂ) + 2 * (e' : ℂ) := by rw [← ee]; push_cast; ring
    rw [this] at hk
    push_cast
    linear_combination hk
  exact ⟨Ψ, conjSelfDual_of_conjSelfDual_twist har fil.conjSelfDual₂ uΨ i csi, raΨ, attΨ, tl⟩
end AutomorphyLifting.X.BaseChangeMembersRegular
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace AutomorphyLifting.X
include hGA1 in
set_option linter.unusedVariables false in
theorem _root_.FurtherClosedImplications.LF.X.unindW (I : PolarisedDeformation.IsobaricInputs) (hG : E.GaloisRepresentationExistsEveryRank) (hAt : E.At) : AutomorphyLifting.X.UninductionAnyWeight := (FurtherClosedImplications.LF.X.BaseChangeMembersRegular.unindW' hGA1) I.sp I.desc hG
end AutomorphyLifting.X
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace AutomorphyLifting.X
open AutomorphicTensorProduct.TensorProductFromCohomology
variable (s : UnitaryTraceFormula.TwistedSpectralExpansion)
include s
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.LF.X.galX : E.GaloisRepresentationExistsEveryRank := (FurtherClosedImplications.LF.E.galS hGA1) ((FurtherClosedImplications.LF.E.inp hGA1 hCRe) s)
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.LF.X.udX : E.UnitaryFormsExistEveryRank := (FurtherClosedImplications.LF.E.ud hGA1) ((FurtherClosedImplications.LF.E.inp hGA1 hCRe) s)
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.LF.X.crystallineWeightBounds_holds₂ : CrystallineWeightBounds := crystallineWeightBounds_of ((FurtherClosedImplications.Crystallinity₂.CrystallinityVariant.crW hGA1 hCRe) s) Crystallinity.residually_multiplicity_free_statement
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.LF.X.aut : AutOfW := autOfW ((FurtherClosedImplications.LF.X.galX hGA1 hCRe) s) _root_.TameTaylorWilesSystems.finIdx (_root_.TameTaylorWilesSystems.uComm _root_.TameTaylorWilesSystems.finIdx) _root_.TameTaylorWilesSystems.jac
  _root_.TameTaylorWilesSystems.T.psi _root_.TameTaylorWilesSystems.T.principalSeriesOfTraces_holds global_property_holds
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.LF.X.g4S : G4W := g4W ((FurtherClosedImplications.LF.X.udX hGA1 hCRe) s) ((FurtherClosedImplications.LF.X.aut hGA1 hCRe) s) AutomorphyLifting.LR.interpolation_holds bf E.at' lifting_auxiliary_first_holds global_property_holds fieldConstructions_unconditional lifting_auxiliary_third_holds
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.LF.X.s1S : MinimalSystemAnyWeightDeepLevel := minimalSystemAnyWeightDeepLevel_of_finiteIndex ((FurtherClosedImplications.LF.X.udX hGA1 hCRe) s) ((FurtherClosedImplications.LF.X.aut hGA1 hCRe) s) E.taylorWilesSystemExistsEveryRank_holds E.T.out0_holds _root_.TameTaylorWilesSystems.finIdx E.at' global_property_holds fieldConstructions_unconditional
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.LF.X.sxS : IharaSystemAnyWeight := iharaSystemAnyWeight_of_iwahoriBlockCharacter ((FurtherClosedImplications.LF.X.udX hGA1 hCRe) s) ((FurtherClosedImplications.LF.X.aut hGA1 hCRe) s) sysTx E.T.out0_holds ((FurtherClosedImplications.LF.X.g4S hGA1 hCRe) s) _root_.TameTaylorWilesSystems.finIdx
  (_root_.TameTaylorWilesSystems.uComm _root_.TameTaylorWilesSystems.finIdx) _root_.TameTaylorWilesSystems.jac _root_.TameTaylorWilesSystems.T.psi E.at' global_property_holds unitaryCuspSmallCentres_holds _root_.TameTaylorWilesSystems.T.formsFreeBaseChange_holds
  _root_.TameTaylorWilesSystems.h1 _root_.TameTaylorWilesSystems.ParahoricCharacters.blkIw lifting_auxiliary_first_holds
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.LF.X.raiseS : LevelRaisingWithDrift := raise patching_local_products ((FurtherClosedImplications.LF.X.sxS hGA1 hCRe) s) uni (patchedSupportRaising_of_coproduct PolarisedDeformation.C.copIrr PolarisedDeformation.C.copFlat) box _root_.TameTaylorWilesSystems.TameRingJordanTypes.tDim
  _root_.TameTaylorWilesSystems.chi _root_.TameTaylorWilesSystems.tameGal ((FurtherClosedImplications.LF.X.galX hGA1 hCRe) s)
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.LF.X.first_lifting_unipotent_type_of_spectral : L1U := l1U patching_local_products ((FurtherClosedImplications.LF.X.sxS hGA1 hCRe) s) uni box (AutomorphyLifting.T.suppV_of_copIrr PolarisedDeformation.C.copIrr) _root_.TameTaylorWilesSystems.TameRingJordanTypes.tDim _root_.TameTaylorWilesSystems.chi
  _root_.TameTaylorWilesSystems.tameGal ((FurtherClosedImplications.LF.X.galX hGA1 hCRe) s) PerfectRingCohomology.dimLe
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.LF.X.first_lifting_any_weight_of_spectral : L1W := l1W RankTwoModularityLifting.LI.patchMain ((FurtherClosedImplications.LF.X.s1S hGA1 hCRe) s) box (AutomorphyLifting.T.suppV_of_copIrr PolarisedDeformation.C.copIrr) (AutomorphyLifting.T.smoothUnramifiedPoint_of_tameGalois _root_.TameTaylorWilesSystems.tameGal)
  ((FurtherClosedImplications.LF.X.galX hGA1 hCRe) s) E.at' exponent_finite_place_holds
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.LF.X.first_lifting_variant_of_spectral : L1A := l1A RankTwoModularityLifting.LI.patchMain ((FurtherClosedImplications.LF.X.s1S hGA1 hCRe) s) ((FurtherClosedImplications.LF.E.cr hGA1 hCRe) ((FurtherClosedImplications.LF.E.inp hGA1 hCRe) s)) (tameLiftingRingDimension_of_tameGalois _root_.TameTaylorWilesSystems.tameGal) PerfectRingCohomology.boxCrystallineQuotientExists_holds PerfectRingCohomology.boxEta
  PerfectRingCohomology.dimLe ((FurtherClosedImplications.LF.X.galX hGA1 hCRe) s)
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.LF.X.exact_weights_odd_step : ExactWeightsOddStep := exactWeightsOddStep_of_tower ((FurtherClosedImplications.LF.X.first_lifting_variant_of_spectral hGA1 hCRe) s) fil inW AutomorphyLifting.T.adT bf tw ((FurtherClosedImplications.LF.X.galX hGA1 hCRe) s) E.at' lifting_auxiliary_third_holds lifting_auxiliary_first_holds PolarisedDeformation.K.sim PolarisedDeformation.H.imUp fieldConstructions_unconditional
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.LF.X.unW : UninductionAnyWeight := (FurtherClosedImplications.LF.X.unindW hGA1) lifting_first_hypotheses_hold ((FurtherClosedImplications.LF.X.galX hGA1 hCRe) s) E.at'
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.LF.X.harris_step_any_weight : HsW := hsW ((FurtherClosedImplications.LF.X.first_lifting_any_weight_of_spectral hGA1 hCRe) s) ((FurtherClosedImplications.LF.X.exact_weights_odd_step hGA1 hCRe) s) hsb inW ((FurtherClosedImplications.LF.X.unW hGA1 hCRe) s) wtEx ((FurtherClosedImplications.LF.X.crystallineWeightBounds_holds₂ hGA1 hCRe) s) bf ((FurtherClosedImplications.LF.X.galX hGA1 hCRe) s) E.at' lifting_auxiliary_third_holds lifting_auxiliary_first_holds fieldConstructions_unconditional
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.LF.X.harris_step_unipotent_type : HsU :=
  hsU ((FurtherClosedImplications.LF.X.first_lifting_unipotent_type_of_spectral hGA1 hCRe) s) ((FurtherClosedImplications.LF.X.exact_weights_odd_step hGA1 hCRe) s) hsb inW ((FurtherClosedImplications.LF.X.unW hGA1 hCRe) s) wtEx ((FurtherClosedImplications.LF.X.crystallineWeightBounds_holds₂ hGA1 hCRe) s) bf ((FurtherClosedImplications.LF.X.galX hGA1 hCRe) s) E.at' lifting_auxiliary_third_holds lifting_auxiliary_first_holds tyt fieldConstructions_unconditional global_property_holds
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.LF.X.lifting_any_weight : LiftW := anyWeightLifting_of_tower ((FurtherClosedImplications.LF.E.w2 hGA1) ((FurtherClosedImplications.LF.E.inp hGA1 hCRe) s)) ((FurtherClosedImplications.LF.X.harris_step_any_weight hGA1 hCRe) s) ((FurtherClosedImplications.LF.E.tower_descent hGA1) ((FurtherClosedImplications.LF.E.inp hGA1 hCRe) s)) (FurtherClosedImplications.LF.potentiallyIwahoriLevel_holds₂ hGA1) bf tw E.at' wtEx lifting_auxiliary_third_holds lifting_auxiliary_first_holds
  lifting_first_hypotheses_hold.kill fieldConstructions_unconditional PolarisedDeformation.H.imUp
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.LF.X.lifting_monodromy : LiftM := liftM_of ((FurtherClosedImplications.LF.E.w2 hGA1) ((FurtherClosedImplications.LF.E.inp hGA1 hCRe) s)) ((FurtherClosedImplications.LF.X.raiseS hGA1 hCRe) s) ((FurtherClosedImplications.LF.X.harris_step_unipotent_type hGA1 hCRe) s) ((FurtherClosedImplications.LF.X.crystallineWeightBounds_holds₂ hGA1 hCRe) s) ((FurtherClosedImplications.LF.E.tower_descent hGA1) ((FurtherClosedImplications.LF.E.inp hGA1 hCRe) s)) (FurtherClosedImplications.LF.potentiallyIwahoriLevel_holds₂ hGA1) bf DworkFamily.T.grothendieckQuasiUnipotence_holds
  DworkFamily.T.ju _root_.TameTaylorWilesSystems.tameGal E.at' wtEx lifting_auxiliary_third_holds lifting_auxiliary_first_holds lifting_first_hypotheses_hold.kill fieldConstructions_unconditional PolarisedDeformation.H.imUp
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.LF.X.lifting_any_weight_cm_field : LiftWF := liftWF_of ((FurtherClosedImplications.LF.X.lifting_any_weight hGA1 hCRe) s) (FurtherClosedImplications.LF.E.upFS hGA1) ((ModusPonensForm.LL.LocalLanglandsConsequences.op hGA1)).op4.op1.dn ((FurtherClosedImplications.LF.X.galX hGA1 hCRe) s) E.at' SP_unitaryIsobaricStrongMultiplicityOne
  weakLiftFormalProperties_holds ((ModusPonensForm.LL.LocalLanglandsConsequences.op hGA1)).bcW global_property_holds exponent_finite_place_holds BaseChangeAndInduction.Main.archimedeanBaseChange_holds AutomorphicTensorProduct.places AutomorphicTensorProduct.splitF
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.LF.X.lifting_monodromy_cm_field : LiftMF := liftMF_of ((FurtherClosedImplications.LF.X.lifting_monodromy hGA1 hCRe) s) (FurtherClosedImplications.LF.E.upFS hGA1) ((ModusPonensForm.LL.LocalLanglandsConsequences.op hGA1)).op4.op1.dn ((FurtherClosedImplications.LF.X.galX hGA1 hCRe) s) E.at' SP_unitaryIsobaricStrongMultiplicityOne
  weakLiftFormalProperties_holds ((ModusPonensForm.LL.LocalLanglandsConsequences.op hGA1)).bcW global_property_holds exponent_finite_place_holds BaseChangeAndInduction.Main.archimedeanBaseChange_holds AutomorphicTensorProduct.places AutomorphicTensorProduct.splitF
include hGA1 in
theorem _root_.FurtherClosedImplications.LF.X.any_weight_main_theorem_of_spectral : SemisimpleAttachedRepresentations := thmB'_of (FurtherClosedImplications.FurtherAutomorphicImplications.automorphic_half_thmB0 hGA1) ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.galoisTotallyRealSelfDual_holds₂ hGA1) s)
end AutomorphyLifting.X
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity.H
open AutomorphicTensorProduct.TensorProductFromCohomology AutomorphyLifting AutomorphyLifting.E
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.H.residualPotAutomorphyPrimeField_holds : ResidualPotAutomorphyPrimeField₂ :=
  residualPotAutomorphyPrimeField_of_baseChange BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ BaseChangeAndInduction.Main.glob MoretBaillyTheory.twistedModularCurvePoint_holds (FurtherClosedImplications.ModularityImplications.modFld hGA1 hCoh hSBg) G.lgK G.intersectionSolubleTotallyReal_holds cmCurveTorsionFieldSoluble_holds chebotarevDegreeOne_holds (ClosedImplications.FirstModularityImplications.bcX hGA1) (cuspCMOf chebotarevDegreeOne_holds)
variable (s : UnitaryTraceFormula.TwistedSpectralExpansion)
include s
include hGA1 hCoh hSBg hCRe in
theorem _root_.FurtherClosedImplications.ModularityImplications.H.serreAny : SerreAny := (FurtherClosedImplications.ModularityImplications.H.serre_of hGA1 hCoh hSBg hCRe) s hsb dimP crDet ptI ptR
include hGA1 hCoh hSBg hCRe in
theorem _root_.FurtherClosedImplications.ModularityImplications.H.fontaineMazur_statement_holds₂ : FontaineMazurWeightTwo := fontaineMazurAnyRamificationImplication_holds ((FurtherClosedImplications.LF.X.lifting_monodromy_cm_field hGA1 hCRe) s) G.lgK ((FurtherClosedImplications.ModularityImplications.G.egU hGA1 hCRe) s) ((FurtherClosedImplications.ModularityImplications.G.solU hGA1 hCoh hCRe) s) (FurtherClosedImplications.ModularityImplications.H.residualPotAutomorphyPrimeField_holds hGA1 hCoh hSBg)
include hGA1 hCoh hSBg hCRe in
theorem _root_.FurtherClosedImplications.ModularityImplications.H.liftG3 : LiftG3 := potCrystallineLiftOfLocalPoints_holds SerreNebentypus.kw localComponentAtL_holds localComponentAwayFromL_holds (SerreNebentypus.locBOf KhareWintenbergerLifts.locB) SerreNebentypus.nebentypusInertiaDichotomy_holds ((FurtherClosedImplications.ModularityImplications.H.finC hGA1 hCRe) s hsb) G.lgK
  ((FurtherClosedImplications.ModularityImplications.G.residualPotentialAutomorphy_primeField hGA1 hCoh hSBg) G.lgK G.intersectionSolubleTotallyReal_holds) ptI ptR ptV
include hGA1 hCoh hSBg hCRe in
theorem _root_.FurtherClosedImplications.ModularityImplications.H.serreAll : SerreAll := serreAllOf ((FurtherClosedImplications.ModularityImplications.H.liftG3 hGA1 hCoh hSBg hCRe) s) ((FurtherClosedImplications.ModularityImplications.H.fontaineMazur_statement_holds₂ hGA1 hCoh hSBg hCRe) s) twU psiEx (FurtherClosedImplications.ModularityImplications.DescentAndLifting.formT hGA1) weightTwoIffInfinitesimalCharacter_holds mdlEx
end TotallyRealModularity.H
end
