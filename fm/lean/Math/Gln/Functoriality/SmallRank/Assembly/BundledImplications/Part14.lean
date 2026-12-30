import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part01
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part01
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part13
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part23
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part26
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part27
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part04
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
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
open AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers (hcj)
variable {c n : ℕ} {L M : Fld} [NumberField L] [NumberField M] {σ : Fin c → G}
  {l : ℕ} [Fact l.Prime] {θ : G → (Ol l)ˣ} {ι : Ql l ≃+* ℂ} {e' : ℕ} {w : Fin c → ℤ} {Φ : Set (Ideal Zb)}
  {W : Rep c (Ol l)} {χ : Cusp M (Fin 1)} {B : Cusp L (Fin (n * c))} {ρ : Rep n (Ol l)}
include hGA1 in
theorem _root_.BundledImplications.L.LF.E.IsobaricFrobeniusEigenvalues.conj_selfDual_of_mem_baseChange (S : da.Sp) (hnc : 0 < n * c) (cB : IsUnitaryConjSelfDual B) (h : L ≤ M)
    {C : Isob M} (uC : AutomorphicTensorProduct.Unit C) (bC : WBC h {cf B hnc} C) (hC : ∀ τ, isobaricInfinitesimalCharacter C τ = apM (n * c) 1) [IsCMField M] {π : AutomorphicTensorProduct.CF M}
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
  have ap : ∀ x ∈ π.f.inf (AutomorphicRepresentationsGL.coE i), ∃ k : ℕ, x = k - (((n * c : ℕ) : ℂ) - 1) / 2 := fun x hx =>
    mem_ap (Multiset.mem_of_le (hC _ ▸ le_inf hπ _) hx)
  have t := (BundledImplications.L.BundledAutomorphicImplications.Top.pInf hGA1) M (.inr inferInstance) ⟨π.1, π.2, uC π hπ⟩ ⟨AutomorphicRepresentationsGL.coE i, fun a ha b hb => by
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hb
    obtain ⟨k, rfl⟩ := ap x hx
    obtain ⟨k', rfl⟩ := ap y hy
    exact ⟨k - k', by simp⟩⟩
  have tc := UnitaryTraceFormula.TwistInfinitesimalCharacter.infinitesimalCharacter_conjugate_eq_neg π.f t.2.2 i fun x hx => by
    obtain ⟨k, rfl⟩ := ap x hx
    simp
  have fx : dF (cjF cc π) = π := by
    refine eq_of_inf (τ := AutomorphicRepresentationsGL.coE i) (hC _ ▸ OddAbelianUninduction.ap_nodup _) hπ (cl π hπ) ?_
    refine (UnitaryTraceFormula.TwistInfinitesimalCharacter.infinitesimalCharacter_conjugateDual π _).trans ?_
    rw [tc, Multiset.map_map]
    simp
  have t' : (π.f.cj cc).dual = π.f := eq_form_of_cuspForm_mk_eq (π := π) (x := (π.f.cj cc).dual) fx
  have e2 := congrArg Cusp.dual t'
  rwa [Cusp.dual_dual] at e2
end AutomorphyLifting.E.IsobaricFrobeniusEigenvalues
end
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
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
theorem _root_.BundledImplications.L.LF.E.IsobaricFrobeniusEigenvalues.exists_unitary_attached_conjSelfDual_twist₄ (S : da.Sp) (hD : BaseChangeAndInduction.Desc) (hG : GaloisRepresentationExistsEveryRank) (har : HarrisFieldsEveryRank c L M M L σ) (I : TensorProductLifting.IsInd L M σ θ W)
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
    (BundledImplications.L.LF.E.IsobaricFrobeniusEigenvalues.conj_selfDual_of_mem_baseChange hGA1) S hnc w0.1 h uC bC (inf_C S hnc w0 h tLM uC bC) (mem j)⟩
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
theorem _root_.BundledImplications.L.LF.E.IsobaricFrobeniusEigenvalues.unindG' (S : da.Sp) (hD : BaseChangeAndInduction.Desc) (hG : GaloisRepresentationExistsEveryRank) : T.UninducingAbelianExtension := by
  intro l n c e' _ L M _ _ σ ι Φ w θ W χ B ρ har fil hn ee w0 att rep _ iM
  obtain ⟨κ, rfl⟩ := AutomorphicRepresentationsGL.exists_hecke χ
  have ez : hf n + 2 * (e' : ℤ) = hf (n * c) := by simp only [hf]; omega
  have hnc : 0 < n * c := Nat.mul_pos hn har.pos
  have h := har.le
  have tLM : FieldTower₃ L M := har.twr
  have uκ := κ.unitary_iff.1 fil.conjSelfDual₂.1
  obtain ⟨C, uC, bC⟩ := da.exists_weakBaseChange_of_fieldTower S tLM h _ (kb3.unitary_singleton_of_unitary hnc w0.1.1)
  obtain ⟨Ψ, i, uΨ, attΨ, -, csi⟩ := (BundledImplications.L.LF.E.IsobaricFrobeniusEigenvalues.exists_unitary_attached_conjSelfDual_twist₄ hGA1) S hD hG har fil.ind hn hnc ee w0 att rep iM h tLM uC bC uκ fil.att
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
theorem _root_.BundledImplications.L.LF.E.T.unindG (I : PolarisedDeformation.IsobaricInputs) (hG : E.GaloisRepresentationExistsEveryRank) (hAt : E.At) : AutomorphyLifting.E.T.UninducingAbelianExtension := (BundledImplications.L.LF.E.IsobaricFrobeniusEigenvalues.unindG' hGA1) I.sp I.desc hG
end AutomorphyLifting.E.T
end
end
