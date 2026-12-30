import Gln.Functoriality.SmallRank.AutomorphicForms.InductionCuspidality.BaseChangeDecomposition
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Main
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb isobaricInfinitesimalCharacter)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphyLifting.BaseChangeDistinctCuspForms
open PolarisedDeformation PolarisedDeformation.hv
variable {c n e d : ℕ} {L M : Fld} [NumberField L] [NumberField M] {σ : Fin c → G}
  {l : ℕ} [Fact l.Prime] {θ : G → (Ol l)ˣ} {ι : Ql l ≃+* ℂ} {e' : ℕ} {w : Fin c → ℤ}
  {W : Rep c (Ol l)} {χ : Cusp M (Fin 1)} {B : Cusp L (Fin (n * c))} {ρ : Rep n (Ol l)}

theorem exists_unitary_attached_conjSelfDual_twist (S : da.Sp) (hD : BaseChangeAndInduction.Desc) (hG : GaloisRepresentationExistsOddRank) (har : HarrisFields c L M M L σ) (st : Step d L M) (I : TensorProductLifting.IsInd L M σ θ W)
    (odd : Odd n) (hnc : 0 < n * c) (ee : (e + e' : ℤ) = hf (n * c)) (w0 : W0 B) (att : IsAttachedIntegerExponent B ι (hf (n * c)) (tn ρ W))
    (rep : IsRep (Gal L) ρ) (iM : Irr (Gal M) (gen ρ)) (h : L ≤ M)
    (tLM : FieldTower₃ L M) {C : Isob M} (uC : AutomorphicTensorProduct.Unit C) (bC : WBC h {cf B hnc} C) {κ : Hecke M} (uκ : BaseChangeAndInduction.UH κ)
    (aκ : IsAttachedIntegerExponent κ.cusp ι e' (c1 θ)) : ∃ (Ψ : Cusp M (Fin n)) (i : Fin c), Ψ.Unitary ∧ IsAttachedIntegerExponent Ψ ι e ρ ∧
      cf (Ψ.tw (kj κ σ i)) odd.pos ∈ C ∧ IsUnitaryConjSelfDual (Ψ.tw (kj κ σ i)) := by
  have hn := odd.pos
  have hc : 0 < c := har.odd.pos
  have fM := har.fdM
  obtain ⟨nC, cC, rk⟩ := count0 S hD har st I hnc w0.1.1 att h uC bC
  obtain ⟨p, ep⟩ := enum cC
  have mp : ∀ j, p j ∈ C := fun j => ep ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val j)
  choose q hq using fun j => form_of (rk _ (mp j)) hn
  obtain ⟨_, -⟩ := fd_cm M fM
  have mem : ∀ j, cf (q j) hn ∈ C := fun j => hq j ▸ mp j
  have cs : ∀ j, IsUnitaryConjSelfDual (q j) := fun j => ⟨uC _ (mem j), inferInstance,
    complexConj_eq_dual_of_mem_baseChange S hD har hnc (odd.mul har.odd) w0.1 h uC bC nC cC (mem j)⟩
  have G := fun j => (hG l n M ι (q j) odd fM (cs j)
    (regularAlgebraic_of_mem_isobaric fM odd har.odd (inf_C S hnc w0 h tLM uC bC) (mem j))).1
  choose R aR sR using G
  set a : ℤ := hf n - (e + e') with ha
  have fR := fun j => (ka.isAttachedIntegerExponent_iff.1 (aR j)).2.2
  have rR := fun j => AutomorphicRepresentationsGL.isRep_genericFibre (aR j).1
  have Fj := fun j => (AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps n l M ι _ _ inferInstance (rR j) (fR j)).2.2.2.2.1 a
  have fU : ∀ j, AutomorphicRepresentationsGL.HasFr M ι (AutomorphicRepresentationsGL.twE (gen (R j)) a) (ka.tF (q j) (e + e')) := fun j =>
    (AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps n l M ι _ _ inferInstance (Fj j).1 (Fj j).2.2).2.1 _ ⟨∅, fun P _ _ => tF_map_mul_qq_zpow _ _ _ _⟩
  have fT : AutomorphicRepresentationsGL.HasFr M ι (gen (tn ρ W)) (tI C (e + e')) := by
    have := hasFrobenius_of_weakBaseChange h (AutomorphicRepresentationsGL.isRep_genericFibre att.1) (hasFrobenius_of_isAttachedIntegerExponent hnc att) bC
    rwa [← ee] at this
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
    rw [frobeniusEigenvalues_eq_sum_of_eq_map hn ep hq _ hP', da.multiset_map_finset_sum₂₃, Multiset.sum_sum, pow_one] at t1
    refine t1.trans ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have t2 := ka.trace_pow_eq_sum_of_charpoly ι.toRingHom ((a2 j (Finset.mem_univ _)).2 φ hφ) 1
    rw [pow_one] at t2
    exact t2.symm
  have hθ : IsHom (Gal M) θ := c1_hom aκ.1
  have N := harrisField_normal_over_quadratic har
  have hσ := fun j => (har.mem j).1
  have rρ : IsRep (Gal M) ρ := hu.isRep_mono (Gal_anti h) rep
  have hTh := fun i => θj_hom N hσ hθ i
  have hT := fun i => tw_hom (hTh i) rρ
  have iT := fun i => hu.irr_tw (θj θ σ i) iM
  have le2 : L ≤ M := hu.le_of_fieldTower₂ (hu.tower_of_odd_steps har.twr)
  have hs : ∀ g ∈ Gal M, ∑ i, (gen (TensorProductLifting.tw ρ (θj θ σ i)) g).val.trace = (gen (tn ρ W) g).val.trace := fun g hg => by
    rw [kf.generic_tensorRep, ka.tensorRep_val₃, ka.trace_kr₂, da.ind_diag N le2 hσ (hi.harrisFields_existsUnique_coset har) (hi.harrisFields_isInduced_intermediate har I) hg, Matrix.trace_diagonal,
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
  have at₁ := attached_of_twist S hn (Fj j).1 (fU j) rρ (c1_hom' (hTh i)) (iT i) (hT i) tr (hasFr_kj S N hσ aκ i)
  have uj : BaseChangeAndInduction.UH (kj κ σ i) := fun x => uκ _
  refine ⟨(q j).tw ((kj κ σ i).pow (-1)), i, BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ _ (fun y => ?_) (cs j).1, at₁, ?_, ?_⟩
  · simp [AutomorphicRepresentationsGL.Hecke.pow, uj y]
  · rw [tw_inv_tw]; exact mem j
  · rw [tw_inv_tw]; exact cs j
end AutomorphyLifting.BaseChangeDistinctCuspForms

namespace AutomorphyLifting.T
open PolarisedDeformation PolarisedDeformation.hv AutomorphyLifting.BaseChangeDistinctCuspForms
theorem uninduceCyclicStep_of_descent (S : da.Sp) (hD : BaseChangeAndInduction.Desc) (hG : GaloisRepresentationExistsOddRank) : UninduceCyclicStep := by
  intro l n c d e _ L M _ _ σ ι e' w θ W χ B ρ har st fil odd ee w0 att rep _ iM
  obtain ⟨κ, rfl⟩ := AutomorphicRepresentationsGL.exists_hecke χ
  have hn := odd.pos
  have hnc : 0 < n * c := Nat.mul_pos hn har.odd.pos
  have h := har.le
  have tLM : FieldTower₃ L M := .single ⟨d, st⟩
  have uκ := κ.unitary_iff.1 fil.conjSelfDual₂.1
  obtain ⟨C, uC, bC⟩ := da.exists_weakBaseChange_of_fieldTower S tLM h _ (kb3.unitary_singleton_of_unitary hnc w0.1.1)
  obtain ⟨Ψ, i, uΨ, attΨ, -, csi⟩ := exists_unitary_attached_conjSelfDual_twist S hD hG har st fil.ind odd hnc ee w0 att rep iM h tLM uC bC uκ fil.att
  have fT : AutomorphicRepresentationsGL.HasFr M ι (gen (tn ρ W)) (tI C ((e : ℤ) + e')) := by
    have := hasFrobenius_of_weakBaseChange h (AutomorphicRepresentationsGL.isRep_genericFibre att.1) (hasFrobenius_of_isAttachedIntegerExponent hnc att) bC
    rwa [← ee] at this
  have eC : C = ∑ j, AutomorphicTensorProduct.twI (kj κ σ j) {cf Ψ hn} := dec (e := e) (e' := e') S (harrisField_normal_over_quadratic har) (fun j => (har.mem j).1) har.rep
    fil.ind h (hu.isRep_mono (Gal_anti h) rep) (hu.isRep_mono (Gal_anti h) fil.rep) uκ fil.att
    (kb3.unitary_singleton_of_unitary hn uΨ) uC (hasFrobenius_of_isAttachedIntegerExponent hn attΨ) fT
  exact ⟨Ψ, isUnitaryConjSelfDual_of_twist_conjHecke har fil.conjSelfDual₂ uΨ i csi, attΨ, sumset_infinityType_eq_progression har fil hn (inf_C S hnc w0 h tLM uC bC) eC⟩

set_option linter.unusedVariables false in
theorem uninduceCyclicStep_of_InS (I : PolarisedDeformation.IsobaricInputs) (hG : AutomorphyLifting.GaloisRepresentationExistsOddRank) (hAt : PolarisedDeformation.K.At) (hUp : PolarisedDeformation.K.Up) (hLo : PolarisedDeformation.K.Lo) : AutomorphyLifting.T.UninduceCyclicStep :=
  uninduceCyclicStep_of_descent I.sp I.desc hG
end AutomorphyLifting.T
