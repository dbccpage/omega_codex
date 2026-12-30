import Gln.Functoriality.SmallRank.AutomorphicForms.InductionCuspidality.BaseChangeDecomposition
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SmoothPoints
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Main
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb isobaricInfinitesimalCharacter)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphyLifting.OddAbelianUninduction
open PolarisedDeformation PolarisedDeformation.hv AutomorphyLifting.BaseChangeDistinctCuspForms
variable {c n e : ℕ} {L M : Fld} [NumberField L] [NumberField M] {σ : Fin c → G}
  {l : ℕ} [Fact l.Prime] {θ : G → (Ol l)ˣ} {ι : Ql l ≃+* ℂ} {e' : ℕ} {w : Fin c → ℤ}
  {W : Rep c (Ol l)} {χ : Cusp M (Fin 1)} {B : Cusp L (Fin (n * c))} {ρ : Rep n (Ol l)}

lemma ap_nodup (N : ℕ) : (apM N 1).Nodup := by
  refine Multiset.Nodup.map (fun i j h => ?_) (Multiset.nodup_range N)
  simpa using h

theorem countG (S : da.Sp) (hD : BaseChangeAndInduction.Desc) (har : HarrisFields c L M M L σ) (I : TensorProductLifting.IsInd L M σ θ W)
    (hnc : 0 < n * c) (w0 : W0 B) {z : ℤ} (att : IsAttachedIntegerExponent B ι z (tn ρ W)) (h : L ≤ M) (t : FieldTower₃ L M) {C : Isob M}
    (uC : AutomorphicTensorProduct.Unit C) (bC : WBC h {cf B hnc} C) : C.Nodup ∧ Multiset.card C = c ∧ ∀ π ∈ C, π.rk = n := by
  obtain ⟨_, -⟩ := fd_cm M har.fdM
  have u₀ := kb3.unitary_singleton_of_unitary hnc w0.1.1
  have h0 : ∀ g ∈ Gal L, g ∉ Gal M → (gen (tn ρ W) g).val.trace = 0 := fun g hg hn => by
    have : (gen W g).val.trace = 0 := by
      have t : ∑ i, (W g).val i i = 0 := tr_W har I hg hn
      show ∑ i, (algebraMap (Ol l) (Ql l)) ((W g).val i i) = 0
      rw [← map_sum, t, map_zero]
    rw [kf.generic_tensorRep, ka.tensorRep_val₃, ka.trace_kr₂, this, mul_zero]
  obtain ⟨τ⟩ : Nonempty (M →+* ℂ) := inferInstance
  have nC : C.Nodup := by
    refine nodup_of_bind (S := fun π : AutomorphicTensorProduct.CF M => π.f.inf τ) (fun π h0 => ?_) ?_
    · have := inf_card π.f τ
      rw [show π.f.inf τ = 0 from h0, Multiset.card_zero] at this
      exact π.2.ne this
    · have := ap_nodup (n * c)
      rwa [← inf_C S hnc w0 h t uC bC τ] at this
  have cC : Multiset.card C = c := by
    have := isobaricInner_tower_eq_relIndex_mul S t h (AutomorphicRepresentationsGL.isRep_genericFibre att.1) h0 u₀ uC (hasFrobenius_of_isAttachedIntegerExponent hnc att) bC
    rwa [isobaricInner_self_eq_card_of_nodup nC, isobaricInner_self_eq_card_of_nodup (Multiset.nodup_singleton _), rel_c har, Multiset.card_singleton, mul_one] at this
  obtain ⟨b, mb⟩ := Multiset.card_pos_iff_exists_mem.1 (cC ▸ har.odd.pos : 0 < Multiset.card C)
  have rk : ∀ π ∈ C, π.rk = b.rk := fun π m => by
    obtain ⟨g, -, rfl⟩ := conjugate_of_mem_baseChange_tower S hD t h (harrisField_normal_over_quadratic har) u₀ uC bC mb m
    rfl
  have rC : AutomorphicTensorProduct.rank C = n * c := (((S.wops L M h _ 0 _ 0).2 bC).2.1).trans (by simp [AutomorphicTensorProduct.rank])
  have r2 : AutomorphicTensorProduct.rank C = b.rk * c := by
    rw [AutomorphicTensorProduct.rank, Multiset.map_congr rfl rk, Multiset.map_const', Multiset.sum_replicate, cC, smul_eq_mul, mul_comm]
  have e1 : b.rk = n := Nat.eq_of_mul_eq_mul_right har.odd.pos (r2.symm.trans rC)
  exact ⟨nC, cC, fun π m => (rk π m).trans e1⟩

theorem exists_cusp_attached_twist_mem_oddDegree (S : da.Sp) (hD : BaseChangeAndInduction.Desc) (hG : GaloisRepresentationExistsOddRank) (har : HarrisFields c L M M L σ) (I : TensorProductLifting.IsInd L M σ θ W)
    (odd : Odd n) (hnc : 0 < n * c) (ee : (e + e' : ℤ) = hf (n * c)) (w0 : W0 B) (att : IsAttachedIntegerExponent B ι (hf (n * c)) (tn ρ W))
    (rep : IsRep (Gal L) ρ) (iM : Irr (Gal M) (gen ρ)) (h : L ≤ M)
    (tLM : FieldTower₃ L M) {C : Isob M} (uC : AutomorphicTensorProduct.Unit C) (bC : WBC h {cf B hnc} C) {κ : Hecke M} (uκ : BaseChangeAndInduction.UH κ)
    (aκ : IsAttachedIntegerExponent κ.cusp ι e' (c1 θ)) : ∃ (Ψ : Cusp M (Fin n)) (i : Fin c), Ψ.Unitary ∧ IsAttachedIntegerExponent Ψ ι e ρ ∧
      cf (Ψ.tw (kj κ σ i)) odd.pos ∈ C ∧ IsUnitaryConjSelfDual (Ψ.tw (kj κ σ i)) := by
  have hn := odd.pos
  have hc : 0 < c := har.odd.pos
  have fM := har.fdM
  obtain ⟨nC, cC, rk⟩ := countG S hD har I hnc w0 att h tLM uC bC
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
end AutomorphyLifting.OddAbelianUninduction

namespace AutomorphyLifting.T
open PolarisedDeformation PolarisedDeformation.hv AutomorphyLifting.BaseChangeDistinctCuspForms AutomorphyLifting.OddAbelianUninduction
theorem unindG' (S : da.Sp) (hD : BaseChangeAndInduction.Desc) (hG : GaloisRepresentationExistsOddRank) : UninducingOddDegree := by
  intro l n c e _ L M _ _ σ ι e' w θ W χ B ρ har fil odd ee w0 att rep _ iM
  obtain ⟨κ, rfl⟩ := AutomorphicRepresentationsGL.exists_hecke χ
  have hn := odd.pos
  have hnc : 0 < n * c := Nat.mul_pos hn har.odd.pos
  have h := har.le
  have tLM : FieldTower₃ L M := hu.tower_of_odd_steps har.twr
  have uκ := κ.unitary_iff.1 fil.conjSelfDual₂.1
  obtain ⟨C, uC, bC⟩ := da.exists_weakBaseChange_of_fieldTower S tLM h _ (kb3.unitary_singleton_of_unitary hnc w0.1.1)
  obtain ⟨Ψ, i, uΨ, attΨ, -, csi⟩ := exists_cusp_attached_twist_mem_oddDegree S hD hG har fil.ind odd hnc ee w0 att rep iM h tLM uC bC uκ fil.att
  have fT : AutomorphicRepresentationsGL.HasFr M ι (gen (tn ρ W)) (tI C ((e : ℤ) + e')) := by
    have := hasFrobenius_of_weakBaseChange h (AutomorphicRepresentationsGL.isRep_genericFibre att.1) (hasFrobenius_of_isAttachedIntegerExponent hnc att) bC
    rwa [← ee] at this
  have eC : C = ∑ j, AutomorphicTensorProduct.twI (kj κ σ j) {cf Ψ hn} := dec (e := e) (e' := e') S (harrisField_normal_over_quadratic har) (fun j => (har.mem j).1) har.rep
    fil.ind h (hu.isRep_mono (Gal_anti h) rep) (hu.isRep_mono (Gal_anti h) fil.rep) uκ fil.att
    (kb3.unitary_singleton_of_unitary hn uΨ) uC (hasFrobenius_of_isAttachedIntegerExponent hn attΨ) fT
  exact ⟨Ψ, isUnitaryConjSelfDual_of_twist_conjHecke har fil.conjSelfDual₂ uΨ i csi, attΨ, sumset_infinityType_eq_progression har fil hn (inf_C S hnc w0 h tLM uC bC) eC⟩

theorem unindG (I : PolarisedDeformation.IsobaricInputs) (hG : AutomorphyLifting.GaloisRepresentationExistsOddRank) : AutomorphyLifting.T.UninducingOddDegree := unindG' I.sp I.desc hG
end AutomorphyLifting.T
