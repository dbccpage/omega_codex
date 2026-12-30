import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.BaseChangeSupport
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SmoothPoints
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

lemma orb_eq (τ : M ≃+* M) (d : ℕ) (b : AutomorphicTensorProduct.CF M) :
    orb τ d {b} = (Multiset.range d).map fun j => (cjF τ)^[j] b := by
  have it : ∀ j : ℕ, (cjF τ)^[j] b = cjF (τ ^ j) b := fun j => by
    induction j with
    | zero => rw [pow_zero, cuspFormConj_one]; rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih, cuspFormConj_conj, pow_succ]
  simp only [it]
  exact sum_single (Finset.range d) fun j => cjF (τ ^ j) b

lemma orb_nodup {τ : M ≃+* M} (hd : d.Prime) (h1 : τ ^ d = 1) {b : AutomorphicTensorProduct.CF M} (ne : cjI τ {b} ≠ {b}) :
    (orb τ d {b}).Nodup := by
  have it : ∀ j : ℕ, (cjF τ)^[j] b = cjF (τ ^ j) b := fun j => by
    induction j with
    | zero => rw [pow_zero, cuspFormConj_one]; rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih, cuspFormConj_conj, pow_succ]
  have hper : Function.IsPeriodicPt (cjF τ) d b := by
    show (cjF τ)^[d] b = b
    rw [it, h1, cuspFormConj_one]
  have hmin : Function.minimalPeriod (cjF τ) b = d := by
    rcases (Nat.dvd_prime hd).1 hper.minimalPeriod_dvd with h | h
    · exact absurd (congrArg (fun x => ({x} : Isob M)) (Function.minimalPeriod_eq_one_iff_isFixedPt.1 h)) ne
    · exact h
  rw [orb_eq]
  refine Multiset.Nodup.map_on (fun i hi j hj h => ?_) (Multiset.nodup_range d)
  exact Function.iterate_injOn_Iio_minimalPeriod (by rw [Set.mem_Iio, hmin]; exact Multiset.mem_range.1 hi)
    (by rw [Set.mem_Iio, hmin]; exact Multiset.mem_range.1 hj) h

theorem count0 (S : da.Sp) (hD : BaseChangeAndInduction.Desc) (har : HarrisFields c L M M L σ) (st : Step d L M) (I : TensorProductLifting.IsInd L M σ θ W)
    (hnc : 0 < n * c) (uB : B.Unitary) {z : ℤ} (att : IsAttachedIntegerExponent B ι z (tn ρ W)) (h : L ≤ M) {C : Isob M} (uC : AutomorphicTensorProduct.Unit C)
    (bC : WBC h {cf B hnc} C) : C.Nodup ∧ Multiset.card C = c ∧ ∀ π ∈ C, π.rk = n := by
  obtain ⟨⟨⟨_, u⟩, _, u'⟩, s, τ, η, Cy⟩ := step_cyc st
  have hd := st.2.2.1
  have dc : d = c := (rel_step Cy hd).symm.trans (rel_c har)
  have u₀ := kb3.unitary_singleton_of_unitary hnc uB
  have h0 : ∀ g ∈ Gal L, g ∉ Gal M → (gen (tn ρ W) g).val.trace = 0 := fun g hg hn => by
    have : (gen W g).val.trace = 0 := by
      have t : ∑ i, (W g).val i i = 0 := tr_W har I hg hn
      show ∑ i, (algebraMap (Ol l) (Ql l)) ((W g).val i i) = 0
      rw [← map_sum, t, map_zero]
    rw [kf.generic_tensorRep, ka.tensorRep_val₃, ka.trace_kr₂, this, mul_zero]
  have stb := tw_stab S Cy hd u₀ (AutomorphicRepresentationsGL.isRep_genericFibre att.1) (hasFrobenius_of_isAttachedIntegerExponent hnc att) h0
  obtain ⟨b, -, eC, ne, -⟩ := ((hD L M d s τ η Cy hd u u').1 (cf B hnc) C u₀ uC bC).2 stb
  have cC : Multiset.card C = c := by rw [eC, BaseChangeAndInduction.TwistActionPoleCount.card_orb, Multiset.card_singleton, mul_one, dc]
  have rk : ∀ π ∈ C, π.rk = b.rk := fun π m => by
    rw [eC] at m
    obtain ⟨j, -, mj⟩ := Multiset.mem_sum.1 m
    obtain ⟨π₁, m₁, rfl⟩ := exists_eq_conj_of_mem_isobaricConj mj
    obtain rfl := Multiset.mem_singleton.1 m₁
    rfl
  have rC : AutomorphicTensorProduct.rank C = n * c := (((S.wops L M h _ 0 _ 0).2 bC).2.1).trans (by simp [AutomorphicTensorProduct.rank])
  have r2 : AutomorphicTensorProduct.rank C = b.rk * c := by
    rw [AutomorphicTensorProduct.rank, Multiset.map_congr rfl rk, Multiset.map_const', Multiset.sum_replicate, cC, smul_eq_mul, mul_comm]
  have e1 : b.rk = n := Nat.eq_of_mul_eq_mul_right har.odd.pos (r2.symm.trans rC)
  exact ⟨eC ▸ orb_nodup hd (BaseChangeAndInduction.TwistActionPoleCount.sig_pow Cy) ne, cC, fun π m => (rk π m).trans e1⟩

lemma inf_C (S : da.Sp) (hnc : 0 < n * c) (w0 : W0 B) (h : L ≤ M) (t : FieldTower₃ L M) {C : Isob M} (uC : AutomorphicTensorProduct.Unit C)
    (bC : WBC h {cf B hnc} C) (τ : M →+* ℂ) : isobaricInfinitesimalCharacter C τ = apM (n * c) 1 := by
  rw [(da.spherical_and_infinitesimal_up_tower S t h _ _ (kb3.unitary_singleton_of_unitary hnc w0.1.1) uC bC).1 τ]
  simp only [isobaricInfinitesimalCharacter, Multiset.singleton_bind]
  exact hu.infinitesimalCharacter_of_weight_zero w0.2 _

lemma regularAlgebraic_of_mem_isobaric (fM : Fd M) (odd : Odd n) (oc : Odd c) {C : Isob M} (hC : ∀ τ, isobaricInfinitesimalCharacter C τ = apM (n * c) 1)
    {f : Cusp M (Fin n)} (m : cf f odd.pos ∈ C) : f.IsRegularAlgebraic := by
  obtain ⟨_, -⟩ := fd_cm M fM
  refine regularAlgebraic_of_infChar_int_nodup f odd (inf_card f) fun τ => int_sub (odd.mul oc) (t := 0) ?_
  have : f.inf τ ≤ apM (n * c) 1 := by
    rw [← hC τ]
    obtain ⟨C₁, rfl⟩ := Multiset.exists_cons_of_mem m
    simp only [isobaricInfinitesimalCharacter, Multiset.cons_bind]
    exact Multiset.le_add_right _ _
  simpa using this

lemma sumset_infinityType_eq_progression (har : HarrisFields c L M M L σ) {κ : Hecke M} (fil : Fil L M M L σ ι e' w ∅ θ W κ.cusp) (hn : 0 < n) {C : Isob M}
    (hC : ∀ τ, isobaricInfinitesimalCharacter C τ = apM (n * c) 1) {Ψ : Cusp M (Fin n)} (eC : C = ∑ j, AutomorphicTensorProduct.twI (kj κ σ j) {cf Ψ hn}) (φ : Qb →+* ℂ) :
    multisetSumset (Ψ.inf (rsC M φ)) (Finset.univ.val.map fun j => ((e' - w j : ℤ) : ℂ)) = apM (n * c) 1 := by
  obtain ⟨_, -⟩ := fd_cm M har.fdM
  obtain ⟨bb, hbb⟩ := fil.inf
  have e1 : ∀ j, (kj κ σ j).cusp.inf (rsC M φ) = {bb (φ.comp (σ j : Qb →+* Qb))} := fun j => by
    rw [infChar_conjHecke_eq_comp (harrisField_normal_over_quadratic har) (fun j => (har.mem j).1), (hbb _).1]
  rw [← hC (rsC M φ), eC, ← (hbb φ).2, ← hi.sum_multisetSumset_singleton, isobaricInfinitesimalCharacter, da.multiset_bind_finset_sum₄]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← e1 j]
  exact ((Multiset.singleton_bind _ _).trans (da.inf_tw Ψ _ _)).symm
end AutomorphyLifting.BaseChangeDistinctCuspForms
