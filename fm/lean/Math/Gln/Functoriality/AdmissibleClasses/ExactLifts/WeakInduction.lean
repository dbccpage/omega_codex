import Gln.Functoriality.AdmissibleClasses.ExactLifts.MonomialExactness
open NumberField Filter Polynomial
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleClasses.E.WeakInductionTempered
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction LocalLanglandsCorrespondence
open SolubleTowers.N (wS CharacterSystemRestriction IndS)
variable {k E : Fld} [NumberField k] [NumberField E]
theorem satake_trivialCharacter (I : AutomorphicTensorProduct.In) (w : AutomorphicTensorProduct.Pl E) : satI (CMBaseChange.heckeCharIsobaric (Hecke.one E)) w = {1} := by
  simp only [satI, CMBaseChange.heckeCharIsobaric, Multiset.singleton_bind]; exact AutomorphicTensorProduct.Ar.sat_one I w
theorem spherical_trivialCharacter (I : AutomorphicTensorProduct.In) (w : AutomorphicTensorProduct.Pl E) : SphI (CMBaseChange.heckeCharIsobaric (Hecke.one E)) w := fun π m => by
  rw [Multiset.mem_singleton.1 m]; exact MonomialExactness.sph_one I w
theorem unitary_trivialCharacter : AutomorphicTensorProduct.Unit (CMBaseChange.heckeCharIsobaric (Hecke.one E)) := fun π m => by
  rw [Multiset.mem_singleton.1 m]; exact AutomorphicTensorProduct.Ar.unitary_cusp_hecke_one
theorem finprod_places_over_eq_prod₂ (h : k ≤ E) (v : AutomorphicTensorProduct.Pl k) (f : AutomorphicTensorProduct.Pl E → ℂ[X]) :
    ∏ᶠ (w : AutomorphicTensorProduct.Pl E) (_ : und h w = v), f w = ∏ w ∈ ov h v, f w := by
  rw [← finprod_mem_coe_finset]
  congr 1; ext w; simp [BaseChangeAndInduction.mem_placesOver₆]
theorem tpR (I : AutomorphicTensorProduct.In) (h : k ≤ E) {R : Isob k} (uR : AutomorphicTensorProduct.Unit R) (wR : IsWeakAutomorphicInduction h (CMBaseChange.heckeCharIsobaric (Hecke.one E)) R) : CMBaseChange.IsTemperedAlmostEverywhere₃ R := by
  filter_upwards [CMBaseChange.eventually_unramifiedIn h] with v hU
  obtain ⟨sR, eR⟩ := SolubleTowers.wXa I k E h (CMBaseChange.heckeCharIsobaric (Hecke.one E)) R v unitary_trivialCharacter uR wR hU fun w _ => spherical_trivialCharacter I w
  refine ⟨sR, fun α hα => ?_⟩
  have a0 : α ≠ 0 := LocalLanglandsCorrespondence.pg.ne_zero_of_mem_satake_isobaric I sR α hα
  have ev : (eulerPolynomial₂ (satI R v)).eval α⁻¹ = 0 := by
    unfold eulerPolynomial₂
    rw [eval_multiset_prod]
    refine Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨_, Multiset.mem_map_of_mem _ hα, ?_⟩)
    simp [a0]
  rw [eR] at ev
  unfold CMBaseChange.inducedEulerFactor at ev
  rw [eval_prod] at ev
  obtain ⟨w, mw, hw⟩ := Finset.prod_eq_zero_iff.1 ev
  rw [satake_trivialCharacter I w] at hw
  have f0 := AutomorphicTensorProduct.fd_pos h w
  have : (α⁻¹) ^ fd h w = 1 := by
    simp [eulerPolynomial₂] at hw
    linear_combination -hw
  have n1 := Complex.norm_eq_one_of_pow_eq_one this f0.ne'
  rwa [norm_inv, inv_eq_one] at n1
theorem weakInduction_tensor_baseChange (h : k ≤ E) {R A B : Isob k} {A' : Isob E} (wR : IsWeakAutomorphicInduction h (CMBaseChange.heckeCharIsobaric (Hecke.one E)) R) (WT : IsWeakTensorProduct₂ R A B)
    (W : WBC h A A') (I : AutomorphicTensorProduct.In) : IsWeakAutomorphicInduction h A' B := by
  filter_upwards [wR, WT, (BaseChangeAndInduction.eventually_iff_forall_placesOver (h := h)).1 W] with v e1 e2 e3
  rw [finprod_places_over_eq_prod₂ h v] at e1 ⊢
  rw [e2, BaseChangeAndInduction.LocalBaseChange₃.eulerPoly_tensor_eq_prod_expand (ov h v) (fd h) (satI R v) (fun w => satI (CMBaseChange.heckeCharIsobaric (Hecke.one E)) w) (satI A v) e1]
  refine Finset.prod_congr rfl fun w m => ?_
  rw [satake_trivialCharacter I w, e3 w m, BaseChangeAndInduction.mem_placesOver₆.1 m]
  congr 2
  simp [tens]
theorem system_eq_induced_at_chosenPrime (WS : SolubleTowers.N.WsA) (S : SolubleTowers.N.SyA) (h : k ≤ E) {A : Isob k} {B : Isob E} (v : AutomorphicTensorProduct.Pl k) (e : CharacterInduction.AIv h B A v) :
    wS A (ptV k v).P = IndS k E (wS B) (ptV k v).P := by
  have hP := (ptV k v).max
  have sB := (WS E B 0).1
  have sI := ((S k E h (rank B) 0 (wS B) 0).1 sB).1
  have sA := (WS k A 0).1
  have hv : (PolarisedDeformation.pt k _ hP).v = v :=
    IsDedekindDomain.HeightOneSpectrum.ext ((PolarisedDeformation.pt k _ hP).ov.symm.trans (ptV k v).ov)
  funext g
  by_cases hg : g ∈ WW k (ptV k v).P
  · have D := SolubleTowers.SystemsOfFormsBasic.decomp_g h _ hP (fun w => mv (ptV k v) (ptV E w)) (fun w hw => by
      rw [hv] at hw
      have m := SolubleTowers.N.DeepCharacterCandidates.mv_spec h v w hw
      exact ⟨m.1, by rw [← m.2]; exact (ptV E w).ov⟩) (wS B) sB.2.2 hg
    rw [hv] at D
    show _ = ∑ᶠ t : Gal k ⧸ (Gal E).subgroupOf (Gal k), _
    rw [D, SolubleTowers.N.DeepCharacterCandidates.weilSystem_placePoint_eq_localChar]
    have e' : wI (ptV k v) A = _ := e
    rw [e', Finset.sum_apply]
    refine Finset.sum_congr rfl fun w hw => ?_
    have m := SolubleTowers.N.DeepCharacterCandidates.mv_spec h v w hw
    have hg' : g ∈ (ptV k v).W := hg
    rw [CharacterInduction.InducedCharacter₃, restrictConjCharacter_of_mem hg', inv_inv, ← m.2, SolubleTowers.N.DeepCharacterCandidates.weilSystem_placePoint_eq_localChar]
    rfl
  · rw [SolubleTowers.N.DeepCharacterCandidates.isCharacterSystem_eq_zero_of_not_mem sA hP hg, SolubleTowers.N.DeepCharacterCandidates.isCharacterSystem_eq_zero_of_not_mem sI hP hg]
end AdmissibleClasses.E.WeakInductionTempered
