import Gln.Functoriality.AdmissibleClasses.ExactLifts.MonomialSums
open NumberField Filter Polynomial
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AdmissibleClasses.E.MonomialExactness
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction LocalLanglandsCorrespondence
open SolubleTowers.N (wS CharacterSystemRestriction)
variable {k E : Fld} [NumberField k] [NumberField E]
theorem monEx (I : AutomorphicTensorProduct.In) (Z : SupercuspidalCorrespondenceExists) (hR : SolubleTowers.N.SpanningFamilyReciprocity) (hS : ∀ P hP, Span (Fam k P hP)) (h : k ≤ E) (bc : BCw h)
    {Q : Ideal Zb} (hQ : Q.IsMaximal) (hD : Dec Q ⊓ Gal k ≤ Gal E) {T : Isob k} {F : Multiset (UnitaryHeckeCharacterOver k)} (R : Real T (RR F))
    {T' : Isob E} (uT' : AutomorphicTensorProduct.Unit T') (W : WBC h T T') : wI (PolarisedDeformation.pt E Q hQ) T' = restrictConjCharacter (PolarisedDeformation.pt E Q hQ).W 1 (wI (PolarisedDeformation.pt k Q hQ) T) := by
  have spE := MonomialBaseChange.span_up I h bc hQ hD (hS Q hQ)
  obtain ⟨F', eF⟩ := LocalLanglandsCorrespondence.tg.res_F LocalLanglandsCorrespondence.M.mr h F
  have R' := LocalLanglandsCorrespondence.realises_restrict_of_weakBaseChange h W uT' R eF
  have m : ((sP T' Q hQ, RR F' Q) : SupportCharacterPair (PolarisedDeformation.pt E Q hQ)) ∈ Fam E Q hQ := ⟨T', F', R', rfl⟩
  have r := hR (PolarisedDeformation.pt E Q hQ) (psi _) (Fam E Q hQ) (LocalLanglandsCorrespondence.M.pg I E Q hQ) spE _ (Sp.base _ m)
  rw [(LocalLanglandsCorrespondence.t3s.isobaricChar_eq_sum_bind_support Z (PolarisedDeformation.pt E Q hQ) T').trans r.2.symm, AdmissibleField.TensorSphericalPlaces.weilCharacter_eq_of_realizes I Z hR hS hQ R, eF Q hQ]
theorem monomial_tests_separate (I : AutomorphicTensorProduct.In) (hR : SolubleTowers.N.SpanningFamilyReciprocity) (Z : SupercuspidalCorrespondenceExists) (hS : ∀ P hP, Span (Fam k P hP)) (v : AutomorphicTensorProduct.Pl k) :
    CharacterInduction.SeparatesCharacters (ptV k v) {τ | ∃ (T : Isob k) (F : Multiset (UnitaryHeckeCharacterOver k)), Real T (RR F) ∧ τ = CharacterInduction.wV T v} := by
  have t : CharacterInduction.SeparatesCharacters (PolarisedDeformation.pt k (ptV k v).P (ptV k v).max)
      {τ | ∃ (T : Isob k) (F : Multiset (UnitaryHeckeCharacterOver k)), Real T (RR F) ∧ τ = CharacterInduction.wV T v} := fun n n' θ θ' i i' e => by
    refine virtualInductionSum_of_inputs.eq_of_pair LocalLanglandsCorrespondence.galA (LocalLanglandsCorrespondence.M.pg I k _ _) (hS _ _) i i' ?_
    rintro _ ⟨T, F, R, rfl⟩
    exact e _ ⟨T, F, R, (AdmissibleField.TensorSphericalPlaces.weilCharacter_eq_of_realizes I Z hR hS _ R).symm.trans (CharacterInduction.wI_pt_eq_wV T v)⟩
  exact ParameterRestrictionInduction₂.pt_eq (ptV k v) ▸ t
theorem conj_of (h : k ≤ E) {P Q : Ideal Zb} (hP : P.IsMaximal) (hQ : Q.IsMaximal)
    (e : (PolarisedDeformation.pt k Q hQ).v = (PolarisedDeformation.pt k P hP).v) : ∃ t ∈ Gal k, Q = t⁻¹ • P := by
  have := hP.isPrime; have := hQ.isPrime
  have e3 : P.under (𝓞 k) = Q.under (𝓞 k) := (PolarisedDeformation.pt k P hP).ov.trans ((congrArg (·.asIdeal) e).symm.trans (PolarisedDeformation.pt k Q hQ).ov.symm)
  obtain ⟨g, hg, eg⟩ := trans_primes k P Q e3
  exact ⟨g⁻¹, (Gal k).inv_mem hg, by rw [inv_inv]; exact eg⟩
theorem dec_conj {P : Ideal Zb} {t g : G} (hg : g ∈ Dec (t⁻¹ • P)) : t * g * t⁻¹ ∈ Dec P := by
  have : g • t⁻¹ • P = t⁻¹ • P := hg
  show (t * g * t⁻¹) • P = P
  rw [mul_smul, mul_smul, this, smul_inv_smul]
theorem sph_one (I : AutomorphicTensorProduct.In) (w : AutomorphicTensorProduct.Pl E) : ((Hecke.one E).cusp.loc w).Sph := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, cl2, -⟩ := I.glob E 1 (Hecke.one E).cusp w one_pos
  have l1 : lch (Hecke.one E) w = 1 := MonoidHom.ext fun x => (Hecke.loc_apply (Hecke.one E) w x).trans rfl
  have e : localComponentClass (Hecke.one E).cusp w = ch 1 := by
    rw [BaseChangeAndInduction.CuspFormLocalComponents₂.loc_uniq _ w (Hecke.isLoc (Hecke.one E) w)]
    have := tw_cl (x := ptV E w) (lch (Hecke.one E) w) (AutomorphicRepresentationsGL.triv (AutomorphicComparison.GLv (Fin 1) w))
    refine this.symm.trans ?_
    rw [l1, tw_one]; exact AutomorphicTensorProduct.Ar.cl_triv1
  exact (cl2 {0} (by rw [e, Multiset.map_singleton, BaseChangeAndInduction.nu_zero]; exact (cuspidal_charClass continuous_const).supp) (by simp)).1
end AdmissibleClasses.E.MonomialExactness
