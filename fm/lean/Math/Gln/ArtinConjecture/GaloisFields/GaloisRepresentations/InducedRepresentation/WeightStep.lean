import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedRepresentation.LeastWeight
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical Pointwise
open DworkFamily.St ArtinGalois.Data RegularReciprocity.PadicHodgeComparison
noncomputable section
namespace ArtinGaloisProofs.B3tau
open ArtinGaloisProofs.InducedHodgeTateWeightStep (gal_iff mem_gal_sqrtField_iff₃ gal_sup gal_le IsDeRhamWithHodgeTateWeights ht_ind exists_cc cc_inv cc_neg prime_pos map_neg_stepWeights
  one_ext places)
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {S : InductionData p d2} {d3 : I3 p d1 d2} {κ : ℕ}

theorem E_le_k : d2.E ≤ d2.k := le_sup_left.trans le_sup_left

theorem twist {F : Fld} (fd : FiniteDimensional ℚ F) {P : Ideal Zb} {j : Qb →+* Ql p} (hj : Ind j P)
    {ψ χ : Rep p 1} (hχ : IsRep F χ) (hu : ∀ g ∈ Ine P ⊓ Gal F, χ g = 1) :
    (IsCrystallineRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j ψ) → IsCrystallineRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j (mulR ψ χ))) ∧
    (IsDeRhamLocalRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j ψ) → IsDeRhamLocalRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j (mulR ψ χ))) ∧
    (∀ γ M, IsDeRhamLocalRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j ψ) → HasHodgeTateWeightMultiset (localGaloisSubgroup j F P) (pullbackToLocalGalois j ψ) γ M →
      HasHodgeTateWeightMultiset (localGaloisSubgroup j F P) (pullbackToLocalGalois j (mulR ψ χ)) γ M) := by
  have C := ctx p
  have rL := isRepL_of C fd hj hχ
  obtain ⟨cr, ht⟩ := C.law.unr 1 _ _ rL fun g hg d => by
    have i : res j g ∈ Ine P := (C.tr.ine P j g hj).2 d
    exact hu _ ⟨i, (mem_locR.1 hg).2⟩
  have T := C.law.tens 1 1 (localGaloisSubgroup j F P) (pullbackToLocalGalois j ψ) (pullbackToLocalGalois j χ) (pullbackToLocalGalois j (mulR ψ χ)) fun g _ => by
    ext x y
    fin_cases x; fin_cases y
    simp [pullbackToLocalGalois, mulR, Matrix.mul_apply, Matrix.kroneckerMap_apply]
    congr <;> exact Subsingleton.elim _ _
  refine ⟨fun c => T.1 c cr, fun d => T.2.1 d (C.law.cris_dR _ _ _ cr), fun γ M d h => ?_⟩
  have := (T.2.2 (C.law.hodgeTateOfDeRham _ _ _ d) (C.law.hodgeTateOfDeRham _ _ _ (C.law.cris_dR _ _ _ cr))).2 γ M _ h (ht γ)
  have e : ∀ N : Multiset ℤ, (N.bind fun a => (Multiset.replicate 1 (0 : ℤ)).map (a + ·)) = N := fun N => by
    induction N using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp only [Multiset.cons_bind, ih]; simp [Multiset.singleton_add]
  rw [e] at this
  exact this


section step
variable (S d3 κ) (g₀ g₁ : AbsGaloisRat) {ψ : Rep p 1}

theorem complexConj_conj_mem_gal_inducingField {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) {g : AbsGaloisRat} (hg : g ∈ Gal S.InducingField) : c⁻¹ * g * c ∈ Gal S.InducingField := by
  rw [cc_inv hc]; exact S.complexConj_mul_mul_mem_gal_inducingField hc hg

theorem ht_neg' (htp : ∀ Q j, Ind j Q → (∀ x ∈ d2.E, j x = d3.j x) →
      IsDeRhamWithHodgeTateWeights (localGaloisSubgroup j S.InducingField Q) (pullbackToLocalGalois j ψ) fun γ => {-(w S d3 κ g₀ g₁ ((γ : Ql p →+* Ql p).comp j))})
    (anti : ∀ c, RegularReciprocity.St.IsComplexConjugationElement c → ∀ g ∈ Gal S.InducingField, ψ (c * g * c) = (ψ g)⁻¹)
    {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) {Q : Ideal Zb} {j : Qb →+* Ql p} (hj : Ind j Q)
    (e : ∀ x ∈ d2.E, j (c x) = d3.j x) :
    IsDeRhamWithHodgeTateWeights (localGaloisSubgroup j S.InducingField Q) (pullbackToLocalGalois j ψ)
      fun γ => {w S d3 κ g₀ g₁ ((γ : Ql p →+* Ql p).comp (j.comp (c : Qb →+* Qb)))} := by
  have C := ctx p
  have h := (htp _ _ (ind_comp hj c) e).move (H' := localGaloisSubgroup j S.InducingField Q)
    (ρ' := pullbackToLocalGalois (j.comp (c : Qb →+* Qb)) ψ) (open_loc C S.InducingField hj S.finiteDimensional_inducingField)
    (fun g hg => mem_locR.2 (by
      rw [res_comp']
      exact ⟨dec_conj c (mem_locR.1 hg).1, complexConj_conj_mem_gal_inducingField S hc (mem_locR.1 hg).2⟩)) (fun g _ => rfl)
  have h2 := h.dual (τ := pullbackToLocalGalois j ψ) fun g hg => one_ext (by
    have hi : c⁻¹ * res j g * c = c * res j g * c := by rw [cc_inv hc]
    have h1 : pullbackToLocalGalois (j.comp (c : Qb →+* Qb)) ψ g = (ψ (res j g))⁻¹ := by
      show ψ _ = _
      rw [res_comp', hi]
      exact anti c hc _ (mem_locR.1 hg).2
    rw [h1, inv_inv]
    rfl)
  simpa only [Multiset.map_singleton, neg_neg] using h2

theorem step (hψ : IsRep S.InducingField ψ)
    (htp : ∀ Q j, Ind j Q → (∀ x ∈ d2.E, j x = d3.j x) →
      IsDeRhamWithHodgeTateWeights (localGaloisSubgroup j S.InducingField Q) (pullbackToLocalGalois j ψ) fun γ => {-(w S d3 κ g₀ g₁ ((γ : Ql p →+* Ql p).comp j))})
    (anti : ∀ c, RegularReciprocity.St.IsComplexConjugationElement c → ∀ g ∈ Gal S.InducingField, ψ (c * g * c) = (ψ g)⁻¹)
    (h0 : g₀⁻¹ • d3.P = d3.v0) (h1 : g₁⁻¹ • d3.P = d3.v1) :
    HasStepHodgeTateWeights d2.k d3.b κ (IndRep S.s S.InducingField ψ) := by
  intro P hP j hj
  have C := ctx p
  have fk : FiniteDimensional ℚ d2.k := inferInstance
  obtain ⟨c, hc⟩ := exists_cc
  have mdec : ∀ γ, res j γ ∈ DecompositionGroupAt P := fun γ => (C.tr.range P j hj).le ⟨γ, rfl⟩
  have hγ : ∀ γ : Γ p, (γ : Ql p →+* Ql p).comp j = j.comp (res j γ : Qb →+* Qb) := fun γ =>
    RingHom.ext fun x => (res_spec' j γ x).symm
  have indγ : ∀ γ : Γ p, Ind ((γ : Ql p →+* Ql p).comp j) P := fun γ => by
    have h := ind_comp hj (res j γ)
    rwa [show (res j γ)⁻¹ • P = P from (DecompositionGroupAt P).inv_mem (mdec γ), ← hγ] at h
  have fixE : ∀ γ, ∀ x ∈ d2.E, res j γ x = x := fun γ x hx => by
    simpa using d3.split P hP.1 hP.2 _ (mdec γ) 1 x (le_sup_left (α := Fld) hx)
  have sE : ∀ a, ∀ x ∈ d2.E, S.s a x = x := fun a x hx => gal_iff.1 (S.s_k a) x (E_le_k hx)
  have place : ∀ (Q : Ideal Zb) (σ : Qb →+* Ql p), Ind σ Q → (∀ x ∈ d2.E, σ x = d3.j x) →
      (Finset.univ.val.map fun a => w S d3 κ g₀ g₁ (σ.comp (S.s a : Qb →+* Qb))) = stepWeights d3.b κ := by
    intro Q σ hσ e
    refine dist S d3 κ h0 h1 Q (ind_max C hσ) (places d3 (ind_max C hσ) (Ideal.ext fun x => ?_)) σ hσ
    have e1 : σ (algebraMap (NumberField.RingOfIntegers d2.E) Zb x : Qb) =
        d3.j (algebraMap (NumberField.RingOfIntegers d2.E) Zb x : Qb) := e _ (x : d2.E).2
    exact (hσ _).trans (Iff.trans (by rw [e1]) (d3.hP _).symm)
  suffices h : IsDeRhamWithHodgeTateWeights (localGaloisSubgroup j d2.k P) (pullbackToLocalGalois j (IndRep S.s S.InducingField ψ)) fun _ => stepWeights d3.b κ from h
  by_cases e : ∀ x ∈ d2.E, j x = d3.j x
  · have h := ht_ind fk S.finiteDimensional_inducingField hψ S.cos' hj
      (f := fun γ a => -(w S d3 κ g₀ g₁ ((γ : Ql p →+* Ql p).comp (j.comp (S.s a : Qb →+* Qb)))))
      fun a => htp _ _ (ind_comp hj (S.s a)) fun x hx => by
        show j (S.s a x) = _
        rw [sE a x hx, e x hx]
    convert h using 2 with γ
    have k := place P _ (indγ γ) fun x hx => by
      rw [hγ]; show j (res j γ x) = _
      rw [fixE γ x hx, e x hx]
    rw [← map_neg_stepWeights, ← k, Multiset.map_map]
    rfl
  · have e' : ∀ x ∈ d2.E, j (c x) = d3.j x := by
      have hs : j (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) ≠ d3.j (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) := fun hs => e fun x hx => by
        induction hx using IntermediateField.adjoin_induction with
        | mem x hx => rw [Set.mem_singleton_iff.1 hx, hs]
        | algebraMap r => rw [eq_ratCast, map_ratCast, map_ratCast]
        | add x y _ _ a b => rw [map_add, map_add, a, b]
        | inv x _ a => rw [map_inv₀, map_inv₀, a]
        | mul x y _ _ a b => rw [map_mul, map_mul, a, b]
      have hn : j (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) = -d3.j (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) := by
        refine (sq_eq_sq_iff_eq_or_eq_neg.1 ?_).resolve_left hs
        rw [← map_pow, ← map_pow, ArtinGaloisProofs.InducedHodgeTateWeightStep.sq_sq, eq_ratCast, map_ratCast, map_ratCast]
      intro x hx
      induction hx using IntermediateField.adjoin_induction with
      | mem x hx =>
        rw [Set.mem_singleton_iff.1 hx, cc_neg hc (neg_lt_zero.2 (prime_pos d2.prime.1)), map_neg, hn, neg_neg]
      | algebraMap r => rw [AlgEquiv.commutes, eq_ratCast, map_ratCast, map_ratCast]
      | add x y _ _ a b => rw [map_add, map_add, map_add, a, b]
      | inv x _ a => rw [map_inv₀, map_inv₀, map_inv₀, a]
      | mul x y _ _ a b => rw [map_mul, map_mul, map_mul, a, b]
    have h := ht_ind fk S.finiteDimensional_inducingField hψ S.cos' hj
      (f := fun γ a => w S d3 κ g₀ g₁ ((γ : Ql p →+* Ql p).comp ((j.comp (S.s a : Qb →+* Qb)).comp (c : Qb →+* Qb))))
      fun a => ht_neg' S d3 κ g₀ g₁ htp anti hc (ind_comp hj (S.s a)) fun x hx => by
        show j (S.s a (c x)) = _
        have hcx : c x ∈ d2.E := by
          induction hx using IntermediateField.adjoin_induction with
          | mem x hx =>
            rw [Set.mem_singleton_iff.1 hx, cc_neg hc (neg_lt_zero.2 (prime_pos d2.prime.1))]
            exact neg_mem (IntermediateField.mem_adjoin_simple_self ℚ _)
          | algebraMap r => rw [AlgEquiv.commutes]; exact d2.E.algebraMap_mem r
          | add x y _ _ a b => rw [map_add]; exact add_mem a b
          | inv x _ a => rw [map_inv₀]; exact inv_mem a
          | mul x y _ _ a b => rw [map_mul]; exact mul_mem a b
        rw [sE a _ hcx, e' x hx]
    convert h using 2 with γ
    have hex : ∀ a, ∃ b, (S.s b)⁻¹ * (c⁻¹ * S.s a * c) ∈ Gal S.InducingField := fun a =>
      S.cos'.2.2 _ (ArtinGaloisProofs.InducedHodgeTateWeightStep.conj_k (S.s_k a))
    choose π hπ using hex
    have inj : Function.Injective π := fun a b h => by
      have h1 := mul_mem (inv_mem (hπ a)) (h ▸ hπ b)
      refine S.cos'.2.1 a b ?_
      have h2 := complexConj_conj_mem_gal_inducingField S hc h1
      have i := cc_inv hc
      have e : c⁻¹ * (((S.s (π a))⁻¹ * (c⁻¹ * S.s a * c))⁻¹ * ((S.s (π a))⁻¹ * (c⁻¹ * S.s b * c))) * c =
          (c⁻¹ * c⁻¹) * ((S.s a)⁻¹ * S.s b) * (c * c) := by group
      have cc1 : c * c = 1 := cc_sq hc
      have cc2 : c⁻¹ * c⁻¹ = 1 := by rw [i]; exact cc1
      rwa [e, cc2, cc1, one_mul, mul_one] at h2
    have k := place (c⁻¹ • P) (((γ : Ql p →+* Ql p).comp j).comp (c : Qb →+* Qb)) (ind_comp (indγ γ) c)
      fun x hx => by
        rw [hγ]; show j (res j γ (c x)) = _
        have : res j γ (c x) = c x := by
          simpa using d3.split P hP.1 hP.2 _ (mdec γ) c x (le_sup_left (α := Fld) hx)
        rw [this, e' x hx]
    rw [← k]
    conv_lhs => rw [← Multiset.map_univ_val_equiv (Equiv.ofBijective π ⟨inj, Finite.surjective_of_injective inj⟩),
      Multiset.map_map]
    refine Multiset.map_congr rfl fun a _ => w_M g₀ g₁ _ _ fun x hx => ?_
    show γ (j (c (S.s (π a) x))) = γ (j (S.s a (c x)))
    refine congrArg (fun z => γ (j z)) ?_
    have h := gal_iff.1 (hπ a) x hx
    simp only [AlgEquiv.mul_apply] at h
    have h' := congrArg (S.s (π a)) h
    rw [show S.s (π a) ((S.s (π a))⁻¹ _) = _ from (S.s (π a)).apply_symm_apply _] at h'
    rw [← h']
    exact c.apply_symm_apply _

end step
end ArtinGaloisProofs.B3tau
