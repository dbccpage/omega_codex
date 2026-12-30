import Gln.AnabelianGeometry.Foundations.Curves.PlaneNets.Diagonal
import Gln.ForMathlib.Compatibility.MemLp

namespace PadicSections
namespace G

variable {k : Type} [Field k]

theorem eval_sumAlgEquiv_eq_aeval_sumElim (P : MvPolynomial (Fin 3 ⊕ Fin 3) k) (v : Fin 3 → k) :
    MvPolynomial.eval (fun i => MvPolynomial.C (v i)) (MvPolynomial.sumAlgEquiv k (Fin 3) (Fin 3) P)
      = MvPolynomial.aeval (Sum.elim (fun i => MvPolynomial.C (v i)) MvPolynomial.X) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.sumAlgEquiv_C_inl, MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    cases i with
    | inl i => simp [hp, MvPolynomial.sumAlgEquiv_X_inl]
    | inr i => simp [hp, MvPolynomial.sumAlgEquiv_X_inr]

theorem rename_inr_dvd_of_dvd_slices [Infinite k] (De : MvPolynomial (Fin 3) k) (hDe : Irreducible De)
    (P : MvPolynomial (Fin 3 ⊕ Fin 3) k)
    (h : ∀ v : Fin 3 → k, (∀ j, v j ≠ 0) →
      De ∣ MvPolynomial.aeval (Sum.elim (fun i => MvPolynomial.C (v i)) MvPolynomial.X) P) :
    MvPolynomial.rename Sum.inr De ∣ P := by
  classical
  set e := MvPolynomial.sumAlgEquiv k (Fin 3) (Fin 3) with he
  set Q := e P with hQ
  let I : Ideal (MvPolynomial (Fin 3) k) := Ideal.span {De}
  have hI : I.IsPrime := (Ideal.span_singleton_prime hDe.ne_zero).mpr hDe.prime
  let φ : k →+* (MvPolynomial (Fin 3) k ⧸ I) := (Ideal.Quotient.mk I).comp MvPolynomial.C
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra ha0
    have hmem : MvPolynomial.C a ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp ha
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
    apply hDe.not_isUnit
    have hu : IsUnit (c * De) := by rw [hc]; exact (IsUnit.mk0 a ha0).map MvPolynomial.C
    exact isUnit_of_mul_isUnit_right hu
  set Q' := MvPolynomial.map (Ideal.Quotient.mk I) Q with hQ'
  have hzero : Q' = 0 := by
    obtain ⟨T, hT⟩ := Infinite.exists_subset_card_eq k (Q'.totalDegree + 2)
    have hT' : Q'.totalDegree < (T.erase 0).card := by
      have := Finset.pred_card_le_card_erase (s := T) (a := 0)
      omega
    apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset Q' (fun _ => (T.erase 0).image φ)
    · intro i
      rw [Finset.card_image_of_injective _ hφ]
      exact (MvPolynomial.degreeOf_le_totalDegree Q' i).trans_lt hT'
    · intro x hx
      have hx' : ∀ i, ∃ a ∈ T.erase 0, φ a = x i := fun i => Finset.mem_image.mp (hx i)
      choose v hv hvx using hx'
      have hxv : x = fun i => Ideal.Quotient.mk I (MvPolynomial.C (v i)) := by
        funext i; rw [← hvx i]; rfl
      have hv0 : ∀ j, v j ≠ 0 := fun j => (Finset.mem_erase.mp (hv j)).1
      obtain ⟨c, hc⟩ := h v hv0
      rw [hxv, hQ', MvPolynomial.eval_map]
      have h2 := MvPolynomial.eval₂_comp_left (Ideal.Quotient.mk I) (RingHom.id _)
        (fun i => MvPolynomial.C (v i)) Q
      rw [RingHom.comp_id] at h2
      rw [show (fun i => (Ideal.Quotient.mk I) (MvPolynomial.C (v i))) =
          (⇑(Ideal.Quotient.mk I) ∘ fun i => MvPolynomial.C (v i)) from rfl, ← h2]
      have h3 : MvPolynomial.eval₂ (RingHom.id _) (fun i => MvPolynomial.C (v i)) Q
          = MvPolynomial.eval (fun i => MvPolynomial.C (v i)) Q := rfl
      rw [h3, hQ, eval_sumAlgEquiv_eq_aeval_sumElim, hc]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
  have hC : MvPolynomial.C De ∣ Q := by
    rw [CompatibilityTheory.MvPolynomial.C_dvd_iff_dvd_coeff]
    intro β
    have : MvPolynomial.coeff β Q' = 0 := by rw [hzero, CompatibilityTheory.MvPolynomial.coeff_zero]
    rw [hQ', CompatibilityTheory.MvPolynomial.coeff_map] at this
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp this)
  have hre : e (MvPolynomial.rename Sum.inr De) = MvPolynomial.C De := by
    have := AlgHom.congr_fun (MvPolynomial.sumAlgEquiv_comp_rename_inr (R := k) (S₁ := Fin 3) (S₂ := Fin 3)) De
    simpa [MvPolynomial.algebraMap_eq] using this
  rw [← hre] at hC
  have := map_dvd e.symm hC
  rwa [hQ, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at this

end G
end PadicSections
