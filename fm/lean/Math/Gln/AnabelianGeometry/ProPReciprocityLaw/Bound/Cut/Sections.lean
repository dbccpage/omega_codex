import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSeries.Presentation
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSections.TruncatedEvaluation
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Cut.SimpleRoot
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Cut.Split

set_option autoImplicit false

open Filter MvPolynomial

namespace MainClauses.AnabelianReciprocity.ProP.Bound.Cut

open MumfordTateTateForms.LG MumfordTateTateForms.LU.S

noncomputable def substitute {R Γ I : Type} [CommRing R] (γ : Γ → R) (F : MvPolynomial (Γ ⊕ I) ℤ) :
    MvPolynomial I R :=
  aeval (Sum.elim (fun a => C (γ a)) X) F

theorem shows_sum {R I J ι : Type} [CommRing R] [Fintype ι] {j : ℕ} {x : I → R}
    {w : J → MvPolynomial I R} {E : Set I} {G : ι → MvPolynomial (I ⊕ J) R}
    {T : ι → MvPolynomial I R} (c : ι → R) (h : ∀ u, Shows j x w E (G u) (T u)) :
    Shows j x w E (∑ u, c u • G u) (∑ u, c u • T u) := by
  intro A _ _ 𝔪 ξ o hξ ho
  simp only [map_sum, map_smul, ← Finset.sum_sub_distrib, ← smul_sub]
  exact sum_mem fun u _ => Submodule.smul_of_tower_mem _ _ (h u A 𝔪 ξ o hξ ho)

theorem eventually_exists_sections {R Γ I J : Type} [Field R] [Fintype Γ] [Fintype I] (j : ℕ)
    {B r : ℕ} (ε : MumfordTateTateForms.LU.S.Ax Γ I B ≃ J) (γ γ' : Γ → R) (y : I → Γ) (t : Fin r → Γ)
    (P : Γ → Polynomial (MvPolynomial (Fin r) ℤ)) (E : Set I)
    (hP : ∀ a, evalAt (P a) (fun b => γ (t b)) (γ a) = 0)
    (hP' : ∀ a, γ' a * evalAt (P a).derivative (fun b => γ (t b)) (γ a) = 1) :
    ∀ᶠ κ : ℕ in atTop, ∀ (N : ℕ) (F : MvPolynomial (Γ ⊕ I) ℤ), (N : R) ≠ 0 → N ≤ 2 ^ κ ^ B →
      Low (κ ^ B) F → ∃ S : (Fin r → Fin j) → MvPolynomial (I ⊕ J) ℤ, (∀ μ, Low (κ ^ 5) (S μ)) ∧
        Shows j (fun i => γ (y i))
          (fun a => cen κ (fun b => C (γ b)) (fun b => C (γ' b)) (C (N : R)⁻¹) X (ε.symm a)) E
          (∑ μ : Fin r → Fin j, (∏ a, γ (t a) ^ (μ a : ℕ)) • zi R (S μ))
          ((N : R)⁻¹ • substitute γ F) := by
  classical
  obtain ⟨c, hsplit⟩ := exists_split j (V := I ⊕ MumfordTateTateForms.LU.S.Ax Γ I B)
    fun a => .inr (.inl (.inl (t a, true)))
  filter_upwards [MumfordTateTateForms.LU.S.polynomialPresentation_holds j B Γ I (Fin r) P y, eventually_gt_atTop (2 * c)]
    with κ hpres hκ N F hN₀ hN hF
  have hlow : Low (κ ^ B) (C (N : ℤ) : MvPolynomial Γ ℤ) := by
    refine ⟨(totalDegree_C _).trans_le (Nat.zero_le _), fun μ => ?_⟩
    rw [coeff_C]
    split_ifs
    · exact_mod_cast hN
    · simp
  obtain ⟨G, hG, hFG⟩ := hpres _ F hlow hF
  obtain ⟨S, hS, hGS⟩ := hsplit _ G hG
  have hsize : c * (κ ^ 4 + 1) ≤ κ ^ 5 := by
    have : 1 ≤ κ ^ 4 := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ κ 4]
    nlinarith
  refine ⟨fun μ => rename (Sum.map id ε) (S μ),
    fun μ => low_rename_equiv ((Equiv.refl I).sumCongr ε) (low_of_le₂ (hS μ) hsize),
    fun A _ _ 𝔪 ξ o _ ho => ?_⟩
  have descentField1 (a : MumfordTateTateForms.LU.S.Ax Γ I B) : o (ε a) - cen κ (fun b => algebraMap R A (γ b))
      (fun b => algebraMap R A (γ' b)) (algebraMap R A (N : R)⁻¹) ξ a ∈ 𝔪 := by
    simpa only [Equiv.symm_apply_apply, aeval_cen_eq_cen_algebraMap] using ho (ε a)
  have h₁ := hFG A 𝔪 (fun a => algebraMap R A (γ (t a))) _ _ _ ξ (o ∘ ε)
    (fun a => ⟨by rw [← evalAt, ← map_evalAt, hP, map_zero],
      by rw [← evalAt, ← map_evalAt, ← map_mul, hP', map_one]⟩)
    (by rw [aeval_C, map_natCast, ← map_natCast (algebraMap R A), ← map_mul, inv_mul_cancel₀ hN₀,
      map_one]) descentField1
  have h₂ := hGS A 𝔪 (fun a => algebraMap R A (γ (t a)))
    (Sum.elim (fun i => algebraMap R A (γ (y i)) + ξ i) (o ∘ ε))
    fun a => descentField1 (.inl (.inl (t a, true)))
  simp only [substitute, map_sum, map_smul, aeval_intCast_polynomial_eq, aeval_aeval_sumElim_C_X, aeval_rename,
    Sum.elim_comp_map, Function.comp_id]
  simpa only [Algebra.smul_def, map_prod, map_pow, sub_sub_sub_cancel_left] using sub_mem h₁ h₂

end MainClauses.AnabelianReciprocity.ProP.Bound.Cut
