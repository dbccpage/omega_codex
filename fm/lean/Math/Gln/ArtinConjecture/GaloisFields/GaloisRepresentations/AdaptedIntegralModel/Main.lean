import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AdaptedIntegralModel.JacobsonPowers
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Matrix Topology Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGaloisProofs.SchurConjugationElimination
noncomputable section

theorem ArtinGalois.Lift.lemmaB4_1_holds : ArtinGalois.Lift.LemmaB4_1 := by
  intro p _ δ s F r hp7 ok hrep hirr hcsd hred
  obtain ⟨ρf, t₀, W, E₀, hE₀, hρ, ht₀Γ, ht₀H, ht₀s, ht₀1, hW, hEnt, hNp, hND⟩ :=
    stage4 hp7 ok r hrep hirr hcsd hred
  refine ⟨E₀, hE₀, fun E hE₀E hE => ?_⟩
  set H := Gal (kF δ F) with hH
  set Γ := Gal F with hΓ
  have hsgnH : ∀ g ∈ H, sgn H g = 1 := fun g hg => if_pos hg
  have hρmulH : ∀ a ∈ H, ∀ b ∈ Γ, ρf (a * b) = ρf a * ρf b := fun a ha b hb => by
    rw [hρ a (gal_adjoin_le_gal ha) b hb, hsgnH a ha, th_one]
  have hρ1 : ρf 1 = 1 := by
    have := hρmulH 1 H.one_mem 1 Γ.one_mem
    rw [mul_one] at this
    exact (mul_eq_left.1 this.symm)
  have hinvH : ∀ h ∈ H, (ρf h)⁻¹ = ρf h⁻¹ := fun h hh => by
    have := hρmulH h hh h⁻¹ (Γ.inv_mem (gal_adjoin_le_gal hh))
    rw [mul_inv_cancel, hρ1] at this
    exact (eq_inv_of_mul_eq_one_right this.symm).symm
  have ht₀s' : t₀⁻¹ s = s := by rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, ht₀s]
  have hred' : ∀ g ∈ Γ, ∃ h ∈ H, ρf g = ρf h ∧ chi s g = chi s h := by
    intro g hg
    by_cases hgH : g ∈ H
    · exact ⟨g, hgH, rfl, rfl⟩
    · have ht₀H' : t₀⁻¹ ∉ H := fun h => ht₀H (by simpa using H.inv_mem h)
      have hh : g * t₀⁻¹ ∈ H := flipΓ ok g hg _ (Γ.inv_mem ht₀Γ) hgH ht₀H'
      refine ⟨g * t₀⁻¹, hh, ?_, ?_⟩
      · rw [show ρf g = ρf (g * t₀⁻¹ * t₀) by group, hρmulH _ hh _ ht₀Γ, ht₀1, mul_one]
      · simp only [chi, AlgEquiv.mul_apply, ht₀s']
  have hdd1 : ∀ i : Fin p, (if (i : ℕ) ≤ p / 2 then (1 : Ql p) else -1) = 1 ∨
      (if (i : ℕ) ≤ p / 2 then (1 : Ql p) else -1) = -1 := fun i => by split_ifs <;> simp
  have hGlobalKernelIntegrand : ∀ h ∈ H, Int (ρf h).val := fun h hh => by
    by_cases hp : h ∈ CompositumGaloisStabilizer δ s F
    · exact (hNp h hp).int
    · have e : (ρf h).val = sg p (Ql p) (-1) * (sg p (Ql p) (-1) * (ρf h).val) := by
        rw [← Matrix.mul_assoc, sg_neg_one_mul_self, Matrix.one_mul]
      rw [e, sg_neg_one_eq_diagonal]
      exact (diag_int hdd1).mul (by rw [← sg_neg_one_eq_diagonal]; exact (hND h hh hp).int)
  have hmem : ∀ g ∈ Γ, (∀ i j, (ρf g).val i j ∈ OE E) ∧ ∀ i j, ((ρf g)⁻¹).val i j ∈ OE E := by
    intro g hg
    obtain ⟨h, hh, e, -⟩ := hred' g hg
    rw [e, hinvH h hh]
    exact ⟨fun i j => mem_coefficientRing_iff.2 ⟨hE₀E (hEnt h hh i j), hGlobalKernelIntegrand h hh i j⟩,
      fun i j => mem_coefficientRing_iff.2 ⟨hE₀E (hEnt _ (H.inv_mem hh) i j), hGlobalKernelIntegrand _ (H.inv_mem hh) i j⟩⟩
  let ρ : Rep p (OE E) := fun g => if hg : g ∈ Γ then
    Classical.choose (liftGL (OE E) (ρf g) (hmem g hg).1 (hmem g hg).2) else 1
  have hpush : ∀ g ∈ Γ, push (toPadicAlgClosure E) ρ g = ρf g := fun g hg => by
    simp only [push, ρ, dif_pos hg]
    exact Classical.choose_spec (liftGL (OE E) (ρf g) (hmem g hg).1 (hmem g hg).2)
  have hval : ∀ g ∈ Γ, ∀ i j, (((ρ g).val i j : OE E) : Ql p) = (ρf g).val i j := fun g hg i j => by
    rw [← hpush g hg]; rfl
  have hinj : Function.Injective (Matrix.GeneralLinearGroup.map (n := Fin p) (toPadicAlgClosure E)) := fun a b h =>
    Units.ext (Matrix.ext fun i j => Subtype.val_injective (congrArg (fun M : GL (Fin p) (Ql p) => M.val i j) h))
  have hchi : ∀ a ∈ Γ, chi δ a = sgn H a := fun a ha => by
    simp only [chi, sgn]
    by_cases h : a ∈ H
    · rw [if_pos h, if_pos (ArtinGaloisProofs.B3proj.mem_gal_quadraticExtension_iff.1 h).2]
    · rw [if_neg h, if_neg (fun e => h (ArtinGaloisProofs.B3proj.mem_gal_quadraticExtension_iff.2 ⟨ha, e⟩))]
  have hp' : ∀ g ∈ Γ, Matrix.GeneralLinearGroup.map (toPadicAlgClosure E) (ρ g) = ρf g := hpush
  have hddn : ∀ i : Fin p, ‖(if (i : ℕ) ≤ p / 2 then (1 : Ql p) else -1)‖ = 1 := fun i => by
    split_ifs <;> simp
  refine ⟨ρ, ⟨fun a ha b hb => ?_, fun N => ?_, fun g hg i j => ?_⟩, W, fun h hh => ?_⟩
  · apply hinj
    rw [map_mul, map_th, hp' _ (mul_mem ha hb), hp' a ha, hp' b hb, hchi a ha]
    exact hρ a ha b hb
  · obtain ⟨c, hc0, hc1, hcJ⟩ := mem_jac_pow hE
    have hc₀ := cont_one (H := H) r (DworkFamily.SatakeParameterLemmas.rho_one hrep) hrep.2
    have hc₃ := cont_conj (H := (H : Set G)) hc₀ W.val (W⁻¹).val
      (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
    obtain ⟨U, hU, hUb⟩ := hc₃ (c ^ N) (pow_pos hc0 N)
    haveI := fd_kF ok
    have hHo : IsOpen (H : Set G) := IntermediateField.fixingSubgroup_isOpen (kF δ F)
    refine ⟨U ∩ H, Filter.inter_mem hU (hHo.mem_nhds H.one_mem), fun g hg hgΓ i j => ?_⟩
    obtain ⟨hgU, hgH⟩ := hg
    refine hcJ N _ ?_
    have e : ((((ρ g).val - 1) i j : OE E) : Ql p) = (W.val * (r g).val * (W⁻¹).val - 1) i j := by
      rw [Matrix.sub_apply, Matrix.sub_apply, AddSubgroupClass.coe_sub, hval g hgΓ i j, hW g hgH, Units.val_mul, Units.val_mul]
      congr 1
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.one_apply_ne hij]
    rw [e]; exact hUb g hgU hgH i j
  · rw [mem_jac]
    have e1 : (((ρ g).val i j - sg p (OE E) (chi s g) i j : OE E) : Ql p) =
        (ρf g).val i j - sg p (Ql p) (chi s g) i j := by
      rw [AddSubgroupClass.coe_sub, hval g hg i j]
      congr 1
      simp only [sg, Matrix.diagonal_apply]
      split_ifs <;> simp
    rw [e1]
    obtain ⟨h, hh, e2, e3⟩ := hred' g hg
    rw [e2, e3]
    by_cases hp : h ∈ CompositumGaloisStabilizer δ s F
    · rw [show chi s h = 1 from if_pos (mem_Hp.1 hp).2, signMatrix_one]
      exact hNp h hp i j
    · rw [show chi s h = -1 from if_neg (fun e => hp (mem_Hp.2 ⟨hh, e⟩))]
      have h4 := hND h hh hp i j
      rw [sg_neg_one_eq_diagonal, Matrix.sub_apply, Matrix.diagonal_mul] at h4
      rw [sg_neg_one_eq_diagonal]
      by_cases hij : i = j
      · subst hij
        rw [Matrix.one_apply_eq] at h4
        rw [Matrix.diagonal_apply_eq]
        have key : (ρf h).val i i - (if (i : ℕ) ≤ p / 2 then (1 : Ql p) else -1) =
            (if (i : ℕ) ≤ p / 2 then (1 : Ql p) else -1) *
              ((if (i : ℕ) ≤ p / 2 then (1 : Ql p) else -1) * (ρf h).val i i - 1) := by
          split_ifs <;> ring
        rw [key, norm_mul, hddn, one_mul]; exact h4
      · rw [Matrix.one_apply_ne hij, sub_zero, norm_mul, hddn, one_mul] at h4
        rw [Matrix.diagonal_apply_ne _ hij, sub_zero]; exact h4
  · rw [hpush h (gal_adjoin_le_gal hh), hW h hh]
