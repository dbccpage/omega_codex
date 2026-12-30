import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitPlaceTestFunction.PlacesAbove
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain ArtinGalois.PW ArtinGalois.AutomorphicHeckeAnalysis.Sx
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitSupportComparison
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

theorem adelicBounds_core (g : ArtinGalois.SliceCentralCharacter.GlobalChoices k) (n : ℕ) (v : (places k).V) (hsp : conjOf v.1 ≠ v.1)
    (Φ : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (v.1.adicCompletion k) → ℂ) (B : ℝ) (a : ℕ) (y : ℕ → ℝ)
    (hP : SplitLocalBounds (x := LocalCorrespondence.lf v.1) Φ B a y) : LocalFactorBounds n g (fun s => Φ (ArtinGalois.AutomorphicAnalyticInputs.cpt v.1 s).val) v B a y := by
  obtain ⟨hB, hI, hS, hM⟩ := hP
  have hq' : Ideal.absNorm (conjOf v.1).asIdeal = (places k).q v := ArtinGaloisProofs.g1true.absNorm_conjOf v.1
  refine ⟨fun s _ => hB _, ?_, ?_, ?_⟩
  · intro s u _ hu
    obtain ⟨hK1, hb1⟩ := hu v.1 (Finset.mem_insert_self _ _)
    obtain ⟨hK2, hb2⟩ := hu (conjOf v.1) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have c1 := congruent_one_of_placeCongruenceCondition (placeCongruenceCondition_of_valued_sub_one_le v.1 rfl (ArtinGalois.AutomorphicAnalyticInputs.cpt v.1 u) hK1 hb1)
    have c2 := congruent_one_of_placeCongruenceCondition (cg_bar g.c g.hc v.1 u _ a (placeCongruenceCondition_of_valued_sub_one_le (conjOf v.1) hq' (ArtinGalois.AutomorphicAnalyticInputs.cpt (conjOf v.1) u) hK2 hb2))
    have e : (ArtinGalois.AutomorphicAnalyticInputs.cpt v.1 (g.act s u)).val = (ArtinGalois.AutomorphicAnalyticInputs.cpt v.1 u).val⁻¹ * (ArtinGalois.AutomorphicAnalyticInputs.cpt v.1 s).val *
        (ArtinGalois.AutomorphicAnalyticInputs.cpt v.1 (Matrix.GeneralLinearGroup.map g.c.toRingHom u)).val := by
      rw [← cpt_inv_val, ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul]; rfl
    show Φ (ArtinGalois.AutomorphicAnalyticInputs.cpt v.1 (g.act s u)).val = Φ (ArtinGalois.AutomorphicAnalyticInputs.cpt v.1 s).val
    rw [e]
    exact hI _ _ _ c1 c2
  · intro s hs hne
    obtain ⟨-, z0, h1, h2⟩ := hS _ hne
    obtain ⟨z, hz1, hz2, hz3, hz4, hz5⟩ := supp g v.1 hsp s hs z0
    refine ⟨z, hz1, fun w hw => hz2 w (not_above hw).1 (not_above hw).2, hz3, fun w hw i j => ?_⟩
    rcases mem_above hw with rfl | rfl
    · rw [hz4]; exact bound_mul _ rfl a _ (h1 i j)
    · refine bound_mul _ hq' a _ ?_
      rw [hz5]; exact h2 i j
  · intro s hs hne r h hr1 hr2 _
    have ep : ∏ w ∈ above v, ‖ArtinGalois.KA.lowMinor (ArtinGalois.AutomorphicAnalyticInputs.cpt w s).val r h‖ =
        ‖ArtinGalois.KA.lowMinor (ArtinGalois.AutomorphicAnalyticInputs.cpt v.1 s).val r h‖ * ‖ArtinGalois.KA.lowMinor (ArtinGalois.AutomorphicAnalyticInputs.cpt v.1 s).val⁻¹ r h‖ := by
      unfold above
      rw [Finset.prod_pair hsp.symm, norm_lowMinor_conjOf_eq_norm_lowMinor_inv g.c g.hc hs v.1 r h]
    rw [ep]
    refine ⟨hM _ hne r h hr1 hr2, fun ha => ?_⟩
    subst ha
    obtain ⟨-, z0, h1, h2⟩ := hS _ hne
    have l1 := lm_norm_le ((z0 : v.1.adicCompletion k) • (ArtinGalois.AutomorphicAnalyticInputs.cpt v.1 s).val)
      (fun i j => by have := h1 i j; rwa [pow_zero] at this) r h
    have l2 := lm_norm_le ((z0 : v.1.adicCompletion k)⁻¹ • (ArtinGalois.AutomorphicAnalyticInputs.cpt v.1 s).val⁻¹)
      (fun i j => by have := h2 i j; rwa [pow_zero] at this) r h
    rw [lowMinor_smul, norm_mul, norm_pow] at l1 l2
    have hz : ‖(z0 : v.1.adicCompletion k)‖ * ‖(z0 : v.1.adicCompletion k)⁻¹‖ = 1 := by
      rw [← norm_mul, mul_inv_cancel₀ z0.ne_zero, norm_one]
    have := mul_le_one₀ l1 (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)) l2
    calc _ = (‖(z0 : v.1.adicCompletion k)‖ * ‖(z0 : v.1.adicCompletion k)⁻¹‖) ^ r *
          (‖ArtinGalois.KA.lowMinor (ArtinGalois.AutomorphicAnalyticInputs.cpt v.1 s).val r h‖ * ‖ArtinGalois.KA.lowMinor (ArtinGalois.AutomorphicAnalyticInputs.cpt v.1 s).val⁻¹ r h‖) := by
            rw [hz, one_pow, one_mul]
      _ ≤ 1 := by rw [mul_pow]; linarith
end ArtinGaloisProofs.SplitSupportComparison
