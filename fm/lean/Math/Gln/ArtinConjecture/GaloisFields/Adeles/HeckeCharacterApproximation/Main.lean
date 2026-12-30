import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.HeckeApproximation
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacterApproximation.InfinitePlaces
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacterApproximation.Uniformizers
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeCharacterApproximation₂
open ArtinGaloisProofs.HeckeCharacterOfForm
set_option linter.unusedSectionVars false

theorem approx (M : ArtinGalois.LocalGlobalCompatibilityInputs.Main) : ArtinGalois.HeckeCharacterApproximation.HeckeCharApproxPrescribedComponents := by
  intro a ε r hL F _ _ T ξ e k t δ hξ hδ
  obtain ⟨d, hd0, hd1, hdδ⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ d ≤ δ := ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, min_le_left _ _⟩
  obtain ⟨hB, -⟩ := M.dens F T (LocalProductSubgroup T) ((ξB e k t T ξ).comp (LocalProductSubgroup T).subtype) (fun y hy => hy)
    ((ξB_cont e k t T ξ hξ).comp continuous_subtype_val)
  obtain ⟨χH, hχH, hcl⟩ := hB rfl (ApproximationCompactSet T) (d / 2) (isCompact_Cset T) (by positivity)
  have hcl' : ∀ (y : (RamanujanSelberg.Ad F)ˣ) (hy : y ∈ LocalProductSubgroup T), (⟨y, hy⟩ : LocalProductSubgroup T) ∈ ApproximationCompactSet T →
      ‖(χH y : ℂ) - (ξB e k t T ξ y : ℂ)‖ < d / 2 := fun y hy h => by
    rw [← dist_circ]; exact hcl _ h
  let f : RamanujanSelberg.Form F := ⟨1, one_pos, toG χH, isCuspForm_formOfCharacter hχH⟩
  have hsph : ArtinGalois.Aut.Sph f.φ := spherical_formOfCharacter hχH
  have h1 : f.φ 1 = 1 := by simp [f, toG]
  obtain ⟨φ, θ, hθ, -⟩ := (M.comp a ε r hL F (ArtinGalois.Par.single f) fun _ => hsph).1
  obtain ⟨c, hc⟩ : ∃ c, ArtinGalois.Par.OfForm r f c := ⟨θ ⟨0, zero_lt_one⟩, hθ _⟩
  have hn : c.n = 1 := hc.1.symm
  obtain ⟨hF, hR, hC⟩ := M.compOne a ε r hL F f c rfl hc
  refine ⟨f, c, rfl, hc, fun u hu => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨z, hz1, hz2, hz3⟩ := exists_unramified_twist_near_one a hL.1 χH (ξ u) (η := d / 2) (by linarith) (pi_spec u)
      (fun kk => by
        have := hcl' _ (finiteLocalIdele_mem_localProductSubgroup hu _) (localUnit_mem_approximationCompactSet hu kk)
        rw [dist_circ]
        rwa [productCharacter_finiteLocalIdele e k t T ξ hu] at this)
      (by
        have := hcl' _ (finiteLocalIdele_mem_localProductSubgroup hu _) (uniformizer_mem_approximationCompactSet hu)
        rw [dist_circ]
        rwa [productCharacter_finiteLocalIdele e k t T ξ hu] at this)
    refine ⟨z, hz1, by linarith, fun w => ?_⟩
    have hdet : ((c.fin u).ρ w).det = (χH (uF u (a (LocalCorrespondence.lf u) w)) : ℂ) := by
      have := hF u w 1
      rw [one_mul, h1, mul_one] at this
      exact this.symm
    rw [matrix_eq_det_smul_one_of_eq_one hn ((c.fin u).ρ w), hdet, hz3 w]
  · obtain ⟨e', t', hre, hχ⟩ := hR w hw
    have hv : ∀ x : ℝˣ, (χH (uI w (eR hw) x) : ℂ) = ArchimedeanLanglandsParameter.realQuasiCharacter e'.toNat (t' * I) x := fun x => by
      have := hχ x 1
      rw [one_mul, h1, mul_one] at this
      exact this
    obtain ⟨he, ht⟩ := eq_and_abs_sub_lt_of_realCharacter_close (e := e w hw) (e' := e') (t := t w) (t' := t') hd0 hd1
      (by
        have := hcl' _ (infiniteLocalIdele_mem_localProductSubgroup T _ _ _) (neg_one_real_mem_compactSet T hw)
        rwa [hv, ξB_real, Units.val_neg, Units.val_one] at this)
      (fun s hs => by
        have := hcl' _ (infiniteLocalIdele_mem_localProductSubgroup T _ _ _) (memRexp T hw hs)
        rwa [hv, ξB_real, Units.val_mk0] at this)
    exact ⟨t', lt_of_lt_of_le ht hdδ, by rw [hre, he]⟩
  · obtain ⟨k', t', hco, hχ⟩ := hC w hw
    have hv : ∀ x : ℂˣ, (χH (uI w (eC hw) x) : ℂ) = ArchimedeanLanglandsParameter.complexQuasiCharacter k' (t' * I) x := fun x => by
      have := hχ (eC hw) (continuous_complexCompletionEquiv₂ hw) (complexCompletionEquiv_algebraMap₂ hw) x 1
      rw [one_mul, h1, mul_one] at this
      exact this
    obtain ⟨hk, ht⟩ := eq_and_abs_sub_lt_of_complexCharacter_close (k := k w hw) (k' := k') (t := t w) (t' := t') hd0 hd1
      (fun z => by
        have := hcl' _ (infiniteLocalIdele_mem_localProductSubgroup T _ _ _) (circle_complex_mem_compactSet T hw z)
        rwa [hv, productCharacter_infiniteLocalIdele_of_isComplex, Units.val_mk0] at this)
      (fun s hs => by
        have := hcl' _ (infiniteLocalIdele_mem_localProductSubgroup T _ _ _) (memCexp T hw hs)
        rwa [hv, productCharacter_infiniteLocalIdele_of_isComplex, Units.val_mk0] at this)
    exact ⟨t', lt_of_lt_of_le ht hdδ, by rw [hco, hk]⟩

end ArtinGaloisProofs.HeckeCharacterApproximation₂

theorem ArtinGalois.HeckeCharacterApproximation.heckeApproximationReduction_holds : ArtinGalois.HeckeCharacterApproximation.HeckeApproximationReduction := by
  unfold ArtinGalois.HeckeCharacterApproximation.HeckeApproximationReduction
  intro _ M _ _
  exact ArtinGaloisProofs.HeckeCharacterApproximation₂.approx M
