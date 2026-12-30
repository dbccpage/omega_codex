import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.IntegralLevels
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicForms.TranslationDifferential
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.HarmonicImageLevelReduction
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison ArtinGaloisProofs.HeckeLevelConjugation
variable {B : Base} {D : Datum B}

theorem lev_cj_and_le_KO {U : Subgroup (FiniteAdelicGL₁₁ D)} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
    {S : Set (RamanujanSelberg.Pl D.K)} (hL : Lev D U Uw S) :
    ∃ g : FiniteAdelicGL₁₁ D, (∀ w ∉ S, comp D g w = 1) ∧ Lev D (ArtinGaloisProofs.HeckeLevelConjugation.cj g U) (fun w => ArtinGaloisProofs.HeckeLevelConjugation.cj (cw w g) (Uw w)) S ∧
      ∀ w, ArtinGaloisProofs.HeckeLevelConjugation.cj (cw w g) (Uw w) ≤ RamanujanSelberg.KO w D.N := by
  obtain ⟨⟨hU, -⟩, hS, hout, hoc, w₀, hw₀⟩ := hL
  choose g₀ hg₀ using fun w => ArtinGaloisProofs.HeckeLevelConjugation.exists_conj w D.N (Uw w) (hoc w).2
  let gc : ∀ w : RamanujanSelberg.Pl D.K, GL (Fin D.N) (w.adicCompletion D.K) := fun w => if w ∈ S then g₀ w else 1
  have hgc : ∀ w ∉ S, gc w = 1 := fun w hw => if_neg hw
  obtain ⟨g, hg⟩ := ArtinGaloisProofs.HeckeLevelConjugation.glue gc
    (Filter.eventually_cofinite.2 (hS.subset fun w hw => by_contra fun c => hw (hgc w c)))
  have hcj : ∀ w ∉ S, ArtinGaloisProofs.HeckeLevelConjugation.cj (cw w g) (Uw w) = Uw w := fun w hw => by
    ext z
    rw [mem_conjSubgroup_iff₁₃, hg, hgc w hw]
    simp
  have hgS : ∀ w ∉ S, comp D g w = 1 := fun w hw => by rw [← val_localComponent, hg, hgc w hw]; rfl
  refine ⟨g, hgS, ⟨⟨mem_conj_iff_forall_component hU g, ?_⟩, hS, fun w hw => (hcj w hw).trans (hout w hw), fun w => ?_, w₀, ?_⟩,
    fun w => ?_⟩
  · exact Filter.eventually_cofinite.2 (hS.subset fun w hw => by_contra fun c => hw ((hcj w c).trans (hout w c)))
  · have e : ((ArtinGaloisProofs.HeckeLevelConjugation.cj (cw w g) (Uw w) : Subgroup _) : Set (GL (Fin D.N) (w.adicCompletion D.K))) =
        ((Homeomorph.mulLeft (cw w g)).trans (Homeomorph.mulRight (cw w g)⁻¹)) '' (Uw w : Set _) := rfl
    show IsOpen ((ArtinGaloisProofs.HeckeLevelConjugation.cj (cw w g) (Uw w) : Subgroup _) : Set (GL (Fin D.N) (w.adicCompletion D.K))) ∧
      IsCompact ((ArtinGaloisProofs.HeckeLevelConjugation.cj (cw w g) (Uw w) : Subgroup _) : Set (GL (Fin D.N) (w.adicCompletion D.K)))
    rw [e]
    exact ⟨(Homeomorph.isOpenMap _) _ (hoc w).1, (hoc w).2.image (Homeomorph.continuous _)⟩
  · rintro _ ⟨k, hk, rfl⟩ m hm hp
    rw [← map_pow] at hp
    rw [hw₀ k hk m hm ((MulAut.conj (cw w₀ g)).injective (hp.trans (map_one _).symm)), map_one]
  · by_cases hw : w ∈ S
    · intro z hz
      refine hg₀ w ?_
      rwa [show g₀ w = cw w g by rw [hg]; exact (if_pos hw).symm]
    · exact ((hcj w hw).trans (hout w hw)).le

end ArtinGaloisProofs.HarmonicImageLevelReduction

open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison ArtinGaloisProofs.HarmonicImageLevelReduction ArtinGaloisProofs.HeckeLevelConjugation CategoryTheory in
open scoped ArtinGalois.ArchimedeanStandardDatum in
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI in
theorem ArtinGalois.HarmonicFormComparison.harmImRed_holds : ArtinGalois.HarmonicFormComparison.HarmImRed := by
  unfold ArtinGalois.HarmonicFormComparison.HarmImRed
  intro hK
  unfold ArtinGalois.HarmonicFormComparison.HarmIm
  intro hP B D j wt V _ _ σ ρi hwt hext U Uw S f A hn hL hSph hReg hSat hne d hd i hi cl hsur hlin hker hhk
  obtain ⟨g, hg, hL', hKO⟩ := lev_cj_and_le_KO hL
  have hne' : ∃ i, GeneralisedHeckeEigenspace₂ D (ArtinGaloisProofs.HeckeLevelConjugation.cj g U) σ S A i ≠ ⊥ := by
    obtain ⟨i₀, h₀⟩ := hne
    refine ⟨i₀, fun e => h₀ ?_⟩
    rw [← map_GE (σ := σ) (U := U) g S A hg i₀, Submodule.map_eq_bot_iff] at e
    exact e
  have key := hK hP D j wt σ ρi hwt hext (ArtinGaloisProofs.HeckeLevelConjugation.cj g U) (fun w => ArtinGaloisProofs.HeckeLevelConjugation.cj (cw w g) (Uw w)) S f A hn hL' hKO hSph hReg hSat hne'
    (ArtinGaloisProofs.HarmonicImageLevelReduction.transportedDifferential U g d) (isChevalleyEilenberg_translated_differential hext hd) i hi (fun v => eg σ U g i (cl ((R j ρi U g i).symm v))) ?_ ?_ ?_ ?_
  · ext x
    constructor
    · rintro ⟨ω, hω, rfl⟩
      have h1 : eg σ U g i (cl ω) ∈ (GeneralisedHeckeEigenspace₂ D (ArtinGaloisProofs.HeckeLevelConjugation.cj g U) σ S A i : Set (HcV D (ArtinGaloisProofs.HeckeLevelConjugation.cj g U) σ i)) := by
        rw [← key]
        exact ⟨R j ρi U g i ω, formRightTranslation_mem_coch1 j ρi g (fun _ hu => mem_conjSubgroup_iff₁₃.1 hu) ω.2 hω,
          congrArg (fun v => eg σ U g i (cl v)) ((R j ρi U g i).symm_apply_apply ω)⟩
      rw [← map_GE g S A hg i, SetLike.mem_coe, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply] at h1
      exact h1
    · intro hx
      have h1 : eg σ U g i x ∈ (GeneralisedHeckeEigenspace₂ D (ArtinGaloisProofs.HeckeLevelConjugation.cj g U) σ S A i : Set (HcV D (ArtinGaloisProofs.HeckeLevelConjugation.cj g U) σ i)) := by
        rw [← map_GE g S A hg i, SetLike.mem_coe, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
        exact hx
      rw [← key] at h1
      obtain ⟨ω, hω, e⟩ := h1
      exact ⟨(R j ρi U g i).symm ω,
        formRightTranslation_mem_coch1 j ρi g⁻¹ (fun u hu => mem_conjSubgroup_iff₁₃.2 (by simpa [mul_assoc] using hu)) ω.2 hω,
        (eg σ U g i).injective e⟩
  · intro x
    obtain ⟨v, h1, h2, h3⟩ := hsur ((eg σ U g i).symm x)
    refine ⟨R j ρi U g i v, (R_inv v).2 h1, ?_, ?_⟩
    · rw [dR_eq_zero_iff, Equiv.symm_apply_apply]
      exact h2
    · show eg σ U g i (cl ((R j ρi U g i).symm (R j ρi U g i v))) = x
      rw [Equiv.symm_apply_apply, h3, LinearEquiv.apply_symm_apply]
  · intro v v' t h1 h2 h3 h4
    show eg σ U g i (cl ((R j ρi U g i).symm (t • v + v'))) = _
    rw [R_symm_lin, hlin _ _ t ((R_symm_inv v).2 h1) ((dR_eq_zero_iff v).1 h2) ((R_symm_inv v').2 h3) ((dR_eq_zero_iff v').1 h4),
      map_add, map_smul]
  · intro v h1 h2
    show eg σ U g i (cl ((R j ρi U g i).symm v)) = 0 ↔ _
    rw [LinearEquiv.map_eq_zero_iff, hker _ ((R_symm_inv v).2 h1) ((dR_eq_zero_iff v).1 h2)]
    constructor
    · rintro ⟨k, u, hk, hu, e⟩
      subst hk
      refine ⟨k, R j ρi U g k u, rfl, (R_inv u).2 hu, ?_⟩
      show R j ρi U g (k + 1) (d k ((R j ρi U g k).symm (R j ρi U g k u))) = v
      rw [Equiv.symm_apply_apply]
      exact (R j ρi U g (k + 1)).symm_apply_eq.1 (Eq.symm e) |>.symm
    · rintro ⟨k, u, hk, hu, e⟩
      subst hk
      refine ⟨k, (R j ρi U g k).symm u, rfl, (R_symm_inv u).2 hu, ?_⟩
      exact ((R j ρi U g (k + 1)).symm_apply_eq.2 e.symm).symm
  · intro t φ' hφ v v' h1 h2 hR
    have et : t = g * (g⁻¹ * t * g) * g⁻¹ := by group
    rw [et] at hφ hR
    have hp := isHecke_conjugateLevelIso_pull g hφ
    show eg σ U g i (cl ((R j ρi U g i).symm v')) = CohomologyEndomorphism₂ D (ArtinGaloisProofs.HeckeLevelConjugation.cj g U) σ φ' i (eg σ U g i (cl ((R j ρi U g i).symm v)))
    have hR' : IsHeckeImageCochain D U (g⁻¹ * t * g) ((R j ρi U g i).symm v : Alt D V i) ((R j ρi U g i).symm v' : Alt D V i) := by
      refine hkRel_of_formRightTranslation (g := g) ((R j ρi U g i).symm v).2 ?_
      rw [← R_val, ← R_val, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hR
    rw [hhk _ _ hp _ _ ((R_symm_inv v).2 h1) ((dR_eq_zero_iff v).1 h2) hR']
    exact conjugateLevel_cohomologyEnd g (by rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]) i _
