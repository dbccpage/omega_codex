import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.IntegralLevels
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicForms.TranslationHecke
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LevelConjugation.HeckeEquivariant
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter CategoryTheory
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.HarmonicClassInjectivity
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

theorem lev_conj {B : Base} (D : Datum B) (U : Subgroup (FiniteAdelicGL₁₁ D))
    (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))) (S : Set (RamanujanSelberg.Pl D.K))
    (hL : Lev D U Uw S) :
    ∃ (g : FiniteAdelicGL₁₁ D) (Uw' : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))),
      (∀ w ∉ S, comp D g w = 1) ∧ Lev D (ArtinGaloisProofs.HeckeLevelConjugation.cj g U) Uw' S ∧ ∀ w, Uw' w ≤ RamanujanSelberg.KO w D.N := by
  obtain ⟨⟨hU, -⟩, hS, hout, hoc, w₀, hw₀⟩ := hL
  choose g₀ hg₀ using fun w => ArtinGaloisProofs.HeckeLevelConjugation.exists_conj w D.N (Uw w) (hoc w).2
  let gc : ∀ w : RamanujanSelberg.Pl D.K, GL (Fin D.N) (w.adicCompletion D.K) := fun w => if w ∈ S then g₀ w else 1
  have hgc : ∀ w ∉ S, gc w = 1 := fun w hw => if_neg hw
  obtain ⟨g, hg⟩ := ArtinGaloisProofs.HeckeLevelConjugation.glue gc
    (Filter.eventually_cofinite.2 (hS.subset fun w hw => by_contra fun c => hw (hgc w c)))
  have hcj : ∀ w ∉ S, ArtinGaloisProofs.HeckeLevelConjugation.cj (ArtinGaloisProofs.HeckeLevelConjugation.cw w g) (Uw w) = Uw w := fun w hw => by
    ext z
    rw [ArtinGaloisProofs.HeckeLevelConjugation.mem_conjSubgroup_iff₁₃, hg, hgc w hw]
    simp
  have hgS : ∀ w ∉ S, comp D g w = 1 := fun w hw => by rw [← ArtinGaloisProofs.HeckeLevelConjugation.val_localComponent, hg, hgc w hw]; rfl
  refine ⟨g, fun w => ArtinGaloisProofs.HeckeLevelConjugation.cj (ArtinGaloisProofs.HeckeLevelConjugation.cw w g) (Uw w), hgS,
    ⟨⟨ArtinGaloisProofs.HeckeLevelConjugation.mem_conj_iff_forall_component hU g, ?_⟩, hS, fun w hw => (hcj w hw).trans (hout w hw), fun w => ?_, w₀, ?_⟩, fun w => ?_⟩
  · exact Filter.eventually_cofinite.2 (hS.subset fun w hw => by_contra fun c => hw ((hcj w c).trans (hout w c)))
  · have e : (ArtinGaloisProofs.HeckeLevelConjugation.cj (ArtinGaloisProofs.HeckeLevelConjugation.cw w g) (Uw w) : Set (GL (Fin D.N) (w.adicCompletion D.K))) =
        ((Homeomorph.mulLeft (ArtinGaloisProofs.HeckeLevelConjugation.cw w g)).trans (Homeomorph.mulRight (ArtinGaloisProofs.HeckeLevelConjugation.cw w g)⁻¹)) ''
          (Uw w : Set _) := rfl
    rw [e]
    exact ⟨(Homeomorph.isOpenMap _) _ (hoc w).1, (hoc w).2.image (Homeomorph.continuous _)⟩
  · rintro _ ⟨k, hk, rfl⟩ m hm hp
    rw [← map_pow] at hp
    rw [hw₀ k hk m hm ((MulAut.conj (ArtinGaloisProofs.HeckeLevelConjugation.cw w₀ g)).injective (hp.trans (map_one _).symm)), map_one]
  · by_cases hw : w ∈ S
    · intro z hz
      refine hg₀ w ?_
      rwa [show g₀ w = ArtinGaloisProofs.HeckeLevelConjugation.cw w g by rw [hg]; exact (if_pos hw).symm]
    · exact ((hcj w hw).trans (hout w hw)).le

variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) {V : Type} [AddCommGroup V] [Module ℂ V]
  (σ : Representation ℂ (GL (Fin D.N) D.K) V) (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V)

theorem classMap_formTranslationMap (g : FiniteAdelicGL₁₁ D) (U : Subgroup (FiniteAdelicGL₁₁ D)) (h1 : ∀ u ∈ ArtinGaloisProofs.HeckeLevelConjugation.cj g U, g⁻¹ * u * g ∈ U)
    (h2 : ∀ u ∈ U, g⁻¹⁻¹ * u * g⁻¹ ∈ ArtinGaloisProofs.HeckeLevelConjugation.cj g U)
    (d : ∀ n, Om D j ρi U n → Om D j ρi U (n + 1)) (i : ℕ) (cl : Om D j ρi U i → HcV D U σ i)
    (hcl : ClF D j σ ρi U d i cl) :
    ClF D j σ ρi (ArtinGaloisProofs.HeckeLevelConjugation.cj g U)
      (fun n v => FormTranslationMap D j ρi g h1 (n + 1) (d n (FormTranslationMap D j ρi g⁻¹ h2 n v))) i
      (fun v => ArtinGaloisProofs.HeckeLevelConjugation.eg σ U g i (cl (FormTranslationMap D j ρi g⁻¹ h2 i v))) := by
  obtain ⟨hon, hlin, hker, hhk⟩ := hcl
  have r : ∀ k v, FormTranslationMap D j ρi g⁻¹ h2 k (FormTranslationMap D j ρi g h1 k v) = v := fun k v =>
    formTranslationMap_formTranslationMap D j ρi g g⁻¹ h1 h2 (inv_mul_cancel g) k v
  have r' : ∀ k v, FormTranslationMap D j ρi g h1 k (FormTranslationMap D j ρi g⁻¹ h2 k v) = v := fun k v =>
    formTranslationMap_formTranslationMap D j ρi g⁻¹ g h2 h1 (mul_inv_cancel g) k v
  have z : ∀ n (v : Om D j ρi (ArtinGaloisProofs.HeckeLevelConjugation.cj g U) n),
      FormTranslationMap D j ρi g h1 (n + 1) (d n (FormTranslationMap D j ρi g⁻¹ h2 n v)) = 0 → d n (FormTranslationMap D j ρi g⁻¹ h2 n v) = 0 := fun n v h => by
    rw [← r (n + 1) (d n (FormTranslationMap D j ρi g⁻¹ h2 n v)), h]
    exact map_zero _
  refine ⟨fun x => ?_, fun v v' t hv hd hv' hd' => ?_, fun v hv hd => ?_, fun t φ' hφ v v' hv hd hR => ?_⟩
  · obtain ⟨v, hv, hd, hx⟩ := hon ((ArtinGaloisProofs.HeckeLevelConjugation.eg σ U g i).symm x)
    refine ⟨FormTranslationMap D j ρi g h1 i v, differentialFormsRep_formTranslationMap_fixed D j ρi g h1 i v hv, ?_, ?_⟩
    · dsimp only
      rw [r, hd]
      exact map_zero _
    · dsimp only
      rw [r, hx, LinearEquiv.apply_symm_apply]
  · dsimp only
    rw [map_add, map_smul, hlin _ _ t (differentialFormsRep_formTranslationMap_fixed D j ρi g⁻¹ h2 i v hv) (z i v hd) (differentialFormsRep_formTranslationMap_fixed D j ρi g⁻¹ h2 i v' hv') (z i v' hd'),
      map_add, map_smul]
  · dsimp only
    rw [LinearEquiv.map_eq_zero_iff, hker _ (differentialFormsRep_formTranslationMap_fixed D j ρi g⁻¹ h2 i v hv) (z i v hd)]
    constructor
    · rintro ⟨k, u, hk, hu, e⟩
      subst hk
      refine ⟨k, FormTranslationMap D j ρi g h1 k u, rfl, differentialFormsRep_formTranslationMap_fixed D j ρi g h1 k u hu, ?_⟩
      simp only at e ⊢
      rw [r, e, r']
    · rintro ⟨k, u, hk, hu, e⟩
      subst hk
      refine ⟨k, FormTranslationMap D j ρi g⁻¹ h2 k u, rfl, differentialFormsRep_formTranslationMap_fixed D j ρi g⁻¹ h2 k u hu, ?_⟩
      simp only at e ⊢
      rw [← e, r]
  · dsimp only
    have ht : g * (g⁻¹ * t * g) * g⁻¹ = t := by group
    have hφ2 : IsDoubleCosetHeckeOperator₃ D (ArtinGaloisProofs.HeckeLevelConjugation.cj g U) σ (g * (g⁻¹ * t * g) * g⁻¹) φ' := by rw [ht]; exact hφ
    rw [← ht] at hR
    have hT : IsHeckeImageCochain D U (g⁻¹ * t * g) (FormTranslationMap D j ρi g⁻¹ h2 i v : Alt D V i) (FormTranslationMap D j ρi g⁻¹ h2 i v' : Alt D V i) := by
      rw [coe_formTranslationMap, coe_formTranslationMap]
      exact hkRel_T D g _ _ _ (FormTranslationMap D j ρi g⁻¹ h2 i v).2.2.2.1 hR
    rw [hhk _ _ (ArtinGaloisProofs.HeckeLevelConjugation.isHecke_conjugateLevelIso_pull g hφ2) _ _ (differentialFormsRep_formTranslationMap_fixed D j ρi g⁻¹ h2 i v hv) (z i v hd) hT]
    exact ArtinGaloisProofs.HeckeLevelConjugation.conjugateLevel_cohomologyEnd g (by simp) i _

theorem inj_T (g : FiniteAdelicGL₁₁ D) (U : Subgroup (FiniteAdelicGL₁₁ D)) (S : Set (RamanujanSelberg.Pl D.K)) (hS : S.Finite)
    (hg : ∀ w ∉ S, comp D g w = 1) (h1 : ∀ u ∈ ArtinGaloisProofs.HeckeLevelConjugation.cj g U, g⁻¹ * u * g ∈ U)
    (h2 : ∀ u ∈ U, g⁻¹⁻¹ * u * g⁻¹ ∈ ArtinGaloisProofs.HeckeLevelConjugation.cj g U)
    (φ : RamanujanSelberg.G D.K D.N → ℂ) (i : ℕ) (cl : Om D j ρi U i → HcV D U σ i)
    (h : Set.InjOn (fun v => ArtinGaloisProofs.HeckeLevelConjugation.eg σ U g i (cl (FormTranslationMap D j ρi g⁻¹ h2 i v)))
      {v : Om D j ρi (ArtinGaloisProofs.HeckeLevelConjugation.cj g U) i | (v : Alt D V i) ∈ HorizontalCochains D j ρi (ArtinGaloisProofs.HeckeLevelConjugation.cj g U) φ i}) :
    Set.InjOn cl {v : Om D j ρi U i | (v : Alt D V i) ∈ HorizontalCochains D j ρi U φ i} := by
  have r : ∀ v, FormTranslationMap D j ρi g⁻¹ h2 i (FormTranslationMap D j ρi g h1 i v) = v := fun v =>
    formTranslationMap_formTranslationMap D j ρi g g⁻¹ h1 h2 (inv_mul_cancel g) i v
  intro a ha b hb e
  have := h (T_mem_coch1 D j ρi S hS g h1 hg φ ha : _ ∈ HorizontalCochains D j ρi _ φ i)
    (T_mem_coch1 D j ρi S hS g h1 hg φ hb : _ ∈ HorizontalCochains D j ρi _ φ i)
    (x₁ := FormTranslationMap D j ρi g h1 i a) (x₂ := FormTranslationMap D j ρi g h1 i b) (by simp only [r]; exact congrArg _ e)
  rw [← r a, this, r]

theorem main : ArtinGalois.HarmonicFormComparison.HarmInjRed := by
  unfold ArtinGalois.HarmonicFormComparison.HarmInjRed ArtinGalois.HarmonicFormComparison.HarmInjK ArtinGalois.HarmonicFormComparison.HarmInj
  intro hK hP B D j wt V _ _ σ ρi hwt hext U Uw S f A hn hL hSph hR hA hGE d hd i hi cl c1 c2 c3 c4
  obtain ⟨g, Uw', hg, hL', hK'⟩ := lev_conj D U Uw S hL
  have h1 : ∀ u ∈ ArtinGaloisProofs.HeckeLevelConjugation.cj g U, g⁻¹ * u * g ∈ U := fun _ hu => ArtinGaloisProofs.HeckeLevelConjugation.mem_conjSubgroup_iff₁₃.1 hu
  have h2 : ∀ u ∈ U, g⁻¹⁻¹ * u * g⁻¹ ∈ ArtinGaloisProofs.HeckeLevelConjugation.cj g U := fun u hu =>
    ArtinGaloisProofs.HeckeLevelConjugation.mem_conjSubgroup_iff₁₃.2 (by simpa [mul_assoc] using hu)
  obtain ⟨e1, e2, e3, e4⟩ := classMap_formTranslationMap D j σ ρi g U h1 h2 d i cl ⟨c1, c2, c3, c4⟩
  have hGE' : ∃ i, GeneralisedHeckeEigenspace₂ D (ArtinGaloisProofs.HeckeLevelConjugation.cj g U) σ S A i ≠ ⊥ := hGE.imp fun k hk c => hk (by
    rw [← ArtinGaloisProofs.HeckeLevelConjugation.map_GE g S A hg k, Submodule.map_eq_bot_iff] at c
    exact c)
  exact inj_T D j σ ρi g U S hL.2.1 hg h1 h2 _ i cl
    (hK hP D j wt σ ρi hwt hext _ Uw' S f A hn hL' hK' hSph hR hA hGE' _
      (isChevalleyEilenberg_translate D j ρi g g⁻¹ h1 h2 (mul_inv_cancel g) d hd) i hi _ e1 e2 e3 e4)

end ArtinGaloisProofs.HarmonicClassInjectivity

theorem ArtinGalois.HarmonicFormComparison.harmInjRed_holds : ArtinGalois.HarmonicFormComparison.HarmInjRed := ArtinGaloisProofs.HarmonicClassInjectivity.main
