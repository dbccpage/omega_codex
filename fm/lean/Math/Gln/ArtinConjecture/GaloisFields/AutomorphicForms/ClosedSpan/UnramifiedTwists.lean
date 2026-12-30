import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ClosedSpan.TrivialBaseChange
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ClosedSpan.MultiplicationOperator
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ClosedSpan.IntegralScalarProducts
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ClosedSpan.CharacterBound
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_s3
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.InducedDatumApproximation ArtinGalois.InducedConverseTheorem ArtinGalois.BaseChangeIntermediate ArtinGalois.FieldTowers
open DworkFamily.St (Fld)

theorem single_r {F : Type} [Field F] [NumberField F] (g : RamanujanSelberg.Form F) : (ArtinGalois.Par.single g).r = 1 := rfl

theorem exists_baseChange_character₂ (hM : ArtinGalois.LocalGlobalCompatibilityInputs.Main) (hBa : Base) {F K : Type} [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra F K] (χ : RamanujanSelberg.Form F) (hn : χ.n = 1) (hχ : Sph χ.φ) :
    ∃ χ' : RamanujanSelberg.Form K, χ'.n = 1 ∧ Sph χ'.φ ∧ EqAtAlmostAllPlaces (cuspFormDatum χ') (res K (cuspFormDatum χ)) := by
  obtain ⟨g, hg⟩ := hM.norm F K χ hn hχ
  have hW := hg.1
  have hS : IsSum (ArtinGalois.Par.single g) := (hBa.dict F K).2.2.2 χ _ hW
  have hae := ((hBa.dict F K).2.1 χ (ArtinGalois.Par.single g) hχ hS).1 hW
  have hd : isobaricSumDatum (ArtinGalois.Par.single g) = cuspFormDatum g := by
    funext v m
    change ∑ _i : Fin 1, ((RamanujanSelberg.q v ^ (-((0 : ℝ) * m)) : ℝ) : ℂ) * cuspFormDatum g v m = _
    simp
  rw [hd] at hae
  have hrank := hW.2.2.1
  change ∑ _i : Fin 1, g.n = χ.n at hrank
  simp at hrank
  exact ⟨g, hrank.trans hn, hS.2 ⟨0, by simp [ArtinGalois.Par.single]⟩, hae⟩

theorem gen_fin' (hip : IsSemidefiniteInnerProduct) (horth : Orth) {k' L K : Fld} [NumberField K] {l : ℕ} {y : Dat K}
    (hy : Gen k' L K l y) : HasFiniteNorm y := by
  obtain ⟨M, hM, h, B, -, hB, -, rfl⟩ := hy
  have hB' := (form_fin0 hip horth B hB).1
  let _ := ArtinGalois.alg h
  exact ((hip K M).2.2.2.2 0 (cuspFormDatum B) finN_zero hB').1

theorem star_le_one {F : Type} [Field F] [NumberField F] (η : RamanujanSelberg.Form F) (hn : η.n = 1) (v : RamanujanSelberg.Pl F) (m : ℕ) :
    ‖star (cuspFormDatum η) v m‖ ≤ 1 := by
  rw [Pi.star_apply, Pi.star_apply, norm_star]; exact norm_character_data_le_one η hn v m

theorem twist_gen (hM : ArtinGalois.LocalGlobalCompatibilityInputs.Main) (hBa : Base) (hR1 : ArtinGalois.EL.R1) (hdeg : ArtinGalois.AbelianUnramifiedComparison.Deg)
    {k' L K : Fld} [NumberField L] [NumberField K] (hKL : K ≤ L) (l : ℕ) (hs : SplitsCompletely l L)
    (η : RamanujanSelberg.Form K) (hη : FinChar η) (hηl : UnrOver l η) (y : Dat K) (hy : Gen k' L K l y) :
    Appr {y | Gen k' L K l y} (star (cuspFormDatum η) * y) := by
  have hip := hBa.ip
  obtain ⟨M, hMnf, hKM, B', hlay, hB', hB'l, rfl⟩ := hy
  let _ := ArtinGalois.alg hKM
  have hML : M ≤ L := hlay.2.1
  obtain ⟨gb, hgb, hgbn, hgbae⟩ := (hBa.tw K).2.1 η hη.2.1
  have hgbn1 : gb.n = 1 := hgbn.trans hη.1
  obtain ⟨gM, hgMn, hgM, hgMae⟩ := exists_baseChange_character₂ hM hBa (F := K) (K := M) gb hgbn1 hgb
  have hgMl : ∀ w : RamanujanSelberg.Pl M, (l : 𝓞 M) ∈ w.asIdeal → Unr w gM.φ := by
    intro w hw
    have hloc := split_local K M L hKM hML l hs w hw
    have hv : (l : 𝓞 K) ∈ (w.under (𝓞 K)).asIdeal := by
      show (l : 𝓞 K) ∈ Ideal.comap (algebraMap (𝓞 K) (𝓞 M)) w.asIdeal
      rw [Ideal.mem_comap, map_natCast]; exact hw
    refine unramified_baseChange_of_degree_one hR1 hdeg gb gM hgbn1 hgMn hgMae w (by rw [hloc.1, hloc.2]) ?_
    exact dual_unr hR1 hBa.tw η gb hη hgbn1 hgbae _ (hηl _ hv)
  obtain ⟨C, hC, -, hCae⟩ := (hBa.tw M).1 B' gM hB' hgM hgMn
  have hCl : UnrOver l C := fun w hw => (((hR1 M M).2.2.2 B' C gM w hB' hC hgMn hCae (hB'l w hw)).2 (hgMl w hw))
  have hgen : Gen k' L K l (inductionAlongInclusion hKM (cuspFormDatum C)) := ⟨M, hMnf, hKM, C, hlay, hC, hCl, rfl⟩
  have hG : ∀ y ∈ {y | Gen k' L K l y}, HasFiniteNorm y := fun y hy => gen_fin' hip hM.orth hy
  obtain ⟨ϑ1, hϑ1, hb1⟩ := hM.lrs M B' hB'
  obtain ⟨ϑ2, hϑ2, hb2⟩ := hM.lrs M C hC
  set ϑ := min ϑ1 ϑ2
  have hϑ : 0 < ϑ := lt_min hϑ1 hϑ2
  have hfB : HasFiniteNorm (inductionAlongInclusion hKM (cuspFormDatum B')) := gen_fin' hip hM.orth ⟨M, hMnf, hKM, B', hlay, hB', hB'l, rfl⟩
  have hfT : HasFiniteNorm (star (cuspFormDatum η) * inductionAlongInclusion hKM (cuspFormDatum B')) :=
    ((hip K K).2.2.2.1 _ _ 1 hfB (star_le_one η hη.1)).1
  have hbT : Bd ϑ (star (cuspFormDatum η) * inductionAlongInclusion hKM (cuspFormDatum B')) :=
    bd_mul_le (bd_ind (bd_mono hb1 (min_le_left _ _))) (star_le_one η hη.1)
  have hbC : Bd ϑ (inductionAlongInclusion hKM (cuspFormDatum C)) := bd_ind (bd_mono hb2 (min_le_right _ _))
  have hae : EqAtAlmostAllPlaces (inductionAlongInclusion hKM (cuspFormDatum C)) (star (cuspFormDatum η) * inductionAlongInclusion hKM (cuspFormDatum B')) := by
    have e1 : EqAtAlmostAllPlaces (star (cuspFormDatum η) * inductionAlongInclusion hKM (cuspFormDatum B')) (ind K (cuspFormDatum B' * res M (star (cuspFormDatum η)))) := by
      refine Eventually.of_forall fun v m hm => ?_
      have := (hBa.adj K M).2.2.2.1 (cuspFormDatum B') (star (cuspFormDatum η)) v m hm
      rw [this, Pi.mul_apply, Pi.mul_apply, mul_comm]; rfl
    have e2 : EqAtAlmostAllPlaces (cuspFormDatum B' * res M (star (cuspFormDatum η))) (cuspFormDatum C) := by
      have a1 : EqAtAlmostAllPlaces (res M (star (cuspFormDatum η))) (cuspFormDatum gM) :=
        ae_trans' (ae_res (K := M) (ae_symm' hgbae)) (ae_symm' hgMae)
      exact ae_trans' (ae_mul (ae_refl' _) a1) (ae_symm' hCae)
    exact ae_symm' (ae_trans' e1 (ae_ind e2))
  exact appr_ae hip _ hG hϑ (gen_fin' hip hM.orth hgen) hfT hbC hbT hae (appr_self hip _ hG hgen)

theorem twist_appr' (hM : ArtinGalois.LocalGlobalCompatibilityInputs.Main) (hBa : Base) (hR1 : ArtinGalois.EL.R1) (hdeg : ArtinGalois.AbelianUnramifiedComparison.Deg)
    {k' L K : Fld} [NumberField L] [NumberField K] (hKL : K ≤ L) (l : ℕ) (hs : SplitsCompletely l L)
    (η : RamanujanSelberg.Form K) (hη : FinChar η) (hηl : UnrOver l η) (y : Dat K) (hyF : HasFiniteNorm y)
    (hy : Appr {y | Gen k' L K l y} y) : Appr {y | Gen k' L K l y} (star (cuspFormDatum η) * y) :=
  appr_mul hBa.ip _ (fun y hy => gen_fin' hBa.ip hM.orth hy) _ (star_le_one η hη.1)
    (fun y hy => twist_gen hM hBa hR1 hdeg hKL l hs η hη hηl y hy) hyF hy

end ArtinGaloisProofs.e_s3
