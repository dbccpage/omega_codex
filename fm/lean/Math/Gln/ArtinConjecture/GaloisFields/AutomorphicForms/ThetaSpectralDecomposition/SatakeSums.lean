import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaSpectralDecomposition.Regularity
import Gln.ArtinConjecture.GaloisFields.Statements.SpectralMembers.FinitenessOverCMFields
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ThetaSpectralExpansion
open NumberField IsDedekindDomain DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Sp

theorem sat_sum (hF : HeckeDoubleCosetFinite) {k : Fld} [NumberField k] {N : ℕ} {ι : Type} (w : RamanujanSelberg.Pl k) (A : Multiset ℂ)
    (hA : A.card = N) (s : Finset ι) (φ : ι → RamanujanSelberg.G k N → ℂ) (h : ∀ j ∈ s, RamanujanSelberg.Sat w (φ j) A) :
    RamanujanSelberg.Sat w (fun z => ∑ j ∈ s, φ j z) A := by
  refine ⟨hA, fun x hx g => Finset.sum_congr rfl fun j hj => (h j hj).2.1 x hx g, fun ϖ hϖ i hi g => ?_⟩
  rw [hecke_sum hF, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj => (h j hj).2.2 ϖ hϖ i hi g

theorem intOn {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {N : ℕ} (φ : RamanujanSelberg.G k N → ℂ) (hφ : RamanujanSelberg.IsCuspForm φ)
    (t : RamanujanSelberg.G k N) :
    MeasureTheory.IntegrableOn (fun u : AdelicUpperUnipotent k N => φ (u.1 * 1 * t) * ((g.Z N).χ u.1)⁻¹) (g.Z N).DU (g.Z N).μU := by
  have : OpensMeasurableSpace (AdelicUpperUnipotent k N) := ⟨le_rfl⟩
  obtain ⟨C, hC⟩ := hφ.bdd
  have hχc : Continuous fun u : AdelicUpperUnipotent k N => (g.Z N).χ u.1 := by
    unfold Fix.χ
    refine continuous_subtype_val.comp ((g.Z N).cont.comp ?_)
    refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
    split_ifs
    · exact ((Units.continuous_val (M := Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k))).comp continuous_subtype_val).matrix_elem a b
    · exact continuous_const
  have hχ0 : ∀ u : AdelicUpperUnipotent k N, (g.Z N).χ u.1 ≠ 0 := fun u => Circle.coe_ne_zero _
  have hcont : Continuous fun u : AdelicUpperUnipotent k N => φ (u.1 * 1 * t) * ((g.Z N).χ u.1)⁻¹ :=
    (hφ.cont.comp ((continuous_subtype_val.mul continuous_const).mul continuous_const)).mul (hχc.inv₀ hχ0)
  refine MeasureTheory.Measure.integrableOn_of_bounded (M := C) ?_ hcont.aestronglyMeasurable ?_
  · rw [(g.Z N).one]; exact ENNReal.one_ne_top
  · refine Filter.Eventually.of_forall fun u => ?_
    rw [norm_mul, norm_inv]
    have h1 : ‖(g.Z N).χ u.1‖ = 1 := Circle.norm_coe _
    rw [h1, inv_one, mul_one]
    exact hC _

theorem spectralFinitenessCM_of (h : CuspFormFiniteEigenSum) : SpectralFinitenessCM := fun k _ _ N Sg F hN hA => h k N Sg F hN hA

theorem translatedThetaFiniteDecomposition_of (hF : HeckeDoubleCosetFinite) (hC : ThetaTranslateAdmissible) (hFin : SpectralFinitenessCM) (hM : ThetaComponentMemFamily) : TranslatedThetaFiniteDecomposition := by
  intro hIn hSubgroupTreeOfCharts hSat hFC k _ _ k' L K _ _ hS T gc hB g n O hn
  obtain ⟨κ1, h1⟩ := hC hIn hSubgroupTreeOfCharts hSat hFC k k' L K hS T gc hB g n O hn
  obtain ⟨κ2, h2⟩ := hM hIn hSubgroupTreeOfCharts hSat hFC k k' L K hS T gc hB g n O hn
  refine ⟨max κ1 κ2, fun κ hκ Tw hN S t ht i => ?_⟩
  obtain ⟨J, φ, a, hdec⟩ := hFin k (2 * n + 1) Tw.S (fun z => g.θ (S.Φ i 0) (z * t⁻¹)) (by omega)
    (h1 κ (le_of_max_le_left hκ) Tw hN S t ht i)
  have hmem := h2 κ (le_of_max_le_right hκ) Tw hN S t ht i J φ a hdec
  obtain ⟨hsum, hcusp, hsat, -⟩ := hdec
  have hfin : i.2.1.Finite := by
    obtain ⟨C, hC'⟩ := hFC k hB Tw
    obtain ⟨t₀, -, hF0⟩ := i.2.2
    exact (hC' i.1).1.subset (by rw [hF0]; exact fun x hx => hx.1)
  let gj : Fin J → Mem Tw i := fun j => ⟨_, hmem j, hfin⟩
  let _ : Fintype (Mem Tw i) := Fintype.ofFinite _
  refine ⟨fun τ z => ∑ j ∈ Finset.univ.filter (fun j => gj j = τ), φ j z, fun z => ?_, fun τ w hw => ?_, fun τ => ?_⟩
  · rw [finsum_eq_sum_of_fintype, show g.θ (S.Φ i 0) (z * t⁻¹) = ∑ j, φ j z from hsum z]
    exact (Finset.sum_fiberwise Finset.univ gj (fun j => φ j z)).symm
  · have ht' : τ.1 ∈ Tw.Floor i.1 := floor_of Tw i τ
    have hcard : (satAt Tw τ.1 w).card = 2 * n + 1 := (ArtinGaloisProofs.g1true.satAt_card Tw ht' w hw).trans hN
    have hm : Finset.univ.val.map (sv Tw n τ.1 w) = satAt Tw τ.1 w := ArtinGaloisProofs.g1true.map_getD _ hcard
    rw [hm]
    refine sat_sum hF w _ hcard _ φ fun j hj => ?_
    have hj' : gj j = τ := (Finset.mem_filter.1 hj).2
    have e : a j w = satAt Tw τ.1 w := by
      rw [← hj']
      simp only [satAt, dif_pos hw, gj]
    rw [← e]
    exact hsat j w hw
  · have e : (fun u : AdelicUpperUnipotent k (2 * n + 1) => (∑ j ∈ Finset.univ.filter (fun j => gj j = τ), φ j (u.1 * 1 * t)) *
        ((g.Z _).χ u.1)⁻¹) = fun u => ∑ j ∈ Finset.univ.filter (fun j => gj j = τ),
          φ j (u.1 * 1 * t) * ((g.Z _).χ u.1)⁻¹ := by
      funext u; rw [Finset.sum_mul]
    show MeasureTheory.IntegrableOn (fun u : AdelicUpperUnipotent k (2 * n + 1) =>
      (∑ j ∈ Finset.univ.filter (fun j => gj j = τ), φ j (u.1 * 1 * t)) * ((g.Z _).χ u.1)⁻¹) _ _
    rw [e]
    exact MeasureTheory.integrable_finsetSum _ fun j _ => intOn g (φ j) (hcusp j) t

theorem thetaTranslateAdmissible_of (hR : ThetaTranslateCuspidal) : ThetaTranslateAdmissible := by
  intro hIn hSubgroupTreeOfCharts hSat hFC k _ _ k' L K _ _ hS T gc hB g n O hn
  obtain ⟨κ₀, h⟩ := hR hIn hSubgroupTreeOfCharts hSat hFC k k' L K hS T gc hB g n O hn
  refine ⟨κ₀, fun κ hκ Tw hN S t ht i => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h κ hκ Tw hN S t ht i
  refine ⟨h1, fun w hw x hx y => ?_, h2, h3⟩
  have hu : Fin1 (t * RamanujanSelberg.finitePlaceEmbedding w x * t⁻¹) := by
    rw [fin1_iff, map_mul, map_mul, map_inv, (fin1_iff _).1 ht.2.1, (fin1_iff _).1 (fin1_jFin w x)]
    simp
  show g.θ (S.Φ i 0) (y * RamanujanSelberg.finitePlaceEmbedding w x * t⁻¹) = g.θ (S.Φ i 0) (y * t⁻¹)
  rw [show y * RamanujanSelberg.finitePlaceEmbedding w x * t⁻¹ = y * t⁻¹ * (t * RamanujanSelberg.finitePlaceEmbedding w x * t⁻¹) by group]
  unfold GlobalChoices.θ
  refine tsum_congr fun s => ?_
  show S.Φa _ * S.Φf i 0 _ = S.Φa _ * S.Φf i 0 _
  rw [apply_act_mul_eq_of_Arch_of_Fin1 thR g _ _ S.arch _ _ _ hu]
  congr 1
  rw [← act_act g s.out.1.1 (y * t⁻¹) (t * RamanujanSelberg.finitePlaceEmbedding w x * t⁻¹)]
  exact ht.2.2 i _ (act_mem_symmetricSpace₃ inv g _ _ s.out.2) w hw x hx

theorem reducedE (hC : ThC) (hCu : ThetaTranslateAdmissible) (hFin : SpectralFinitenessCM) (hM : ThetaComponentMemFamily) : ArtinGalois.BaseChangeLemmaOfInputs.SpectralSideOfCentralCharacter :=
  reducedD hC (translatedThetaFiniteDecomposition_of hkFin hCu hFin hM)

theorem reducedF (hC : ThC) (hCu : ThetaTranslateCuspidal) (hFin : SpectralFinitenessCM) (hM : ThetaComponentMemFamily) : ArtinGalois.BaseChangeLemmaOfInputs.SpectralSideOfCentralCharacter :=
  reducedE hC (thetaTranslateAdmissible_of hCu) hFin hM

end ArtinGaloisProofs.ThetaSpectralExpansion
