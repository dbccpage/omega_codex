import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitSum.CountableRationalPoints
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Matrix Set
open scoped Classical ENNReal Pointwise
noncomputable section
namespace ArtinGaloisProofs.OrbitalDecomposition
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.AutomorphicHeckeAnalysis.OneCut

lemma sub_smul_set {G : Type} [Group G] (H : Subgroup G) (c : H) (S : Set G) : c • S = (c : G) • S := by
  ext x; simp only [Set.mem_smul_set, Subgroup.smul_def, smul_eq_mul]

theorem unipotentCosetSumUnfolding_holds : UnipotentCosetSumUnfolding := by
  intro k _ _ g N ι' ρ f hR hf hmeas hsum hbd DF hDF
  obtain ⟨h, hhI, hh⟩ := hbd
  have iH : (g.Z N).μU.IsHaarMeasure := (g.Z N).hU
  have iQ := countable_rational_unipotent (k := k) N
  have iF := countable_unipotentRational g N
  have iSQ := smulInv N (g.Z N).μU ((RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N))
  have iSF := smulInv N (g.Z N).μU ((ConjFixedRationalUnipotent g N).subgroupOf (AdelicUpperUnipotent k N))
  have hDU : IsFundamentalDomain ((RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N)) (g.Z N).DU (g.Z N).μU := (g.Z N).fdU
  have huniq : ∀ i j (φ ψ : AdelicUpperUnipotent k N), φ.1 ∈ ConjFixedRationalUnipotent g N → ψ.1 ∈ ConjFixedRationalUnipotent g N → φ * ρ i = ψ * ρ j → i = j ∧ φ = ψ := by
    intro i j φ ψ hφ hψ he
    have hγ : (φ * ρ i).1 ∈ RationalGeneralLinear k N := (RationalGeneralLinear k N).mul_mem hφ.1.2 (hR.1 i)
    obtain ⟨p, -, hu⟩ := hR.2 (φ * ρ i) hγ
    have e1 := hu (i, φ) ⟨hφ, rfl⟩
    have e2 := hu (j, ψ) ⟨hψ, he⟩
    have := e1.trans e2.symm
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  have hone : (1 : AdelicUpperUnipotent k N).1 ∈ ConjFixedRationalUnipotent g N := (ConjFixedRationalUnipotent g N).one_mem
  let ρΓ : ι' → (RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N) := fun i => ⟨ρ i, hR.1 i⟩
  have hinj : Function.Injective ρΓ := fun i j e =>
    (huniq i j 1 1 hone hone (by rw [one_mul, one_mul]; exact congrArg Subtype.val e)).1
  have iC : Countable ι' := hinj.countable
  let D' : Set (AdelicUpperUnipotent k N) := ⋃ i, ρ i • (g.Z N).DU
  have hsm : ∀ i, ρ i • (g.Z N).DU = ρΓ i • (g.Z N).DU := fun i => (sub_smul_set _ (ρΓ i) _).symm
  have hdisj : ∀ (a b : AdelicUpperUnipotent k N) (i j : ι'), a.1 ∈ ConjFixedRationalUnipotent g N → b.1 ∈ ConjFixedRationalUnipotent g N → (a ≠ b ∨ i ≠ j) →
      AEDisjoint (g.Z N).μU ((a * ρ i) • (g.Z N).DU) ((b * ρ j) • (g.Z N).DU) := by
    intro a b i j ha hb hne
    have hc : (a * ρ i).1 ∈ RationalGeneralLinear k N := (RationalGeneralLinear k N).mul_mem ha.1.2 (hR.1 i)
    have hd : (b * ρ j).1 ∈ RationalGeneralLinear k N := (RationalGeneralLinear k N).mul_mem hb.1.2 (hR.1 j)
    have hcd : (⟨a * ρ i, hc⟩ : (RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N)) ≠ ⟨b * ρ j, hd⟩ := by
      intro e
      obtain ⟨e1, e2⟩ := huniq i j a b ha hb (congrArg Subtype.val e)
      rcases hne with hne | hne
      · exact hne e2
      · exact hne e1
    have := hDU.aedisjoint hcd
    simpa only [Function.onFun, sub_smul_set] using this
  have hD' : IsFundamentalDomain ((ConjFixedRationalUnipotent g N).subgroupOf (AdelicUpperUnipotent k N)) D' (g.Z N).μU := by
    refine ⟨NullMeasurableSet.iUnion fun i => by rw [hsm]; exact hDU.nullMeasurableSet_smul (ρΓ i), ?_, ?_⟩
    · filter_upwards [hDU.ae_covers] with x hx
      obtain ⟨γ, hγ⟩ := hx
      obtain ⟨⟨i, φ⟩, ⟨hφ, he⟩, -⟩ := hR.2 (γ⁻¹ : (RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N)).1 (γ⁻¹).2
      refine ⟨⟨φ⁻¹, (ConjFixedRationalUnipotent g N).inv_mem hφ⟩, mem_iUnion.2 ⟨i, ?_⟩⟩
      refine ⟨γ • x, hγ, ?_⟩
      have e : ρ i = φ⁻¹ * (γ⁻¹ : (RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N)).1 := by rw [he]; group
      show ρ i * ((γ : AdelicUpperUnipotent k N) * x) = φ⁻¹ * x
      rw [e, Subgroup.coe_inv]; group
    · intro a b hab
      simp only [Function.onFun, D', Set.smul_set_iUnion]
      rw [AEDisjoint.iUnion_left_iff]
      intro i
      rw [AEDisjoint.iUnion_right_iff]
      intro j
      have e1 : a • (ρ i • (g.Z N).DU) = ((a : AdelicUpperUnipotent k N) * ρ i) • (g.Z N).DU := by
        rw [sub_smul_set, smul_smul]
      have e2 : b • (ρ j • (g.Z N).DU) = ((b : AdelicUpperUnipotent k N) * ρ j) • (g.Z N).DU := by
        rw [sub_smul_set, smul_smul]
      rw [e1, e2]
      exact hdisj a b i j a.2 b.2 (Or.inl fun e => hab (Subtype.ext e))
  have hemb : ∀ i, MeasurableEmbedding (fun x : AdelicUpperUnipotent k N => ρ i * x) := fun i => (MeasurableEquiv.mulLeft (ρ i)).measurableEmbedding
  have hmp : ∀ i, MeasurePreserving (fun x : AdelicUpperUnipotent k N => ρ i * x) (g.Z N).μU (g.Z N).μU := fun i =>
    measurePreserving_mul_left (g.Z N).μU (ρ i)
  have himg : ∀ i, (fun x : AdelicUpperUnipotent k N => ρ i * x) '' (g.Z N).DU = ρ i • (g.Z N).DU := fun i => rfl
  have exists_opens_agree_mem : ∀ i, ∫ x in ρ i • (g.Z N).DU, f x ∂(g.Z N).μU = ∫ u in (g.Z N).DU, f (ρ i * u) ∂(g.Z N).μU := by
    intro i; rw [← himg]; exact (hmp i).setIntegral_image_emb (hemb i) f _
  have hlpiece : ∀ i, ∫⁻ x in ρ i • (g.Z N).DU, ‖f x‖ₑ ∂(g.Z N).μU = ∫⁻ u in (g.Z N).DU, ‖f (ρ i * u)‖ₑ ∂(g.Z N).μU := by
    intro i; rw [← himg]; exact ((hmp i).setLIntegral_comp_emb (hemb i) _ _).symm
  have hsumfin : ∑' i, ∫⁻ u in (g.Z N).DU, ‖f (ρ i * u)‖ₑ ∂(g.Z N).μU ≠ ⊤ := by
    rw [← lintegral_tsum fun i => (hmeas i).enorm]
    refine ne_top_of_le_ne_top hhI.2.ne ?_
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem₀ (g.Z N).fdU.nullMeasurableSet] with u hu
    have e : ∑' i, ‖f (ρ i * u)‖ₑ = ENNReal.ofReal (∑' i, ‖f (ρ i * u)‖) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) (hsum u hu)]
      simp only [ofReal_norm]
    rw [e, Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal ((hh u hu).trans (le_abs_self _))
  have hD'int : IntegrableOn f D' (g.Z N).μU := by
    refine ⟨?_, ?_⟩
    · rw [aestronglyMeasurable_iUnion_iff]
      intro i
      rw [← himg, ← ((hmp i).restrict_image_emb (hemb i) _).map_eq]
      exact (hemb i).aestronglyMeasurable_map_iff.mpr (hmeas i)
    · unfold HasFiniteIntegral
      calc ∫⁻ x in D', ‖f x‖ₑ ∂(g.Z N).μU ≤ ∑' i, ∫⁻ x in ρ i • (g.Z N).DU, ‖f x‖ₑ ∂(g.Z N).μU :=
            lintegral_iUnion_le _ _
        _ = ∑' i, ∫⁻ u in (g.Z N).DU, ‖f (ρ i * u)‖ₑ ∂(g.Z N).μU := tsum_congr hlpiece
        _ < ⊤ := lt_top_iff_ne_top.mpr hsumfin
  have hmain : ∫ x in D', f x ∂(g.Z N).μU = ∫ u in (g.Z N).DU, ∑' i, f (ρ i * u) ∂(g.Z N).μU := by
    rw [integral_iUnion_ae (fun i => by rw [hsm]; exact hDU.nullMeasurableSet_smul (ρΓ i))
      (fun i j hij => by simpa only [one_mul] using hdisj 1 1 i j hone hone (Or.inr hij)) hD'int]
    rw [tsum_congr exists_opens_agree_mem, integral_tsum hmeas hsumfin]
  refine ⟨(hD'.integrableOn_iff hDF (fun φ x => hf φ.1 φ.2 x)).mp hD'int, ?_⟩
  rw [← hmain]
  exact hD'.setIntegral_eq hDF (fun φ x => hf φ.1 φ.2 x)
end ArtinGaloisProofs.OrbitalDecomposition
