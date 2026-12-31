import Gln.ArtinConjecture.GaloisFields.TraceFormula.RankOrbits.FundamentalDomainIntegral
import Gln.ArtinConjecture.GaloisFields.Statements.ConditionalForms.Part25
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Topology
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.RankOrbits
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA ArtinGaloisProofs.LowerMinorVanishing
variable {k : Fld} [NumberField k] [IsCMField k]

theorem coe_adelicUnipotent_eq {N : ℕ} : (AdelicUpperUnipotent k N : Set (RamanujanSelberg.G k N)) = {u : RamanujanSelberg.G k N | IsUnitriangularOverRing (u : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k))} := by
  ext u
  refine ⟨fun h => unitriangular_coe_of_mem_UA h, fun h => Subgroup.subset_closure ⟨fun i j hij => h.2 i j hij, h.1⟩⟩

theorem isClosed_adelicUnipotent {N : ℕ} : IsClosed (AdelicUpperUnipotent k N : Set (RamanujanSelberg.G k N)) := by
  rw [coe_adelicUnipotent_eq]
  have hc : ∀ i j : Fin N, Continuous fun u : RamanujanSelberg.G k N => (u : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j := fun i j =>
    (continuous_apply j).comp ((continuous_apply i).comp (Units.continuous_val (M := Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k))))
  have e : {u : RamanujanSelberg.G k N | IsUnitriangularOverRing (u : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k))} =
      (⋂ i, (fun u : RamanujanSelberg.G k N => (u : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i i) ⁻¹' {1}) ∩
        ⋂ i, ⋂ j, ⋂ (_ : j < i), (fun u : RamanujanSelberg.G k N => (u : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j) ⁻¹' {0} := by
    ext u; simp [IsUnitriangularOverRing]
  rw [e]
  exact (isClosed_iInter fun i => isClosed_singleton.preimage (hc i i)).inter
    (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_singleton.preimage (hc i j))

theorem val_emb {N : ℕ} : MeasurableEmbedding (fun u : AdelicUpperUnipotent k N => (u : RamanujanSelberg.G k N)) := by
  have : BorelSpace (AdelicUpperUnipotent k N) := ⟨rfl⟩
  have : BorelSpace (RamanujanSelberg.G k N) := ⟨rfl⟩
  have h := (isClosed_adelicUnipotent (k := k) (N := N)).isClosedEmbedding_subtypeVal.measurableEmbedding
  have e : (inferInstance : MeasurableSpace (AdelicUpperUnipotent k N)) = (Subtype.instMeasurableSpace : MeasurableSpace (AdelicUpperUnipotent k N)) := by
    show borel _ = MeasurableSpace.comap Subtype.val _
    rw [BorelSpace.measurable_eq (α := RamanujanSelberg.G k N), borel_comap]
  refine ⟨Subtype.val_injective, continuous_subtype_val.measurable, fun s hs => h.measurableSet_image' ?_⟩
  rw [← e]
  exact hs

theorem intOn_fd (g : GlobalChoices k) {N : ℕ} {E : Set (AdelicUpperUnipotent k N)}
    (hE : IsFundamentalDomain ((RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N)) E (g.Z N).μU) (f : AdelicUpperUnipotent k N → ℂ)
    (hf : ∀ (γ : (RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N)) x, f (γ • x) = f x) :
    IntegrableOn f (g.Z N).DU (g.Z N).μU ↔ IntegrableOn f E (g.Z N).μU := by
  have := countable_rationalUnipotent (k := k) (N := N)
  have : BorelSpace (AdelicUpperUnipotent k N) := ⟨rfl⟩
  have : (g.Z N).μU.IsMulLeftInvariant := (g.Z N).hU.toIsMulLeftInvariant
  have : MeasurableConstSMul ((RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N)) (AdelicUpperUnipotent k N) :=
    ⟨fun c => (continuous_const_mul ((c : AdelicUpperUnipotent k N))).measurable⟩
  have : SMulInvariantMeasure ((RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N)) (AdelicUpperUnipotent k N) (g.Z N).μU :=
    ⟨fun c s hs => measure_preimage_mul (g.Z N).μU (c : AdelicUpperUnipotent k N) s⟩
  exact (g.Z N).fdU.integrableOn_iff hE hf

theorem unipotentQuotient_integral_eq_prod_integral (hUD : ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs.UnipotentMeasureDecomposition₂) (g : GlobalChoices k) {N r : ℕ} (hr1 : 1 ≤ r) (hN : 2 * r < N) {D : Set (RamanujanSelberg.Ad k)}
    (hD : IsAddFundamentalDomain (kA k) D g.μ) (F : RamanujanSelberg.G k N → ℂ)
    (hinv : ∀ γ : RamanujanSelberg.G k N, γ ∈ RationalGeneralLinear k N → γ ∈ AdelicUpperUnipotent k N → ∀ u : RamanujanSelberg.G k N, u ∈ AdelicUpperUnipotent k N → F (γ * u) = F u)
    (hint : IntegrableOn (fun u : AdelicUpperUnipotent k N => F u) (g.Z N).DU (g.Z N).μU) :
    Integrable (fun p : (AdelicUpperUnipotent k r × AdelicUpperUnipotent k r) × YCo k N r => F (yfull N r p.2 * dg N r (p.1.1 : RamanujanSelberg.G k r) (p.1.2 : RamanujanSelberg.G k r)))
        ((((g.Z r).μU.restrict (g.Z r).DU).prod ((g.Z r).μU.restrict (g.Z r).DU)).prod (sectionBoxMeasure g N r D)) ∧
      ∫ u in (g.Z N).DU, F u ∂(g.Z N).μU =
        ∫ p, F (yfull N r p.2 * dg N r (p.1.1 : RamanujanSelberg.G k r) (p.1.2 : RamanujanSelberg.G k r))
          ∂((((g.Z r).μU.restrict (g.Z r).DU).prod ((g.Z r).μU.restrict (g.Z r).DU)).prod (sectionBoxMeasure g N r D)) := by
  obtain ⟨E, hE, hΨ⟩ := hUD k g N r hr1 hN D hD
  have hf : ∀ (γ : (RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N)) (x : AdelicUpperUnipotent k N), (fun u : AdelicUpperUnipotent k N => F u) (γ • x) = F x :=
    fun γ x => hinv γ.1.1 γ.2 γ.1.2 x.1 x.2
  have hintE := (intOn_fd g hE _ hf).mp hint
  have hmap : Integrable F (Measure.map (fun u : AdelicUpperUnipotent k N => (u : RamanujanSelberg.G k N)) ((g.Z N).μU.restrict E)) :=
    (val_emb.integrable_map_iff).mpr hintE
  have hΨ' : MeasurePreserving (fun p : (AdelicUpperUnipotent k r × AdelicUpperUnipotent k r) × YCo k N r => yfull N r p.2 * dg N r (p.1.1 : RamanujanSelberg.G k r) (p.1.2 : RamanujanSelberg.G k r))
      ((((g.Z r).μU.restrict (g.Z r).DU).prod ((g.Z r).μU.restrict (g.Z r).DU)).prod (sectionBoxMeasure g N r D))
      (Measure.map (fun u : AdelicUpperUnipotent k N => (u : RamanujanSelberg.G k N)) ((g.Z N).μU.restrict E)) := hΨ
  refine ⟨(hΨ'.integrable_comp hmap.aestronglyMeasurable).mpr hmap, ?_⟩
  rw [setInt_fd g hE _ hf, ← val_emb.integral_map, ← hΨ'.map_eq,
    integral_map hΨ'.aemeasurable (by rw [hΨ'.map_eq]; exact hmap.aestronglyMeasurable)]

theorem ae_translates (g : GlobalChoices k) {N : ℕ} (f : AdelicUpperUnipotent k N → ℂ)
    (h : ∀ γ : (RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N), AEStronglyMeasurable (fun x => f (γ • x)) ((g.Z N).μU.restrict (g.Z N).DU)) :
    AEStronglyMeasurable f (g.Z N).μU := by
  have := countable_rationalUnipotent (k := k) (N := N)
  have : BorelSpace (AdelicUpperUnipotent k N) := ⟨rfl⟩
  have : (g.Z N).μU.IsMulLeftInvariant := (g.Z N).hU.toIsMulLeftInvariant
  have : MeasurableConstSMul ((RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N)) (AdelicUpperUnipotent k N) :=
    ⟨fun c => (continuous_const_mul ((c : AdelicUpperUnipotent k N))).measurable⟩
  have : SMulInvariantMeasure ((RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N)) (AdelicUpperUnipotent k N) (g.Z N).μU :=
    ⟨fun c s hs => measure_preimage_mul (g.Z N).μU (c : AdelicUpperUnipotent k N) s⟩
  rw [← Measure.restrict_univ (μ := (g.Z N).μU), ← Measure.restrict_congr_set (g.Z N).fdU.iUnion_smul_ae_eq,
    aestronglyMeasurable_iUnion_iff]
  intro γ
  have hmp : MeasurePreserving (γ • · : AdelicUpperUnipotent k N → AdelicUpperUnipotent k N) (g.Z N).μU (g.Z N).μU := measurePreserving_smul γ _
  have he : MeasurableEmbedding (γ • · : AdelicUpperUnipotent k N → AdelicUpperUnipotent k N) := (MeasurableEquiv.smul γ : AdelicUpperUnipotent k N ≃ᵐ AdelicUpperUnipotent k N).measurableEmbedding
  have hr : (g.Z N).μU.restrict (γ • (g.Z N).DU) = Measure.map (γ • · : AdelicUpperUnipotent k N → AdelicUpperUnipotent k N) ((g.Z N).μU.restrict (g.Z N).DU) := by
    conv_lhs => rw [← hmp.map_eq]
    rw [he.restrict_map, Set.preimage_smul, inv_smul_smul]
  rw [hr, he.aestronglyMeasurable_map_iff]
  exact h γ

theorem psi_term (g : GlobalChoices k) {N r : ℕ} (hN : 2 * r < N) (Φ : RamanujanSelberg.G k N → ℂ) (hcc : ∀ x, g.c (g.c x) = x)
    (hZ : ∀ (s : RamanujanSelberg.G k N) (z : kˣ), g.InAdelicSymmetricSpace s → (z : k) * IsCMField.complexConj k z = 1 → Φ (RamanujanSelberg.blockScalarDiagonal N (principalIdele₆ z) * s) = Φ s)
    (p : GL (Fin r) k × RankSectionQuotient k N r) (u : RamanujanSelberg.G k N) :
    Φ (g.act (Psi g hN p).out.1.1 u) = Φ (g.act (gQ (sCirc (cmComplexConjugation k) N r p.1.val)) (gQ p.2.out.1 * u)) := by
  obtain ⟨z, hz, -, hout⟩ := rationalMatrix_parametrisation_eq_smul g hN p
  have hsC : IsUnit (sCirc (cmComplexConjugation k) N r p.1.val) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_det_of_right_inverse (rankRepresentative_mem_symmetricSpace (cmComplexConjugation k) hN ((Matrix.isUnit_iff_isUnit_det _).mp p.1.isUnit)))
  rw [hout, act_scalar_mul_eq_scalar_mul_act, hZ _ z (act_mem_symmetricSpace_of_mem g hcc (adelicOfRational_mem_symmetricSpace g (inS_Mq hN p.1 p.2)) u) hz, Mq_eq_Mm_out]
  unfold RankOrbitPoint
  rw [act_split g hsC (inv_mul_of_isRankSectionMatrix p.2.out.2) u]

theorem term_meas (g : GlobalChoices k) {N : ℕ} (hN : 0 < N) (Φ : RamanujanSelberg.G k N → ℂ) (hC : OrbitSumAbsolutelyConverges g Φ) (hcc : ∀ x, g.c (g.c x) = x)
    (hZ : ∀ (s : RamanujanSelberg.G k N) (z : kˣ), g.InAdelicSymmetricSpace s → (z : k) * IsCMField.complexConj k z = 1 → Φ (RamanujanSelberg.blockScalarDiagonal N (principalIdele₆ z) * s) = Φ s)
    (s : g.RationalSymmetricSpaceModCenter N) :
    AEStronglyMeasurable (fun u : AdelicUpperUnipotent k N => Φ (g.act s.out.1.1 u.1) * ((g.Z N).χ u.1)⁻¹) (g.Z N).μU := by
  refine ae_translates g _ fun γ => ?_
  obtain ⟨G, hG, hγG⟩ := exists_unitriangular_of_rational_unipotent γ.2 γ.1.2
  have hGi : G⁻¹ * G = 1 := nonsing_inv_mul G (by rw [det_eq_one_of_isUnitriangularOverRing (R := k) ⟨hG.1, hG.2⟩]; exact isUnit_one)
  set t : g.RationalSymmetricSpaceModCenter N := Quot.mk _ (trP g hG hGi s) with ht
  have hm := hC.2.2 ({t} : Set (g.RationalSymmetricSpaceModCenter N))
  refine hm.congr (Filter.Eventually.of_forall fun u => ?_)
  show (∑' x : ({t} : Set (g.RationalSymmetricSpaceModCenter N)), Φ (g.act x.1.out.1.1 u.1)) * ((g.Z N).χ u.1)⁻¹ =
    Φ (g.act s.out.1.1 (γ • u).1) * ((g.Z N).χ (γ • u).1)⁻¹
  rw [tsum_singleton t (fun x : g.RationalSymmetricSpaceModCenter N => Φ (g.act x.out.1.1 u.1)), ht, tr_val g hN hcc Φ hZ hG hGi s u.1]
  have e : ((γ • u : AdelicUpperUnipotent k N) : RamanujanSelberg.G k N) = gQ G * u.1 := by rw [← hγG]; rfl
  have h1 : gQ G ∈ RationalGeneralLinear k N := by rw [← hγG]; exact γ.2
  have h2 : gQ G ∈ AdelicUpperUnipotent k N := by rw [← hγG]; exact γ.1.2
  rw [e, unipotentCharacter_mul g h2 u.2, chi_rat g h1 h2, one_mul]

end ArtinGaloisProofs.RankOrbits
