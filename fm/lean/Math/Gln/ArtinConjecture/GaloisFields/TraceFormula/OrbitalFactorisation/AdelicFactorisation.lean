import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitalFactorisation.Assembly
import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitalFactorisation.UnipotentPoints
import Gln.ArtinConjecture.GaloisFields.Statements.Orbits.FactorizationFromSupport
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalOrbitalIntegrals
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.OrbL ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.L9

theorem act_act {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {N : ℕ} (s t : RamanujanSelberg.G k N) :
    g.act (g.act s t) t⁻¹ = s := by
  unfold GlobalChoices.act GlobalChoices.bar
  rw [map_inv]; group

theorem act_mem_symmetricSpace_of_standardConj (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {N : ℕ} (s t : RamanujanSelberg.G k N)
    (hs : g.InAdelicSymmetricSpace s) : g.InAdelicSymmetricSpace (g.act s t) := by
  unfold GlobalChoices.InAdelicSymmetricSpace at *
  unfold GlobalChoices.act
  have hbb : g.bar (g.bar t) = t := bar_bar hC g t
  have hbm : ∀ a b : RamanujanSelberg.G k N, g.bar (a * b) = g.bar a * g.bar b := fun a b => map_mul _ a b
  have hbi : ∀ a : RamanujanSelberg.G k N, g.bar a⁻¹ = (g.bar a)⁻¹ := fun a => map_inv _ a
  rw [hbm, hbm, hbi, hbb]
  calc t⁻¹ * s * g.bar t * ((g.bar t)⁻¹ * g.bar s * t) = t⁻¹ * (s * g.bar s) * t := by group
    _ = 1 := by rw [hs]; group

theorem cpt_act_t {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {N : ℕ} (w : RamanujanSelberg.Pl k) (s t : RamanujanSelberg.G k N)
    (ht : cpt w t = 1) (hbt : g.bar t = t) : cpt w (g.act s t) = cpt w s := by
  unfold GlobalChoices.act
  rw [hbt, map_mul, map_mul, map_inv, ht, inv_one, one_mul, mul_one]

theorem stdAt_of (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {n : ℕ}
    (D : FiniteLocalData g n) (v : (places k).V) (t : RamanujanSelberg.G k (2 * n + 1)) (ht : cpt v.1 t = 1 ∧ cpt (conjOf v.1) t = 1)
    (hbt : g.bar t = t)
    (h : ∀ s : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s →
      (cpt v.1 s ∈ RamanujanSelberg.KO v.1 _ → ArtinGalois.AutomorphicHeckeAnalysis.Fg.loc g n D v (g.act s t⁻¹) = 1) ∧
      (ArtinGalois.AutomorphicHeckeAnalysis.Fg.loc g n D v (g.act s t⁻¹) ≠ 0 → ∃ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 ∧
        cpt v.1 (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s) ∈ RamanujanSelberg.KO v.1 _ ∧ cpt (conjOf v.1) (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s) ∈ RamanujanSelberg.KO (conjOf v.1) _)) :
    ArtinGalois.AutomorphicHeckeAnalysis.Fg.StdAt g n D v := by
  intro s hs
  have h1 := h (g.act s t) (act_mem_symmetricSpace_of_standardConj hC g s t hs)
  rw [act_act] at h1
  refine ⟨fun hK => h1.1 (by rw [cpt_act_t g v.1 s t ht.1 hbt]; exact hK), fun hne => ?_⟩
  obtain ⟨z, hz1, hz2, hz3⟩ := h1.2 hne
  refine ⟨z, hz1, ?_, ?_⟩
  · rw [map_mul] at hz2 ⊢; rw [cpt_act_t g v.1 s t ht.1 hbt] at hz2; exact hz2
  · rw [map_mul] at hz3 ⊢; rw [cpt_act_t g (conjOf v.1) s t ht.2 hbt] at hz3; exact hz3

theorem W_one {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k)
    (i : ArtinGalois.PW.Fam Tw) (f : ∀ v : (places k).V, grp n ((places k).split v) → ℂ) (Φf : RamanujanSelberg.G k (2 * n + 1) → ℂ)
    (Φs : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ)
    (Φi : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K → ℂ)
    (hP : IsUniformPureDatum T Tw n gc g i f Φf Φs Φi) (hS1 : ∀ v ∈ (W0 T Tw n gc).S, ∀ y, f v y = 1) (v : (places k).V)
    (hv : f v = 1) : LocalWhittakerValue₂ g n Φs Φi v = 1 := by
  obtain ⟨Ω, mΩ, ν, p, hν, -, -, hW⟩ := pure_data T Tw n gc g i f Φf Φs Φi hP hS1
  rw [hW v, hv]; exact int_one _ (hν v)

theorem rankZeroOrbitalFactorisation_of_general (hF : ArtinGalois.AutomorphicHeckeAnalysis.Fg.FactGen) : RankZeroOrbitalFactorisation := by
  intro hC hU hConv k _ _ k' L K _ _ hS T gc hB g n O hn
  obtain ⟨cg, c, T₀, hcg, hc, hstd0, hmain⟩ := hF hC k g n
  refine ⟨0, fun κ _ Tw hTw S x hSup hx => ?_⟩
  obtain ⟨hWS, hbt, -, -, hcpt, -, hdata⟩ := hx
  refine ⟨cg * ArtinGalois.AutomorphicHeckeAnalysis.Fg.ArchimedeanIdentityIntegral g (2 * n + 1) S.Φa * ∏ v ∈ T₀ ∪ x.1, c v, fun i μ D hμ hD => ?_⟩
  obtain ⟨f, -, hoff, hP, hstdD⟩ := hD
  have hS1 : ∀ v ∈ (W0 T Tw n gc).S, ∀ y, f v y = 1 := fun v hv y => by
    rw [hoff v fun p hp hpv => hμ p hp (hpv ▸ hv)]; rfl
  have hc1 : ∀ v ∉ T₀ ∪ x.1, c v = 1 := by
    intro v hv
    obtain ⟨D0, hD0⟩ := hdata i 0 (fun p hp => by simp at hp)
    obtain ⟨f0, -, hoff0, hP0, hstd0D⟩ := hD0
    have hvT : v ∉ T₀ := fun h => hv (Finset.mem_union_left _ h)
    have hvE : v ∉ x.1 := fun h => hv (Finset.mem_union_right _ h)
    have hvS : v ∉ (W0 T Tw n gc).S := fun h => hvE (hWS v h)
    have hTest : ArtinGalois.AutomorphicHeckeAnalysis.Fg.TestAt g n D0 v :=
      ⟨fun h => let ⟨ω, _, hT, _⟩ := hP0.2.2.1 v h; ⟨ω, hT⟩, fun h => let ⟨ω, _, hT, _⟩ := hP0.2.2.2 v h; ⟨ω, hT⟩⟩
    have hStd : ArtinGalois.AutomorphicHeckeAnalysis.Fg.StdAt g n D0 v := by
      obtain ⟨c0, -, hc0, hcl⟩ := hstd0D v hvS (fun p hp => by simp at hp)
      refine stdAt_of hC g D0 v x.2 (hcpt v (Or.inl hvE)) hbt fun s hs => ?_
      have := hcl s hs
      rw [hc0 hvE] at this
      exact this
    have h1 := hstd0 D0 v hvT hTest hStd
    have hS10 : ∀ v ∈ (W0 T Tw n gc).S, ∀ y, f0 v y = 1 := fun v hv y => by
      rw [hoff0 v fun p hp _ => by simp at hp]; rfl
    have hw0 : ArtinGalois.AutomorphicHeckeAnalysis.Fg.LocalWhittakerValueAtOne g n D0 v = 1 :=
      W_one T Tw n gc g i f0 _ D0.Φs D0.Φi hP0 hS10 v (hoff0 v fun p hp _ => by simp at hp)
    rw [hw0, mul_one] at h1; exact h1
  let Tset : Finset (places k).V := (T₀ ∪ x.1) ∪ μ.support.image pl
  have hout : ∀ v ∉ Tset, v ∉ T₀ ∪ x.1 ∧ ∀ p ∈ μ.support, pl p ≠ v := fun v hv =>
    ⟨fun h => hv (Finset.mem_union_left _ h), fun p hp hpv => hv (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨p, hp, hpv⟩))⟩
  have hArch : ArtinGalois.AutomorphicHeckeAnalysis.Fg.ArchOnly S.Φa := by
    obtain ⟨x0, Φw, -, hΦw, -⟩ := S.arch
    intro s s' h
    rw [hΦw s, hΦw s']
    congr 1
    exact Finset.prod_congr rfl fun w _ => by rw [h w]
  have hΦ : ∀ s, g.InAdelicSymmetricSpace s → S.Φ i μ s = S.Φa s * D.Φ s := fun s hs => by
    show S.Φa s * S.Φf i μ s = _
    rw [hP.1 s hs]; rfl
  have hTest : ∀ v ∈ Tset, ArtinGalois.AutomorphicHeckeAnalysis.Fg.TestAt g n D v := fun v _ =>
    ⟨fun h => let ⟨ω, _, hT, _⟩ := hP.2.2.1 v h; ⟨ω, hT⟩, fun h => let ⟨ω, _, hT, _⟩ := hP.2.2.2 v h; ⟨ω, hT⟩⟩
  have hStd : ∀ v ∉ Tset, ArtinGalois.AutomorphicHeckeAnalysis.Fg.StdAt g n D v := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := hout v hv
    have hvE : v ∉ x.1 := fun h => hv1 (Finset.mem_union_right _ h)
    have hvS : v ∉ (W0 T Tw n gc).S := fun h => hvE (hWS v h)
    obtain ⟨c0, -, hc0, hcl⟩ := hstdD v hvS hv2
    refine stdAt_of hC g D v x.2 (hcpt v (Or.inl hvE)) hbt fun s hs => ?_
    have := hcl s hs
    rw [hc0 hvE] at this
    exact this
  have hsub : T₀ ⊆ Tset := fun v hv => Finset.mem_union_left _ (Finset.mem_union_left _ hv)
  rw [hmain S.Φa (S.Φ i μ) D Tset hsub hArch hΦ hTest hStd, Finset.prod_mul_distrib]
  have hcT : ∏ v ∈ Tset, c v = ∏ v ∈ T₀ ∪ x.1, c v :=
    (Finset.prod_subset Finset.subset_union_left fun v _ hn => hc1 v hn).symm
  have hWT : ∏ v ∈ Tset, ArtinGalois.AutomorphicHeckeAnalysis.Fg.LocalWhittakerValueAtOne g n D v = ∏ᶠ v, LocalWhittakerValue₂ g n D.Φs D.Φi v := by
    refine (finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_).symm
    by_contra hn
    exact hv (W_one T Tw n gc g i f _ D.Φs D.Φi hP hS1 v (hoff v (hout v hn).2))
  rw [hcT, hWT]
  ring

theorem yLoc : ArtinGalois.AutomorphicHeckeAnalysis.Fg.LocalOrbitsOfFactorisation := fun hF => asm3 (rankZeroOrbitalFactorisation_of_general hF)

end ArtinGaloisProofs.LocalOrbitalIntegrals
