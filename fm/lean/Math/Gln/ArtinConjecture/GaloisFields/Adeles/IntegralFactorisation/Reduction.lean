import Gln.ArtinConjecture.GaloisFields.Statements.Orbits.IdentityOrbitFactorization
import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.SystemExistencePieces
import Gln.ArtinConjecture.GaloisFields.Adeles.Conjugation.Main
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open NumberField.InfinitePlace.Completion
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GlobalIntegralFactorisation
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.Sx ArtinGalois.AutomorphicHeckeAnalysis
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {k : Fld} [NumberField k] [IsCMField k]

theorem supportedOffS_zero {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS)
    (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) : IsSupportedOffS T Tw n gc 0 := by
  intro p hp; simp at hp

theorem fOf_zero {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS)
    (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (i : ArtinGalois.PW.Fam Tw) (v : (places k).V) (y) :
    fOf T Tw n gc i 0 v y = 1 := by
  simp [fOf]

theorem act_cpt (g : GlobalChoices k) {N : ℕ} (s t : RamanujanSelberg.G k N) (w : RamanujanSelberg.Pl k)
    (hb : g.bar t = t) (hw : cpt w t = 1) : cpt w (g.act s t⁻¹) = cpt w s := by
  have hb' : g.bar t⁻¹ = t⁻¹ := by
    unfold GlobalChoices.bar at hb ⊢
    rw [map_inv, hb]
  unfold GlobalChoices.act
  rw [hb', inv_inv, map_mul, map_mul, map_inv, hw]
  simp

theorem globalFactorisation_of_general_of_archimedean (hF : ArtinGalois.AutomorphicHeckeAnalysis.Fg.FactGen) (hA : ArtinGalois.AutomorphicHeckeAnalysis.Fg.ArchFac) : ArtinGalois.AutomorphicHeckeAnalysis.Sx.GlobalFactorisationClaim := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Sx.GlobalFactorisationClaim GFactP
  intro hB hI hP k _ _ k' L K _ _ hS T gc hbase g n O₁ O₂ Tw Lf κ Φa hn hN hok hArch hW
  have hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd := ArtinGalois.BaseChangeLemmaOfInputs.tConj_holds
  obtain ⟨cg, c, T₀, hcg, hc, -, hfac⟩ := hF hC k g n
  obtain ⟨x, Φw, hx, hΦa, hΦ1⟩ := hW
  obtain ⟨C, R, t, ht1, htd, htdiag, htbar, htR, hmain, -⟩ := hok.2.main
  refine ⟨cg * x * ∏ v ∈ T₀ ∪ R ∪ (W0 T Tw n gc).S, c v,
    mul_ne_zero (mul_ne_zero hcg hx) (Finset.prod_ne_zero_iff.2 fun v _ => hc v), fun i => ?_⟩
  let D : ArtinGalois.AutomorphicHeckeAnalysis.L8.FiniteLocalData g n := ⟨fun v h => Lf.Φs i 0 v h, fun v h => Lf.Φi i 0 v h⟩
  have hW1 : ∀ v, ArtinGalois.AutomorphicHeckeAnalysis.Fg.LocalWhittakerValueAtOne g n D v = 1 := by
    intro v
    unfold ArtinGalois.AutomorphicHeckeAnalysis.Fg.LocalWhittakerValueAtOne
    split_ifs with h
    · have hcl : ClS T Tw n gc g i v h (fOf T Tw n gc i 0 v) (Lf.Φs i 0 v h) := by
        by_cases hv : v ∈ (W0 T Tw n gc).S
        · exact hok.1.cl i 0 v h hv
        · exact hok.2.clS i 0 (supportedOffS_zero T Tw n gc) v h hv
      obtain ⟨ω, E, -, -, -, hE⟩ := hcl
      have hf : ∀ o, E.f o = 1 := by
        split_ifs at hE with hv
        · exact fun o => (hE o).1
        · obtain ⟨p, -, -, hp⟩ := hE
          exact fun o => ((hp o).1).trans (fOf_zero T Tw n gc i v _)
      have := E.prob
      show (g.Qs v h).SplitWhittakerOfTestFunction (Lf.Φs i 0 v h) 1 1 = 1
      rw [E.mean]
      simp [hf, (E.one _).1, (E.one _).2]
    · obtain ⟨ω, E, -, -, p, -, -, hp⟩ := hok.2.clI i 0 (supportedOffS_zero T Tw n gc) v h
      have hf : ∀ o, E.f o = 1 := fun o => ((hp o).1).trans (fOf_zero T Tw n gc i v _)
      have := E.prob
      show (g.Qi v h).InertWhittakerOfTestFunction (Lf.Φi i 0 v h) 1 = 1
      rw [E.mean]
      simp [hf, E.one]
  have hTest : ∀ v, ArtinGalois.AutomorphicHeckeAnalysis.Fg.TestAt g n D v := by
    intro v
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hcl : ClS T Tw n gc g i v h (fOf T Tw n gc i 0 v) (Lf.Φs i 0 v h) := by
        by_cases hv : v ∈ (W0 T Tw n gc).S
        · exact hok.1.cl i 0 v h hv
        · exact hok.2.clS i 0 (supportedOffS_zero T Tw n gc) v h hv
      obtain ⟨ω, E, ht, -⟩ := hcl
      exact ⟨ω, ht⟩
    · obtain ⟨ω, E, ht, -⟩ := hok.2.clI i 0 (supportedOffS_zero T Tw n gc) v h
      exact ⟨ω, ht⟩
  have hStd : ∀ v, v ∉ T₀ ∪ R ∪ (W0 T Tw n gc).S → ArtinGalois.AutomorphicHeckeAnalysis.Fg.StdAt g n D v := by
    intro v hv s hs
    have hvR : v ∉ R := fun h => hv (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hvS : ¬ IsSplitPlaceOfS T Tw n gc v := fun h => hv (Finset.mem_union_right _ h.1)
    have hloc : Lf.loc i 0 v (g.act s t⁻¹) = Lf.loc i 0 v s := by
      unfold LocFam.loc
      split_ifs with h
      · rw [act_cpt g s t _ htbar (htR v hvR _ (by rw [(g.hs v h).1]; exact Finset.mem_insert_self _ _))]
      · rw [act_cpt g s t _ htbar (htR v hvR _ (by rw [(g.hi v h).1]; exact Finset.mem_insert_self _ _))]
    obtain ⟨c', -, hcR, hsp⟩ := hmain i v hvS
    obtain ⟨h1, h2⟩ := hsp s hs
    rw [hcR hvR, hloc] at h1
    rw [hloc] at h2
    exact ⟨h1, h2⟩
  have hprod : ∀ s, g.InAdelicSymmetricSpace s → (Φa * Lf.Φf i 0) s = Φa s * D.Φ s := by
    intro s hs
    simp only [Pi.mul_apply, LocFam.Φf, if_pos hs]
    rfl
  rw [hfac Φa (Φa * Lf.Φf i 0) D (T₀ ∪ R ∪ (W0 T Tw n gc).S)
    (fun v hv => Finset.mem_union_left _ (Finset.mem_union_left _ hv))
    (fun s s' h => by rw [hΦa, hΦa]; simp only [h]) hprod (fun v _ => hTest v) hStd]
  rw [hA hC k g _ Φa x Φw hΦa]
  have h1' : ∀ w, WPhiInf (ArtinGalois.AutomorphicHeckeAnalysis.Fg.complexPlaceAddChar₂ g w) (Φw w) = 1 := hΦ1
  have hl : ∀ v, localWhittakerValue Lf i v = 1 := hW1
  simp only [h1', hW1, hl, finprod_one, Finset.prod_const_one, mul_one]

end ArtinGaloisProofs.GlobalIntegralFactorisation
