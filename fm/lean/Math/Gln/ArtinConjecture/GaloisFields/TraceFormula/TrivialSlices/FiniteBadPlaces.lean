import Gln.ArtinConjecture.GaloisFields.TraceFormula.TrivialSlices.ExceptionalEntryBound
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix Topology IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TrivialSliceTruncatedMeasures
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8

section Bas
variable {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k)
variable {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
  {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {n : ℕ} {O : ℝ} {κ : ℕ} {Tw : Tower2 k}

theorem loc_bound (hC : ConjStd) (S : Sys T Tw n gc g κ O) (E₀ : Finset (places k).V) (T₀ : RamanujanSelberg.G k (2 * n + 1))
    (hT : g.bar T₀ = T₀)
    (hT1 : ∀ v : (places k).V, v ∉ E₀ ∨ v ∈ (W0 T Tw n gc).S → cpt v.1 T₀ = 1 ∧ cpt (conjOf v.1) T₀ = 1)
    (i : ArtinGalois.PW.Fam Tw) (μ : (places k).P →₀ ℕ) (D : FiniteLocalData g n) (hD : ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystemDatum S E₀ T₀ i μ D)
    (v : (places k).V) :
    ∃ R : ℝ, 1 ≤ R ∧ ((v ∉ E₀ ∧ v ∉ (W0 T Tw n gc).S ∧ ∀ p ∈ μ.support, pl p ≠ v) → R = 1) ∧
      ∀ s, g.InAdelicSymmetricSpace s → fac g D v s ≠ 0 → ∃ z₀ : (RamanujanSelberg.Ad k)ˣ, z₀.val * g.c z₀.val = 1 ∧
        ∀ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 → ‖pw v.1 z.val‖ = ‖pw v.1 z₀.val‖ →
          ∀ w, (w = v.1 ∨ w = conjOf v.1) → ∀ a b, ‖(cpt w (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s)).val a b‖ ≤ R := by
  by_cases hA : v ∉ (W0 T Tw n gc).S ∧ ∀ p ∈ μ.support, pl p ≠ v
  · refine ⟨if v ∈ E₀ then max 1 (max (LocalConditionNumber T₀ v.1) (LocalConditionNumber T₀ (conjOf v.1))) else 1, ?_, fun h => if_neg h.1,
      fun s hs hne => ?_⟩
    · split_ifs
      · exact le_max_left _ _
      · exact le_rfl
    obtain ⟨z₀, hz₀, hk⟩ := bound_A g hC S E₀ T₀ hT v i μ D hD hA.1 hA.2 s hs hne
    refine ⟨z₀, hz₀, fun z hz hzn w hw a b => ?_⟩
    obtain ⟨b1, b2⟩ := entry_back g T₀ hT z s w (hk z hz hzn w hw) a b
    by_cases hE : v ∈ E₀
    · rw [if_pos hE]
      refine b1.trans ?_
      rcases hw with rfl | rfl
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    · rw [if_neg hE]
      obtain ⟨t1, t2⟩ := hT1 v (Or.inl hE)
      rcases hw with rfl | rfl
      · exact b2 t1
      · exact b2 t2
  · obtain ⟨f, -, -, hP, -, -⟩ := hD
    by_cases hsp : (places k).split v
    · obtain ⟨ω, E, hTest, -⟩ := hP.2.2.1 v hsp
      obtain ⟨R, hR1, hR⟩ := bound_B_split g hC v hsp (D.Φs v hsp) hTest.2.1
      refine ⟨R, hR1, fun h => absurd ⟨h.2.1, h.2.2⟩ hA, fun s hs hne => ?_⟩
      have hw : (g.Qs v hsp).w = v.1 := (g.hs v hsp).1
      have hne' : D.Φs v hsp (cpt (g.Qs v hsp).w s).val ≠ 0 := by
        unfold fac at hne; rwa [dif_pos hsp] at hne
      obtain ⟨z₀, hz₀, hb⟩ := hR s hs hne'
      refine ⟨z₀, hz₀, ?_⟩
      rw [← hw]
      exact hb
    · obtain ⟨ω, E, hTest, -⟩ := hP.2.2.2 v hsp
      obtain ⟨R, hR1, hR⟩ := bound_B_inert g hC v hsp (D.Φi v hsp) hTest.2.2.1
      refine ⟨R, hR1, fun h => absurd ⟨h.2.1, h.2.2⟩ hA, fun s hs hne => ?_⟩
      have hw : (g.Qi v hsp).w = v.1 := (g.hi v hsp).1
      have hne' : D.Φi v hsp (cpt (g.Qi v hsp).w s).val ≠ 0 := by
        unfold fac at hne; rwa [dif_neg hsp] at hne
      obtain ⟨z₀, hz₀, hb⟩ := hR s hs hne'
      refine ⟨z₀, hz₀, ?_⟩
      rw [← hw]
      exact hb

theorem bad_finite {N : ℕ} (s : RamanujanSelberg.G k N) :
    {v : (places k).V | cpt v.1 s ∉ RamanujanSelberg.KO v.1 N ∨ cpt (conjOf v.1) s ∉ RamanujanSelberg.KO (conjOf v.1) N}.Finite := by
  have h := Filter.eventually_cofinite.1 (ArtinGaloisProofs.ThetaSpectralExpansion.eventually_localComponent_mem_integralGL s)
  have hinj : Function.Injective fun v : (places k).V => conjOf v.1 := by
    intro a b hab
    apply Subtype.ext
    have := congrArg conjOf hab
    simpa only [ArtinGaloisProofs.g1true.conjOf_conjOf] using this
  refine ((h.preimage Subtype.val_injective.injOn).union (h.preimage hinj.injOn)).subset ?_
  intro v hv
  exact hv

theorem pure_finite (S : Sys T Tw n gc g κ O) (E₀ : Finset (places k).V) (T₀ : RamanujanSelberg.G k (2 * n + 1))
    (i : ArtinGalois.PW.Fam Tw) (μ : (places k).P →₀ ℕ) (D : FiniteLocalData g n) (hD : ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystemDatum S E₀ T₀ i μ D) :
    {v : (places k).V | ¬ ∀ s : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → cpt v.1 s ∈ RamanujanSelberg.KO v.1 _ → fac g D v s = 1}.Finite := by
  obtain ⟨f, -, -, hP, -, -⟩ := hD
  exact Filter.eventually_cofinite.1 hP.2.1

end Bas
end ArtinGaloisProofs.TrivialSliceTruncatedMeasures
