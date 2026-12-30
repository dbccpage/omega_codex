import Gln.ArtinConjecture.GaloisFields.TraceFormula.TrivialSlices.SmallInteger
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix Topology IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TrivialSliceTruncatedMeasures
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8

section Ts
variable {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k)
variable {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
  {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {n : ℕ} {O : ℝ} {κ : ℕ} {Tw : Tower2 k}

theorem loc_inv (hC : ConjStd) (S : Sys T Tw n gc g κ O) (E₀ : Finset (places k).V) (T₀ : RamanujanSelberg.G k (2 * n + 1))
    (i : ArtinGalois.PW.Fam Tw) (μ : (places k).P →₀ ℕ) (D : FiniteLocalData g n) (hD : ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystemDatum S E₀ T₀ i μ D) (v : (places k).V) :
    ∃ ε > 0, ∀ y a : RamanujanSelberg.G k (2 * n + 1), (∀ i j, ‖((cpt v.1 a).val - 1) i j‖ < ε) →
      (∀ i j, ‖((cpt (conjOf v.1) a).val - 1) i j‖ < ε) → fac g D v (g.act y a) = fac g D v y := by
  obtain ⟨f, -, -, hP, -, -⟩ := hD
  by_cases hsp : (places k).split v
  · obtain ⟨ω, E, hTest, -⟩ := hP.2.2.1 v hsp
    obtain ⟨ε, hε, h⟩ := exists_act_invariant_near_one_split g hC v hsp (D.Φs v hsp) hTest.1
    have hw : (g.Qs v hsp).w = v.1 := (g.hs v hsp).1
    refine ⟨ε, hε, fun y a h1 h2 => ?_⟩
    unfold fac
    rw [dif_pos hsp, dif_pos hsp]
    exact h y a (by rw [hw]; exact h1) (by rw [hw]; exact h2)
  · obtain ⟨ω, E, hTest, -⟩ := hP.2.2.2 v hsp
    obtain ⟨ε, hε, h⟩ := exists_act_invariant_near_one_inert g hC v hsp (D.Φi v hsp) hTest.2.1
    have hw : (g.Qi v hsp).w = v.1 := (g.hi v hsp).1
    refine ⟨ε, hε, fun y a h1 h2 => ?_⟩
    unfold fac
    rw [dif_neg hsp, dif_neg hsp]
    exact h y a (by rw [hw]; exact h1)

theorem mix_lev (hC : ConjStd) (S : Sys T Tw n gc g κ O) (hX : ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystem S) (i i' : ArtinGalois.PW.Fam Tw)
    (μ μ' : (places k).P →₀ ℕ) (hμ : IsSupportedOffS T Tw n gc μ) (hμ' : IsSupportedOffS T Tw n gc μ') (P : Finset (places k).V) :
    ∃ Lv : ℕ, 0 < Lv ∧ ∀ s, g.InAdelicSymmetricSpace s →
      Lev Lv fun x => (FiniteLocalData.mix P (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i' μ') (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ)).Φ (g.act s x) := by
  have h₁ := dsW_std g S hX i' μ' hμ'
  have h₂ := dsW_std g S hX i μ hμ
  obtain ⟨hWE, hbar, -, -, hT1, -, -⟩ := exceptionalSet_admissible g S hX
  choose ε₁ hε₁ hi₁ using loc_inv g hC S _ _ i' μ' _ h₁
  choose ε₂ hε₂ hi₂ using loc_inv g hC S _ _ i μ _ h₂
  let F : Finset (places k).V := ArtinGalois.AutomorphicHeckeAnalysis.L10.E0 S ∪ μ.support.image pl ∪ μ'.support.image pl
  obtain ⟨Lv, hLv, hL⟩ := exists_L2 F (fun v => v.1) (fun v => conjOf v.1) (fun v => min (ε₁ v) (ε₂ v))
    (fun v => lt_min (hε₁ v) (hε₂ v))
  refine ⟨Lv, hLv, fun s hs u hu1 hu x => ?_⟩
  dsimp only
  rw [act_mul, mix_Φ_fac, mix_Φ_fac]
  have hy := ArtinGaloisProofs.a12_l7n_exp7.act_mem_symmetricSpace g hC hs x
  have ha : ∀ w, cpt w u ∈ RamanujanSelberg.KO w _ := fun w => (hu w).1
  apply finprod_congr
  intro v
  by_cases hvF : v ∈ F
  · have hn : ∀ w : RamanujanSelberg.Pl k, ‖(Lv : w.adicCompletion k)‖ < min (ε₁ v) (ε₂ v) →
        ∀ i j, ‖((cpt w u).val - 1) i j‖ < min (ε₁ v) (ε₂ v) := by
      intro w hw i j
      exact lt_of_le_of_lt ((v_le_iff_norm w _ _).1 ((hu w).2 i j)) hw
    have e1 := hn _ (hL v hvF).1
    have e2 := hn _ (hL v hvF).2
    split_ifs
    · exact hi₁ v _ u (fun i j => lt_of_lt_of_le (e1 i j) (min_le_left _ _))
        (fun i j => lt_of_lt_of_le (e2 i j) (min_le_left _ _))
    · exact hi₂ v _ u (fun i j => lt_of_lt_of_le (e1 i j) (min_le_right _ _))
        (fun i j => lt_of_lt_of_le (e2 i j) (min_le_right _ _))
  · have hvE : v ∉ ArtinGalois.AutomorphicHeckeAnalysis.L10.E0 S := fun h => hvF (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hvS : v ∉ (W0 T Tw n gc).S := fun h => hvE (hWE v h)
    have hμv : ∀ p ∈ μ.support, pl p ≠ v := fun p hp h => hvF (by
      rw [← h]; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem pl hp)))
    have hμv' : ∀ p ∈ μ'.support, pl p ≠ v := fun p hp h => hvF (by
      rw [← h]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem pl hp))
    obtain ⟨t1, t2⟩ := hT1 v (Or.inl hvE)
    split_ifs
    · exact fac_gen g hC S _ _ hbar v t1 t2 i' μ' _ h₁ hvS hvE hμv' _ u hy ha
    · exact fac_gen g hC S _ _ hbar v t1 t2 i μ _ h₂ hvS hvE hμv _ u hy ha

end Ts
end ArtinGaloisProofs.TrivialSliceTruncatedMeasures
