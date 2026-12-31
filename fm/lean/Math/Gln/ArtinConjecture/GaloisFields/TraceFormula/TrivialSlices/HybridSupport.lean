import Gln.ArtinConjecture.GaloisFields.TraceFormula.TrivialSlices.FiniteBadPlaces
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix Topology IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TrivialSliceTruncatedMeasures
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8

section Bbs
variable {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k)
variable {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
  {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {n : ℕ} {O : ℝ} {κ : ℕ} {Tw : Tower2 k}

theorem mix_supp (hC : ConjStd) (S : Sys T Tw n gc g κ O) (hX : ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystem S) (i i' : ArtinGalois.PW.Fam Tw)
    (μ μ' : (places k).P →₀ ℕ) (hμ : IsSupportedOffS T Tw n gc μ) (hμ' : IsSupportedOffS T Tw n gc μ') (P : Finset (places k).V) :
    ∃ Lv : ℕ, 0 < Lv ∧ ∀ s, g.InAdelicSymmetricSpace s → (FiniteLocalData.mix P (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i' μ') (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ)).Φ s ≠ 0 →
      ∃ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 ∧ ∀ (w : RamanujanSelberg.Pl k) (a b : Fin (2 * n + 1)),
        Valued.v ((Lv : w.adicCompletion k) * (cpt w (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s)).val a b) ≤ 1 := by
  have h₁ := dsW_std g S hX i' μ' hμ'
  have h₂ := dsW_std g S hX i μ hμ
  obtain ⟨hWE, hbar, -, -, hT1, -, -⟩ := exceptionalSet_admissible g S hX
  choose R₁ hR₁1 hR₁e hR₁ using loc_bound g hC S _ _ hbar hT1 i' μ' _ h₁
  choose R₂ hR₂1 hR₂e hR₂ using loc_bound g hC S _ _ hbar hT1 i μ _ h₂
  let F : Finset (places k).V := ArtinGalois.AutomorphicHeckeAnalysis.L10.E0 S ∪ μ.support.image pl ∪ μ'.support.image pl
  have hRpos : ∀ v, 0 < max (R₁ v) (R₂ v) := fun v => lt_of_lt_of_le one_pos ((hR₁1 v).trans (le_max_left _ _))
  obtain ⟨Lv, hLv, hL⟩ := exists_L2 F (fun v => v.1) (fun v => conjOf v.1) (fun v => (max (R₁ v) (R₂ v))⁻¹)
    (fun v => inv_pos.2 (hRpos v))
  refine ⟨Lv, hLv, fun s hs hne => ?_⟩
  set D₁ := ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i' μ'
  set D₂ := ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ
  have hbad := bad_finite s
  have hfin : (Function.mulSupport fun v => if v ∈ P then fac g D₁ v s else fac g D₂ v s).Finite := by
    refine ((hbad.union (pure_finite g S _ _ i' μ' D₁ h₁)).union (pure_finite g S _ _ i μ D₂ h₂)).subset ?_
    intro v hv
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
    obtain ⟨⟨⟨k1, -⟩, p1⟩, p2⟩ := hc
    apply hv
    dsimp only
    split_ifs
    · exact p1 s hs k1
    · exact p2 s hs k1
  have hall : ∀ v, (if v ∈ P then fac g D₁ v s else fac g D₂ v s) ≠ 0 := by
    intro v h
    apply hne
    rw [mix_Φ_fac]
    exact finprod_eq_zero _ v h hfin
  have hz : ∀ v : (places k).V, ∃ z₀ : (RamanujanSelberg.Ad k)ˣ, z₀.val * g.c z₀.val = 1 ∧
      ∀ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 → ‖pw v.1 z.val‖ = ‖pw v.1 z₀.val‖ →
        ∀ w, (w = v.1 ∨ w = conjOf v.1) → ∀ a b, ‖(cpt w (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s)).val a b‖ ≤ max (R₁ v) (R₂ v) := by
    intro v
    have hv := hall v
    by_cases hP : v ∈ P
    · rw [if_pos hP] at hv
      obtain ⟨z₀, hz₀, hb⟩ := hR₁ v s hs hv
      exact ⟨z₀, hz₀, fun z hz hzn w hw a b => (hb z hz hzn w hw a b).trans (le_max_left _ _)⟩
    · rw [if_neg hP] at hv
      obtain ⟨z₀, hz₀, hb⟩ := hR₂ v s hs hv
      exact ⟨z₀, hz₀, fun z hz hzn w hw a b => (hb z hz hzn w hw a b).trans (le_max_right _ _)⟩
  choose zs hzs1 hzs2 using hz
  obtain ⟨z, hzc, hzn⟩ := glue g hC (F ∪ hbad.toFinset) zs (fun v _ => hzs1 v)
  refine ⟨z, hzc, fun w a b => ?_⟩
  apply Valued.toNormedField.norm_le_one_iff.1
  rw [norm_mul]
  obtain ⟨v, hwv⟩ := cover w
  have hL1 : ‖(Lv : w.adicCompletion k)‖ ≤ 1 := norm_nat_le w Lv
  by_cases hvG : v ∈ F ∪ hbad.toFinset
  · have hn := hzn v
    rw [if_pos hvG] at hn
    have hb := hzs2 v z hzc hn w hwv a b
    by_cases hvF : v ∈ F
    · have hLw : ‖(Lv : w.adicCompletion k)‖ < (max (R₁ v) (R₂ v))⁻¹ := by
        rcases hwv with rfl | rfl
        · exact (hL v hvF).1
        · exact (hL v hvF).2
      calc ‖(Lv : w.adicCompletion k)‖ * ‖(cpt w (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s)).val a b‖
          ≤ (max (R₁ v) (R₂ v))⁻¹ * max (R₁ v) (R₂ v) :=
            mul_le_mul hLw.le hb (norm_nonneg _) (inv_nonneg.2 (hRpos v).le)
        _ = 1 := inv_mul_cancel₀ (hRpos v).ne'
    · have hvE : v ∉ ArtinGalois.AutomorphicHeckeAnalysis.L10.E0 S := fun h => hvF (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hvS : v ∉ (W0 T Tw n gc).S := fun h => hvE (hWE v h)
      have hμv : ∀ p ∈ μ.support, pl p ≠ v := fun p hp h => hvF (by
        rw [← h]; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem pl hp)))
      have hμv' : ∀ p ∈ μ'.support, pl p ≠ v := fun p hp h => hvF (by
        rw [← h]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem pl hp))
      rw [hR₁e v ⟨hvE, hvS, hμv'⟩, hR₂e v ⟨hvE, hvS, hμv⟩, max_self] at hb
      calc ‖(Lv : w.adicCompletion k)‖ * ‖(cpt w (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s)).val a b‖ ≤ 1 * 1 :=
            mul_le_mul hL1 hb (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  · have hn := hzn v
    rw [if_neg hvG] at hn
    have hvb : v ∉ hbad.toFinset := fun h => hvG (Finset.mem_union_right _ h)
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_or, not_not, not_not] at hvb
    have hzw : ‖pw w z.val‖ = 1 := by
      rcases hwv with rfl | rfl
      · exact hn
      · have := norm_z g hC z hzc v.1
        rw [hn, one_mul] at this
        exact this
    have hsw : cpt w s ∈ RamanujanSelberg.KO w _ := by
      rcases hwv with rfl | rfl
      · exact hvb.1
      · exact hvb.2
    rw [component_scalar_mul₂, Matrix.smul_apply, smul_eq_mul, norm_mul, hzw, one_mul]
    calc ‖(Lv : w.adicCompletion k)‖ * ‖(cpt w s).val a b‖ ≤ 1 * 1 :=
          mul_le_mul hL1 (norm_entry_le_one_of_mem_integralGL w hsw a b) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

end Bbs
end ArtinGaloisProofs.TrivialSliceTruncatedMeasures
