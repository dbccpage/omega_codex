import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Slices.NormBounds
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix IsDedekindDomain Filter Topology
open scoped Classical nonZeroDivisors
noncomputable section
namespace ArtinGaloisProofs.SliceMinorEstimates
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW
variable {k : Fld} [NumberField k] [IsCMField k]

def SliceIdeal (s : ValuationSlice k) : Ideal (𝓞 k) := ∏ v ∈ s.support, (v.1.asIdeal) ^ (s v).toNat

theorem absNorm_Id (s : ValuationSlice k) (hs : ∀ v, 0 ≤ s v) : (Ideal.absNorm (SliceIdeal s) : ℝ) = s.Q := by
  rw [SliceIdeal, map_prod, Nat.cast_prod, Q_eq]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [map_pow, Nat.cast_pow, ← zpow_natCast, Int.toNat_of_nonneg (hs v)]
  rfl

theorem count_Id (s : ValuationSlice k) (hs : ∀ v, 0 ≤ s v) (v : (places k).V) :
    FractionalIdeal.count k v.1 ((SliceIdeal s : Ideal (𝓞 k)) : FractionalIdeal (𝓞 k)⁰ k) = s v := by
  have hc : ((SliceIdeal s : Ideal (𝓞 k)) : FractionalIdeal (𝓞 k)⁰ k) =
      ∏ u ∈ s.support, ((u.1.asIdeal : Ideal (𝓞 k)) : FractionalIdeal (𝓞 k)⁰ k) ^ (s u).toNat := by
    rw [SliceIdeal, ← FractionalIdeal.coeIdealHom_apply, map_prod]
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [map_pow]; rfl
  rw [hc, FractionalIdeal.count_prod]
  · simp only [FractionalIdeal.count_pow, FractionalIdeal.count_maximal]
    by_cases hv : v ∈ s.support
    · rw [Finset.sum_eq_single v]
      · simp [Int.toNat_of_nonneg (hs v)]
      · intro u _ hu
        rw [if_neg (fun e => hu (Subtype.ext e)), mul_zero]
      · intro h; exact absurd hv h
    · rw [Finsupp.notMem_support_iff.mp hv]
      apply Finset.sum_eq_zero
      intro u hu
      rw [if_neg (fun e => hv (by rwa [show u = v from Subtype.ext e] at hu)), mul_zero]
  · intro u _
    exact pow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr u.1.ne_bot)

theorem Id_inj {s s' : ValuationSlice k} (hs : ∀ v, 0 ≤ s v) (hs' : ∀ v, 0 ≤ s' v) (h : SliceIdeal s = SliceIdeal s') : s = s' := by
  ext v
  rw [← count_Id s hs v, ← count_Id s' hs' v, h]

theorem Q_add (s s' : ValuationSlice k) : (s + s').Q = s.Q * s'.Q := by
  unfold ValuationSlice.Q
  rw [Finsupp.prod_add_index']
  · intro v; simp
  · intro v a b; exact zpow_add₀ (q_pos v.1).ne' _ _

theorem ideal_count : ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y → {I : Ideal (𝓞 k) | (Ideal.absNorm I : ℝ) ≤ Y}.Finite ∧
    ({I : Ideal (𝓞 k) | (Ideal.absNorm I : ℝ) ≤ Y}.ncard : ℝ) ≤ C * Y := by
  have hfin : ∀ Y : ℝ, 0 ≤ Y → {I : Ideal (𝓞 k) | (Ideal.absNorm I : ℝ) ≤ Y}.Finite := by
    intro Y hY
    refine (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 k) ⌊Y⌋₊).subset fun I hI => ?_
    simp only [Set.mem_setOf_eq] at hI ⊢
    exact Nat.le_floor hI
  obtain ⟨c0, ht⟩ : ∃ c0 : ℝ, Tendsto (fun s : ℝ ↦
      (Nat.card {I : Ideal (𝓞 k) // Ideal.absNorm I ≤ s} : ℝ) / s) atTop (𝓝 c0) :=
    ⟨_, NumberField.Ideal.tendsto_norm_le_div_atTop k⟩
  obtain ⟨Y0, hY0⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds (lt_add_one c0)))
  set Y1 := max Y0 1 with hY1
  have hcard : ∀ Y : ℝ, 0 ≤ Y → (Nat.card {I : Ideal (𝓞 k) // Ideal.absNorm I ≤ Y} : ℝ) =
      ({I : Ideal (𝓞 k) | (Ideal.absNorm I : ℝ) ≤ Y}.ncard : ℝ) := by
    intro Y hY
    rw [Set.ncard_def]
    rfl
  have h1 := hY0 Y1 (le_max_left _ _)
  have hYOnePos : 0 < Y1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  rw [div_lt_iff₀ hYOnePos, hcard Y1 hYOnePos.le] at h1
  have hc0 : 0 < c0 + 1 := by
    have : (0 : ℝ) ≤ _ := Nat.cast_nonneg ({I : Ideal (𝓞 k) | (Ideal.absNorm I : ℝ) ≤ Y1}.ncard)
    nlinarith
  refine ⟨(c0 + 1) * Y1, by positivity, fun Y hY => ⟨hfin Y (by linarith), ?_⟩⟩
  by_cases hYY : Y1 ≤ Y
  · have h2 := hY0 Y (le_trans (le_max_left _ _) hYY)
    rw [div_lt_iff₀ (by linarith), hcard Y (by linarith)] at h2
    have honeLeY : 1 ≤ Y1 := le_max_right _ _
    have := mul_le_mul_of_nonneg_left honeLeY (by positivity : 0 ≤ (c0 + 1) * Y)
    nlinarith
  · push Not at hYY
    have hmono : {I : Ideal (𝓞 k) | (Ideal.absNorm I : ℝ) ≤ Y}.ncard ≤
        {I : Ideal (𝓞 k) | (Ideal.absNorm I : ℝ) ≤ Y1}.ncard :=
      Set.ncard_le_ncard (fun I hI => le_trans hI hYY.le) (hfin Y1 hYOnePos.le)
    have : ({I : Ideal (𝓞 k) | (Ideal.absNorm I : ℝ) ≤ Y}.ncard : ℝ) ≤ (c0 + 1) * Y1 := by
      exact (Nat.cast_le.mpr hmono).trans h1.le
    have hpos : 0 ≤ (c0 + 1) * Y1 := by positivity
    nlinarith

end ArtinGaloisProofs.SliceMinorEstimates
