import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemExistence.ProductOverPlaces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemExistence.DeepAndFixedPlaces
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Filter Topology IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TestSystemExistence
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Sx

variable {k : Fld} [NumberField k] [IsCMField k]

theorem lenAt_ge_one (μ : (places k).P →₀ ℕ) (v : (places k).V) : (1 : ℝ) ≤ lenAt μ v := by
  unfold lenAt
  have : 1 ≤ ∏ p ∈ μ.support.filter (fun p => ArtinGalois.AW.Places.pl p = v), ArtinGalois.AW.Places.nm p ^ μ p := by
    apply Finset.one_le_prod'
    intro p _
    apply Nat.one_le_pow
    unfold ArtinGalois.AW.Places.nm
    apply Nat.pow_pos
    show 0 < Ideal.absNorm (ArtinGalois.AW.Places.pl p).1.asIdeal
    exact Nat.pos_of_ne_zero (fun h => (ArtinGalois.AW.Places.pl p).1.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))
  exact_mod_cast this

theorem cpt_prod_above {N : ℕ} (l : List (places k).V) (hl : l.Nodup) (tp : (places k).V → RamanujanSelberg.G k N)
    (htp : ∀ v w, w ∉ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v → cpt w (tp v) = 1) (v : (places k).V) (w : RamanujanSelberg.Pl k) (hw : w ∈ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v) :
    cpt w (l.map tp).prod = if v ∈ l then cpt w (tp v) else 1 := by
  rw [map_list_prod, List.map_map]
  exact prod_single l hl (cpt w ∘ tp) v (fun v' _ hv' => htp v' w (fun h' => hv' (above_unique h' hw)))

theorem isDiag_prod {N : ℕ} (l : List (RamanujanSelberg.G k N)) (h : ∀ x ∈ l, x.val.IsDiag) : l.prod.val.IsDiag := by
  induction l with
  | nil => exact Matrix.isDiag_one
  | cons x l ih =>
    rw [List.prod_cons, Units.val_mul]
    have hx := h x (List.mem_cons_self ..)
    have hl := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [Matrix.isDiag_iff_diagonal_diag] at hx hl
    rw [← hx, ← hl, Matrix.diagonal_mul_diagonal]
    exact Matrix.isDiag_diagonal _

theorem localFactorsOffSplitPlaces_of_split_inert (hSp : LocOSplitAP) (hIp : LocOInertAP) (hPU : PsiUnrP) : LocalFactorsOffSplitPlaces := by
  intro hIn hSubgroupTreeOfCharts hSat hLoc hE1 hAs hWU hWS hMS hNP hOne hSL k _ _ k' L K _ _ hS T gc hB g n hn
  have hP : LocalHypothesesOutsideS := ⟨hIn, hSubgroupTreeOfCharts, hSat, hLoc, hE1, hAs, hWU, hWS, hMS, hNP, hOne, hSL⟩
  obtain ⟨O₁, h1⟩ := hSp hP k k' L K hS T gc hB g n hn
  obtain ⟨O₂, h2⟩ := hIp hP k k' L K hS T gc hB g n hn
  refine ⟨O₁ + O₂, fun Tw hN => ?_⟩
  choose Cs ts hts1 hts2 hsunr htsD htsB hsfam using h1 Tw hN
  choose Φs' hΦs using hsfam
  choose Ci ti hti1 hti2 hiunr htiD htiB hifam using h2 Tw hN
  choose Φi' hΦi using hifam
  let Cp : (places k).V → ℝ := fun v =>
    if h : (places k).split v ∧ v ∉ (W0 T Tw n gc).S then Cs v h.1 h.2 else if h' : ¬ (places k).split v then Ci v h' else 1
  let tp : (places k).V → RamanujanSelberg.G k (2 * n + 1) := fun v =>
    if h : (places k).split v ∧ v ∉ (W0 T Tw n gc).S then ts v h.1 h.2 else if h' : ¬ (places k).split v then ti v h' else 1
  let Lf : LocFam Tw n g := ⟨fun i μ v h => if hv : v ∉ (W0 T Tw n gc).S then Φs' v h hv i μ else fun _ => 0,
    fun i μ v h => Φi' v h i μ⟩
  let R : Finset (places k).V := (hPU k hB g).toFinset
  let C : ℝ := 1 + ∑ v ∈ R, |Cp v|
  let t : RamanujanSelberg.G k (2 * n + 1) := (R.toList.map tp).prod
  have htp : ∀ v w, w ∉ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v → cpt w (tp v) = 1 := by
    intro v w hw
    by_cases h : (places k).split v ∧ v ∉ (W0 T Tw n gc).S
    · simp only [tp, dif_pos h]; exact hts1 v h.1 h.2 w hw
    · by_cases h' : ¬ (places k).split v
      · simp only [tp, dif_neg h, dif_pos h']; exact hti1 v h' w hw
      · simp only [tp, dif_neg h, dif_neg h']; exact map_one _
  have hcomp : ∀ v w, w ∈ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v → cpt w t = if v ∈ R then cpt w (tp v) else 1 := by
    intro v w hw
    have := cpt_prod_above R.toList (Finset.nodup_toList R) tp htp v w hw
    simpa [Finset.mem_toList] using this
  have hR : ∀ v, v ∉ R → (∀ h, SplitAdditiveCharactersUnramified g.G (g.Qs v h)) ∧ ∀ h, Unr g.G (g.Qi v h) := by
    intro v hv
    have hv' : v ∉ {v : (places k).V | (∃ h : (places k).split v, ¬ SplitAdditiveCharactersUnramified g.G (g.Qs v h)) ∨
        (∃ h : ¬ (places k).split v, ¬ Unr g.G (g.Qi v h))} := fun h => hv ((hPU k hB g).mem_toFinset.mpr h)
    simp only [Set.mem_ofPred_eq, not_or, not_exists, not_not] at hv'
    exact hv'
  have hCp : ∀ v ∈ R, |Cp v| ≤ C := by
    intro v hv
    have := Finset.single_le_sum (f := fun v => |Cp v|) (fun _ _ => abs_nonneg _) hv
    simp only [C]
    linarith
  have hC1 : (1 : ℝ) ≤ C := by
    simp only [C]
    have := Finset.sum_nonneg (s := R) (fun v _ => abs_nonneg (Cp v))
    linarith
  have bnd : ∀ (c0 X : ℝ) (O' : ℕ) (v : (places k).V) (μ : (places k).P →₀ ℕ), (v ∈ R → c0 ≤ C) → (v ∉ R → c0 = 1) →
      X ≤ c0 * (lenAt μ v : ℝ) ^ O' → O' ≤ O₁ + O₂ →
      X ≤ (if v ∈ R then C else 1) * (lenAt μ v : ℝ) ^ (O₁ + O₂) := by
    intro c0 X O' v μ h1 h2 hX hO
    have hL := lenAt_ge_one μ v
    have hLp : (lenAt μ v : ℝ) ^ O' ≤ (lenAt μ v : ℝ) ^ (O₁ + O₂) := pow_le_pow_right₀ hL hO
    by_cases hvR : v ∈ R
    · rw [if_pos hvR]
      calc X ≤ c0 * (lenAt μ v : ℝ) ^ O' := hX
        _ ≤ C * (lenAt μ v : ℝ) ^ O' := mul_le_mul_of_nonneg_right (h1 hvR) (by positivity)
        _ ≤ C * (lenAt μ v : ℝ) ^ (O₁ + O₂) := mul_le_mul_of_nonneg_left hLp (by linarith)
    · rw [if_neg hvR, h2 hvR] at *
      linarith
  have bndy : ∀ (c0 X : ℝ) (v : (places k).V) (μ : (places k).P →₀ ℕ), (v ∈ R → c0 ≤ C) → (v ∉ R → c0 = 1) →
      X ≤ c0 * lenAt μ v → X ≤ (if v ∈ R then C else 1) * lenAt μ v := by
    intro c0 X v μ h1 h2 hX
    have hL := lenAt_ge_one μ v
    by_cases hvR : v ∈ R
    · rw [if_pos hvR]
      exact le_trans hX (mul_le_mul_of_nonneg_right (h1 hvR) (by linarith))
    · rw [if_neg hvR, h2 hvR] at *
      exact hX
  refine ⟨Lf, fun i μ hμ v h hv => ?_, fun i μ hμ v h => ?_, C, R, t, ?_, ?_, ?_, ?_, fun v hvR w hw => ?_,
    fun i v hv => ?_, fun i μ hμ v hv => ?_⟩
  · have e : Lf.Φs i μ v h = Φs' v h hv i μ := by simp [Lf, hv]
    rw [e]
    exact ((hΦs v h hv i).2 μ hμ).1
  · exact ((hΦi v h i).2 μ hμ).1
  · intro w hw
    obtain ⟨v₀, hv₀⟩ := exists_above w
    have hw0 : v₀.1 ∈ Tw.S := by
      rcases mem_above.mp hv₀ with e | e
      · rw [← e]; exact hw
      · have : conjOf w ∈ Tw.S := (ArtinGaloisProofs.g1true.conjOf_mem_iff Tw w).mpr hw
        rw [e, ArtinGaloisProofs.g1true.conjOf_conjOf] at this
        exact this
    have hS0 : v₀ ∈ (W0 T Tw n gc).S := (Finset.mem_subtype (p := Chosen)).mpr hw0
    have hsp0 := S_split T Tw n gc v₀ hS0
    have htp0 : tp v₀ = 1 := by
      have n1 : ¬ ((places k).split v₀ ∧ v₀ ∉ (W0 T Tw n gc).S) := fun h => h.2 hS0
      have n2 : ¬ ¬ (places k).split v₀ := fun h => h hsp0
      simp only [tp, dif_neg n1, dif_neg n2]
    rw [hcomp v₀ w hv₀, htp0, map_one]
    split_ifs <;> rfl
  · refine infOne_prod _ (fun x hx => ?_)
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx
    by_cases h : (places k).split v ∧ v ∉ (W0 T Tw n gc).S
    · simp only [tp, dif_pos h]; exact hts2 v h.1 h.2
    · by_cases h' : ¬ (places k).split v
      · simp only [tp, dif_neg h, dif_pos h']; exact hti2 v h'
      · simp only [tp, dif_neg h, dif_neg h']; exact infOne_one
  · refine isDiag_prod _ (fun x hx => ?_)
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx
    by_cases h : (places k).split v ∧ v ∉ (W0 T Tw n gc).S
    · simp only [tp, dif_pos h]; exact htsD v h.1 h.2
    · by_cases h' : ¬ (places k).split v
      · simp only [tp, dif_neg h, dif_pos h']; exact htiD v h'
      · simp only [tp, dif_neg h, dif_neg h']; exact Matrix.isDiag_one
  · show GeneralLinearGroup.map g.c.toRingHom (R.toList.map tp).prod = (R.toList.map tp).prod
    rw [map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left (fun v _ => ?_)
    show g.bar (tp v) = tp v
    by_cases h : (places k).split v ∧ v ∉ (W0 T Tw n gc).S
    · simp only [tp, dif_pos h]; exact htsB v h.1 h.2
    · by_cases h' : ¬ (places k).split v
      · simp only [tp, dif_neg h, dif_pos h']; exact htiB v h'
      · simp only [tp, dif_neg h, dif_neg h']; exact map_one _
  · rw [hcomp v w hw, if_neg hvR]
  · by_cases hsp : (places k).split v
    · have hvS : v ∉ (W0 T Tw n gc).S := fun hs => hv ⟨hs, hsp⟩
      have hl0 : Lf.loc i 0 v = fun s => Φs' v hsp hvS i 0 (cpt (g.Qs v hsp).w s).val := by
        funext s; simp [LocFam.loc, Lf, hsp, hvS]
      have htpe : tp v = ts v hsp hvS := by simp [tp, hsp, hvS]
      have hct : ∀ w ∈ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v, cpt w t = cpt w (ts v hsp hvS) := by
        intro w hw
        rw [hcomp v w hw, ← htpe]
        split_ifs with hvR
        · rfl
        · rw [htpe, (hsunr v hsp hvS ((hR v hvR).1 hsp)).2 w]
      obtain ⟨c, hc0, hcU, hstd⟩ := (hΦs v hsp hvS i).1
      refine ⟨c, hc0, fun hvR => hcU ((hR v hvR).1 hsp), fun s hs => ?_⟩
      rw [hl0]
      exact hstd t hct s hs
    · have n1 : ¬ ((places k).split v ∧ v ∉ (W0 T Tw n gc).S) := fun h => hsp h.1
      have hl0 : Lf.loc i 0 v = fun s => Φi' v hsp i 0 (cpt (g.Qi v hsp).w s).val := by
        funext s; simp [LocFam.loc, Lf, hsp]
      have htpe : tp v = ti v hsp := by simp only [tp, dif_neg n1, dif_pos hsp]
      have hct : ∀ w ∈ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v, cpt w t = cpt w (ti v hsp) := by
        intro w hw
        rw [hcomp v w hw, ← htpe]
        split_ifs with hvR
        · rfl
        · rw [htpe, (hiunr v hsp ((hR v hvR).2 hsp)).2 w]
      obtain ⟨c, hc0, hcU, hstd⟩ := (hΦi v hsp i).1
      refine ⟨c, hc0, fun hvR => hcU ((hR v hvR).2 hsp), fun s hs => ?_⟩
      rw [hl0]
      exact hstd t hct s hs
  · by_cases hsp : (places k).split v
    · have hvS : v ∉ (W0 T Tw n gc).S := fun hs => hv ⟨hs, hsp⟩
      have hl : ∀ μ', Lf.loc i μ' v = fun s => Φs' v hsp hvS i μ' (cpt (g.Qs v hsp).w s).val := by
        intro μ'; funext s; simp [LocFam.loc, Lf, hsp, hvS]
      obtain ⟨-, ⟨B, a, y, hPB, hB1, ha1, hy1⟩, hone, heq, hcor, htf⟩ := (hΦs v hsp hvS i).2 μ hμ
      have hCpe : Cp v = Cs v hsp hvS := by simp [Cp, hsp, hvS]
      have htpe : tp v = ts v hsp hvS := by simp [tp, hsp, hvS]
      have hcle : v ∈ R → Cs v hsp hvS ≤ C := fun hvR => le_trans (le_abs_self _) (hCpe ▸ hCp v hvR)
      have hc1 : v ∉ R → Cs v hsp hvS = 1 := fun hvR => (hsunr v hsp hvS ((hR v hvR).1 hsp)).1
      have hct : ∀ w ∈ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v, cpt w t = cpt w (ts v hsp hvS) := by
        intro w hw
        rw [hcomp v w hw, ← htpe]
        split_ifs with hvR
        · rfl
        · rw [htpe, (hsunr v hsp hvS ((hR v hvR).1 hsp)).2 w]
      obtain ⟨hinv, J, c, l, hl1, hsym, hhk⟩ := htf t hct
      refine ⟨⟨B, a, y, by rw [hl]; exact hPB, bnd _ _ O₁ v μ hcle hc1 hB1 (by omega),
        bnd _ _ O₁ v μ hcle hc1 ha1 (by omega), fun r => bndy _ _ v μ hcle hc1 (hy1 r)⟩,
        fun hvR hlen s hs hK => by rw [hl]; exact hone ((hR v hvR).1 hsp) hlen s hs hK,
        fun hlen => by rw [hl, hl 0, heq hlen], fun r hr => ?_,
        fun s hs w hw x hx => by rw [hl 0]; exact hinv s hs w hw x hx,
        J, c, l, hl1, hsym, fun s hs => by rw [hl μ, hl 0]; exact hhk s hs⟩
      rw [hl 0]
      refine cornerInv_mono ?_ (hcor r hr)
      by_cases hvR : v ∈ R
      · rw [if_pos hvR]
        split_ifs
        · exact Nat.zero_le _
        · exact Nat.ceil_mono (hcle hvR)
      · rw [if_neg hvR, if_pos ((hR v hvR).1 hsp)]
    · have hl : ∀ μ', Lf.loc i μ' v = fun s => Φi' v hsp i μ' (cpt (g.Qi v hsp).w s).val := by
        intro μ'; funext s; simp [LocFam.loc, Lf, hsp]
      obtain ⟨-, ⟨B, a, y, hPB, hB1, ha1, hy1⟩, hone, heq, hcor, htf⟩ := (hΦi v hsp i).2 μ hμ
      have n1 : ¬ ((places k).split v ∧ v ∉ (W0 T Tw n gc).S) := fun h => hsp h.1
      have hCpe : Cp v = Ci v hsp := by simp only [Cp, dif_neg n1, dif_pos hsp]
      have htpe : tp v = ti v hsp := by simp only [tp, dif_neg n1, dif_pos hsp]
      have hcle : v ∈ R → Ci v hsp ≤ C := fun hvR => le_trans (le_abs_self _) (hCpe ▸ hCp v hvR)
      have hc1 : v ∉ R → Ci v hsp = 1 := fun hvR => (hiunr v hsp ((hR v hvR).2 hsp)).1
      have hct : ∀ w ∈ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v, cpt w t = cpt w (ti v hsp) := by
        intro w hw
        rw [hcomp v w hw, ← htpe]
        split_ifs with hvR
        · rfl
        · rw [htpe, (hiunr v hsp ((hR v hvR).2 hsp)).2 w]
      obtain ⟨hinv, J, c, l, hl1, hsym, hhk⟩ := htf t hct
      refine ⟨⟨B, a, y, by rw [hl]; exact hPB, bnd _ _ O₂ v μ hcle hc1 hB1 (by omega),
        bnd _ _ O₂ v μ hcle hc1 ha1 (by omega), fun r => bndy _ _ v μ hcle hc1 (hy1 r)⟩,
        fun hvR hlen s hs hK => by rw [hl]; exact hone ((hR v hvR).2 hsp) hlen s hs hK,
        fun hlen => by rw [hl, hl 0, heq hlen], fun r hr => ?_,
        fun s hs w hw x hx => by rw [hl 0]; exact hinv s hs w hw x hx,
        J, c, l, hl1, hsym, fun s hs => by rw [hl μ, hl 0]; exact hhk s hs⟩
      rw [hl 0]
      refine cornerInv_mono ?_ (hcor r hr)
      by_cases hvR : v ∈ R
      · rw [if_pos hvR]
        split_ifs
        · exact Nat.zero_le _
        · exact Nat.ceil_mono (hcle hvR)
      · rw [if_neg hvR, if_pos ((hR v hvR).2 hsp)]

end ArtinGaloisProofs.TestSystemExistence
