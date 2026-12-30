import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemExistence.SizeFromLocalBounds
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TestSystemExistence
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Sx

variable {k : Fld} [NumberField k] [IsCMField k]

theorem gSizeP : GSizeP := by
  intro hC k _ _ k' L K _ _ hS T gc hB g n O₁ O₂ hn
  refine ⟨((O₁ + O₂ + 1 : ℕ) : ℝ), fun Tw Lf hN hok => ?_⟩
  obtain ⟨hinv, hval⟩ := hC k hB g.c g.hc
  obtain ⟨CS, hbS⟩ := hok.1.bd
  obtain ⟨CO, R, t, -, -, -, -, -, -, hm⟩ := hok.2.main
  have key : ∀ i μ, IsSupportedOffS T Tw n gc μ → ∀ v, ∃ (B : ℝ) (a : ℕ) (y : ℕ → ℝ), LocalFactorBounds n g (Lf.loc i μ v) v B a y ∧
      (IsSplitPlaceOfS T Tw n gc v → (v.1 ∈ Tw.Sd → B ≤ CS * (((places k).q v : ℕ) : ℝ) ^ (O₁ * i.1) ∧ (a : ℝ) ≤ O₁ * i.1 + CS ∧
          ∀ r, y r ≤ CS * (((places k).q v : ℕ) : ℝ) ^ (-(2 * i.1 * r * (2 * n + 1 - r) : ℝ))) ∧
        (v.1 ∉ Tw.Sd → B ≤ CS ∧ (a : ℝ) ≤ CS ∧ ∀ r, y r ≤ CS)) ∧
      (¬ IsSplitPlaceOfS T Tw n gc v → B ≤ (if v ∈ R then CO else 1) * (lenAt μ v : ℝ) ^ O₂ ∧
        (((places k).q v : ℕ) : ℝ) ^ a ≤ (if v ∈ R then CO else 1) * (lenAt μ v : ℝ) ^ O₂ ∧
        ∀ r, y r ≤ (if v ∈ R then CO else 1) * lenAt μ v) := by
    intro i μ hμ v
    by_cases hI : IsSplitPlaceOfS T Tw n gc v
    · obtain ⟨B, a, y, hPB, hd, hf⟩ := hbS i μ v hI
      exact ⟨B, a, y, hPB, fun _ => ⟨hd, hf⟩, fun h => absurd hI h⟩
    · obtain ⟨B, a, y, hPB, h1, h2, h3⟩ := (hm i μ hμ v hI).1
      exact ⟨B, a, y, hPB, fun h => absurd h hI, fun _ => ⟨h1, h2, h3⟩⟩
  choose Bv av yv hPBv hSv hOv using key
  let SS : Finset (places k).V := ((W0 T Tw n gc).S : Finset (places k).V) ∪ R
  let K1 : ℝ := max CS 1 * max CO 1
  let Q0 : ℝ := ∏ v ∈ SS, (((places k).q v : ℕ) : ℝ) ^ (⌈CS⌉₊ + 1)
  let C : ℝ := K1 ^ SS.card * Q0
  have hK1 : 1 ≤ K1 := one_le_mul_of_one_le_of_one_le (le_max_right _ _) (le_max_right _ _)
  have hCSK : max CS 1 ≤ K1 := le_mul_of_one_le_right (by positivity) (le_max_right _ _)
  have hCOK : max CO 1 ≤ K1 := le_mul_of_one_le_left (by positivity) (le_max_right _ _)
  have hQ0 : 1 ≤ Q0 := Finset.one_le_prod₀ (fun v _ => one_le_pow₀ (by exact_mod_cast q_ge_one v))
  have hC1 : 1 ≤ C := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK1) hQ0
  refine ⟨C, fun i μ hμ => ?_⟩
  let F : Finset (places k).V := SS ∪ μ.support.image ArtinGalois.AW.Places.pl
  have hSSF : SS ⊆ F := Finset.subset_union_left
  have hImF : μ.support.image ArtinGalois.AW.Places.pl ⊆ F := Finset.subset_union_right
  have hSF : ∀ v, IsSplitPlaceOfS T Tw n gc v → v ∈ SS := fun v h => Finset.mem_union_left _ h.1
  have hout : ∀ v ∉ F, Bv i μ hμ v ≤ 1 ∧ av i μ hμ v = 0 ∧ ∀ r, yv i μ hμ v r ≤ 1 := by
    intro v hv
    have hvS : v ∉ SS := fun h => hv (hSSF h)
    have hI : ¬ IsSplitPlaceOfS T Tw n gc v := fun h => hvS (hSF v h)
    have hR : v ∉ R := fun h => hvS (Finset.mem_union_right _ h)
    have hlen : lenAt μ v = 1 := lenAt_eq_one (fun h => hv (hImF h))
    obtain ⟨h1, h2, h3⟩ := hOv i μ hμ v hI
    rw [if_neg hR, hlen] at h1 h2 h3
    simp only [Nat.cast_one, one_pow, mul_one] at h1 h2 h3
    refine ⟨h1, ?_, h3⟩
    by_contra ha
    have hq2 : (2 : ℝ) ≤ (((places k).q v : ℕ) : ℝ) := by exact_mod_cast q_ge_two v
    have : (2 : ℝ) ≤ (((places k).q v : ℕ) : ℝ) ^ av i μ hμ v :=
      le_trans hq2 (le_self_pow₀ (by linarith) ha)
    linarith
  obtain ⟨hpos, hsup, hlev, hsupp, hmin⟩ := size_struct hok hinv i μ hμ F (Bv i μ hμ) (av i μ hμ) (yv i μ hμ)
    (hPBv i μ hμ) (fun v hv => ⟨(hout v hv).1, (hout v hv).2.1⟩)
  set e := i.1
  have hq1 : ∀ v : (places k).V, (1 : ℝ) ≤ (((places k).q v : ℕ) : ℝ) := fun v => by exact_mod_cast q_ge_one v
  have hlam1 : ∀ v, (1 : ℝ) ≤ (lenAt μ v : ℝ) := lenAt_ge_one μ
  let Dset : Finset (places k).V := ((W0 T Tw n gc).S : Finset (places k).V).filter (fun v => v.1 ∈ Tw.Sd)
  have hDS : ∀ v, v ∈ Dset ↔ IsSplitPlaceOfS T Tw n gc v ∧ v.1 ∈ Tw.Sd := by
    intro v
    constructor
    · intro h
      have h' := Finset.mem_filter.mp h
      exact ⟨⟨h'.1, S_split T Tw n gc v h'.1⟩, h'.2⟩
    · intro h
      exact Finset.mem_filter.mpr ⟨h.1.1, h.2⟩
  have hDF : Dset ⊆ F := fun v h => hSSF (Finset.mem_union_left _ (Finset.mem_filter.mp h).1)
  let κ : (places k).V → ℝ := fun v => if v ∈ SS then K1 else 1
  let κ' : (places k).V → ℝ := fun v => if v ∈ SS then K1 * (((places k).q v : ℕ) : ℝ) ^ (⌈CS⌉₊ + 1) else 1
  let D1 : (places k).V → ℝ := fun v => if v ∈ Dset then ((((places k).q v : ℕ) : ℝ) ^ e) ^ O₁ else 1
  have hκ1 : ∀ v, 1 ≤ κ v := fun v => by simp only [κ]; split_ifs <;> linarith
  have hD1 : ∀ v, 1 ≤ D1 v := fun v => by
    simp only [D1]; split_ifs
    · exact one_le_pow₀ (one_le_pow₀ (hq1 v))
    · exact le_rfl
  have pB : ∀ v ∈ F, max (Bv i μ hμ v) 1 ≤ κ v * D1 v * (lenAt μ v : ℝ) ^ O₂ := by
    intro v _
    by_cases hI : IsSplitPlaceOfS T Tw n gc v
    · have hκv : κ v = K1 := if_pos (hSF v hI)
      rw [hκv]
      obtain ⟨hd, hf⟩ := hSv i μ hμ v hI
      by_cases hdeep : v.1 ∈ Tw.Sd
      · have hD : D1 v = (((places k).q v : ℕ) : ℝ) ^ (O₁ * e) := by
          simp only [D1, if_pos ((hDS v).mpr ⟨hI, hdeep⟩)]; rw [← pow_mul, mul_comm]
        rw [hD]
        exact max_le_of (hd hdeep).1 hCSK (one_le_pow₀ (hq1 v)) (one_le_pow₀ (hlam1 v))
      · have hD : D1 v = 1 := by simp only [D1]; rw [if_neg (fun h => hdeep ((hDS v).mp h).2)]
        rw [hD]
        exact max_le_of (by rw [mul_one]; exact (hf hdeep).1) hCSK le_rfl (one_le_pow₀ (hlam1 v))
    · have hD : D1 v = 1 := by simp only [D1]; rw [if_neg (fun h => hI ((hDS v).mp h).1)]
      rw [hD]
      obtain ⟨h1, -, -⟩ := hOv i μ hμ v hI
      have hc : max (if v ∈ R then CO else 1) 1 ≤ κ v := by
        by_cases hR : v ∈ R
        · rw [if_pos hR]
          have hvSS : v ∈ SS := Finset.mem_union_right _ hR
          show max CO 1 ≤ (if v ∈ SS then K1 else 1)
          rw [if_pos hvSS]; exact hCOK
        · rw [if_neg hR, max_self]; exact hκ1 v
      have := max_le_of h1 hc (one_le_pow₀ (hlam1 v)) (le_refl (1 : ℝ))
      linarith [this]
  have pL : ∀ v ∈ F, (((places k).q v : ℕ) : ℝ) ^ max (av i μ hμ v) 1 ≤
      κ' v * D1 v * (lenAt μ v : ℝ) ^ O₂ * (lenAt μ v : ℝ) := by
    intro v hvF
    have hq := hq1 v
    have hstep : (((places k).q v : ℕ) : ℝ) ^ max (av i μ hμ v) 1 ≤
        (((places k).q v : ℕ) : ℝ) ^ av i μ hμ v * (((places k).q v : ℕ) : ℝ) := by
      rw [← pow_succ]; exact pow_le_pow_right₀ hq (by omega)
    refine le_trans hstep ?_
    have hL1 : 1 ≤ (lenAt μ v : ℝ) ^ O₂ := one_le_pow₀ (hlam1 v)
    by_cases hI : IsSplitPlaceOfS T Tw n gc v
    · have hκv : κ' v = K1 * (((places k).q v : ℕ) : ℝ) ^ (⌈CS⌉₊ + 1) := if_pos (hSF v hI)
      rw [hκv]
      obtain ⟨hd, hf⟩ := hSv i μ hμ v hI
      have hqa : (((places k).q v : ℕ) : ℝ) ^ av i μ hμ v ≤ D1 v * (((places k).q v : ℕ) : ℝ) ^ ⌈CS⌉₊ := by
        by_cases hdeep : v.1 ∈ Tw.Sd
        · have hD : D1 v = (((places k).q v : ℕ) : ℝ) ^ (O₁ * e) := by
            simp only [D1, if_pos ((hDS v).mpr ⟨hI, hdeep⟩)]; rw [← pow_mul, mul_comm]
          rw [hD, ← pow_add]
          refine pow_le_pow_right₀ hq ?_
          have h1 := (hd hdeep).2.1
          have h2 := Nat.le_ceil CS
          have : (av i μ hμ v : ℝ) ≤ ((O₁ * e + ⌈CS⌉₊ : ℕ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        · have hD : D1 v = 1 := by simp only [D1]; rw [if_neg (fun h => hdeep ((hDS v).mp h).2)]
          rw [hD, one_mul]
          refine pow_le_pow_right₀ hq ?_
          have h1 := (hf hdeep).2.1
          have h2 := Nat.le_ceil CS
          have : (av i μ hμ v : ℝ) ≤ (⌈CS⌉₊ : ℝ) := by linarith
          exact_mod_cast this
      have hD1v := hD1 v
      calc (((places k).q v : ℕ) : ℝ) ^ av i μ hμ v * (((places k).q v : ℕ) : ℝ)
          ≤ D1 v * (((places k).q v : ℕ) : ℝ) ^ ⌈CS⌉₊ * (((places k).q v : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hqa (by linarith)
        _ = (((places k).q v : ℕ) : ℝ) ^ (⌈CS⌉₊ + 1) * D1 v * 1 := by rw [pow_succ]; ring
        _ ≤ (((places k).q v : ℕ) : ℝ) ^ (⌈CS⌉₊ + 1) * D1 v * (K1 * (lenAt μ v : ℝ) ^ O₂ * (lenAt μ v : ℝ)) := by
            have h3 : 1 ≤ K1 * (lenAt μ v : ℝ) ^ O₂ * (lenAt μ v : ℝ) :=
              one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK1 hL1) (hlam1 v)
            exact mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = K1 * (((places k).q v : ℕ) : ℝ) ^ (⌈CS⌉₊ + 1) * D1 v * (lenAt μ v : ℝ) ^ O₂ * (lenAt μ v : ℝ) := by ring
    · have hD : D1 v = 1 := by simp only [D1]; rw [if_neg (fun h => hI ((hDS v).mp h).1)]
      rw [hD, mul_one]
      obtain ⟨-, h2, -⟩ := hOv i μ hμ v hI
      by_cases hvSS : v ∈ SS
      · have hκv : κ' v = K1 * (((places k).q v : ℕ) : ℝ) ^ (⌈CS⌉₊ + 1) := if_pos hvSS
        rw [hκv]
        have hc : (if v ∈ R then CO else 1) ≤ K1 := by
          split_ifs
          · exact le_trans (le_max_left _ _) hCOK
          · exact hK1
        have hqq : (((places k).q v : ℕ) : ℝ) ≤ (((places k).q v : ℕ) : ℝ) ^ (⌈CS⌉₊ + 1) :=
          le_self_pow₀ hq (by omega)
        calc (((places k).q v : ℕ) : ℝ) ^ av i μ hμ v * (((places k).q v : ℕ) : ℝ)
            ≤ ((if v ∈ R then CO else 1) * (lenAt μ v : ℝ) ^ O₂) * (((places k).q v : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right h2 (by linarith)
          _ ≤ (K1 * (lenAt μ v : ℝ) ^ O₂) * (((places k).q v : ℕ) : ℝ) ^ (⌈CS⌉₊ + 1) := by
              gcongr
          _ ≤ K1 * (((places k).q v : ℕ) : ℝ) ^ (⌈CS⌉₊ + 1) * (lenAt μ v : ℝ) ^ O₂ * (lenAt μ v : ℝ) := by
              have := hlam1 v
              have hpos : 0 ≤ K1 * (((places k).q v : ℕ) : ℝ) ^ (⌈CS⌉₊ + 1) * (lenAt μ v : ℝ) ^ O₂ := by positivity
              nlinarith
      · have hκv : κ' v = 1 := if_neg hvSS
        rw [hκv, one_mul]
        have hR : v ∉ R := fun h => hvSS (Finset.mem_union_right _ h)
        rw [if_neg hR, one_mul] at h2
        have hvIm : v ∈ μ.support.image ArtinGalois.AW.Places.pl := by
          rcases Finset.mem_union.mp hvF with h | h
          · exact absurd h hvSS
          · exact h
        have hql : (((places k).q v : ℕ) : ℝ) ≤ (lenAt μ v : ℝ) := by exact_mod_cast q_le_lenAt hvIm
        exact mul_le_mul h2 hql (by linarith) (by positivity)
  let D2 : ℕ → (places k).V → ℝ := fun r v =>
    if v ∈ Dset then (((places k).q v : ℕ) : ℝ) ^ (-(2 * e * r * (2 * n + 1 - r) : ℝ)) else 1
  have hDTwoNonneg : ∀ r v, 0 ≤ D2 r v := fun r v => by
    simp only [D2]; split_ifs
    · exact Real.rpow_nonneg (by linarith [hq1 v]) _
    · norm_num
  have pY : ∀ r, ∀ v ∈ F, yv i μ hμ v r ≤ κ v * D2 r v * (lenAt μ v : ℝ) := by
    intro r v _
    by_cases hI : IsSplitPlaceOfS T Tw n gc v
    · have hκv : κ v = K1 := if_pos (hSF v hI)
      rw [hκv]
      obtain ⟨hd, hf⟩ := hSv i μ hμ v hI
      by_cases hdeep : v.1 ∈ Tw.Sd
      · have hD : D2 r v = (((places k).q v : ℕ) : ℝ) ^ (-(2 * e * r * (2 * n + 1 - r) : ℝ)) := by
          simp only [D2, if_pos ((hDS v).mpr ⟨hI, hdeep⟩)]
        have := le_of_c (y := yv i μ hμ v r) (c := CS) (K := K1) (D := D2 r v) (E := 1)
          (by rw [hD, mul_one]; exact (hd hdeep).2.2 r) hCSK (hDTwoNonneg r v) (by norm_num)
        calc yv i μ hμ v r ≤ K1 * D2 r v * 1 := this
          _ ≤ K1 * D2 r v * (lenAt μ v : ℝ) :=
            mul_le_mul_of_nonneg_left (hlam1 v) (mul_nonneg (by linarith) (hDTwoNonneg r v))
      · have hD : D2 r v = 1 := by simp only [D2]; rw [if_neg (fun h => hdeep ((hDS v).mp h).2)]
        rw [hD]
        have := le_of_c (y := yv i μ hμ v r) (c := CS) (K := K1) (D := 1) (E := 1)
          (by rw [mul_one, mul_one]; exact (hf hdeep).2.2 r) hCSK (by norm_num) (by norm_num)
        calc yv i μ hμ v r ≤ K1 * 1 * 1 := this
          _ ≤ K1 * 1 * (lenAt μ v : ℝ) := mul_le_mul_of_nonneg_left (hlam1 v) (by linarith)
    · have hD : D2 r v = 1 := by simp only [D2]; rw [if_neg (fun h => hI ((hDS v).mp h).1)]
      rw [hD]
      obtain ⟨-, -, h3⟩ := hOv i μ hμ v hI
      have hc : max (if v ∈ R then CO else 1) 1 ≤ κ v := by
        by_cases hR : v ∈ R
        · rw [if_pos hR]
          have hvSS : v ∈ SS := Finset.mem_union_right _ hR
          show max CO 1 ≤ (if v ∈ SS then K1 else 1)
          rw [if_pos hvSS]; exact hCOK
        · rw [if_neg hR, max_self]; exact hκ1 v
      exact le_of_c (by rw [mul_one]; exact h3 r) hc (by norm_num) (by linarith [hlam1 v])
  have hκprod : ∏ v ∈ F, κ v = K1 ^ SS.card := prod_ite_const F SS hSSF K1
  have hκ'prod : ∏ v ∈ F, κ' v = C := by
    show ∏ v ∈ F, (if v ∈ SS then K1 * (((places k).q v : ℕ) : ℝ) ^ (⌈CS⌉₊ + 1) else 1) = C
    rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr hSSF, Finset.prod_mul_distrib, Finset.prod_const]
  have hlamprod : ∏ v ∈ F, (lenAt μ v : ℝ) = (ArtinGalois.AW.Places.len μ : ℝ) := by
    rw [← prod_lenAt μ F hImF]; push_cast; rfl
  have hlen1 : (1 : ℝ) ≤ (ArtinGalois.AW.Places.len μ : ℝ) := by
    rw [← hlamprod]; exact Finset.one_le_prod₀ (fun v _ => hlam1 v)
  have hT1 : (1 : ℝ) ≤ Tw.T e := T_ge_one Tw e
  have hXT : Tw.T e ≤ Tw.X e := by
    show Tw.T e ≤ Tw.T e ^ Tw.N
    exact le_self_pow₀ hT1 (by rw [hN]; omega)
  have hDOneProdLe : ∏ v ∈ F, D1 v ≤ Tw.T e ^ O₁ := by
    show ∏ v ∈ F, (if v ∈ Dset then ((((places k).q v : ℕ) : ℝ) ^ e) ^ O₁ else 1) ≤ _
    rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr hDF, Finset.prod_pow]
    exact pow_le_pow_left₀ (Finset.prod_nonneg (fun v _ => by positivity)) (prod_deep_le Tw e _) O₁
  have hDTwoProdLe : ∀ r, r ≤ 2 * n + 1 → ∏ v ∈ F, D2 r v ≤ Tw.T e ^ (-(r * (2 * n + 1 - r) : ℝ)) := by
    intro r hr
    have hx : (0 : ℝ) ≤ (r * (2 * n + 1 - r) : ℝ) := by
      have : (r : ℝ) ≤ 2 * n + 1 := by exact_mod_cast hr
      positivity
    show ∏ v ∈ F, (if v ∈ Dset then (((places k).q v : ℕ) : ℝ) ^ (-(2 * e * r * (2 * n + 1 - r) : ℝ)) else 1) ≤ _
    rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr hDF]
    have e1 : ∀ v : (places k).V, (((places k).q v : ℕ) : ℝ) ^ (-(2 * e * r * (2 * n + 1 - r) : ℝ)) =
        (((((places k).q v : ℕ) : ℝ) ^ e) ^ 2) ^ (-(r * (2 * n + 1 - r) : ℝ)) := by
      intro v
      rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith [hq1 v])]
      congr 1
      push_cast; ring
    rw [Finset.prod_congr rfl (fun v _ => e1 v), Real.finsetProd_rpow _ _ (fun v _ => by positivity)]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (T_le_deep T Tw n gc e) (by linarith)
  have hX1 : (1 : ℝ) ≤ Tw.X e := le_trans hT1 hXT
  have hCK : K1 ^ SS.card ≤ C := le_mul_of_one_le_right (by positivity) hQ0
  have hpowX : Tw.T e ^ O₁ * (ArtinGalois.AW.Places.len μ : ℝ) ^ O₂ * (ArtinGalois.AW.Places.len μ : ℝ) ≤
      (Tw.X e * (ArtinGalois.AW.Places.len μ : ℝ)) ^ (((O₁ + O₂ + 1 : ℕ) : ℝ)) := by
    rw [Real.rpow_natCast, mul_pow]
    calc Tw.T e ^ O₁ * (ArtinGalois.AW.Places.len μ : ℝ) ^ O₂ * (ArtinGalois.AW.Places.len μ : ℝ)
        = Tw.T e ^ O₁ * (ArtinGalois.AW.Places.len μ : ℝ) ^ (O₂ + 1) := by ring
      _ ≤ Tw.X e ^ (O₁ + O₂ + 1) * (ArtinGalois.AW.Places.len μ : ℝ) ^ (O₁ + O₂ + 1) :=
          mul_le_mul (le_trans (pow_le_pow_left₀ (by linarith) hXT O₁) (pow_le_pow_right₀ hX1 (by omega)))
            (pow_le_pow_right₀ hlen1 (by omega)) (by positivity) (by positivity)
  have BB : ∏ v ∈ F, max (Bv i μ hμ v) 1 ≤
      C * (Tw.X e * (ArtinGalois.AW.Places.len μ : ℝ)) ^ (((O₁ + O₂ + 1 : ℕ) : ℝ)) := by
    calc ∏ v ∈ F, max (Bv i μ hμ v) 1 ≤ ∏ v ∈ F, (κ v * D1 v * (lenAt μ v : ℝ) ^ O₂) :=
          Finset.prod_le_prod₀ (fun v _ => le_trans zero_le_one (le_max_right _ _)) pB
      _ = (∏ v ∈ F, κ v) * (∏ v ∈ F, D1 v) * (∏ v ∈ F, (lenAt μ v : ℝ)) ^ O₂ := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow]
      _ = K1 ^ SS.card * (∏ v ∈ F, D1 v) * (ArtinGalois.AW.Places.len μ : ℝ) ^ O₂ := by rw [hκprod, hlamprod]
      _ ≤ C * (Tw.T e ^ O₁ * (ArtinGalois.AW.Places.len μ : ℝ) ^ O₂ * (ArtinGalois.AW.Places.len μ : ℝ)) := by
          have h1 : (∏ v ∈ F, D1 v) * (ArtinGalois.AW.Places.len μ : ℝ) ^ O₂ ≤
              Tw.T e ^ O₁ * (ArtinGalois.AW.Places.len μ : ℝ) ^ O₂ * (ArtinGalois.AW.Places.len μ : ℝ) := by
            have := mul_le_mul_of_nonneg_right hDOneProdLe (by positivity : (0 : ℝ) ≤ (ArtinGalois.AW.Places.len μ : ℝ) ^ O₂)
            have h2 : Tw.T e ^ O₁ * (ArtinGalois.AW.Places.len μ : ℝ) ^ O₂ ≤
                Tw.T e ^ O₁ * (ArtinGalois.AW.Places.len μ : ℝ) ^ O₂ * (ArtinGalois.AW.Places.len μ : ℝ) :=
              le_mul_of_one_le_right (by positivity) hlen1
            linarith
          calc K1 ^ SS.card * (∏ v ∈ F, D1 v) * (ArtinGalois.AW.Places.len μ : ℝ) ^ O₂
              = K1 ^ SS.card * ((∏ v ∈ F, D1 v) * (ArtinGalois.AW.Places.len μ : ℝ) ^ O₂) := by ring
            _ ≤ C * (Tw.T e ^ O₁ * (ArtinGalois.AW.Places.len μ : ℝ) ^ O₂ * (ArtinGalois.AW.Places.len μ : ℝ)) :=
                mul_le_mul hCK h1 (by
                  exact mul_nonneg (Finset.prod_nonneg (fun v _ => by linarith [hD1 v])) (by positivity))
                  (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left hpowX (by linarith)
  have BL : ((∏ v ∈ F, (places k).q v ^ max (av i μ hμ v) 1 : ℕ) : ℝ) ≤
      C * (Tw.X e * (ArtinGalois.AW.Places.len μ : ℝ)) ^ (((O₁ + O₂ + 1 : ℕ) : ℝ)) := by
    rw [Nat.cast_prod]
    simp only [Nat.cast_pow]
    calc ∏ v ∈ F, (((places k).q v : ℕ) : ℝ) ^ max (av i μ hμ v) 1
        ≤ ∏ v ∈ F, (κ' v * D1 v * (lenAt μ v : ℝ) ^ O₂ * (lenAt μ v : ℝ)) :=
          Finset.prod_le_prod₀ (fun v _ => by positivity) pL
      _ = (∏ v ∈ F, κ' v) * (∏ v ∈ F, D1 v) * (∏ v ∈ F, (lenAt μ v : ℝ)) ^ O₂ * (∏ v ∈ F, (lenAt μ v : ℝ)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow]
      _ = C * (∏ v ∈ F, D1 v) * (ArtinGalois.AW.Places.len μ : ℝ) ^ O₂ * (ArtinGalois.AW.Places.len μ : ℝ) := by
          rw [hκ'prod, hlamprod]
      _ ≤ C * (Tw.T e ^ O₁ * (ArtinGalois.AW.Places.len μ : ℝ) ^ O₂ * (ArtinGalois.AW.Places.len μ : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_right hDOneProdLe
            (by positivity : (0 : ℝ) ≤ (ArtinGalois.AW.Places.len μ : ℝ) ^ O₂ * (ArtinGalois.AW.Places.len μ : ℝ))
          have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ C)
          linarith [h2]
      _ ≤ _ := mul_le_mul_of_nonneg_left hpowX (by linarith)
  have BY : ∀ r, r ≤ 2 * n + 1 → (∀ v ∈ F, 0 ≤ yv i μ hμ v r) →
      ∏ v ∈ F, yv i μ hμ v r ≤ C * (ArtinGalois.AW.Places.len μ : ℝ) * Tw.T e ^ (-(r * (2 * n + 1 - r) : ℝ)) := by
    intro r hr hy0
    have hTx : 0 ≤ Tw.T e ^ (-(r * (2 * n + 1 - r) : ℝ)) := Real.rpow_nonneg (by linarith) _
    calc ∏ v ∈ F, yv i μ hμ v r ≤ ∏ v ∈ F, (κ v * D2 r v * (lenAt μ v : ℝ)) :=
          Finset.prod_le_prod₀ hy0 (pY r)
      _ = (∏ v ∈ F, κ v) * (∏ v ∈ F, D2 r v) * (∏ v ∈ F, (lenAt μ v : ℝ)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      _ = K1 ^ SS.card * (∏ v ∈ F, D2 r v) * (ArtinGalois.AW.Places.len μ : ℝ) := by rw [hκprod, hlamprod]
      _ ≤ C * Tw.T e ^ (-(r * (2 * n + 1 - r) : ℝ)) * (ArtinGalois.AW.Places.len μ : ℝ) := by
          have hD2p : 0 ≤ ∏ v ∈ F, D2 r v := Finset.prod_nonneg (fun v _ => hDTwoNonneg r v)
          have h1 := mul_le_mul hCK (hDTwoProdLe r hr) hD2p (by linarith)
          exact mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = _ := by ring
  refine ⟨∏ v ∈ F, (places k).q v ^ max (av i μ hμ v) 1, BL,
    ⟨hpos, fun s hs => (hsup s hs).trans BB, hlev, hsupp, fun s hs hne r h hr1 hr2 hmin' T' hT' hL => ?_⟩⟩
  obtain ⟨hy0, hle⟩ := hmin s hs hne r h hr1 hr2 hmin' T' hT' hL
  exact hle.trans (BY r h hy0)

end ArtinGaloisProofs.TestSystemExistence
