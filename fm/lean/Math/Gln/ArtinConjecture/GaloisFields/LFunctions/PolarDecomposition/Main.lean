import Gln.ArtinConjecture.GaloisFields.LFunctions.PolarDecomposition.MemberShape
set_option autoImplicit false
open Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGaloisProofs.ContourPairFactorBound

theorem ArtinGaloisProofs.ContourPairFactorBound.listPairProduct_eq_map_star {B : Base} (W : TowerWithFamilies B) (l l' : List (Ptc B)) (z : ℂ) :
    ContinuedListDirichletProduct W l l' z = PP W.DD l (l'.map fun b => (B.star b.1, b.2)) z := by
  simp only [ContinuedListDirichletProduct, PP, List.map_map, Function.comp_def]
  rfl

theorem ArtinGaloisProofs.ContourPairFactorBound.rho_nonneg {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (hW : W.Ax c) {M : Set B.Form}
    {κ : Kind B} (hK : IsAdmissibleKind W c i M κ) : 0 ≤ rho W κ := by
  cases κ with
  | inl π => exact norm_nonneg _
  | inr x =>
    obtain ⟨π, π', z⟩ := x
    have := re_nonpos_of_couple W c i hW hK.1
    simp only [rho]; linarith

theorem ArtinGalois.MeanValueTheory.polarDecomposition_holds : ArtinGalois.MeanValueTheory.ContourDecompositionReduction := by
  intro hT _ B c W hW
  have hS : ArtinGalois.A6.Symm := hT.2.2.2.2.1
  have hst : ∀ π, B.star (B.star π) = π := fun π => (hW.a4.star π).1
  have hϑ : 0 < c.ϑ := by unfold Consts.ϑ; positivity
  have hC1 : 1 ≤ c.C₁ := hW.A1.2.1
  unfold TowerWithFamilies.EventuallyUpToEpsilonPower TowerWithFamilies.EventuallyWithUniformConstant
  intro ε hε
  obtain ⟨T₁, hT₁⟩ := hW.a4.pairing_lower_bound (c.C₁ + 1) (ε / 4) (by positivity)
  obtain ⟨T₂, hT₂⟩ := hW.a4.zero_repulsion (c.C₁ + 1)
  refine ⟨4, max (max T₁ T₂) (max 16 (Real.exp (max 4 (16 / c.ϑ)))), by norm_num, fun i hi => ?_⟩
  have hT1 : T₁ ≤ W.T i := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hi
  have hT2 : T₂ ≤ W.T i := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hi
  have hT16 : 16 ≤ W.T i := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hi
  have hTe : Real.exp (max 4 (16 / c.ϑ)) ≤ W.T i := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hi
  have hParameterPos : 0 < W.T i := by linarith
  have hLg : max 4 (16 / c.ϑ) ≤ W.𝓛 i := by
    rw [TowerWithFamilies.𝓛, Real.le_log_iff_exp_le hParameterPos]; exact hTe
  have hL4 : 4 ≤ W.𝓛 i := le_trans (le_max_left _ _) hLg
  have hLϑ : 16 / c.ϑ ≤ W.𝓛 i := le_trans (le_max_right _ _) hLg
  have hL0 : 0 < W.𝓛 i := by linarith
  have hu0 : 0 < W.ι i := by rw [TowerWithFamilies.ι]; positivity
  have hu4 : W.ι i ≤ 1 / 4 := by rw [TowerWithFamilies.ι]; exact one_div_le_one_div_of_le (by norm_num) hL4
  have huϑ : W.ι i ≤ c.ϑ / 16 := by
    rw [TowerWithFamilies.ι, div_le_div_iff₀ hL0 (by norm_num)]
    rw [div_le_iff₀ hϑ] at hLϑ; linarith
  have p2 : W.𝓛 i ^ (-2 : ℝ) = W.ι i ^ 2 := by rw [← rpow_neg_eq_iota_pow W i hL0 2]; norm_num
  have p3 : W.𝓛 i ^ (-3 : ℝ) = W.ι i ^ 3 := by rw [← rpow_neg_eq_iota_pow W i hL0 3]; norm_num
  have p5 : W.𝓛 i ^ (-5 : ℝ) = W.ι i ^ 5 := by rw [← rpow_neg_eq_iota_pow W i hL0 5]; norm_num
  have q2 : Real.log (W.T i) ^ (-2 : ℝ) = W.ι i ^ 2 := p2
  have q3 : Real.log (W.T i) ^ (-3 : ℝ) = W.ι i ^ 3 := p3
  have u2 : W.ι i ^ 2 ≤ W.ι i / 4 := by nlinarith
  have u3 : W.ι i ^ 3 ≤ W.ι i ^ 2 / 4 := by nlinarith [pow_pos hu0 2]
  have u4 : W.ι i ^ 4 ≤ W.ι i ^ 3 / 4 := by nlinarith [pow_pos hu0 3]
  have u5 : W.ι i ^ 5 ≤ W.ι i ^ 4 / 4 := by nlinarith [pow_pos hu0 4]
  have u5p : 0 < W.ι i ^ 5 := by positivity
  have u3p : 0 < W.ι i ^ 3 := by positivity
  have hH1 : 1 ≤ W.H c i := by rw [TowerWithFamilies.H]; exact Real.one_le_rpow (by linarith) (by linarith)
  have hTE : W.T i ^ (c.C₁ + 1) = W.H c i * W.T i := by rw [Real.rpow_add hParameterPos, Real.rpow_one, TowerWithFamilies.H]
  have hHE : 16 * W.H c i ≤ W.T i ^ (c.C₁ + 1) := by rw [hTE]; nlinarith
  intro M hch ξ hξ
  have hU : Uniq W c i M := uniqueness_of_size_bounds W c i hW hS hch (E := c.C₁ + 1)
    (fun π π₁ π₂ z₁ z₂ h1 h2 h3 h4 => ⟨(hT₂ (W.T i) hT2 π π₁ π₂ z₁ z₂ h1 h2 h3 h4).1,
      (hT₂ (W.T i) hT2 π π₁ π₂ z₁ z₂ h1 h2 h3 h4).2.1⟩)
    (by linarith) (by linarith) (by rw [p5, p2]; nlinarith) (by rw [p5]; nlinarith)
  refine ⟨NeighbourKinds W c i M ξ.1, card_FF_le_eight W c i M ξ.1, fun ξ₁ hξ₁ l hl l' hl' => ?_⟩
  obtain ⟨k, rfl⟩ := halves_eq hst hl
  obtain ⟨k', rfl⟩ := halves_eq hst hl'
  have hPs : ∀ π, W.Pool c i (B.star π) ↔ W.Pool c i π := fun π => by
    simp only [TowerWithFamilies.Pool, (hW.a4.star π).2.1, (hW.a4.star π).2.2.1]
  have mo := entriesInBox_mems_and_Shp W c i hW hL0 (by linarith) (by linarith) hξ
  have mo₁ := entriesInBox_mems_and_Shp W c i hW hL0 (by linarith) (by linarith) hξ₁
  have eL := map_ok hPs mo.1 (hs k) k
  have eM := map_ok hPs mo₁.1 (!hs k') k'
  have hfo : ∀ p q, W.Pool c i p → W.Pool c i q → ∀ ρ ∈ [p, q], B.rank ρ ≤ c.R ∧ B.cond ρ ≤ W.T i ^ (c.C₁ + 1) := by
    intro p q hp hq ρ hρ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
    rcases hρ with rfl | rfl
    · exact ⟨hp.1, by linarith [hp.2]⟩
    · exact ⟨hq.1, by linarith [hq.2]⟩
  have Hy : Hyp W.DD {z : ℂ | -c.ϑ / 2 ≤ z.re}
      {v : ℂ | |v.re| < Real.log (W.T i) ^ (-3 : ℝ) ∧ |v.im| < W.T i ^ (c.C₁ + 1)}
      {ζ : ℂ | |ζ.im| ≤ W.T i ^ (c.C₁ + 1) + 1 ∧ -Real.log (W.T i) ^ (-2 : ℝ) ≤ ζ.re}
      {π | W.Pool c i π} (W.T i ^ (ε / 4)) (rho W ξ₁.1) ((kindPointMembers ξ).map (mp (hs k) k))
      ((kindPointMembers ξ₁).map (mp (!hs k') k')) := {
    β1 := Real.one_le_rpow (by linarith) (by positivity)
    ρ0 := rho_nonneg W c i hW hξ₁.1
    stO := (isOpen_lt (continuous_abs.comp continuous_re) continuous_const).inter
      (isOpen_lt (continuous_abs.comp continuous_im) continuous_const)
    fl := fun a ha => (eL.1 a ha).1
    fm := fun b hb => (eM.1 b hb).1
    hol := fun a ha b hb p (hp : W.Pool c i p) q (hq : W.Pool c i q) w hw => by
      have ra := (eL.1 a ha).2.1
      have rb := (eM.1 b hb).2.1
      have hw' : -c.ϑ / 2 ≤ w.re := hw
      have hre : -c.ϑ ≤ (w + a.2 + b.2).re := by
        simp only [add_re]
        have := neg_abs_le a.2.re
        have := neg_abs_le b.2.re
        linarith
      have hf : AnalyticAt ℂ (fun w : ℂ => w + a.2 + b.2) w := by fun_prop
      exact AnalyticAt.comp (g := W.DD p q) (f := fun w : ℂ => w + a.2 + b.2) (hW.a4.hol p q hp.1 hq.1 _ hre) hf
    pole := fun a ha b hb => by
      have ra := (eL.1 a ha).2.1
      have rb := (eM.1 b hb).2.1
      show -c.ϑ / 2 ≤ (-(a.2 + b.2)).re
      simp only [neg_re, add_re]
      have := le_abs_self a.2.re
      have := le_abs_self b.2.re
      linarith
    st := fun a ha a' ha' b hb b' hb' => by
      obtain ⟨r1, i1⟩ := eL.2 a ha a' ha'
      obtain ⟨r2, i2⟩ := eM.2 b hb b' hb'
      have t1 : |((a'.2 - a.2) + (b'.2 - b.2)).re| ≤ |(a'.2 - a.2).re| + |(b'.2 - b.2).re| := by
        rw [add_re]; exact abs_add_le _ _
      have t2 : |((a'.2 - a.2) + (b'.2 - b.2)).im| ≤ |(a'.2 - a.2).im| + |(b'.2 - b.2).im| := by
        rw [add_im]; exact abs_add_le _ _
      refine ⟨?_, ?_⟩
      · rw [q3]; linarith
      · linarith
    zr := fun b hb b' hb' => by
      obtain ⟨r2, i2⟩ := eM.2 b hb b' hb'
      refine ⟨by linarith, ?_⟩
      rw [q2]
      have := neg_abs_le (b'.2 - b.2).re
      linarith
    L0 := fun p (hp : W.Pool c i p) q (hq : W.Pool c i q) v hv => by
      by_cases hex : ∃ z₀ : ℂ, |z₀.im| ≤ W.T i ^ (c.C₁ + 1) + 1 ∧ -Real.log (W.T i) ^ (-2 : ℝ) ≤ z₀.re ∧
          W.DD p q z₀ = 0
      · obtain ⟨z₀, h1, h2, h3⟩ := hex
        have := (hT₁ (W.T i) hT1 p q (hfo p q hp hq) v hv.1.le hv.2.le _ (Or.inl ⟨z₀, h1, h2, h3, rfl⟩)).2
        calc _ ≤ _ := this
          _ ≤ W.T i ^ (ε / 4) * 1 := by gcongr; exact min_le_left _ _
          _ = _ := mul_one _
      · have hex' : ∀ z₀ : ℂ, |z₀.im| ≤ W.T i ^ (c.C₁ + 1) + 1 → -Real.log (W.T i) ^ (-2 : ℝ) ≤ z₀.re →
            W.DD p q z₀ ≠ 0 := fun z₀ h1 h2 h3 => hex ⟨z₀, h1, h2, h3⟩
        have := (hT₁ (W.T i) hT1 p q (hfo p q hp hq) v hv.1.le hv.2.le 1 (Or.inr ⟨rfl, hex'⟩)).2
        simpa using this
    L := fun p (hp : W.Pool c i p) q (hq : W.Pool c i q) ζ hζ h0 v hv =>
      (hT₁ (W.T i) hT1 p q (hfo p q hp hq) v hv.1.le hv.2.le _ (Or.inl ⟨ζ, hζ.1, hζ.2, h0, rfl⟩)).2
    cj := fun p (hp : W.Pool c i p) q (hq : W.Pool c i q) ζ hζ h0 => by
      have hre : -c.ϑ ≤ ζ.re := by
        have := hζ.2; rw [q2] at this; linarith
      refine ⟨by rw [(hS B c W hW.a4 p q hp.1 hq.1 ζ hre).1, h0, map_zero], ?_⟩
      exact ⟨by simpa using hζ.1, by simpa using hζ.2⟩
    auxiliaryItem₄ := Shp_map_mp hst mo.2 (hs k) k
    shm := member_pair_zero_close W c i hW hS hst hξ₁ (by rw [p5]; nlinarith) hϑ.le k' }
  obtain ⟨z₀, r, ⟨G, Z, hG, hGe⟩, hr, hz₀, hrF⟩ := core Hy
  refine ⟨G, z₀, r, Z, hG, ?_, ?_, ?_, ?_⟩
  · rcases hz₀ with rfl | ⟨a, ha, b, hb, rfl⟩
    · simp only [zero_re, abs_zero]; positivity
    · have ra := (eL.1 a ha).2.1
      have rb := (eM.1 b hb).2.1
      rw [neg_re, abs_neg, add_re]
      calc _ ≤ |a.2.re| + |b.2.re| := abs_add_le _ _
        _ ≤ 3 * W.ι i := by linarith
  · rw [show (4 : ℝ) * W.T i ^ ε = 4 * (W.T i ^ (ε / 4)) ^ 4 by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hParameterPos.le]; norm_num]
    exact hr
  · intro hn
    by_contra hr0
    obtain ⟨a, ha, b, hb, hab⟩ := hrF hr0
    apply hn
    obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.1 ha
    obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.1 hb
    have fa : (mp (hs k) k a₀).1 ∈ frm ξ.1 := by
      have := mem_frm_of_memb (memb_of_mem_mems ha₀)
      simp only [mp]
      split_ifs
      · exact frm_star hst this
      · exact this
    refine mem_neighbourKinds_of_formMemKind W c i hU hξ₁.1 (memb_of_mem_mems hb₀) ?_
    rw [hab] at fa
    simp only [mp] at fa
    split_ifs at fa
    · simpa [hst] using frm_star hst fa
    · exact fa
  · intro z hz hZ
    rw [listPairProduct_eq_map_star, hat_eq hst]
    exact hGe z hz hZ
