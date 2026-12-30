import Gln.ArtinConjecture.GaloisFields.LFunctions.DiagramShift.ShiftHolomorphy
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open MeasureTheory Complex Filter Set
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IdlePieceShift
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

section bound
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (M : Set B.Form) {m r n : ℕ}

lemma im_shift_real (A : Finset (Fin m)) (ξ : Fin m → KindPoint B) (x : ℝ) (b : Fin m) :
    ∀ p ∈ kindPointMembers (shiftPointsOn A ξ (x : ℂ) b), ∃ q ∈ kindPointMembers (ξ b), p.2.im = q.2.im ∧ p.1 = q.1 := by
  intro p hp
  simp only [shiftPointsOn] at hp
  rw [members_add_eq_map, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  refine ⟨q, hq, ?_, rfl⟩
  split_ifs <;> simp

lemma norm_tint_shifted_le (e₁ : ℝ) (nB : ℕ) (a₀ : B.P → ℂ) (med : Fin n → B.P → ℂ) (lg : Fin r → B.P → ℂ) (d : Dg m r n)
    (hv : d.Valid) (a : Fin m) (hinactive : d.IsInactiveVertex a) (ξ : Fin m → KindPoint B) (α : Fin m → ℂ) (x : ℝ)
    (hx0 : 0 ≤ x) (hxy : x ≤ c.y)
    (K63 Ka Ksm Kg Kb M₀ : ℝ) (auxConst_nonneg : 0 ≤ K63) (hKa : 0 ≤ Ka) (smallConst_nonneg : 0 ≤ Ksm) (hKg : 0 ≤ Kg) (hH : 0 ≤ W.H c i)
    (hι : 0 < W.ι i) (hιy : 4 * W.ι i ≤ c.y) (hy1 : 6 * c.y ≤ 1)
    (hYX : W.T i ^ e₁ ≤ W.X i ^ c.A) (hXA : W.X i ^ (1 / 2 : ℝ) ≤ W.X i ^ c.A)
    (hlegs : Legs W c i nB e₁ a₀ (List.ofFn med) lg)
    (hOn : ∀ b, OnC W c i M (ξ b))
    (hIn : ∀ ξ, OnC W c i M ξ → ArtinGalois.FactorConvergenceClaims.MembersInStrip W c i (3 / 2 * W.ι i) ξ)
    (hα : ∀ b, (d.g b = none → α b = 0) ∧ ∀ l, d.g b = some l → (α b).re = 3 * c.y)
    (h63 : ∀ (γ : ℂ) ξ, |γ.re| ≤ 1 → Bdd W c i ξ →
      (∀ ξ₁, Bdd W c i ξ₁ → ‖regularPairFactor W (W.T i ^ e₁) γ ξ ξ₁‖ ≤ K63) ∧
      ∀ a, Source W c i nB e₁ a → ‖srcReg W (W.T i ^ e₁) a γ ξ‖ ≤ K63)
    (hAbsB : ∀ (γ : ℂ) ξ ξ₁ x x₁, ArtinGalois.FactorConvergenceClaims.MembersInStrip W c i x ξ → ArtinGalois.FactorConvergenceClaims.MembersInStrip W c i x₁ ξ₁ → x + x₁ + W.ι i / 2 ≤ γ.re →
      ‖pfG W γ ξ ξ₁‖ ≤ Ka)
    (hSameB : ∀ ξ, OnC W c i M ξ → ∀ ξ₁, OnC W c i M ξ₁ → ∀ w : ℂ, 0 ≤ w.re → w.re ≤ c.y →
      |w.im| ≤ 13 * W.H c i → ‖pfG W 0 (ξ.1, ξ.2 + w) (ξ₁.1, ξ₁.2 + w)‖ ≤ Ksm)
    (hLegB : ∀ a', Tame W c i nB a' → (∀ p, W.X i ^ c.A < nm p → a' p = 0) → ∀ (β : ℂ) ξ x,
      ArtinGalois.FactorConvergenceClaims.MembersInStrip W c i x ξ → (x ≤ β.re + 2 * W.ι i → ‖pr a' (sh (chG W ξ) β)‖ ≤ Kg ∧ ‖src W a' β ξ‖ ≤ Kg) ∧
      ∀ y ≥ (0 : ℝ), x ≤ β.re + 2 * W.ι i + y → (∀ p, W.X i ^ (1 / 2 : ℝ) < nm p → a' p = 0) →
        ‖pr a' (sh (chG W ξ) β)‖ ≤ Kg * W.X i ^ (y / 2))
    (hBall : ∀ ξ' : Fin m → KindPoint B, (∀ k, ∃ x, ArtinGalois.FactorConvergenceClaims.MembersInStrip W c i x (ξ' k) ∧ x ≤ (α k).re + c.ϑ / 2) →
      ∀ p, ‖(a₀ + ∑ k, sh (chG W (ξ' k)) (α k)) p‖ ≤ M₀ * (nm p : ℝ) ^ (-c.ϑ / 2))
    (hBallB : ∀ a' : B.P → ℂ, (∀ p, ‖a' p‖ ≤ M₀ * (nm p : ℝ) ^ (-c.ϑ / 2)) → ‖W.placewiseMean i 1 a'‖ ≤ Kb)
    (hΓ1 : ∀ ξ' : Fin m → KindPoint B, ‖∫ o, ∏ b, W.Γs i (α b) (kindPointMembers (ξ' b)) o ∂W.μΩ i‖ ≤ 1) :
    ‖diagramIntegrand W c i e₁ a₀ med lg d (shiftPointsOn (Finset.univ.filter (· ∈ d.piece a)) ξ (x : ℂ)) α‖ ≤
      ((1 + Ka + Ksm + K63) ^ m) ^ m * (Kg + K63) ^ m * Kg ^ r * (Kg * W.X i ^ (c.y / 2)) ^ n *
        (∏ b, ‖wt W c i (shiftPointsOn (Finset.univ.filter (· ∈ d.piece a)) ξ (x : ℂ) b)‖) * Kb := by
  set A := Finset.univ.filter (· ∈ d.piece a) with hAdef
  have hmemA : ∀ b, b ∈ A ↔ b ∈ d.piece a := fun b => by simp [hAdef]
  have hy0 : 0 ≤ c.y := by linarith
  have hθ : c.ϑ = 20 * c.y := by unfold Consts.y; ring
  obtain ⟨-, -, hsrc, hmed, hlg⟩ := hlegs
  have hInS : ∀ b, ArtinGalois.FactorConvergenceClaims.MembersInStrip W c i (3 / 2 * W.ι i + (if b ∈ A then x else 0)) (shiftPointsOn A ξ (x : ℂ) b) := by
    intro b
    refine In_mono (In_shift (hIn (ξ b) (hOn b)) _) ?_
    split_ifs <;> simp [abs_of_nonneg hx0]
  have hite0 : ∀ b, 0 ≤ (if b ∈ A then x else 0) := fun b => by split_ifs <;> linarith
  have hite1 : ∀ b, (if b ∈ A then x else 0) ≤ x := fun b => by split_ifs <;> linarith
  have hBdd : ∀ b, Bdd W c i (shiftPointsOn A ξ (x : ℂ) b) := fun b =>
    In_mono (hInS b) (by linarith [hite1 b])
  have hαre : ∀ b, 0 ≤ (α b).re ∧ (α b).re ≤ 3 * c.y := by
    intro b
    rcases h : d.g b with _ | l
    · rw [(hα b).1 h]; simp; linarith
    · rw [(hα b).2 l h]; constructor <;> linarith
  have hAux : ∀ b ∈ A, (α b).re = 3 * c.y ∨ (d.g a = none ∧ (∀ b ∈ d.piece a, b ∉ d.MarkedVertices) ∧ (∀ l, d.cL l ∉ d.piece a)) := by
    intro b hb
    rcases hinactive with ⟨l, hl, -⟩ | ⟨hn, hSe, hcL, -⟩
    · left; exact (hα b).2 l ((g_of_mem_piece d ((hmemA b).1 hb)).trans hl)
    · right; exact ⟨hn, hSe, hcL⟩
  have hsupA : ∀ a' : B.P → ℂ, Supp (W.T i ^ e₁) (W.X i ^ (1 / 2 : ℝ)) a' → ∀ p, W.X i ^ (1 / 2 : ℝ) < nm p → a' p = 0 :=
    fun a' h p hp => by_contra fun hne => absurd (h p hne).2 (not_le.2 hp)
  refine norm_tint_le_prod_bounds W c i e₁ a₀ med lg d (shiftPointsOn A ξ (x : ℂ)) α _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ (hΓ1 _)
  ·
    intro b₁ b₂
    unfold pairF
    by_cases hlt : b₁ < b₂
    swap
    · simp only [hlt, if_false, norm_one]; linarith
    simp only [hlt, if_true]
    have hγre : |(if d.g b₁ = d.g b₂ then (0 : ℂ) else α b₁ + α b₂).re| ≤ 1 := by
      split_ifs
      · simp
      · rw [add_re, abs_le]; constructor <;> linarith [hαre b₁, hαre b₂]
    have hreg := (h63 _ (shiftPointsOn A ξ (x : ℂ) b₁) hγre (hBdd b₁)).1 (shiftPointsOn A ξ (x : ℂ) b₂) (hBdd b₂)
    by_cases hE : (b₁, b₂) ∈ d.Edges₂
    swap
    · simp only [hE, if_false]; linarith
    simp only [hE, if_true]
    have hG : ‖pfG W (if d.g b₁ = d.g b₂ then 0 else α b₁ + α b₂) (shiftPointsOn A ξ (x : ℂ) b₁) (shiftPointsOn A ξ (x : ℂ) b₂)‖ ≤ Ka + Ksm := by
      by_cases hg : d.g b₁ = d.g b₂
      · rw [if_pos hg]
        have hiff : b₁ ∈ A ↔ b₂ ∈ A := by
          rw [hmemA, hmemA]
          constructor
          · intro h; exact mem_piece_of_edge d hv h (Or.inl hE) hg.symm
          · intro h; exact mem_piece_of_edge d hv h (Or.inr hE) hg
        have h2 : (if b₂ ∈ A then (x : ℂ) else 0) = if b₁ ∈ A then (x : ℂ) else 0 := by simp [hiff]
        have := hSameB (ξ b₁) (hOn b₁) (ξ b₂) (hOn b₂) (if b₁ ∈ A then (x : ℂ) else 0)
          (by split_ifs <;> simp [hx0]) (by split_ifs <;> simp [hxy, hy0]) (by split_ifs <;> simp [hH])
        simp only [shiftPointsOn, h2]
        linarith
      · rw [if_neg hg]
        have hnot : ¬(b₁ ∈ A ∧ b₂ ∈ A) := fun h => hg
          ((g_of_mem_piece d ((hmemA b₁).1 h.1)).trans (g_of_mem_piece d ((hmemA b₂).1 h.2)).symm)
        have hs : (if b₁ ∈ A then x else 0) + (if b₂ ∈ A then x else 0) ≤ x := by
          by_cases h1 : b₁ ∈ A
          · have h2 : b₂ ∉ A := fun h2 => hnot ⟨h1, h2⟩
            simp [h1, h2]
          · simp only [h1, if_false, zero_add]; exact hite1 b₂
        have := hAbsB (α b₁ + α b₂) _ _ _ _ (hInS b₁) (hInS b₂) (by linarith [re_gamma c hα hy0 hg])
        linarith
    calc _ ≤ ‖pfG W (if d.g b₁ = d.g b₂ then 0 else α b₁ + α b₂) (shiftPointsOn A ξ (x : ℂ) b₁) (shiftPointsOn A ξ (x : ℂ) b₂)‖ +
          ‖regularPairFactor W (W.T i ^ e₁) (if d.g b₁ = d.g b₂ then 0 else α b₁ + α b₂) (shiftPointsOn A ξ (x : ℂ) b₁) (shiftPointsOn A ξ (x : ℂ) b₂)‖ :=
          norm_sub_le _ _
      _ ≤ _ := by linarith
  ·
    intro b
    have hαb : |(α b).re| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hαre b]
    have hreg := (h63 (α b) (shiftPointsOn A ξ (x : ℂ) b) hαb (hBdd b)).2 a₀ hsrc
    unfold srcF
    by_cases hS : b ∈ d.MarkedVertices
    swap
    · simp only [hS, if_false]; linarith
    simp only [hS, if_true]
    have hsupp : ∀ p, W.X i ^ c.A < nm p → a₀ p = 0 := fun p hp => hsrc.2 p (lt_of_le_of_lt hYX hp)
    have hcond : 3 / 2 * W.ι i + (if b ∈ A then x else 0) ≤ (α b).re + 2 * W.ι i := by
      by_cases hb : b ∈ A
      · rcases hAux b hb with h | ⟨-, hSe, -⟩
        · simp only [hb, if_true]; linarith
        · exact absurd hS (hSe b ((hmemA b).1 hb))
      · simp only [hb, if_false]; linarith [hαre b]
    have := ((hLegB a₀ hsrc.1 hsupp (α b) (shiftPointsOn A ξ (x : ℂ) b) _ (hInS b)).1 hcond).2
    calc _ ≤ ‖src W a₀ (α b) (shiftPointsOn A ξ (x : ℂ) b)‖ + ‖srcReg W (W.T i ^ e₁) a₀ (α b) (shiftPointsOn A ξ (x : ℂ) b)‖ :=
          norm_sub_le _ _
      _ ≤ _ := by linarith
  ·
    intro l
    unfold longLegFactor
    obtain ⟨htame, hsupp⟩ := hlg l
    have hs0 : ∀ p, W.X i ^ c.A < nm p → lg l p = 0 :=
      fun p hp => by_contra fun hne => absurd (hsupp p hne).2 (not_le.2 hp)
    refine ((hLegB (lg l) htame hs0 _ (shiftPointsOn A ξ (x : ℂ) (d.cL l)) _ (hInS _)).1 ?_).1
    by_cases hb : d.cL l ∈ A
    · simp only [hb, if_true]
      rcases hinactive with ⟨l₀, hl₀, hcL⟩ | ⟨-, -, hcL, -⟩
      · have hgb : d.g (d.cL l) = some l₀ := (g_of_mem_piece d ((hmemA _).1 hb)).trans hl₀
        have hls : l ∉ d.s := by
          intro hls
          have := hv.2.1 l hls
          rw [hgb] at this
          cases this
          exact hcL ((hmemA _).1 hb)
        simp only [hls, if_false, (hα _).2 l₀ hgb]; linarith
      · exact absurd ((hmemA _).1 hb) (hcL l)
    · simp only [hb, if_false]
      split_ifs
      · simp; linarith
      · linarith [hαre (d.cL l)]
  ·
    intro k
    unfold mediumLegFactor
    obtain ⟨htame, hsupp⟩ := hmed (med k) (by simp)
    have hs0 := hsupA _ hsupp
    have hs1 : ∀ p, W.X i ^ c.A < nm p → med k p = 0 := fun p hp => hs0 p (lt_of_le_of_lt hXA hp)
    exact (hLegB (med k) htame hs1 _ (shiftPointsOn A ξ (x : ℂ) (d.cM k)) _ (hInS _)).2 c.y hy0
      (by linarith [hαre (d.cM k), hite1 (d.cM k)]) hs0
  ·
    refine hBallB _ (hBall (shiftPointsOn A ξ (x : ℂ)) fun k => ⟨_, hInS k, ?_⟩)
    linarith [hαre k, hite1 k]

lemma norm_weight_shv_le (A : Finset (Fin m)) (ξ : Fin m → KindPoint B) (x : ℝ) (hx0 : 0 ≤ x) (hxy : x ≤ c.y) (Kw E : ℝ)
    (hX : 1 ≤ W.X i) (hKw : 0 ≤ Kw)
    (hOn : ∀ b, OnC W c i M (ξ b))
    (hImB : ∀ ξ, OnC W c i M ξ → ∀ a ∈ kindPointMembers ξ, |a.2.im| ≤ 3 * W.H c i)
    (hSameW : ∀ ξ, OnC W c i M ξ → ∀ w : ℂ, 0 ≤ w.re → w.re ≤ c.y →
      (∀ a ∈ kindPointMembers (ξ.1, ξ.2 + w), |a.2.im| ≤ 3 * W.H c i) →
      ‖wt W c i (ξ.1, ξ.2 + w)‖ ≤ Kw * W.X i ^ (-(kindRank ξ.1 : ℝ) * w.re) ∧
      ((∃ a ∈ kindPointMembers (ξ.1, ξ.2 + w), 5 / 2 * W.H c i ≤ |a.2.im|) → ‖wt W c i (ξ.1, ξ.2 + w)‖ ≤ Kw * E))
    (b : Fin m) :
    ‖wt W c i (shiftPointsOn A ξ (x : ℂ) b)‖ ≤ Kw ∧
      ((∃ q ∈ kindPointMembers (ξ b), 5 / 2 * W.H c i ≤ |q.2.im|) → ‖wt W c i (shiftPointsOn A ξ (x : ℂ) b)‖ ≤ Kw * E) := by
  have hy0 : 0 ≤ c.y := hx0.trans hxy
  have hw0 : 0 ≤ (if b ∈ A then (x : ℂ) else 0).re := by split_ifs <;> simp [hx0]
  have hw1 : (if b ∈ A then (x : ℂ) else 0).re ≤ c.y := by split_ifs <;> simp [hxy, hy0]
  have him : ∀ p ∈ kindPointMembers ((ξ b).1, (ξ b).2 + if b ∈ A then (x : ℂ) else 0), |p.2.im| ≤ 3 * W.H c i := by
    intro p hp
    obtain ⟨q, hq, he, -⟩ := im_shift_real A ξ x b p hp
    rw [he]; exact hImB _ (hOn b) q hq
  have h := hSameW (ξ b) (hOn b) _ hw0 hw1 him
  refine ⟨h.1.trans ?_, fun ⟨q, hq, hq'⟩ => h.2 ?_⟩
  · have : W.X i ^ (-(kindRank (ξ b).1 : ℝ) * (if b ∈ A then (x : ℂ) else 0).re) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hX (by nlinarith [(Nat.cast_nonneg (kindRank (ξ b).1) : (0:ℝ) ≤ _)])
    nlinarith
  · have hq2 : (q.1, q.2 + if b ∈ A then (x : ℂ) else 0) ∈ kindPointMembers ((ξ b).1, (ξ b).2 + if b ∈ A then (x : ℂ) else 0) := by
      rw [members_add_eq_map, List.mem_map]; exact ⟨q, hq, rfl⟩
    refine ⟨_, hq2, ?_⟩
    have : (q.2 + if b ∈ A then (x : ℂ) else 0).im = q.2.im := by split_ifs <;> simp
    simp only [this]; exact hq'

lemma wt_prod_le (A : Finset (Fin m)) (ξ : Fin m → KindPoint B) (x : ℝ) (Kw E : ℝ) (hKw : 0 ≤ Kw) (hE : 0 ≤ E)
    (h : ∀ b, ‖wt W c i (shiftPointsOn A ξ (x : ℂ) b)‖ ≤ Kw ∧
      ((∃ q ∈ kindPointMembers (ξ b), 5 / 2 * W.H c i ≤ |q.2.im|) → ‖wt W c i (shiftPointsOn A ξ (x : ℂ) b)‖ ≤ Kw * E)) :
    (∏ b, ‖wt W c i (shiftPointsOn A ξ (x : ℂ) b)‖) ≤ Kw ^ m ∧
      ((∃ b, ∃ q ∈ kindPointMembers (ξ b), 5 / 2 * W.H c i ≤ |q.2.im|) → (∏ b, ‖wt W c i (shiftPointsOn A ξ (x : ℂ) b)‖) ≤ Kw ^ m * E) := by
  constructor
  · calc (∏ b, ‖wt W c i (shiftPointsOn A ξ (x : ℂ) b)‖) ≤ ∏ _b : Fin m, Kw :=
          Finset.prod_le_prod₀ (fun b _ => norm_nonneg _) (fun b _ => (h b).1)
      _ = Kw ^ m := by simp
  · rintro ⟨b₀, hb₀⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b₀)]
    have h1 := (h b₀).2 hb₀
    have h2 : (∏ b ∈ Finset.univ.erase b₀, ‖wt W c i (shiftPointsOn A ξ (x : ℂ) b)‖) ≤ Kw ^ (m - 1) := by
      calc _ ≤ ∏ _b ∈ Finset.univ.erase b₀, Kw :=
            Finset.prod_le_prod₀ (fun b _ => norm_nonneg _) (fun b _ => (h b).1)
        _ = Kw ^ (m - 1) := by simp [Finset.card_erase_of_mem]
    have hm : Kw ^ m = Kw * Kw ^ (m - 1) := by
      rw [← pow_succ']; congr 1; have := b₀.isLt; omega
    rw [hm]
    calc _ ≤ (Kw * E) * Kw ^ (m - 1) :=
          mul_le_mul h1 h2 (Finset.prod_nonneg fun b _ => norm_nonneg _) (mul_nonneg hKw hE)
      _ = _ := by ring
end bound
end ArtinGaloisProofs.IdlePieceShift
