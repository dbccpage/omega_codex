module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Growth.Cone
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Symmetry.Composition
public import Gln.AbcConjecture.NumberFields.ThetaHeights.Level.GoodLevel

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open AbcNumberFields.Preliminaries₃

private theorem isFormOfDegree_of_pullback_eq' {M d : ℕ} {G F : BaseRing g} (hG : G ∈ modularRing g M)
    (Γ : ThetaSymmetry g M) (hΓ : Γ.pullback G = F) (hF : IsFormOfDegree d F) : IsFormOfDegree d G := by
  obtain ⟨D, H, hH, rfl⟩ := modularGraded g M G hG
  set H' : ℕ → BaseRing g := fun e => if e < D then H e else 0 with hH'
  have hH'f : ∀ e, IsFormOfDegree e (H' e) := fun e => by
    by_cases he : e < D
    · simpa [hH', he] using (hH e).2
    · simpa [hH', he] using isFormOfDegree_zero (g := g) e
  have hsum : ∑ e ∈ Finset.range D, H e = ∑ e ∈ Finset.range (max D (d + 1)), H' e := by
    rw [← Finset.sum_range_add_sum_Ico _ (le_max_left D (d + 1)),
      Finset.sum_eq_zero (s := Finset.Ico D _) fun e he => by
        simp [hH', not_lt.2 (Finset.mem_Ico.1 he).1], add_zero]
    exact Finset.sum_congr rfl fun e he => by simp [hH', Finset.mem_range.1 he]
  set K : ℕ → BaseRing g := fun e => Γ.pullback (H' e) + (-1 : ℂ) • (if e = d then F else 0) with hK
  have hKf : ∀ e, IsFormOfDegree e (K e) := fun e => by
    refine (Γ.isFormOfDegree_pullback (hH'f e)).add (IsFormOfDegree.smul ?_ _)
    split_ifs with h
    · subst h
      exact hF
    · exact isFormOfDegree_zero e
  have hKsum : ∑ e ∈ Finset.range (max D (d + 1)), K e = 0 := by
    have hd : d ∈ Finset.range (max D (d + 1)) := Finset.mem_range.2 (lt_max_of_lt_right (Nat.lt_succ_self d))
    simp only [hK, Finset.sum_add_distrib, ← map_sum, ← hsum, hΓ, neg_one_smul]
    rw [Finset.sum_neg_distrib, Finset.sum_ite_eq']
    simp [hd]
  have hK0 := eq_zero_of_sum_isFormOfDegree hKf hKsum
  rw [hsum, Finset.sum_eq_single d]
  · exact hH'f d
  · intro e he hed
    apply Γ.pullback_injective
    have h0 := hK0 e (Finset.mem_range.1 he)
    simpa [hK, hed] using h0
  · intro hd
    exact absurd (Finset.mem_range.2 (lt_max_of_lt_right (Nat.lt_succ_self d))) hd

private theorem isFormOfDegree_of_mem_formSpan {M d : ℕ} {G : BaseRing g} (hG : G ∈ formSpan g M d) :
    IsFormOfDegree d G := by
  induction hG using Submodule.span_induction with
  | mem x hx => exact hx.2
  | zero => exact isFormOfDegree_zero d
  | add x y _ _ hx hy => exact hx.add hy
  | smul a x _ hx => exact hx.smul a

private theorem exists_norm_le_of_mem_formSpan {M d : ℕ}
    (hb : ∀ F : BaseRing g, F ∈ modularRing g M → IsFormOfDegree d F →
      ∃ C : ℝ, ∀ x : baseOpen g, ‖F.1 x‖ ≤ C * ‖fun a => (thetaNull M a).1 x‖ ^ d)
    {G : BaseRing g} (hG : G ∈ formSpan g M d) :
    ∃ C : ℝ, ∀ x : baseOpen g, ‖G.1 x‖ ≤ C * ‖fun a => (thetaNull M a).1 x‖ ^ d := by
  induction hG using Submodule.span_induction with
  | mem F hF => exact hb F hF.1 hF.2
  | zero => exact ⟨0, fun x => by
      rw [show (0 : BaseRing g).1 x = 0 from rfl, norm_zero, zero_mul]⟩
  | add F G _ _ hF hG =>
    obtain ⟨C, hC⟩ := hF
    obtain ⟨D, hD⟩ := hG
    refine ⟨C + D, fun x => ?_⟩
    show ‖F.1 x + G.1 x‖ ≤ _
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hC x) (hD x))
  | smul a F _ hF =>
    obtain ⟨C, hC⟩ := hF
    refine ⟨‖a‖ * C, fun x => ?_⟩
    show ‖a * F.1 x‖ ≤ _
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg a)

private theorem exists_finset_pullback_eq_of_mem_formSpan {M d : ℕ} {F : BaseRing g}
    (hF : F ∈ formSpan g M d) : ∃ T : Finset (BaseRing g), (∀ G ∈ T, G ∈ formSpan g M d) ∧
      ∀ Γ : ThetaSymmetry g M, ∃ G ∈ T, Γ.pullback G = F := by
  classical
  obtain ⟨n, a, P, rfl⟩ := Submodule.mem_span_set'.1 hF
  have hS : ∀ i, ∃ S : Finset (BaseRing g), (∀ G ∈ S, G ∈ formSpan g M d) ∧
      ∀ Γ : ThetaSymmetry g M, ∃ G ∈ S, Γ.pullback G = (P i).1 := by
    intro i
    obtain ⟨hPR, hPd⟩ := (P i).2
    obtain ⟨S, hSR, hS⟩ := exists_finset_pullback_eq hPR
    refine ⟨S.filter fun G => IsFormOfDegree d G, fun G hG => ?_, fun Γ => ?_⟩
    · obtain ⟨hGS, hGd⟩ := Finset.mem_filter.1 hG
      exact Submodule.subset_span ⟨hSR G hGS, hGd⟩
    · obtain ⟨G, hGS, hGF⟩ := hS Γ
      exact ⟨G, Finset.mem_filter.2 ⟨hGS, isFormOfDegree_of_pullback_eq' (hSR G hGS) Γ hGF hPd⟩, hGF⟩
  choose S hSspan hS using hS
  refine ⟨(Fintype.piFinset S).image fun G => ∑ i, a i • G i, fun G hG => ?_, fun Γ => ?_⟩
  · obtain ⟨G', hG', rfl⟩ := Finset.mem_image.1 hG
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hSspan i _ (Fintype.mem_piFinset.1 hG' i))
  · choose G hGS hGF using fun i => hS i Γ
    refine ⟨∑ i, a i • G i, Finset.mem_image.2 ⟨G, Fintype.mem_piFinset.2 hGS, rfl⟩, ?_⟩
    simp only [map_sum, map_smul, hGF]

theorem nearMax_translate_of_levelGood {g M : ℕ} {c : ℝ} (hL : LevelGood g c M) :
    ∀ (d : ℕ) (F : BaseRing g), F ∈ formSpan g M d → F ≠ 0 →
      ∃ (Γ : ThetaSymmetry g M) (G : BaseRing g) (x₀ : baseOpen g) (S : ℝ),
        G ∈ formSpan g M d ∧ Γ.pullback G = F ∧ x₀.1 none = 1 ∧ SiegelSet c (baseMatrix x₀.1) ∧ G.1 x₀ ≠ 0 ∧
        S / 2 * ‖fun a => (thetaNull M a).1 x₀‖ ^ d ≤ ‖G.1 x₀‖ ∧
        ∀ y : baseOpen g, ‖G.1 y‖ ≤ S * ‖fun a => (thetaNull M a).1 y‖ ^ d := by
  classical
  intro d F hF hF0
  have hred : ReducesTo g M c := hL.reducesTo le_rfl
  have hden : ∀ x : baseOpen g, 0 ≤ ‖fun a => (thetaNull M a).1 x‖ ^ d := fun x => by positivity
  have hratio : ∀ G ∈ formSpan g M d, BddAbove (Set.range fun x : baseOpen g =>
      ‖G.1 x‖ / ‖fun a => (thetaNull M a).1 x‖ ^ d) ∧ ∀ x : baseOpen g,
      ‖G.1 x‖ = ‖G.1 x‖ / ‖fun a => (thetaNull M a).1 x‖ ^ d * ‖fun a => (thetaNull M a).1 x‖ ^ d := by
    intro G hG
    obtain ⟨C, hC⟩ := exists_norm_le_of_mem_formSpan (norm_le_thetaNull_pow_of_levelGood hL d) hG
    refine ⟨⟨max C 0, ?_⟩, fun x => ?_⟩
    · rintro _ ⟨x, rfl⟩
      dsimp only
      rcases (hden x).eq_or_lt with hx | hx
      · rw [← hx, div_zero]
        exact le_max_right _ _
      · exact (div_le_iff₀ hx).2 ((hC x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hx.le))
    · rcases (hden x).eq_or_lt with hx | hx
      · have h1 := hC x
        rw [← hx, mul_zero] at h1
        rw [← hx, mul_zero]
        exact le_antisymm h1 (norm_nonneg _)
      · rw [div_mul_cancel₀ _ hx.ne']
  let s : BaseRing g → ℝ := fun G => ⨆ x : baseOpen g, ‖G.1 x‖ / ‖fun a => (thetaNull M a).1 x‖ ^ d
  have hs : ∀ G ∈ formSpan g M d, ∀ x : baseOpen g,
      ‖G.1 x‖ ≤ s G * ‖fun a => (thetaNull M a).1 x‖ ^ d :=
    fun G hG x => ((hratio G hG).2 x).trans_le
      (mul_le_mul_of_nonneg_right (le_ciSup (hratio G hG).1 x) (hden x))
  obtain ⟨T, hWordSpanOfDegree, hT⟩ := exists_finset_pullback_eq_of_mem_formSpan hF
  set T' := T.filter fun G => ∃ Γ : ThetaSymmetry g M, Γ.pullback G = F with hT'
  have hmem : ∀ (Γ : ThetaSymmetry g M) (G : BaseRing g), G ∈ T → Γ.pullback G = F → G ∈ T' :=
    fun Γ G hG hGF => Finset.mem_filter.2 ⟨hG, Γ, hGF⟩
  obtain ⟨t, ht⟩ := nonempty_setOf_siegel (g := g)
  let x₁ : baseOpen g := ⟨fun o => o.elim 0 t, ht⟩
  have : Nonempty (baseOpen g) := ⟨x₁⟩
  obtain ⟨Γ₀, -⟩ := hred (baseMatrix x₁.1) x₁.2
  obtain ⟨G₀, hG₀T, hG₀F⟩ := hT Γ₀
  have hne : T'.Nonempty := ⟨G₀, hmem Γ₀ G₀ hG₀T hG₀F⟩
  obtain ⟨G₁, hG₁, hS⟩ := Finset.exists_mem_eq_sup' hne s
  set S := T'.sup' hne s with hSdef
  have hle : ∀ G ∈ T', s G ≤ S := fun G hG => Finset.le_sup' s hG
  obtain ⟨y₀, hy₀⟩ : ∃ y : baseOpen g, G₀.1 y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hF0
    have h0 : G₀ = 0 := Subtype.ext (funext fun y => (hcon y).trans rfl)
    rw [← hG₀F, h0, map_zero]
  have hSpos : 0 < S := by
    have hG₀s := hWordSpanOfDegree G₀ hG₀T
    have hpos : 0 < ‖G₀.1 y₀‖ := norm_pos_iff.2 hy₀
    have hd0 : 0 < ‖fun a => (thetaNull M a).1 y₀‖ ^ d := by
      refine (hden y₀).lt_of_ne fun h0 => hpos.ne' ?_
      rw [(hratio G₀ hG₀s).2 y₀, ← h0, mul_zero]
    calc 0 < ‖G₀.1 y₀‖ / ‖fun a => (thetaNull M a).1 y₀‖ ^ d := div_pos hpos hd0
      _ ≤ s G₀ := le_ciSup (hratio G₀ hG₀s).1 y₀
      _ ≤ S := hle G₀ (hmem Γ₀ G₀ hG₀T hG₀F)
  obtain ⟨y, hy⟩ : ∃ y : baseOpen g, S / 2 < ‖G₁.1 y‖ / ‖fun a => (thetaNull M a).1 y‖ ^ d :=
    exists_lt_of_lt_ciSup (show S / 2 < s G₁ by rw [← hS]; exact half_lt_self hSpos)
  obtain ⟨Γ₁, hΓ₁⟩ := (Finset.mem_filter.1 hG₁).2
  have hG₁s := hWordSpanOfDegree G₁ (Finset.mem_filter.1 hG₁).1
  have hy2 : S / 2 * ‖fun a => (thetaNull M a).1 y‖ ^ d ≤ ‖G₁.1 y‖ :=
    (mul_le_mul_of_nonneg_right hy.le (hden y)).trans_eq ((hratio G₁ hG₁s).2 y).symm
  have hy1 : G₁.1 y ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_div] at hy
    linarith
  obtain ⟨Γ', hΓ'⟩ := hred (baseMatrix y.1) y.2
  obtain ⟨G, hGT, hGF⟩ := hT (Γ'.compose Γ₁)
  have hGG₁ : Γ'.pullback G = G₁ :=
    Γ₁.pullback_injective (by rw [← ThetaSymmetry.comp_pullback, hGF, hΓ₁])
  have hGs := hWordSpanOfDegree G hGT
  obtain ⟨f, hf⟩ := isFormOfDegree_of_mem_formSpan hGs
  let y' : baseOpen g := ⟨Γ'.map y.1, Γ'.mapsTo y.2⟩
  have hyτ : baseMatrix y'.1 = Γ'.act (baseMatrix y.1) := Γ'.baseMatrix_map y
  obtain ⟨x₀, hx₀τ, hx₀1⟩ := exists_baseOpen (τ := baseMatrix y'.1) y'.2 1
  have hGy : G.1 y' = G₁.1 y := by
    rw [← hGG₁]
    rfl
  have hθ : (fun a => (thetaNull M a).1 y') = y'.1 none • fun a => (thetaNull M a).1 x₀ := by
    funext a
    rw [Pi.smul_apply, smul_eq_mul, thetaNull_apply, thetaNull_apply, hx₀τ, hx₀1, one_mul]
  have hGy' : G.1 y' = y'.1 none ^ d * G.1 x₀ := by
    rw [hf y', hf x₀, hx₀τ, hx₀1, one_pow, one_mul]
  have hGx : y'.1 none ^ d * G.1 x₀ ≠ 0 := hGy' ▸ hGy ▸ hy1
  have hκ : 0 < ‖y'.1 none‖ ^ d := by
    rw [← norm_pow]
    exact norm_pos_iff.2 (left_ne_zero_of_mul hGx)
  have h1 : S / 2 * ‖fun a => (thetaNull M a).1 y'‖ ^ d ≤ ‖G.1 y'‖ := by
    rw [hGy, show ‖fun a => (thetaNull M a).1 y'‖ = ‖fun a => (thetaNull M a).1 y‖ from
      Γ'.norm_thetaNull_map y]
    exact hy2
  refine ⟨Γ'.compose Γ₁, G, x₀, S, hGs, hGF, hx₀1, ?_, right_ne_zero_of_mul hGx, ?_, fun z => ?_⟩
  · rw [hx₀τ, hyτ]
    exact hΓ'
  · refine le_of_mul_le_mul_left ?_ hκ
    calc ‖y'.1 none‖ ^ d * (S / 2 * ‖fun a => (thetaNull M a).1 x₀‖ ^ d)
        = S / 2 * ‖fun a => (thetaNull M a).1 y'‖ ^ d := by
          rw [hθ, norm_smul, mul_pow]
          ring
      _ ≤ ‖G.1 y'‖ := h1
      _ = ‖y'.1 none‖ ^ d * ‖G.1 x₀‖ := by rw [hGy', norm_mul, norm_pow]
  · exact (hs G hGs z).trans (mul_le_mul_of_nonneg_right (hle G (hmem _ G hGT hGF)) (hden z))

theorem exists_nearMax_translate (h : ExactReduction) (g : ℕ) : ∃ (c : ℝ) (M₀ : ℕ), 0 < c ∧
    ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M → ∀ (d : ℕ) (F : BaseRing g), F ∈ formSpan g M d → F ≠ 0 →
      ∃ (Γ : ThetaSymmetry g M) (G : BaseRing g) (x₀ : baseOpen g) (S : ℝ),
        G ∈ formSpan g M d ∧ Γ.pullback G = F ∧ x₀.1 none = 1 ∧ SiegelSet c (baseMatrix x₀.1) ∧ G.1 x₀ ≠ 0 ∧
        S / 2 * ‖fun a => (thetaNull M a).1 x₀‖ ^ d ≤ ‖G.1 x₀‖ ∧
        ∀ y : baseOpen g, ‖G.1 y‖ ≤ S * ‖fun a => (thetaNull M a).1 y‖ ^ d := by
  obtain ⟨c, M₀, hL⟩ := exists_levelGood h g
  have hc : 0 < c := (hL (4 * (M₀ + 1)) (by omega) (by omega) (dvd_mul_right 4 _)).pos_c
  exact ⟨c, M₀, hc, fun M hMM hM h4 => nearMax_translate_of_levelGood (hL M hMM hM h4)⟩

end AbcNumberFields.ThetaHeights
