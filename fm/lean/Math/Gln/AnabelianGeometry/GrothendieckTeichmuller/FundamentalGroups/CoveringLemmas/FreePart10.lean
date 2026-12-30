import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.FreePart11

namespace PadicSections.GrothendieckTeichmullerTheory.T
open Filter Topology Set

private theorem sq_norm' (w z : ℂ) : ‖w - z‖ ^ 2 = (w.re - z.re) ^ 2 + (w.im - z.im) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring

private theorem small (hFrC : FrC) (hHol : Hol) {I : Type} [Finite I] (a : PlaneConfiguration I) (i : I) (ε : ℝ)
    (hε : 0 < ε) (h1 : ∀ k, k ≠ i → ε < ‖a.1 k - a.1 i‖)
    (h2 : ∀ k, (a.1 k).re ≠ (a.1 i).re → ε < |(a.1 k).re - (a.1 i).re|) (u : PuncturedLine a)
    (hu : u.1 = a.1 i + ε) (γ : Path u u) (hγ : Circ (a.1 i) γ) :
    IsConj (FreeGroup.of i) (fw a (discretePathClass γ)) := by
  obtain ⟨v, p, q, hv, e, hp, hq⟩ := exists_upper_lower_semicircle_paths a _ ε u hu γ hγ
  rw [abs_of_pos hε] at hp hq
  have far : ∀ w : ℂ, ‖w - a.1 i‖ = ε → w.re ≠ (a.1 i).re → ∀ k, (a.1 k).re ≠ w.re := by
    intro w hw hn k hk
    have := h2 k (hk ▸ hn)
    have b := Complex.abs_re_le_norm (w - a.1 i)
    rw [Complex.sub_re, hw, ← hk] at b
    linarith
  have vert : ∀ w : ℂ, w.re = (a.1 i).re → ‖w - a.1 i‖ = |w.im - (a.1 i).im| := fun w hw => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), sq_norm', sq_abs, hw]; ring
  have P := freeWord_path_eq_of_halfPlane hFrC hHol a p (a.1 i).re (xp a (a.1 i + ε * Complex.I)) (fun s hs => by
    obtain ⟨n, σ, s0, hσ⟩ := hp s
    rw [vert _ hs, abs_of_nonneg (by nlinarith)] at n
    congr 1
    apply Complex.ext <;> simp [hs]; linarith) fun s => far _ (hp s).1
  have Q := freeWord_path_eq_of_halfPlane hFrC hHol a q (a.1 i).re (xp a (a.1 i - ε * Complex.I)) (fun s hs => by
    obtain ⟨n, σ, s0, hσ⟩ := hq s
    rw [vert _ hs, abs_of_nonpos (by nlinarith)] at n
    congr 1
    apply Complex.ext <;> simp [hs]; linarith) fun s => far _ (hq s).1
  have u1 : ¬ u.1.re < (a.1 i).re := by rw [hu]; simp [hε.le]
  have v1 : v.1.re < (a.1 i).re := by rw [hv]; simp [hε]
  rw [if_pos v1, if_neg u1] at P Q
  have : fw a (discretePathClass γ) = (xp a (a.1 i - ε * Complex.I))⁻¹ * xp a (a.1 i + ε * Complex.I) := by
    rw [e, map_mul, P, Q]; group
  rw [this]
  refine isConj_prefixWord_inv_mul a _ _ i (fun k hk => ?_) (by simp [lex_lt_lex_iff, hε.le]) (by simp [lex_lt_lex_iff, hε])
  simp only [lex_lt_lex_iff, Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
  refine or_congr Iff.rfl (and_congr_right fun h => ?_)
  have := h1 k hk
  rw [vert _ h, lt_abs] at this
  constructor <;> intro _ <;> rcases this with _ | _ <;> linarith

theorem freeness_second_lemma_of_first (hFrU : FrU) (homotopy_holds : HomotopyStatement) (hFrC : FrC) (hHol : Hol) :
    FrV := by
  intro I _ a z u γ hγ
  refine ⟨fun i hi => ?_, fun h => ?_, fun ha hz hu => ?_⟩
  · have d := (hi i).2 rfl
    have lt : ∀ c : ℝ, 0 < c → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < c := fun c hc =>
      nhdsWithin_le_nhds (gt_mem_nhds hc)
    have E : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < ‖u.1 - z‖ - ‖a.1 i - z‖ ∧
        (∀ k, k ≠ i → ε < ‖a.1 k - a.1 i‖) ∧
        ∀ k, (a.1 k).re ≠ (a.1 i).re → ε < |(a.1 k).re - (a.1 i).re| := by
      refine Eventually.and self_mem_nhdsWithin ((lt _ (sub_pos.2 d)).and (Eventually.and
        (eventually_all.2 fun k => eventually_all.2 fun hk => lt _ ?_)
        (eventually_all.2 fun k => eventually_all.2 fun hk => lt _ ?_)))
      · exact norm_pos_iff.2 (sub_ne_zero.2 (a.2.ne hk))
      · exact abs_pos.2 (sub_ne_zero.2 hk)
    obtain ⟨ε, e0, e1, e2, e3⟩ := E.exists
    obtain ⟨v, δ, hv, hδ, c⟩ := exists_circle_loop_isConj homotopy_holds a z (a.1 i) ε e0.le u γ hγ fun s s0 s1 k => by
      by_cases hk : k = i
      · rw [hk, show a.1 i - (z + s * (a.1 i - z)) = ((1 - s : ℝ) : ℂ) * (a.1 i - z) by
          push_cast; ring, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 s1)]
        have := mul_le_mul_of_nonneg_left d.le (sub_nonneg.2 s1)
        have := mul_pos s0 e0
        apply ne_of_lt; linarith
      · have g := not_lt.1 (mt (hi k).1 hk)
        have t := norm_sub_norm_le (a.1 k - z) (s * (a.1 i - z))
        rw [sub_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg s0.le] at t
        have := mul_lt_mul_of_pos_left e1 s0
        apply ne_of_gt; linarith
    exact (small hFrC hHol a i ε e0 e2 e3 v hv δ hδ).trans ((fw a).map_isConj c).symm
  · obtain ⟨v, δ, hv, hδ, c⟩ := exists_circle_loop_isConj homotopy_holds a z z _ (norm_nonneg (u.1 - z)) u γ hγ
      fun s s0 s1 k => by
        rw [sub_self, mul_zero, add_zero]
        apply ne_of_lt; linarith [h k]
    obtain ⟨w, p, q, hw, e, hp, hq⟩ := exists_upper_lower_semicircle_paths a z _ v hv δ hδ
    rw [abs_norm] at hp hq
    have key : ∀ (y : ℂ) k, ‖y - z‖ = ‖u.1 - z‖ → (a.1 k).re = y.re →
        |(a.1 k).im - z.im| < |y.im - z.im| := fun y k hy hk => by
      have := pow_lt_pow_left₀ (hy ▸ h k) (norm_nonneg _) two_ne_zero
      rw [sq_norm', sq_norm', hk] at this
      rw [← sq_lt_sq]; linarith
    have P := (hFrU I a _ _ p).1 fun s k hk => by
      obtain ⟨n, σ, s0, hσ⟩ := hp s
      have := key _ k n hk
      have m := mul_nonneg s0 (norm_nonneg (u.1 - z))
      rw [abs_of_nonneg (a := (p s).1.im - z.im) (by linarith), abs_lt] at this
      linarith [this.2]
    have Q := (hFrU I a _ _ q).2 fun s k hk => by
      obtain ⟨n, σ, s0, hσ⟩ := hq s
      have := key _ k n hk
      have m := mul_nonneg s0 (norm_nonneg (u.1 - z))
      rw [abs_of_nonpos (a := (q s).1.im - z.im) (by linarith), abs_lt] at this
      linarith [this.1]
    have W : xp a w.1 = 1 := prefixWord_eq_one a _ fun k => by
      have b := (abs_lt.1 ((Complex.abs_re_le_norm (a.1 k - z)).trans_lt (h k))).1
      rw [Complex.sub_re] at b
      rw [lex_lt_lex_iff, hw, Complex.sub_re, Complex.ofReal_re]
      rintro (g | ⟨g, -⟩) <;> linarith
    have : fw a (discretePathClass δ) = xp a (z + ‖u.1 - z‖) := by
      rw [e, map_mul, P, Q, W, hv]; group
    rw [← this]
    exact ((fw a).map_isConj c).symm
  · obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, u.1 = z + ρ :=
      ⟨u.1.re - z.re, by apply Complex.ext <;> simp [hz, hu]⟩
    obtain ⟨w, p, q, hw, e, hp, hq⟩ := exists_upper_lower_semicircle_paths a z ρ u hρ γ hγ
    have n : ‖u.1 - z‖ = |ρ| := by rw [hρ]; simp
    have up : ∀ (y : PuncturedLine a) k, 0 ≤ y.1.im → (a.1 k).re = y.1.re → (a.1 k).im < y.1.im :=
      fun y k g hk => lt_of_le_of_ne ((ha k).le.trans g) fun e => y.2 ⟨k, Complex.ext hk e⟩
    have dn : ∀ (y : PuncturedLine a) k, y.1.im ≤ 0 → (a.1 k).re = y.1.re → y.1.im < (a.1 k).im :=
      fun y k g hk => lt_of_le_of_ne (g.trans (ha k).ge) fun e => y.2 ⟨k, Complex.ext hk e.symm⟩
    rw [n, e, map_mul]
    rcases le_total 0 ρ with r | r
    · rw [(hFrU I a _ _ p).1 fun s k => up _ k (by
          obtain ⟨-, σ, s0, hσ⟩ := hp s
          nlinarith),
        (hFrU I a _ _ q).2 fun s k => dn _ k (by
          obtain ⟨-, σ, s0, hσ⟩ := hq s
          nlinarith), abs_of_nonneg r, hw, hρ, one_mul]
    · rw [(hFrU I a _ _ p).2 fun s k => dn _ k (by
          obtain ⟨-, σ, s0, hσ⟩ := hp s
          nlinarith),
        (hFrU I a _ _ q).1 fun s k => up _ k (by
          obtain ⟨-, σ, s0, hσ⟩ := hq s
          nlinarith), abs_of_nonpos r, hw, hρ, mul_one, Complex.ofReal_neg, sub_neg_eq_add,
        ← sub_eq_add_neg]

end PadicSections.GrothendieckTeichmullerTheory.T
