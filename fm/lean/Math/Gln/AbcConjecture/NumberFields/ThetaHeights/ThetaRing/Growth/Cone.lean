module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Growth.Moment
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Growth.Dominant
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Symmetry.Composition
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Symmetry.Orbit
public import Gln.AbcConjecture.NumberFields.ThetaHeights.Level.GoodLevel

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open AbcNumberFields.Preliminaries₃

private theorem isFormOfDegree_of_pullback_eq {M d : ℕ} {G F : BaseRing g} (hG : G ∈ modularRing g M)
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

private theorem exists_norm_le_of_isFormOfDegree {M d : ℕ} {G : BaseRing g} (hG : G ∈ momentAlgebra g M)
    (hd : IsFormOfDegree d G) {c : ℝ} (hc : 0 < c) : ∃ K : ℝ, 0 ≤ K ∧ ∀ y : baseOpen g,
      SiegelSet c (baseMatrix y.1) → ‖G.1 y‖ ≤ K * ‖y.1 none‖ ^ d := by
  obtain ⟨C, D, hC⟩ := exists_norm_le_of_mem_momentAlgebra hG hc
  obtain ⟨f, hf⟩ := hd
  refine ⟨max C 0 * 2 ^ D, by positivity, fun y hy => ?_⟩
  obtain ⟨z, hzτ, hz1⟩ := exists_baseOpen hy.1 1
  have h1 := hC z (hzτ ▸ hy)
  rw [hf z, hz1, hzτ, one_pow, one_mul, norm_one] at h1
  rw [hf y, norm_mul, norm_pow, mul_comm]
  gcongr
  calc ‖f (baseMatrix y.1)‖ ≤ C * (1 + 1) ^ D := h1
    _ ≤ max C 0 * 2 ^ D := by
      norm_num

theorem norm_le_thetaNull_pow_of_levelGood {g M : ℕ} {c : ℝ} (hL : LevelGood g c M) :
    ∀ (d : ℕ) (F : BaseRing g), F ∈ modularRing g M → IsFormOfDegree d F →
      ∃ C : ℝ, ∀ x : baseOpen g, ‖F.1 x‖ ≤ C * ‖fun a => (thetaNull M a).1 x‖ ^ d := by
  have hc := hL.pos_c
  have hM := hL.pos
  have hA := hL.analyticGood
  intro d F hF hFd
  set c₀ : ℝ := 1 / 2 with hc₀def
  have hc₀ : 0 < c₀ := by norm_num [hc₀def]
  obtain ⟨S, hSR, hS⟩ := exists_finset_pullback_eq hF
  have hK : ∀ G ∈ S, ∃ K : ℝ, 0 ≤ K ∧ (IsFormOfDegree d G → ∀ y : baseOpen g,
      SiegelSet c (baseMatrix y.1) → ‖G.1 y‖ ≤ K * ‖y.1 none‖ ^ d) := by
    intro G hG
    by_cases hd : IsFormOfDegree d G
    · obtain ⟨K, hK0, hK⟩ :=
        exists_norm_le_of_isFormOfDegree (modularRing_le_momentAlgebra g M (hSR G hG)) hd hc
      exact ⟨K, hK0, fun _ => hK⟩
    · exact ⟨0, le_rfl, fun h => absurd h hd⟩
  choose K hK0 hK using hK
  have hsum0 : 0 ≤ ∑ G ∈ S.attach, K G.1 G.2 := Finset.sum_nonneg fun G _ => hK0 G.1 G.2
  refine ⟨(∑ G ∈ S.attach, K G.1 G.2) * c₀⁻¹ ^ d, fun x => ?_⟩
  obtain ⟨Γ, hΓ⟩ := hL.reducesTo le_rfl (baseMatrix x.1) x.2
  obtain ⟨G, hGS, hGF⟩ := hS Γ
  have hGd := isFormOfDegree_of_pullback_eq (hSR G hGS) Γ hGF hFd
  let x' : baseOpen g := ⟨Γ.map x.1, Γ.mapsTo x.2⟩
  have hx' : baseMatrix x'.1 = Γ.act (baseMatrix x.1) := Γ.baseMatrix_map x
  have hFx : F.1 x = G.1 x' := by
    rw [← hGF]
    rfl
  have hb := hK G hGS hGd x' (hx' ▸ hΓ)
  obtain ⟨a, ha⟩ := exists_le_norm_thetaConstant_of_analyticGood hM hA _ hΓ
  have hn : ‖fun a => (thetaNull M a).1 x'‖ = ‖fun a => (thetaNull M a).1 x‖ := Γ.norm_thetaNull_map x
  have hκ : ‖x'.1 none‖ ≤ c₀⁻¹ * ‖fun a => (thetaNull M a).1 x‖ := by
    have h1 : ‖(thetaNull M a).1 x'‖ ≤ ‖fun a => (thetaNull M a).1 x'‖ :=
      norm_le_pi_norm (fun a => (thetaNull M a).1 x') a
    rw [thetaNull_apply, norm_mul, hx', hn] at h1
    rw [le_inv_mul_iff₀ hc₀]
    calc c₀ * ‖x'.1 none‖ ≤ ‖thetaConstant M (Γ.act (baseMatrix x.1)) a‖ * ‖x'.1 none‖ := by gcongr
      _ ≤ _ := by rw [mul_comm]; exact h1
  have hKG : K G hGS ≤ ∑ G ∈ S.attach, K G.1 G.2 :=
    Finset.single_le_sum (f := fun G : S => K G.1 G.2) (fun G _ => hK0 G.1 G.2) (Finset.mem_attach S ⟨G, hGS⟩)
  rw [hFx]
  calc ‖G.1 x'‖ ≤ K G hGS * ‖x'.1 none‖ ^ d := hb
    _ ≤ (∑ G ∈ S.attach, K G.1 G.2) * (c₀⁻¹ * ‖fun a => (thetaNull M a).1 x‖) ^ d := by gcongr
    _ = _ := by rw [mul_pow, mul_assoc]

theorem exists_norm_le_thetaNull_pow (h : ExactReduction) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    ∀ (d : ℕ) (F : BaseRing g), F ∈ modularRing g M → IsFormOfDegree d F →
      ∃ C : ℝ, ∀ x : baseOpen g, ‖F.1 x‖ ≤ C * ‖fun a => (thetaNull M a).1 x‖ ^ d := by
  obtain ⟨c, M₀, hM₀⟩ := exists_levelGood h g
  exact ⟨M₀, fun M hMM hM h4 => norm_le_thetaNull_pow_of_levelGood (hM₀ M hMM hM h4)⟩

end AbcNumberFields.ThetaHeights
