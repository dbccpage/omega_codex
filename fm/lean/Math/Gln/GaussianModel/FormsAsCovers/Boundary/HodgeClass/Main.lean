import Gln.GaussianModel.FormsAsCovers.Boundary.HodgeClass.SliceImage
import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.CutPolynomialGrowth

noncomputable section
namespace FormsAsCovers.Boundary.Hodge
open CategoryTheory Limits Real RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large RamanujanBound.Lines Grand.GradedComplexes FormsAsCovers.Bound.Layers FormsAsCovers.Tests FormsAsCovers.Tests.Mods Finset
open RamanujanBound.Descent (toCone tri_cone)
open scoped ENNReal

theorem sum_quarter (f : ℤ → ℝ≥0∞) (s : Finset ℤ) (c : ℤ) : ∑ k ∈ s, f (k / 4 + c) ≤ 4 * ∑' j, f j := by
  refine (ENNReal.sum_le_tsum s).trans (((Int.divModEquiv 4).tsum_eq fun p => f (p.1 + c)).trans ?_).le
  simpa [ENNReal.tsum_prod', ENNReal.tsum_mul_left] using congrArg (4 * ·) ((Equiv.addRight c).tsum_eq f)

section
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {d y : Form 𝒜}

theorem hrank_le_of_dvd (h : d ∣ y) (E : 𝔸.Large R) (a j) : hrank (E.times y.cen y.g) a j ≤ E.hl (a + d.g) j := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨e, h⟩ := exists_times_mul d z E
  rw [h]; exact (hrank_comp_le_left ..).trans ((hrank_comp_le_left ..).trans ((hrank_le_tgt ..).trans_eq (by simp)))

abbrev mulBy (y : Form 𝒜) (M : 𝔸.Mod R) : M ⟶ (tw y.g).obj M := ObjectProperty.homMk (M.obj.times y.cen y.g)

end

theorem exists_bound (r n₀ : ℕ) [NeZero r] : ∃ (K L : ℕ) (C : ℝ), ∀ {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B]
    [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Module ℝ G] {𝔸 : Axes 𝒜 r} (A : Ample 𝔸) {R : Type} [Ring R] [Algebra ℚ R] [BigLength R]
    {d y : Form 𝒜} {t : 𝔸.Mod R → ℝ} {N Δ : ℝ}, RegularFrom 𝔸 n₀ → d ^ L ∣ y → 𝔸.h - (2 * K) • y.g ∈ A.nef → TriAdditive t → 0 ≤ N → 0 ≤ Δ →
    (∀ M, |t M| ≤ N * ‖M‖) → (∀ M, Kills (y ^ (2 * K)) (𝟙 M.obj) → |t M| ≤ Δ * ‖M‖) →
    ∀ M, |t M| ≤ C * (Δ * ‖M‖ + (N + Δ) * ∑ k ∈ range K, ∑ n ∈ range (L + 1), row M (n • (𝔸.h + d.g) + k • y.g)) := by
  obtain ⟨v, ex⟩ := Grand.GradedComplexes.exists_standard r n₀
  obtain ⟨s, eps, zero, big⟩ : ∃ s : Scale r, s.ε = 1 / 10 ∧ s.b₀ = 0 ∧ s.v = v + 1 := ⟨⟨1 / 10, by simp, le_rfl, 0, v + 1⟩, rfl, rfl, rfl⟩
  obtain ⟨K, C, ghost⟩ := exists_ghost s zero
  let c := #(box r 0) * (exists_hrank_up_le r).choose
  have := s.one_le_C
  refine ⟨K, s.b₁.toNat, s.C * (s.C + 6 * (C * c * 4 : ℕ)), ?_⟩
  intro G B S _ _ _ _ _ 𝒜 _ _ 𝔸 A R _ _ _ d y t N Δ reg dvd nef add p q le small M
  obtain ⟨σ, st⟩ := ex s (by omega) _ reg R
  have mild : IsMild σ := by
    have := (st.turns_twist (n := -1) (by simp [big])).below.mono (show s.ε ≤ π / 8 by linarith [two_le_pi])
    rwa [neg_one_zsmul] at this
  have half : 𝔸.h - (y ^ K).g ∈ A.nef := by
    convert A.nef.smul_mem (r := 2⁻¹) (by simp) (add_mem nef A.mem) using 1
    rw [show (y ^ K).g = K • y.g by simp]; module
  obtain ⟨J, main⟩ := abs_le_ranks (τ := s.lines R) (U := FinPart.map (𝔸.U R)) ((show s.ε / 8 = 1 / 80 by linarith) ▸ st.turns_U) (A.lowers mild half) (y := mulBy (y ^ K))
    (fun _ => ObjectProperty.hom_ext _ (comp_times _)) st.mass_le_U add (N := N * s.C) (Δ := Δ * s.C) (by positivity) (by positivity)
    (fun X => by grw [le, st.norm_le, mul_assoc]) (fun X => ⟨res (y ^ K) X, ObjectProperty.homMk (toCone _), FinPart.isTri_iff.2 (tri_cone _), fun φ => by
      have k : Kills (y ^ (2 * K)) (𝟙 (res (y ^ K) X).obj) := by rw [two_mul, pow_add]; exact Mods.kills_cone ..
      grw [small _ (kills_sub (σ.isTri φ _) (σ.below_lo ..) (A.lowers mild (by simpa using nef) (σ.above_hi φ _))
        (by rw [Kills, kills_id.1 k, comp_zero])), st.norm_le, mul_assoc]⟩) M
  have each (j : ℤ) := ghost (fun k => (FinPart.map (𝔸.U R)).map (mulBy (y ^ k) M))
    (fun k j => c * ∑ n ∈ range (s.b₁.toNat + 1), M.obj.hl (n • (𝔸.h + d.g) + k • y.g) j) (fun k => by
      obtain ⟨e, h⟩ := exists_times_mul (y ^ k) y M.obj
      rw [pow_succ]
      refine ⟨(FinPart.map (𝔸.U R)).map (ObjectProperty.homMk ((𝔸.twist R _).map (M.obj.times y.cen y.g) ≫ e.hom)), ?_, fun j => ?_⟩
      · rw [← Functor.map_comp]; exact congrArg _ (ObjectProperty.hom_ext _ (h.trans (Category.assoc ..)).symm)
      rw [Nat.cast_mul, mul_assoc, ← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun a m => (hrank_U_le s _ (.inl zero.symm) m j).trans (mul_le_mul_right ?_ _)
      rw [Int.Icc_eq_finset_map, sum_map]
      refine (sum_le_sum fun n m => ?_).trans (sum_le_sum_of_subset (range_mono (by omega)))
      refine ((hrank_comp_le_left ..).trans_eq (hrank_twist ..)).trans
        ((hrank_le_of_dvd ((pow_dvd_pow d (show n ≤ _ by simp at m; omega)).trans dvd) ..).trans_eq ?_)
      simp [zero, add_right_comm]) (j * (π / 4) - 3 * π / 8) (j / 4) <| by
      have a : (4 * (j / 4 : ℤ) : ℝ) ≤ j := mod_cast (by omega)
      have b : (j : ℝ) ≤ 4 * (j / 4 : ℤ) + 3 := mod_cast (by omega)
      rw [abs_le]; constructor <;> nlinarith [pi_pos]
  have z : 0 ≤ ∑ k ∈ range K, ∑ n ∈ range (s.b₁.toNat + 1), row M (n • (𝔸.h + d.g) + k • y.g) := sum_nonneg fun _ _ => sum_nonneg fun _ _ => row_nonneg
  have sum : ∑ j ∈ J, rankAt (s.lines R) (j * (π / 4) - 3 * π / 8) ((FinPart.map (𝔸.U R)).map (mulBy (y ^ K) M)) ≤
      (C * c * 4 : ℕ) * ∑ k ∈ range K, ∑ n ∈ range (s.b₁.toNat + 1), row M (n • (𝔸.h + d.g) + k • y.g) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_sum_of_nonneg fun _ _ => rankAt_nonneg .., ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun _ _ => sum_nonneg fun _ _ => row_nonneg]
    refine (sum_le_sum fun j _ => each j).trans ?_
    simp only [← mul_sum, Nat.cast_mul (C * c), Nat.cast_mul C, Nat.cast_mul c, mul_assoc]
    rw [sum_comm, mul_sum _ _ ((4 : ℕ) : ℝ≥0∞)]
    gcongr _ * (_ * ∑ _ ∈ _, ?_) with k
    rw [sum_comm, ENNReal.ofReal_sum_of_nonneg fun _ _ => row_nonneg, mul_sum]
    refine sum_le_sum fun n _ => le_trans (le_of_eq (sum_congr rfl fun j _ => congrArg _ (by ring))) ((sum_quarter _ J (K - k - 2)).trans ?_)
    exact mul_le_mul_right (tsum_le_finiteSupportSum.trans (ENNReal.ofReal_toReal (esum_cohomologyLength_lt_top M.2 _).ne).ge) _
  have := FinPart.norm_nonneg M
  grw [main, sum, st.mass_le]
  generalize ∑ k ∈ range K, ∑ n ∈ range (s.b₁.toNat + 1), row M (n • (𝔸.h + d.g) + k • y.g) = x at z
  linarith [show 0 ≤ s.C * s.C * ((N + Δ) * x) by positivity, show 0 ≤ s.C * (6 * (C * c * 4 : ℕ)) * (Δ * ‖M‖) by positivity]

end FormsAsCovers.Boundary.Hodge
