import Gln.ArtinConjecture.GaloisFields.LFunctions.GodementJacquetTestFunction.Box
set_option autoImplicit false
open MeasureTheory Matrix LocalCorrespondence ArtinGalois.AutZ ArtinGalois.SchwartzMatrixEquivariantMap ArtinGalois.Z
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GodementJacquetBox

theorem core_of (hA : BoxDecomposition) (hV : WhittakerDiagonalVanishing) (hX : BoxVolumeDecomposition) (hS : BoxIndicatorSchwartz) : Core := by
  intro x n σ μ D h2 hμ Λ a hΛ ha
  obtain ⟨m0, hm0⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL (v := x.v) (ι := Fin n) (U := {g | σ.π g a = a})
    ((σ.smooth a).mem_nhds (by simp))
  set m := max m0 1 with hmdef
  have hm1 : 1 ≤ m := le_max_right _ _
  have hJ : ∀ g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) m, σ.π g a = a := fun g hg => hm0 g (SymplecticTransfer.principalCongruenceSubgroupGL_anti (le_max_left _ _) hg)
  obtain ⟨c, hc1, hc2⟩ := SymplecticTransfer.exists_conductor D.ψ D.cont D.ne
  set r := ‖(D.ϖ : x.K)‖ with hrdef
  have hr : r = (SymplecticTransfer.qv x.v)⁻¹ := norm_ϖ D
  have hq : 1 < SymplecticTransfer.qv x.v := SymplecticTransfer.one_lt_residueCard₇ x.v
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r ≠ 1 := by rw [hr]; exact (inv_lt_one_of_one_lt₀ hq).ne
  set d : ℤ := -c with hd
  have hpow : ∀ e : ℤ, r ^ e = SymplecticTransfer.qv x.v ^ (-e) := fun e => by rw [hr, _root_.inv_zpow']
  have htriv : ∀ y : x.K, ‖y‖ ≤ r ^ d → D.ψ y = 1 := fun y hy => hc1 y (by rwa [hpow, hd, neg_neg] at hy)
  have hnt : ∃ y : x.K, ‖y‖ ≤ r ^ (d - 1) ∧ D.ψ y ≠ 1 := by
    obtain ⟨y, hy, hy'⟩ := hc2
    exact ⟨y, by rw [hpow, hd]; convert hy using 2; ring, hy'⟩
  set A : ℤ := d - m with hAdef
  obtain ⟨hXm, hXf, hXpos, hXk⟩ := hX x n D μ m d h2 hm1 hμ
  have hdis : Pairwise (Function.onFun Disjoint (BoxDeterminantShell (x := x) n r A d m)) := by
    intro k k' hkk'
    refine Set.disjoint_left.2 fun g hg hg' => hkk' ?_
    exact zpow_right_injective₀ hr0 hr1 (hg.2.symm.trans hg'.2)
  have hw0 : ∀ k : ℤ, k < A → Λ (σ.π (dgG n (D.ϖ ^ k)) a) = 0 := hV x n σ D Λ a m d h2 hm1 hΛ hJ hnt
  have halg := hA x n σ D Λ a m d h2 hm1 hΛ ha hJ htriv
  refine ⟨SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) (m + m + d.natAbs), fun M => if M ∈ Box n r A d m then (1 : ℂ) else 0,
    (μ.real (BoxDeterminantShell (x := x) n r A d m A) * r ^ (A * ((n : ℤ) - 1)) : ℝ), ?_, SymplecticTransfer.principalCongruenceSubgroupGL_open _, SymplecticTransfer.principalCongruenceSubgroupGL_compact _,
    hS x n D A d m, ?_, fun s => ?_⟩
  · exact_mod_cast (mul_pos hXpos (zpow_pos hr0 _)).ne'
  · intro g hg j hj
    have hgB : g.val ∈ Box n r A d m := by by_contra h; exact hg (if_neg h)
    obtain ⟨⟨k, hk⟩, hw, hst⟩ := halg g hgB
    obtain ⟨hjB, hjd⟩ := hst j hj
    rw [hw k hk, (halg (j * g) hjB).2.1 k (hjd.trans hk)]
  · unfold godementJacquetZeta₂ Ser
    rw [sum_int μ (BoxDeterminantShell (x := x) n r A d m) hdis hXm hXf _
      (fun k => Λ (σ.π (dgG n (D.ϖ ^ k)) a) * ((r ^ k : ℝ) : ℂ) ^ (s + ((n : ℂ) - 1) / 2))
      (fun k g hg => ?_) (fun g hg => ?_), ← tsum_mul_left]
    · refine tsum_congr fun k => ?_
      by_cases hk : A ≤ k
      · rw [hXk k, if_pos hk]
        have hy0 : ((r ^ k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (zpow_pos hr0 k).ne'
        have hn1 : ((n : ℂ) - 1) = ((n - 1 : ℕ) : ℂ) := by push_cast [Nat.cast_sub (by omega : 1 ≤ n)]; ring
        have hsplit : ((r ^ k : ℝ) : ℂ) ^ (s + ((n : ℂ) - 1) / 2) =
            ((r ^ k : ℝ) : ℂ) ^ (s - ((n : ℂ) - 1) / 2) * ((r ^ (k * ((n : ℤ) - 1)) : ℝ) : ℂ) := by
          rw [show s + ((n : ℂ) - 1) / 2 = (s - ((n : ℂ) - 1) / 2) + ((n - 1 : ℕ) : ℂ) by rw [← hn1]; ring,
            Complex.cpow_add _ _ hy0, Complex.cpow_natCast]
          congr 1
          rw [← Complex.ofReal_pow, ← zpow_natCast, ← _root_.zpow_mul]
          congr 2
          push_cast [Nat.cast_sub (by omega : 1 ≤ n)]; ring
        rw [hsplit]
        have hcomb : r ^ (-((k - A) * ((n : ℤ) - 1))) * r ^ (k * ((n : ℤ) - 1)) = r ^ (A * ((n : ℤ) - 1)) := by
          rw [← zpow_add₀ hr0.ne']; congr 1; ring
        have := congrArg (fun t : ℝ => (t : ℂ)) hcomb
        push_cast at this ⊢
        linear_combination (μ.real (BoxDeterminantShell (x := x) n r A d m A) : ℂ) * (Λ (σ.π (dgG n (D.ϖ ^ k)) a)) *
          ((r : ℂ) ^ k) ^ (s - ((n : ℂ) - 1) / 2) * this
      · rw [hXk k, if_neg hk]; simp [hw0 k (by omega)]
    · obtain ⟨hgB, hgd⟩ := hg
      beta_reduce
      rw [if_pos hgB, (halg g hgB).2.1 k hgd, hgd, one_mul]
    · by_cases hgB : g.val ∈ Box n r A d m
      · obtain ⟨k, hk⟩ := (halg g hgB).1
        exact absurd ⟨hgB, hk⟩ (hg k)
      · beta_reduce
        rw [if_neg hgB, zero_mul, zero_mul]

theorem jpssInGodementJacquetSpan_of_box (hA : BoxDecomposition) (hV : WhittakerDiagonalVanishing) (hX : BoxVolumeDecomposition) (hS : BoxIndicatorSchwartz) : ArtinGalois.Z.JPSSInGodementJacquetSpan :=
  jpssInGodementJacquetSpan_of_core (core_of hA hV hX hS)

end ArtinGaloisProofs.GodementJacquetBox
