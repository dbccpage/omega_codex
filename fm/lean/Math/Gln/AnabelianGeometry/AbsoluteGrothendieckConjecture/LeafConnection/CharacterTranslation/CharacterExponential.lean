import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CharacterTranslation.GaussNorms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.Translation.NormPreservation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.SmallCharacters.Logarithm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.SmallCharacters.PowersNearOne

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.Tr
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.ComponentTranslation AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.SmallCharacters Finset
noncomputable section
variable {p : ℕ} [Fact p.Prime] {g m : ℕ} {G : GaussField₂ p g} (B : LatticeWithFormBasis G m)

theorem tr_lam_le (a : Fin B.h → ℤ_[p]) (k : Fin g) : ‖separatedCoordinates B a (Sum.inl k)‖ ≤ ‖B.β 0 a‖ := by
  classical
  have hinj : Function.Injective fun k : Fin g => (Pi.single k 1 : Fin g → ℕ) := by
    intro k k' h
    by_contra hne
    have := congrFun h k
    simp [Pi.single_apply, hne] at this
  have hA : ∀ k : Fin g, ∑ k', (((Pi.single k 1 : Fin g → ℕ) k' : ℕ) : G.CC) * separatedCoordinates B a (Sum.inl k') =
      separatedCoordinates B a (Sum.inl k) := fun k => by simp [Pi.single_apply]
  have h := tr_gen G ∅ (univ.image fun k : Fin g => (Pi.single k 1 : Fin g → ℕ))
    (fun J _ J' _ h => funext fun k => h k (by simp))
    (fun J => ∑ k', ((J k' : ℕ) : G.CC) * separatedCoordinates B a (Sum.inl k'))
    (fun J _ => sum_mem fun k' _ => mul_mem (natCast_mem _ _)
      (show G.io _ ∈ tr_C1 G ∅ from Subring.subset_closure (Or.inl ⟨_, rfl⟩)))
    (mem_image_of_mem _ (mem_univ k))
  rw [sum_image fun x _ y _ h => hinj h] at h
  simp only [hA] at h
  refine h.trans (le_of_eq ?_)
  rw [beta_zero_eq_sum_separatedCoordinates]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  congr 1
  simp [Pi.single_apply, pow_ite]

theorem tr_small {R : Fin (m + 1) → ℝ} (hR : ∀ i, 0 < R i) {a : Fin B.h → ℤ_[p]}
    (ha : ∀ i, R i * ‖B.β i a‖ < expConvergenceRadius p) (j : Fin g ⊕ Fin m) : ‖separatedCoordinates B a j‖ * tr_rho R j < expConvergenceRadius p := by
  cases j with
  | inl k =>
    refine lt_of_le_of_lt ?_ (ha 0)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (tr_lam_le B a k) (hR 0).le
  | inr i => rw [mul_comm]; exact ha i.succ

theorem tr_alpha : ∃ (α : Fin B.h → Fin g ⊕ Fin m → G.CC) (A : ℝ), 0 < A ∧ (∀ l j, ‖α l j‖ ≤ A) ∧
    ∀ a l, G.io (GaussFieldAbelConverse.zc p (a l)) = ∑ j, α l j * separatedCoordinates B a j := by
  classical
  have h1 : ∀ l : Fin B.h, ∃ x : Fin g ⊕ Fin m → ℂ_[p],
      ∑ j, x j • Sum.elim B.c B.b j = (Pi.single l 1 : Fin B.h → ℂ_[p]) := fun l => by
    rw [← Submodule.mem_span_range_iff_exists_fun, Set.Sum.elim_range, B.span]
    trivial
  choose x hx using h1
  refine ⟨fun l j => G.io (x l j), 1 + ∑ l, ∑ j, ‖G.io (x l j)‖, by positivity, fun l j => ?_, fun a l => ?_⟩
  · have h1 : ‖G.io (x l j)‖ ≤ ∑ j, ‖G.io (x l j)‖ :=
      single_le_sum (f := fun j => ‖G.io (x l j)‖) (fun _ _ => norm_nonneg _) (mem_univ j)
    have h2 : ∑ j, ‖G.io (x l j)‖ ≤ ∑ l, ∑ j, ‖G.io (x l j)‖ :=
      single_le_sum (f := fun l => ∑ j, ‖G.io (x l j)‖) (fun _ _ => by positivity) (mem_univ l)
    linarith
  · have h2 : ∀ j, separatedCoordinates B a j = G.io (form (Sum.elim B.c B.b j) a) := fun j => by cases j <;> rfl
    simp only [h2, ← map_mul, ← map_sum]
    congr 1
    have h3 : form (Pi.single l 1 : Fin B.h → ℂ_[p]) a = GaussFieldAbelConverse.zc p (a l) := by simp [form, Pi.single_apply]
    rw [← h3, ← hx l]
    simp only [form, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

theorem expConvergenceRadius_le_one₅ : expConvergenceRadius p ≤ 1 := by
  have h := one_lt_prime_cast_real₅ (p := p)
  exact Real.rpow_le_one_of_one_le_of_nonpos h.le (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith))

theorem tr_exp : ∃ A : ℝ, 0 < A ∧ ∀ (k : ℕ) (ρ : Fin g ⊕ Fin m → ℝ), (∀ j, A * (p : ℝ) ^ (k + 2) ≤ ρ j) →
    ∀ y : Fin B.h → ℂ_[p], (∀ l, ‖y l - 1‖ ≤ (p : ℝ) ^ (-(1 : ℝ) / (p : ℝ) ^ k)) →
    ∃ D : Fin g ⊕ Fin m → G.CC, (∀ j, ‖D j‖ ≤ ρ j) ∧ ∀ n : Fin B.h → ℤ,
      (∀ j, ‖separatedCoordinates B (fun l => (n l : ℤ_[p])) j‖ * ρ j < expConvergenceRadius p) →
      G.io (∏ l, y l ^ n l) = ∏ j, normedFieldExpSeries (separatedCoordinates B (fun l => (n l : ℤ_[p])) j * D j) := by
  obtain ⟨α, A, hA, hα, hpair⟩ := tr_alpha B
  refine ⟨A, hA, fun k ρ hρ y hy => ?_⟩
  have hp1 := one_lt_prime_cast_real₅ (p := p)
  have hp0 : (0 : ℝ) < p := by linarith
  have hP : (0 : ℝ) < (p : ℝ) ^ (k + 2) := by positivity
  have hr1 : invPrimeCubeRadius p ≤ 1 := invPrimeCubeRadius_le_q.trans inv_prime_cast_real_lt_one.le
  have hL : ∀ l, ∃ L : G.CC, ‖L‖ ≤ invPrimeCubeRadius p ∧ normedFieldExpSeries L = G.io (y l) ^ p ^ (k + 2) := fun l => by
    have h1 : ‖G.io (y l) ^ p ^ (k + 2) - 1‖ ≤ invPrimeCubeRadius p :=
      pow_pk2 G.norm_p k (by rw [← map_one G.io, ← map_sub, G.io_norm]; exact hy l)
    obtain ⟨L, -, h2, h3⟩ := exp_surj G.norm_p ⊤ (by simp) (Subfield.mem_top _) h1
    exact ⟨L, h2.trans h1, h3⟩
  choose L hL1 hL2 using hL
  have hnp : ‖(p : G.CC) ^ (k + 2)‖ = ((p : ℝ) ^ (k + 2))⁻¹ := by rw [norm_pow, G.norm_p, inv_pow]
  have hpne : (p : G.CC) ^ (k + 2) ≠ 0 := by
    intro h; rw [h, norm_zero] at hnp; exact (inv_pos.2 hP).ne hnp
  have hD : ∀ j, ‖∑ l, α l j * (L l / (p : G.CC) ^ (k + 2))‖ ≤ ρ j := fun j => by
    refine le_trans (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun l _ => ?_) (hρ j)
    rw [norm_mul, norm_div, hnp, div_inv_eq_mul]
    exact mul_le_mul (hα l j) (mul_le_of_le_one_left hP.le ((hL1 l).trans hr1)) (by positivity) hA.le
  refine ⟨fun j => ∑ l, α l j * (L l / (p : G.CC) ^ (k + 2)), hD, fun n hn => ?_⟩
  have hdvd : ∀ l, ((p : ℤ) ^ (k + 2)) ∣ n l := fun l => by
    rw [← PadicInt.norm_int_le_pow_iff_dvd]
    have h1 : ‖G.io (GaussFieldAbelConverse.zc p (n l : ℤ_[p]))‖ = ‖(n l : ℤ_[p])‖ := by
      rw [G.io_norm]
      exact norm_algebraMap' ℂ_[p] ((n l : ℤ_[p]) : ℚ_[p])
    rw [← h1, hpair (fun l => (n l : ℤ_[p])) l, zpow_neg, zpow_natCast]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
    rw [norm_mul, ← one_div, le_div_iff₀ hP]
    have h2 := (hn j).le.trans expConvergenceRadius_le_one₅
    have h3 := mul_le_mul_of_nonneg_left (hρ j) (norm_nonneg (separatedCoordinates B (fun l => (n l : ℤ_[p])) j))
    have h4 := mul_le_mul_of_nonneg_right (hα l j)
      (mul_nonneg (norm_nonneg (separatedCoordinates B (fun l => (n l : ℤ_[p])) j)) hP.le)
    nlinarith
  choose n' hn' using hdvd
  rw [← normedFieldExpSeries_sum G.norm_p univ _ fun j _ => lt_of_le_of_lt
    (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hD j) (norm_nonneg _)) (hn j)]
  have h5 : ∑ j, separatedCoordinates B (fun l => (n l : ℤ_[p])) j * ∑ l, α l j * (L l / (p : G.CC) ^ (k + 2)) =
      ∑ l, (n' l : G.CC) * L l := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    have h6 := hpair (fun l => (n l : ℤ_[p])) l
    simp only [map_intCast] at h6
    have h7 : (n l : G.CC) = (p : G.CC) ^ (k + 2) * n' l := by rw [hn' l]; push_cast; rfl
    calc _ = (∑ j, α l j * separatedCoordinates B (fun l => (n l : ℤ_[p])) j) * (L l / (p : G.CC) ^ (k + 2)) := by
          rw [sum_mul]; exact sum_congr rfl fun j _ => by ring
      _ = _ := by rw [← h6, h7]; field_simp
  rw [h5, normedFieldExpSeries_sum₂ G.norm_p univ _ fun l _ => ?_, map_prod]
  · refine prod_congr rfl fun l _ => ?_
    rw [normedFieldExpSeries_intCast_mul G.norm_p (hL1 l), hL2, map_zpow₀, hn' l, zpow_mul, ← zpow_natCast]
    push_cast; rfl
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)).trans (hL1 l)

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.Tr
