import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.DistinctConstituents
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.entLocB

theorem q_pos {F : Type} [Field F] [NumberField F] (v : RamanujanSelberg.Pl F) : (0 : ℝ) < ((LocalCorrespondence.lf v).q : ℝ) := by
  exact_mod_cast Nat.pos_of_ne_zero fun h => (LocalCorrespondence.lf v).v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)

section alg
variable {α ι : Type} [Fintype ι] [DecidableEq α] (q : α → ℝ) (hq : ∀ v, 1 ≤ q v)

include hq in
theorem split (S : Finset α) (a : ι → α → ℕ) (n : ι → ℕ) (cD : α → ℤ) :
    ∏ i, ∏ v ∈ S, q v ^ ((a i v : ℤ) + (n i : ℤ) * cD v) =
      (∏ i, ∏ v ∈ S, q v ^ a i v) * ∏ i, ∏ v ∈ S, q v ^ ((n i : ℤ) * cD v) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  have h0 : q v ≠ 0 := (lt_of_lt_of_le one_pos (hq v)).ne'
  rw [zpow_add₀ h0, zpow_natCast]

include hq in
theorem one_le_inner (S : Finset α) (e : α → ℤ) (he : ∀ v, 0 ≤ e v) :
    1 ≤ ∏ v ∈ S, q v ^ e v := by
  calc (1 : ℝ) = ∏ v ∈ S, (1 : ℝ) := by simp
    _ ≤ ∏ v ∈ S, q v ^ e v :=
      Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun v _ => one_le_zpow₀ (hq v) (he v)

include hq in
theorem one_le_two (S : Finset α) (e : ι → α → ℤ) (he : ∀ i v, 0 ≤ e i v) :
    1 ≤ ∏ i, ∏ v ∈ S, q v ^ e i v := by
  calc (1 : ℝ) = ∏ i : ι, (1 : ℝ) := by simp
    _ ≤ ∏ i, ∏ v ∈ S, q v ^ e i v :=
      Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ => one_le_inner q hq S (e i) (he i)

include hq in
theorem sub_le (S T : Finset α) (e : α → ℤ) (he : ∀ v, 0 ≤ e v) (hT : ∀ v, e v ≠ 0 → v ∈ T) :
    ∏ v ∈ S, q v ^ e v ≤ ∏ v ∈ T, q v ^ e v := by
  have h1 : ∏ v ∈ S, q v ^ e v = ∏ v ∈ S ∩ T, q v ^ e v := by
    symm
    refine Finset.prod_subset Finset.inter_subset_left fun v hv hn => ?_
    have : e v = 0 := by
      by_contra h
      exact hn (Finset.mem_inter.2 ⟨hv, hT v h⟩)
    simp [this]
  rw [h1, ← Finset.prod_sdiff (Finset.inter_subset_right : S ∩ T ⊆ T)]
  have h2 : 1 ≤ ∏ v ∈ T \ (S ∩ T), q v ^ e v := one_le_inner q hq _ e he
  have h3 : 0 ≤ ∏ v ∈ S ∩ T, q v ^ e v :=
    Finset.prod_nonneg fun v _ => zpow_nonneg (le_trans zero_le_one (hq v)) _
  nlinarith

include hq in
theorem diff_le (S T : Finset α) (n : ι → ℕ) (cD : α → ℤ) (hc : ∀ v, 0 ≤ cD v)
    (hT : ∀ v, cD v ≠ 0 → v ∈ T) (M₀ : ℕ) (hM : ∑ i, n i ≤ M₀) :
    ∏ i, ∏ v ∈ S, q v ^ ((n i : ℤ) * cD v) ≤ (∏ v ∈ T, q v ^ cD v) ^ M₀ := by
  have hC : 1 ≤ ∏ v ∈ T, q v ^ cD v := one_le_inner q hq T cD hc
  calc ∏ i, ∏ v ∈ S, q v ^ ((n i : ℤ) * cD v) ≤ ∏ i, ∏ v ∈ T, q v ^ ((n i : ℤ) * cD v) := by
        refine Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun v _ =>
          zpow_nonneg (le_trans zero_le_one (hq v)) _) fun i _ => ?_
        refine sub_le q hq S T _ (fun v => mul_nonneg (Int.natCast_nonneg _) (hc v)) fun v h => ?_
        exact hT v fun h' => h (by simp [h'])
    _ = ∏ i, (∏ v ∈ T, q v ^ cD v) ^ n i := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun v _ => ?_
        rw [mul_comm, zpow_mul, zpow_natCast]
    _ = (∏ v ∈ T, q v ^ cD v) ^ ∑ i, n i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (∏ v ∈ T, q v ^ cD v) ^ M₀ := pow_le_pow_right₀ hC hM

end alg
end ArtinGaloisProofs.entLocB
