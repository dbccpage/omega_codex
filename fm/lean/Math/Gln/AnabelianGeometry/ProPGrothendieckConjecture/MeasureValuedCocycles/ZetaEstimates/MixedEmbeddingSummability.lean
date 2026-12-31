import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.ZetaEstimates.NormAtPlaceLipschitz

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace
variable {K : Type} [Field K] [NumberField K]

theorem sh_inv {A m s : ℝ} (hm : 0 < m) (hA : m ≤ A) (h1 : 1 ≤ A) (hs : 1 < s) : A ^ (-s) ≤ 1 / m := by
  refine (Real.rpow_le_rpow_of_exponent_le h1 (by linarith : -s ≤ -1)).trans ?_
  rw [Real.rpow_neg_one, one_div]
  exact inv_anti₀ hm hA

theorem sh_rpow {A B m s : ℝ} (hm : 0 < m) (hA : m ≤ A) (hB : m ≤ B) (h1 : 1 ≤ A) (h2 : 1 ≤ B) (hs : 1 < s) (ht : s < 2) :
    |A ^ (-s) - B ^ (-s)| ≤ 1 / m * (2 * (|A - B| / m)) := by
  have k : ∀ A B : ℝ, m ≤ A → m ≤ B → 1 ≤ A → A ^ (-s) - B ^ (-s) ≤ 1 / m * (2 * (|A - B| / m)) := fun A B hA hB h1 => by
    have a0 : 0 < A := hm.trans_le hA
    have b0 : 0 < B := hm.trans_le hB
    have i := sh_inv hm hA h1 hs
    have l := wf_log hm hA hB
    have e : B ^ (-s) = A ^ (-s) * Real.exp (s * (Real.log A - Real.log B)) := by
      rw [Real.rpow_def_of_pos a0, Real.rpow_def_of_pos b0, ← Real.exp_add]; congr 1; ring
    have x := Real.add_one_le_exp (s * (Real.log A - Real.log B))
    have n := abs_nonneg (Real.log A - Real.log B)
    have y : 1 - Real.exp (s * (Real.log A - Real.log B)) ≤ 2 * (|A - B| / m) := by
      nlinarith [neg_abs_le (Real.log A - Real.log B)]
    rw [e, ← mul_one_sub]
    exact (mul_le_mul_of_nonneg_left y (Real.rpow_nonneg a0.le _)).trans (mul_le_mul_of_nonneg_right i (by positivity))
  refine abs_le.2 ⟨?_, k A B hA hB h1⟩
  have := k B A hB hA h2
  rw [abs_sub_comm] at this
  linarith

open Classical in
theorem sh_one {x y : mixedSpace K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    |mixedEmbedding.norm x - mixedEmbedding.norm y| ≤ Module.finrank ℚ K * ‖x - y‖ := by
  have p : ∀ z : mixedSpace K, ‖z‖ ≤ 1 → ∀ w, 0 ≤ normAtPlace w z ^ mult w ∧ normAtPlace w z ^ mult w ≤ 1 := fun z hz w =>
    ⟨pow_nonneg (normAtPlace_nonneg _ _) _, pow_le_one₀ (normAtPlace_nonneg _ _) ((wf_le w z).trans hz)⟩
  rw [mixedEmbedding.norm_apply, mixedEmbedding.norm_apply, ← wf_sum, Finset.sum_mul]
  refine (wf_prod _ _ _ (p x hx) (p y hy)).trans (Finset.sum_le_sum fun w _ => ?_)
  have a := wf_prod (Finset.range (mult w)) (fun _ => normAtPlace w x) (fun _ => normAtPlace w y)
    (fun _ => ⟨normAtPlace_nonneg _ _, (wf_le w x).trans hx⟩) (fun _ => ⟨normAtPlace_nonneg _ _, (wf_le w y).trans hy⟩)
  simp only [Finset.prod_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at a
  exact a.trans (mul_le_mul_of_nonneg_left (wf_sub w x y) (Nat.cast_nonneg _))

open Classical in
theorem sh_sc {x y : mixedSpace K} {M : ℝ} (hM : 0 < M) (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) :
    |mixedEmbedding.norm x - mixedEmbedding.norm y| ≤ M ^ Module.finrank ℚ K * (Module.finrank ℚ K * (M⁻¹ * ‖x - y‖)) := by
  have q : ∀ z : mixedSpace K, ‖z‖ ≤ M → ‖M⁻¹ • z‖ ≤ 1 := fun z hz => by
    rw [_root_.norm_smul, Real.norm_of_nonneg (inv_pos.2 hM).le, inv_mul_le_iff₀ hM, mul_one]; exact hz
  have a := sh_one (q x hx) (q y hy)
  rw [mixedEmbedding.norm_smul, mixedEmbedding.norm_smul, ← mul_sub, abs_mul, ← smul_sub, _root_.norm_smul,
    Real.norm_of_nonneg (inv_pos.2 hM).le, abs_of_pos (inv_pos.2 hM), abs_of_pos (by positivity), inv_pow,
    inv_mul_le_iff₀ (by positivity)] at a
  exact a

theorem sh_norm (a : 𝓞 K) : mixedEmbedding.norm (mixedEmbedding K a) = (Ideal.absNorm (Ideal.span {a}) : ℝ) := by
  rw [norm_eq_norm, Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int, Nat.cast_natAbs]
  push_cast
  rfl

open Classical in
theorem sh_sum : Summable fun a : 𝓞 K => ‖mixedEmbedding K a‖⁻¹ ^ (Module.finrank ℚ K + 1) := by
  have h := ZLattice.summable_norm_pow_inv (mixedEmbedding.integerLattice K) (Module.finrank ℚ K + 1) (by
    rw [ZLattice.rank ℝ, mixedEmbedding.finrank]; omega)
  let g : 𝓞 K → mixedEmbedding.integerLattice K := fun a => ⟨mixedEmbedding K a, ⟨a, rfl⟩⟩
  have hg : Function.Injective g := fun a b e => by
    have e2 : mixedEmbedding K a = mixedEmbedding K b := congrArg Subtype.val e
    exact RingOfIntegers.ext (mixedEmbedding_injective K e2)
  refine (h.comp_injective hg).congr fun a => ?_
  simp only [Function.comp, g, Submodule.coe_norm]
end ProPGrothendieck.MeasureValuedCocycles
