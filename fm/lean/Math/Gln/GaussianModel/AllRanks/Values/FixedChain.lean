import Gln.GaussianModel.AllRanks.Chain.Fixed
import Gln.GaussianModel.AllRanks.TestFunctions.ExponentExpansion

namespace Grand.Value
open MeasureTheory Filter Topology

variable {n : ℕ}

theorem hasSum_val (B : Exponent.Basis n) (c : Chain n) (φ : Exponent n) : HasSum (fun i => B.coeff i φ * c.val (B.fn i)) (c.val φ) := by
  obtain ⟨k, C, h⟩ := c.exists_abs_G_le φ.val.level_pos.ne'
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) (mul_zero |C| ▸ (B.tendsto φ k).const_mul |C|))
  have d : (φ - ∑ i ∈ s, B.coeff i φ • B.fn i).level ∣ φ.level := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s _ ih =>
      rw [Finset.sum_cons, sub_add_eq_sub_sub_swap, sub_eq_add_neg _ (_ • _), ← neg_smul]
      obtain e | ne := eq_or_ne (B.coeff i φ) 0
      · simpa only [e, neg_zero, zero_smul, add_zero]
      · exact Test.level_add_dvd ih ((Test.level_smul_dvd ..).trans (B.level_dvd ne))
  refine le_of_eq_of_le (by simp [abs_sub_comm]) ((h _ d).trans (mul_le_mul (le_abs_self C) ?_ (Test.seminorm_nonneg ..) (abs_nonneg C)))
  exact le_mul_of_one_le_left (Test.seminorm_nonneg ..) (one_le_pow₀ (mod_cast Test.level_pos _))

variable [HasField n]

theorem isFixed_of_basis (B : Exponent.Basis n) {c : Chain n} (h : ∀ a i, c.val (multGL n a • B.fn i) = c.val (B.fn i)) : c.IsFixed := fun a φ =>
  HasSum.unique (by simpa only [Chain.smul_val, inv_inv, h] using hasSum_val B ((multGL n a)⁻¹ • c) φ) (hasSum_val B c φ)

theorem ae_isFixed {I : Type*} [MeasurableSpace I] {μ : Measure I} {g : Exponent n → I → ℝ}
    (h : ∀ {t : Set (Exponent n)}, t.Countable → ∀ᵐ x ∂μ, ∃ c : Chain n, ∀ σ ∈ t, c.val σ = g σ x) (inv : ∀ a φ, ∀ᵐ x ∂μ, g (multGL n a • φ) x = g φ x)
    {t : Set (Exponent n)} (count : t.Countable) : ∀ᵐ x ∂μ, ∃ c : Chain n, c.IsFixed ∧ ∀ σ ∈ t, c.val σ = g σ x := by
  obtain ⟨B⟩ := Exponent.HasBasis.out n
  have : Countable (Fld n) := (fieldBasis n).repr.injective.countable
  have : Countable (Fld n)ˣ := Units.val_injective.countable
  filter_upwards [h (count.union (Set.countable_range fun p : _ × _ => multGL n p.1 • B.fn p.2)),
    ae_all_iff.2 fun a => ae_all_iff.2 fun i => inv a (B.fn i)] with x ⟨c, e⟩ inv
  have k (a i) := (e _ (.inr ⟨(a, i), rfl⟩)).trans (inv a i)
  exact ⟨c, isFixed_of_basis B fun a i => (k a i).trans (by simpa only [map_one, one_smul] using (k 1 i).symm), fun σ m => e σ (.inl m)⟩

end Grand.Value
