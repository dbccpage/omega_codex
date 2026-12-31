import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Symmetry.Mobius

set_option autoImplicit false

open scoped MatrixGroups ModularForm Topology
open UpperHalfPlane hiding I

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Seeds.Symmetry

variable {l : ℕ} {χ ψ : SL(2, ℚ)}

variable (l) in
def integersAway : Subring ℚ where
  carrier := {x | ∃ (n : ℕ) (m : ℤ), (l : ℚ) ^ n * x = m}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨0, 1, by simp⟩
  neg_mem' := fun ⟨n, m, h⟩ => ⟨n, -m, by simp [h]⟩
  add_mem' := fun ⟨n, m, h⟩ ⟨n', m', h'⟩ =>
    ⟨n + n', l ^ n' * m + l ^ n * m', by push_cast; rw [← h, ← h']; ring⟩
  mul_mem' := fun ⟨n, m, h⟩ ⟨n', m', h'⟩ => ⟨n + n', m * m', by push_cast; rw [← h, ← h']; ring⟩

theorem away_one : IsIntegralAway l 1 := (entriesIn (integersAway l)).one_mem

theorem away_mul (h : IsIntegralAway l χ) (h' : IsIntegralAway l ψ) : IsIntegralAway l (χ * ψ) :=
  (entriesIn (integersAway l)).mul_mem h h'

theorem away_inv (h : IsIntegralAway l χ) : IsIntegralAway l χ⁻¹ :=
  (entriesIn (integersAway l)).inv_mem h

def toRat : SL(2, ℤ) →* SL(2, ℚ) := Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ)

theorem away_toRat (γ : SL(2, ℤ)) : IsIntegralAway l (toRat γ) := fun a b =>
  intCast_mem (integersAway l) (γ a b)

theorem slash_toRat (k : ℤ) (f : ℍ → ℂ) (γ : SL(2, ℤ)) : f ∣[k] toReal (toRat γ) = f ∣[k] γ := by
  rw [ModularForm.SL_slash]
  exact congrArg (f ∣[k] ·) (by ext a b; exact Rat.cast_intCast (γ a b))

theorem slash_slash (k : ℤ) (f : ℍ → ℂ) (χ ψ : SL(2, ℚ)) :
    (f ∣[k] toReal χ) ∣[k] toReal ψ = f ∣[k] toReal (χ * ψ) := by
  rw [map_mul, SlashAction.slash_mul]

theorem slash_toReal_one (k : ℤ) (f : ℍ → ℂ) : f ∣[k] toReal 1 = f := by
  rw [map_one, SlashAction.slash_one]

theorem exists_toRat (h : ∀ a b, ∃ m : ℤ, χ a b = m) : ∃ γ, toRat γ = χ := by
  choose m hm using h
  refine ⟨⟨.of m, ?_⟩, by ext a b; exact (hm a b).symm⟩
  have := det_entries χ
  simp only [hm] at this
  simp only [Matrix.det_fin_two, Matrix.of_apply]
  exact_mod_cast this

variable [Fact l.Prime]

variable (l) in
def maximalCompact : Subgroup SL(2, ℚ_[l]) := entriesIn (PadicInt.subring l)

theorem toRat_mem (γ : SL(2, ℤ)) : toPadic l (toRat γ) ∈ maximalCompact l := fun a b => by
  change (((γ a b : ℤ) : ℚ) : ℚ_[l]) ∈ _
  rw [Rat.cast_intCast]
  exact intCast_mem _ _

theorem exists_toRat_of_mem (h : IsIntegralAway l χ) (h' : toPadic l χ ∈ maximalCompact l) :
    ∃ γ, toRat γ = χ := by
  refine exists_toRat fun a b => ?_
  obtain ⟨n, m, hm⟩ := h a b
  obtain ⟨m, rfl⟩ := (Padic.norm_int_le_pow_iff_dvd (p := l) m n).mp <| by
    rw [← Rat.cast_intCast, ← hm, mul_comm, ← Padic.norm_p_pow]
    push_cast
    exact norm_mul_le_bound (h' a b) le_rfl
  push_cast at hm
  exact ⟨m, mul_left_cancel₀ (pow_ne_zero _ (NeZero.ne _)) hm⟩

theorem maximalCompact_eq : (maximalCompact l : Set SL(2, ℚ_[l])) =
    (fun u : SL(2, ℚ_[l]) => (u : Matrix (Fin 2) (Fin 2) ℚ_[l])) ⁻¹'
      (Metric.closedBall (0 : ℚ_[l]) 1).matrix :=
  Set.ext fun _ => forall₂_congr fun _ _ => mem_closedBall_zero_iff.symm

theorem isOpen_maximalCompact : IsOpen (maximalCompact l : Set SL(2, ℚ_[l])) := by
  rw [maximalCompact_eq]
  exact (IsUltrametricDist.isOpen_closedBall _ one_ne_zero).matrix.preimage
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous

theorem isCompact_maximalCompact : IsCompact (maximalCompact l : Set SL(2, ℚ_[l])) := by
  rw [maximalCompact_eq]
  exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage
    (isCompact_closedBall _ _).matrix

theorem eq_zero_of_forall_mul_mem {x : ℚ_[l]}
    (h : ∀ t ∈ integersAway l, (t : ℚ_[l]) * x ∈ PadicInt.subring l) : x = 0 := by
  by_contra hx
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hx) (Padic.norm_p_lt_one (p := l))
  have H : ‖_‖ ≤ (1 : ℝ) := h ((l : ℚ) ^ n)⁻¹ ⟨n, 1, by simp [NeZero.ne l]⟩
  push_cast at H
  rw [norm_mul, norm_inv, norm_pow,
    inv_mul_le_one₀ (pow_pos (norm_pos_iff.mpr (NeZero.ne _)) _)] at H
  exact H.not_gt hn

theorem eq_one_or_neg_one {u : SL(2, ℚ_[l])}
    (h : ∀ ψ, IsIntegralAway l ψ → toPadic l ψ * u * (toPadic l ψ)⁻¹ ∈ maximalCompact l) :
    u = 1 ∨ u = -1 := by
  have hu : u ∈ maximalCompact l := by simpa using h 1 away_one
  have H {s t : ℚ} (hs : s ∈ integersAway l) (ht : t ∈ integersAway l) (hst : s * t = 0) :
      (u 0 0 + s * u 1 0) - t * (u 0 1 + s * u 1 1) ∈ PadicInt.subring l ∧
        (u 0 1 + s * u 1 1) - s * (u 0 0 + s * u 1 0) ∈ PadicInt.subring l := by
    obtain ⟨ψ, hψ⟩ : ∃ ψ : SL(2, ℚ), ψ.1 = !![1, s; t, 1] := ⟨⟨_, by simp [hst]⟩, rfl⟩
    have := h ψ (show ∀ a b, ψ a b ∈ integersAway l by simp [hψ, Fin.forall_fin_two, hs, ht])
    constructor
    · convert this 0 0 using 1
      simp only [mul_entry]
      simp [Matrix.adjugate_fin_two, hψ]; ring
    · convert this 0 1 using 1
      simp only [mul_entry]
      simp [Matrix.adjugate_fin_two, hψ]; ring
  have hc : u 1 0 = 0 := eq_zero_of_forall_mul_mem fun t ht => by
    simpa using sub_mem (H ht (zero_mem _) (mul_zero _)).1 (hu 0 0)
  have hb : u 0 1 = 0 := eq_zero_of_forall_mul_mem fun t ht => by
    simpa using sub_mem (hu 0 0) (H (zero_mem _) ht (zero_mul _)).1
  have hd : u 1 1 = u 0 0 := sub_eq_zero.mp <| eq_zero_of_forall_mul_mem fun t ht => by
    simpa [hb, hc, mul_sub] using (H ht (zero_mem _) (mul_zero _)).2
  have ha : u 0 0 * u 0 0 = 1 := by simpa [hb, hd] using det_entries u
  refine (mul_self_eq_one_iff.mp ha).imp (fun ha => ?_) fun ha => ?_ <;>
    simp [Matrix.SpecialLinearGroup.ext_iff, Fin.forall_fin_two, ha, hb, hc, hd]

end MainClauses.AnabelianReciprocity.ProP.Seeds.Symmetry
