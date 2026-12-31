import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel.Ordinary
open Matrix Module MeasureTheory

variable {ι : Type} [Fintype ι]

theorem finite_between {M N : ℤ} (hM : M ≠ 0) (hN : N ≠ 0) :
    {L : Submodule ℤ (ι → ℝ) | (∀ m : ι → ℤ, (fun i => (M * m i : ℝ)) ∈ L) ∧
      ∀ x ∈ L, ∀ i, N * x i ∈ (⊥ : Subring ℝ)}.Finite := by
  have : NeZero (M * N).natAbs := ⟨by simp [hM, hN]⟩
  have hN' : (N : ℝ) ≠ 0 := by simpa
  refine Set.Finite.of_finite_image (f := fun L => (fun m i => (m i : ZMod (M * N).natAbs)) ''
    {m : ι → ℤ | (fun i => (m i / N : ℝ)) ∈ L}) (Set.toFinite _) fun L hL L' hL' h => ?_
  wlog hle : ¬ L ≤ L' generalizing L L' with H
  · by_contra hne
    exact hne (H L' hL' L hL h.symm fun h' => hne (le_antisymm (not_not.1 hle) h')).symm
  refine (hle fun x hx => ?_).elim
  choose m hm using fun i => Subring.mem_bot.1 (hL.2 x hx i)
  obtain rfl : x = fun i => (m i / N : ℝ) := funext fun i => by rw [hm]; field_simp
  obtain ⟨m', hm', he⟩ := h.le ⟨m, hx, rfl⟩
  choose k hk using fun i =>
    Int.natAbs_dvd.1 ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun he i))
  convert L'.add_mem (hL'.1 k) hm' using 1
  ext i
  simp only [sub_eq_iff_eq_add.1 (hk i), Pi.add_apply]
  push_cast
  field_simp

theorem exists_ne_zero_abs_lt [DecidableEq ι] (b : Basis ι ℝ (ι → ℝ)) {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (h : |(of b).det| < ∏ i, c i) : ∃ x ∈ Submodule.span ℤ (.range b), x ≠ 0 ∧ ∀ i, |x i| < c i := by
  have : Countable (Submodule.span ℤ (.range b)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (.range b)))
  obtain ⟨x, h0, hx⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (ZSpan.isAddFundamentalDomain' b volume) (s := Set.univ.pi fun i => Metric.ball 0 (c i))
    (by simp) (convex_pi fun _ _ => convex_ball _ _) (by
      simp only [ZSpan.volume_fundamentalDomain, volume_pi_pi, Real.volume_ball,
        ENNReal.ofReal_mul zero_le_two, Finset.prod_mul_distrib, Finset.prod_const,
        finrank_fintype_fun_eq_card, Finset.card_univ, ENNReal.ofReal_ofNat]
      rw [mul_comm, ← ENNReal.ofReal_prod_of_nonneg fun i _ => (hc i).le]
      exact ENNReal.mul_lt_mul_right (by simp) (by simp)
        ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)).2 h))
  exact ⟨x, x.2, by simpa using h0, by simpa using hx⟩

structure HasLevel (q : ℕ) (L : Submodule ℤ (ι → ℝ)) : Prop where
  integral : ∀ x ∈ L, ∀ y ∈ L, x ⬝ᵥ y ∈ (⊥ : Subring ℝ)
  dual : ∀ x, (∀ y ∈ L, x ⬝ᵥ y ∈ (⊥ : Subring ℝ)) → (q : ℝ) • x ∈ L
  rational : ∃ N : ℤ, N ≠ 0 ∧ ∀ x ∈ L, ∀ i, N * x i ∈ (⊥ : Subring ℝ)

namespace HasLevel
variable {q : ℕ} {L : Submodule ℤ (ι → ℝ)} (h : HasLevel q L)
include h

theorem mul_mem {N : ℤ} (hN : ∀ x ∈ L, ∀ i, N * x i ∈ (⊥ : Subring ℝ)) (m : ι → ℤ) :
    (fun i => ((q * N : ℤ) * m i : ℝ)) ∈ L := by
  convert h.dual (fun i => m i * N) fun y hy => sum_mem fun i _ => by
    rw [mul_assoc]; exact Subring.mul_mem _ (intCast_mem _ _) (hN y hy i) using 1
  ext
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

theorem eq_zero {x : ι → ℝ} (hx : x ∈ L) (hs : ∀ i, |x i| < (Fintype.card ι + 1 : ℝ)⁻¹) : x = 0 := by
  obtain ⟨k, hk⟩ := Subring.mem_bot.1 (h.integral x hx x hx)
  have h0 : (0 : ℝ) ≤ k := hk ▸ Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h1 : (k : ℝ) < 1 := by
    refine hk ▸ (Finset.sum_le_card_nsmul _ _ (Fintype.card ι + 1 : ℝ)⁻¹ fun i _ => ?_).trans_lt ?_
    · rw [← abs_mul_abs_self]
      exact (mul_le_of_le_one_left (abs_nonneg _)
        ((hs i).le.trans (inv_le_one_of_one_le₀ (by simp)))).trans (hs i).le
    · rw [nsmul_eq_mul, mul_inv_lt_iff₀ (by positivity)]
      simp
  norm_cast at h0 h1
  exact dotProduct_self_eq_zero.1 (by rw [← hk, show k = 0 by omega, Int.cast_zero])

theorem exists_basis [DecidableEq ι] (hq : q ≠ 0) :
    ∃ b : Basis ι ℝ (ι → ℝ), Submodule.span ℤ (.range b) = L ∧ |(of b).det| ≤ q ^ Fintype.card ι := by
  have : DiscreteTopology L := discreteTopology_of_isOpen_singleton_zero <|
    Metric.isOpen_singleton_iff.2 ⟨(Fintype.card ι + 1 : ℝ)⁻¹, by positivity, fun x hx =>
      Subtype.ext (h.eq_zero x.2 fun i => (norm_le_pi_norm x.1 i).trans_lt (by simpa using hx))⟩
  have : IsZLattice ℝ L := ⟨by
    obtain ⟨N, h0, hN⟩ := h.rational
    refine (Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun ℝ ι)).2 fun i =>
      (Submodule.smul_mem_iff _ (s := (q * N : ℝ)) (by positivity)).1 (Submodule.subset_span ?_)
    rw [SetLike.mem_coe]
    convert h.mul_mem hN (Pi.single i 1) using 1
    ext
    simp [Pi.single_apply]⟩
  obtain ⟨b, rfl⟩ : ∃ b : Basis ι ℝ (ι → ℝ), Submodule.span ℤ (.range b) = L :=
    ⟨_, (IsZLattice.basis L).ofZLatticeBasis_span ℝ⟩
  refine ⟨b, rfl, ?_⟩
  have hd (i : ι) (y : ι → ℝ) : (fun j => b.repr (Pi.single j 1) i) ⬝ᵥ y = b.repr y i := by
    conv_rhs => rw [← (Pi.basisFun ℝ ι).sum_repr y]
    simp [dotProduct, mul_comm]
  choose C hC using fun i => (Submodule.mem_span_range_iff_exists_fun ℤ).1 <|
    h.dual (fun j => b.repr (Pi.single j 1) i) fun y hy =>
      hd i y ▸ Subring.mem_bot.2 ((b.mem_span_iff_repr_mem ℤ y).1 hy i)
  have key : (of C).map (Int.cast : ℤ → ℝ) * (of b * (of b)ᵀ) = (q : ℝ) • 1 := by
    ext i j
    have := congrArg (· ⬝ᵥ b j) (hC i)
    simp only [sum_dotProduct, smul_dotProduct, hd] at this
    simpa [Matrix.mul_apply, dotProduct, Finsupp.single_apply, Matrix.one_apply, @eq_comm _ j i] using this
  replace key := congrArg (fun A => |det A|) key
  simp only [det_mul, det_transpose, det_smul, det_one, mul_one, abs_mul, abs_pow, Nat.abs_cast,
    ← Int.cast_det] at key
  have h1 : (1 : ℝ) ≤ q ^ Fintype.card ι := one_le_pow₀ (Nat.one_le_cast.2 (Nat.pos_of_ne_zero hq))
  have h2 : (1 : ℝ) ≤ |((of C).det : ℤ)| := by
    refine mod_cast Int.one_le_abs fun h0 => ?_
    rw [h0, Int.cast_zero, abs_zero, zero_mul] at key
    linarith
  rw [Int.cast_abs] at h2
  nlinarith [mul_le_mul_of_nonneg_right h2 (mul_self_nonneg |(of b).det|),
    mul_self_nonneg (|(of b).det| - 1)]

end HasLevel

variable (ι) in
theorem exists_bounded_independent [DecidableEq ι] {q : ℕ} (hq : q ≠ 0) : ∃ R : ℝ, ∀ L, HasLevel q L →
    ∃ Y : Matrix ι ι ℝ, Y.det ≠ 0 ∧ (∀ i, Y i ∈ L) ∧ ∀ i j, |Y i j| ≤ R := by
  set δ : ℝ := (Fintype.card ι + 1 : ℝ)⁻¹
  have h0 : 0 < δ := by positivity
  have h1 : δ ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  have h2 : Fintype.card ι * δ < 1 := (mul_inv_lt_iff₀ (by positivity)).2 (by simp)
  obtain ⟨R, hR⟩ := exists_gt (max 1 (q ^ Fintype.card ι / (δ ^ 2) ^ Fintype.card ι))
  obtain ⟨hR1, hR⟩ := max_lt_iff.1 hR
  refine ⟨δ ^ 2 * R, fun L h => ?_⟩
  obtain ⟨b, rfl, hb⟩ := h.exists_basis hq
  choose Y hY hY0 hYc using fun i : ι => exists_ne_zero_abs_lt b
    (c := fun j => δ ^ 2 * if j = i then R else 1) (fun j => by split_ifs <;> positivity)
    (hb.trans_lt (by rw [Finset.prod_mul_distrib]; simpa using (div_lt_iff₀' (by positivity)).1 hR))
  have off {i j} (hj : j ≠ i) : |Y i j| < δ ^ 2 := by simpa [hj] using hYc i j
  refine ⟨of Y, det_ne_zero_of_sum_row_lt_diag fun i => ?_, hY, fun i j =>
    (hYc i j).le.trans (by gcongr; split_ifs <;> linarith)⟩
  calc ∑ j ∈ Finset.univ.erase i, |Y i j| ≤ (Finset.univ.erase i).card • δ ^ 2 :=
        Finset.sum_le_card_nsmul _ _ _ fun j hj => (off (Finset.ne_of_mem_erase hj)).le
    _ ≤ Fintype.card ι * δ ^ 2 := by rw [nsmul_eq_mul]; gcongr; exact Finset.card_le_univ _
    _ < δ := by nlinarith
    _ ≤ |Y i i| := not_lt.1 fun hi => hY0 i <| h.eq_zero (hY i) fun j =>
      if hj : j = i then hj ▸ hi else (off hj).trans_le (show δ ^ 2 ≤ δ by nlinarith)

variable (ι) in
theorem hermite {q : ℕ} (hq : q ≠ 0) : ∃ F : Set (Matrix ι ι ℝ × Submodule ℤ (ι → ℝ)), F.Finite ∧
    ∀ L, HasLevel q L → ∃ A ∈ F, ∃ f : (ι → ℝ) ≃ₗ[ℝ] ι → ℝ,
      (∀ x y, f x ⬝ᵥ f y = x ⬝ᵥ A.1 *ᵥ y) ∧ ∀ x, f x ∈ L ↔ x ∈ A.2 := by
  classical
  obtain ⟨R, hR⟩ := exists_bounded_independent ι hq
  obtain ⟨B, hB⟩ := exists_int_ge (Fintype.card ι • (R * R))
  have fin : {G : ι → ι → ℤ | (∀ i j, G i j ∈ Set.Icc (-B) B) ∧ (of G).det ≠ 0}.Finite :=
    (Set.Finite.pi' fun _ => .pi' fun _ => Set.finite_Icc (-B) B).subset fun G hG => hG.1
  refine ⟨_, fin.biUnion fun G hG => (finite_between one_ne_zero hG.2).image
    (Prod.mk ((of G).map Int.cast)), fun L h => ?_⟩
  obtain ⟨Y, hY0, hY, hYR⟩ := hR L h
  choose G hG using fun i j => Subring.mem_bot.1 (h.integral _ (hY i) _ (hY j))
  have hG' : (of G).map Int.cast = Y * Yᵀ := Matrix.ext hG
  let f := LinearEquiv.ofInjectiveEndo Y.vecMulLinear
    (vecMul_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hY0.isUnit))
  have hf (x) : (of G).map Int.cast *ᵥ x = Y *ᵥ (x ᵥ* Y) := by rw [hG', mulVec_vecMul]
  refine ⟨_, Set.mem_biUnion (x := G) ⟨fun i j => abs_le.1 ?_, ?_⟩
    ⟨L.comap (Y.vecMulLinear.restrictScalars ℤ), ⟨fun m => ?_, fun x hx i => ?_⟩, rfl⟩, f,
    fun x y => by rw [hf, dotProduct_mulVec]; rfl, fun _ => Iff.rfl⟩
  · rw [← Int.cast_le (R := ℝ), Int.cast_abs, hG]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun k _ => ?_)).trans hB
    rw [abs_mul]
    exact mul_le_mul (hYR _ _) (hYR _ _) (abs_nonneg _) ((abs_nonneg _).trans (hYR i k))
  · rw [← Int.cast_ne_zero (α := ℝ), Int.cast_det, hG']
    simpa using hY0
  · change _ ᵥ* Y ∈ L
    simp only [vecMul_eq_sum, Int.cast_one, one_mul, Int.cast_smul_eq_zsmul]
    exact sum_mem fun i _ => L.smul_mem _ (hY i)
  · have : (of G).adjugate.map Int.cast *ᵥ Y *ᵥ (x ᵥ* Y) = (((of G).det : ℤ) : ℝ) • x := by
      rw [← hf, mulVec_mulVec, show (of G).adjugate.map Int.cast = ((of G).map (Int.cast : ℤ → ℝ)).adjugate from
        (Int.castRingHom ℝ).map_adjugate _, adjugate_mul, smul_mulVec, one_mulVec, Int.cast_det]
    rw [← smul_eq_mul, ← Pi.smul_apply, ← this]
    exact sum_mem fun j _ => mul_mem (intCast_mem _ _) (h.integral _ (hY j) _ hx)

end MainClauses.AnabelianReciprocity.Forms.Siegel.Ordinary
