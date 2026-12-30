import Gln.GaussianModel.AllRanks.Growth.LatticeMahlerCriterion

noncomputable section

namespace Grand.Growth
open Matrix Finset Filter
variable {n : ℕ} [NeZero n] {G : Matrix (Fin n) (Fin n) ℝ} {ι : Type} [Fintype ι] {Θ : ι → Matrix (Fin n) (Fin n) ℤ} {C : ℝ}

theorem eventually_submodule (d : G.det ≠ 0) (C1 : 1 ≤ C)
    (stretch : ∀ (t : Fin n → ℤ) l, (∀ i, |(G *ᵥ (t ·)) i| ≤ l) → ∀ i, ∑ j, |(G *ᵥ ((Θ j *ᵥ t) ·)) i| ≤ C * l)
    (indep : ∀ t ≠ 0, LinearIndependent ℤ (Θ · *ᵥ t)) : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (q : ι → ZMod p) (Q a), q ≠ 0 → Q = ∑ j, q j • cast (ZMod p) (Θ j) → Q *ᵥ a ≠ 0 →
    ∃ e A B π, Dual A B (e ᵥ* Q) π ∧ e ᵥ* Q ⬝ᵥ a ≠ 0 ∧ ∀ i j, |(G * cast ℝ B) i j| ^ n ≤ (2 * (16 * C * n) ^ n) ^ n * (p * |G.det|) := by
  have n0 := NeZero.pos n
  have lim : Tendsto (fun p : ℕ => (p * |G.det|) ^ (n : ℝ)⁻¹ / (16 * C)) atTop atTop :=
    ((tendsto_rpow_atTop (by positivity)).comp (tendsto_natCast_atTop_atTop.atTop_mul_const (abs_pos.2 d))).atTop_div_const (by positivity)
  filter_upwards [(lim.const_mul_atTop (by positivity : 0 < 2 * C)).eventually (eventually_card_le d), lim.eventually_gt_atTop 0, eventually_gt_atTop 2]
    with p count pos two _ q Q a nz eQ ne
  have vol : p * |G.det| = (16 * C * ((p * |G.det|) ^ (n : ℝ)⁻¹ / (16 * C))) ^ n := by rw [mul_div_cancel₀ _ (by positivity), Real.rpow_inv_natCast_pow (by positivity) n0.ne']
  generalize (p * |G.det|) ^ (n : ℝ)⁻¹ / (16 * C) = l at *
  replace count (T : Finset (Fin n → ℤ)) (h : ∀ t ∈ T, ∀ i, |(G *ᵥ (t ·)) i| < 2 * C * l) : 2 * #T ≤ p := by
    refine (Nat.cast_le (α := ℝ)).1 ?_
    push_cast
    grw [count T h, ← mul_div_assoc, div_le_iff₀ (abs_pos.2 d), vol, show 16 * C * l = 2 * (4 * (2 * C * l)) by ring, mul_pow 2, ← le_self_pow₀ one_le_two n0.ne']
  have few (T : Finset (Fin n → ℤ)) (h : ∀ t ∈ T, ∀ i, |(G *ᵥ (t ·)) i| < l) := count T fun t m i => (h t m i).trans_le (by nlinarith only [C1, pos])
  have fin : {t : Fin n → ℤ | ∀ i, |(G *ᵥ (t ·)) i| < l}.Finite := by_contra fun h => by
    obtain ⟨T, s, c⟩ := Set.Infinite.exists_subset_card_eq h p
    have := few T s; omega
  have nonzero (t : Fin n → ℤ) (h : ∀ i, |(G *ᵥ (t ·)) i| < l) (z : Q *ᵥ (t ·) = 0) : t = 0 := by_contra fun ne => by
    have (c : ZMod p) : ∃ u : Fin n → ℤ, ∑ j, ((c * q j).val : ℤ) • Θ j *ᵥ t = (p : ℤ) • u := by
      choose u hu using fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd ((∑ j, ((c * q j).val : ℤ) • Θ j *ᵥ t) i) p).1 <| by
        simp only [eQ, sum_mulVec, smul_mulVec, cast_mulVec] at z
        simpa [mul_sum, mul_assoc, -mul_eq_zero, -zsmul_eq_mul, -natCast_zsmul] using congr(c * $z i)
      exact ⟨u, funext hu⟩
    choose u hu using this
    have := count (univ.image u) (forall_mem_image.2 fun c _ i => lt_of_le_of_lt (le_trans (le_of_mul_le_mul_left (a := (p : ℝ)) (by
      have e : (p : ℝ) • (fun i => (u c i : ℝ)) = ∑ j, ((c * q j).val : ℝ) • fun i => ((Θ j *ᵥ t) i : ℝ) := funext fun i => by
        simpa [-ZMod.natCast_val] using congr(($(hu c) i : ℝ)).symm
      have := congr(|(G *ᵥ $e) i|)
      simp only [mulVec_smul, mulVec_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, abs_mul, Nat.abs_cast] at this
      grw [this, abs_sum_le_sum_abs, mul_sum]
      refine sum_le_sum fun j _ => ?_
      grw [abs_mul, Nat.abs_cast, ZMod.val_le]) (by positivity)) (stretch t l (fun i => (h i).le) i)) (by nlinarith only [C1, pos]))
    obtain ⟨j, nz⟩ : ∃ j, q j ≠ 0 := Function.ne_iff.1 nz
    rw [card_image_of_injective _ fun c c' e => mul_right_cancel₀ nz (ZMod.val_injective p (Nat.cast_injective (R := ℤ)
      (Fintype.linearIndependent_iffₛ.1 (indep t ne) _ _ ((hu c).trans (e ▸ (hu c').symm)) j))), card_univ, ZMod.card] at this
    omega
  obtain ⟨e, h⟩ := exists_avoiding (p := p) (T := insert (Q *ᵥ a) ((fin.toFinset.erase 0).image fun t => Q *ᵥ (t ·))) (fun m => by
      obtain ⟨t, m, z⟩ := mem_image.1 ((mem_insert.1 m).resolve_left ne.symm)
      exact ne_of_mem_erase m (nonzero t (fin.mem_toFinset.1 (mem_of_mem_erase m)) z))
    (by grw [card_insert_le, card_image_le, card_erase_le]; have := few fin.toFinset (by simp); omega)
  simp only [forall_mem_insert, forall_mem_image, dotProduct_mulVec] at h
  obtain ⟨A, B, π, dual, le⟩ := exists_dual d pos (α := e ᵥ* Q) (fun z => h.1 (by simp [z])) fun t s z => by_contra fun ne => h.2 (x := t) (by simp [ne, s]) z
  refine ⟨e, A, B, π, dual, h.1, fun i j => ?_⟩
  rw [vol, ← mul_pow]; gcongr
  calc _ ≤ _ := le i j
    _ = 2 * (16 * C * n) ^ n * (1 * l) := by rw [vol, mul_pow _ l, mul_pow _ (n : ℝ), ← mul_pow_sub_one n0.ne' l]; field_simp
    _ ≤ _ := by gcongr; linarith

end Grand.Growth
