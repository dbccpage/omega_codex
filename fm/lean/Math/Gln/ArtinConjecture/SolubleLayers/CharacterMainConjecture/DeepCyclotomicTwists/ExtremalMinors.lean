import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.DeepTwist
namespace ArtinSoluble.C.Deep
open IsUltrametricDist Finset
variable {K V ι κ : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [AddCommGroup V] [Module K V]

theorem hahn_banach (L : V →ₗ[K] K) {n : ℕ} (φ : Fin n → V →ₗ[K] K) (h : ∀ v, (∀ i, ‖φ i v‖ ≤ 1) → ‖L v‖ ≤ 1) :
    ∃ a : Fin n → K, (∀ i, ‖a i‖ ≤ 1) ∧ ∀ v, L v = ∑ i, a i * φ i v := by
  obtain e | lt := eq_top_or_lt_top (LinearMap.range (LinearMap.pi φ))
  · choose w hw using fun i => LinearMap.range_eq_top.1 e (Pi.single i 1)
    have hw (i k) : φ k (w i) = if k = i then 1 else 0 := (congrFun (hw i) k).trans (Pi.single_apply ..)
    refine ⟨fun i => L (w i), fun i => h _ fun k => by rw [hw]; split_ifs <;> simp, fun v => ?_⟩
    obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm K
    have : L (v - ∑ i, φ i v • w i) = 0 := by_contra fun ne => hc.not_ge (by
      have := h ((c / L (v - ∑ i, φ i v • w i)) • (v - ∑ i, φ i v • w i)) (by simp [hw])
      rwa [map_smul, smul_eq_mul, div_mul_cancel₀ _ ne] at this)
    simpa [sub_eq_zero, mul_comm] using this
  obtain ⟨f, f0, le⟩ := Submodule.exists_le_ker_of_lt_top _ lt
  obtain ⟨c, rfl⟩ := (dotProductEquiv K _).surjective f
  obtain ⟨k, hk⟩ := Function.ne_iff.1 ((LinearEquiv.map_ne_zero_iff _).1 f0)
  match n with
  | 0 => exact k.elim0
  | n + 1 =>
    obtain ⟨i, hi⟩ := Finite.exists_max (‖c ·‖)
    obtain ⟨a, ha, e⟩ := hahn_banach L (fun j => φ (i.succAbove j)) fun v hv => h v ((Fin.forall_iff_succAbove i).2 ⟨by
      have : ∑ i, c i * φ i v = 0 := le ⟨v, rfl⟩
      rw [Fin.sum_univ_succAbove _ i] at this
      rw [← mul_le_mul_iff_right₀ ((norm_pos_iff.2 hk).trans_le (hi k)), ← norm_mul, eq_neg_of_add_eq_zero_left this, norm_neg]
      exact norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => norm_mul_le_of_le (hi _) (hv j), hv⟩)
    exact ⟨i.insertNth 0 a, by simp [Fin.forall_iff_succAbove i, ha], by simp [Fin.sum_univ_succAbove _ i, e]⟩

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (K) in
theorem exists_minor_near (f : ι ↪ κ) {c ρ : ℝ} (c1 : c < 1) (ρ0 : 0 ≤ ρ) (ρ1 : ρ < 1) : ∃ M > 1, ∃ c' < 1, ∀ (A : Matrix κ κ K) (B : ι → κ → K),
    c' ≤ ‖A.det‖ → (∀ i k, ‖A i k‖ ≤ M) → (∀ i k, ‖B i k‖ ≤ M) → (∀ i k, ‖B i k - A (f i) k‖ ≤ ρ * M) →
    ∃ k : ι → κ, c ≤ ‖(Matrix.of fun i j => B i (k j)).det‖ := by
  obtain ⟨d, h, d1⟩ := exists_between (max_lt c1 ρ1)
  rw [max_lt_iff] at h
  have ev {a b : ℝ} (h : a < b) (n : ℕ) := (show Continuous fun M : ℝ => a * M ^ n by fun_prop).tendsto 1 |>.eventually_lt_const (u := b) (by simpa)
  obtain ⟨M, M1, l1, l2⟩ := ((ev d1 (Fintype.card κ)).and (ev h.2 (Fintype.card ι + 1))).exists_gt
  have M0 := one_pos.trans M1
  refine ⟨M, M1, _, l1, fun A B le hA hB near => ?_⟩
  obtain ⟨k, hk⟩ := Hadamard.exists_minor A (univ.map f) M1.le hA
  let e : ι ≃ univ.map f := (Equiv.ofInjective f f.injective).trans (.subtypeEquivRight (by simp))
  rw [← Matrix.det_submatrix_equiv_self e, mul_comm] at hk
  have le : d ≤ ‖(A.submatrix f (k ∘ e)).det‖ := le_of_mul_le_mul_right (le.trans hk) (by positivity)
  have := Hadamard.norm_det_sub_le (.of fun i j => B i (k (e j))) (A.submatrix f (k ∘ e)) M1.le (mul_nonneg ρ0 M0.le) (fun _ _ => hB ..) (fun _ _ => hA ..) fun _ _ => near ..
  rw [norm_sub_rev, mul_assoc, ← pow_succ'] at this
  exact ⟨fun j => k (e j), not_lt.1 fun l => le.not_gt (by simpa only [sub_add_cancel] using (norm_add_le_max _ _).trans_lt (max_lt (this.trans_lt l2) (l.trans h.1)))⟩

theorem exists_solution (N : Matrix ι ι K) (le : ∀ i k, ‖N i k‖ ≤ 1) {a : K} (h : ‖a‖ ≤ ‖N.det‖) (i : ι) :
    ∃ v : ι → K, (∀ k, ‖v k‖ ≤ 1) ∧ ∀ i', ∑ k, N i' k * v k = if i' = i then a else 0 := by
  refine ⟨(a / N.det) • N.cramer (Pi.single i 1), fun k => (norm_mul_le_of_le ((norm_div _ _).trans_le (div_le_one_of_le₀ h (norm_nonneg _)))
    (Hadamard.norm_det_le (N.updateCol k (Pi.single i 1)) 1 fun x y => ?_)).trans (by simp), fun i' => ?_⟩
  · rw [Matrix.updateCol_apply, Pi.single_apply]; split_ifs <;> simp [le]
  · change N.mulVec ((a / N.det) • _) i' = _
    rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, div_mul_cancel_of_imp fun e => by simpa [e] using h]; simp [Pi.single_apply]

end ArtinSoluble.C.Deep
