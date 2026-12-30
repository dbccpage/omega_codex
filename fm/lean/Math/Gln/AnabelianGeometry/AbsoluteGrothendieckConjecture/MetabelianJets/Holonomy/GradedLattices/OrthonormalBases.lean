import Mathlib

namespace AbsoluteGrothendieck.TM.HolonomyTower.Lat
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {h : ℕ}

theorem exists_supNorm_orthonormal_basis (n : ℕ) : ∀ E : Submodule K (Fin h → K), Module.finrank K E = n →
    ∃ e : Fin n → Fin h → K, (∀ j, e j ∈ E ∧ ‖e j‖ ≤ 1) ∧ ∀ (a : Fin n → K) j, ‖a j‖ ≤ ‖∑ l, a l • e l‖ := by
  induction n with
  | zero => intro E _; exact ⟨Fin.elim0, fun j => j.elim0, fun _ j => j.elim0⟩
  | succ n ih =>
    intro E hE
    have hne : E ≠ ⊥ := by
      rintro rfl
      simp at hE
    obtain ⟨x, hxE, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨j1, hj1⟩ := Function.ne_iff.1 hx
    obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image Finset.univ (fun j => ‖x j‖) ⟨j1, Finset.mem_univ _⟩
    have hx0 : x j0 ≠ 0 := by
      intro h0
      have := hj0 j1 (Finset.mem_univ _)
      rw [h0, norm_zero] at this
      exact hj1 (norm_le_zero_iff.1 this)
    set e0 : Fin h → K := (x j0)⁻¹ • x with he0
    have h01 : e0 j0 = 1 := by simp [he0, hx0]
    have h0E : e0 ∈ E := E.smul_mem _ hxE
    have h0n : ‖e0‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
      simp only [he0, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv]
      rw [inv_mul_le_iff₀ (norm_pos_iff.2 hx0), mul_one]
      exact hj0 j (Finset.mem_univ _)
    let f : E →ₗ[K] K := (LinearMap.proj j0 : (Fin h → K) →ₗ[K] K).comp E.subtype
    have hr : LinearMap.range f = ⊤ := by
      refine LinearMap.range_eq_top.2 fun t => ⟨t • ⟨e0, h0E⟩, ?_⟩
      simp [f, h01]
    have hk : Module.finrank K ((LinearMap.ker f).map E.subtype) = n := by
      have := LinearMap.finrank_range_add_finrank_ker f
      rw [hr, finrank_top, Module.finrank_self, hE] at this
      rw [Submodule.finrank_map_subtype_eq]; omega
    obtain ⟨e, he, hb⟩ := ih _ hk
    have hz : ∀ j, e j ∈ E ∧ e j j0 = 0 := by
      intro j
      obtain ⟨y, hy, hye⟩ := (he j).1
      rw [← hye]
      exact ⟨y.2, hy⟩
    refine ⟨Fin.cons e0 e, fun j => ?_, fun a j => ?_⟩
    · refine Fin.cases ⟨h0E, h0n⟩ (fun j => ⟨(hz j).1, (he j).2⟩) j
    · set s := ∑ l, a l • (Fin.cons e0 e : Fin (n + 1) → Fin h → K) l with hs
      have hs' : s = a 0 • e0 + ∑ l : Fin n, a l.succ • e l := by rw [hs, Fin.sum_univ_succ]; simp
      have h1 : ‖a 0‖ ≤ ‖s‖ := by
        have : s j0 = a 0 := by rw [hs']; simp [Finset.sum_apply, h01, fun j => (hz j).2]
        rw [← this]; exact norm_le_pi_norm s j0
      refine Fin.cases h1 (fun j => ?_) j
      refine (hb (fun l => a l.succ) j).trans ?_
      have : ∑ l : Fin n, a l.succ • e l = s + -(a 0 • e0) := by rw [hs']; abel
      rw [this]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl ?_)
      rw [norm_neg, norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) h0n).trans h1

theorem lt_dense (D : Set K) (hD : Dense D) (S : Set (Fin h → K)) (h0 : (0 : Fin h → K) ∈ S)
    (hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) (hs : ∀ a ∈ D, ∀ x ∈ S, a • x ∈ S) :
    ∀ x ∈ Submodule.span K S, x ∈ closure S := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact subset_closure hx
  | zero => exact subset_closure h0
  | add x y _ _ hx hy =>
    exact map_mem_closure₂ (f := fun a b : Fin h → K => a + b) continuous_add hx hy hadd
  | smul a x _ hx =>
    exact map_mem_closure₂ (f := fun (a : K) (b : Fin h → K) => a • b) continuous_smul (hD a) hx hs

theorem lt_on (D : Set K) (hD : Dense D) (S : Set (Fin h → K)) (h0 : (0 : Fin h → K) ∈ S)
    (hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) (hs : ∀ a ∈ D, ∀ x ∈ S, a • x ∈ S) :
    ∃ (n : ℕ) (e : Fin n → Fin h → K), (∀ j, e j ∈ S ∧ ‖e j‖ ≤ 1) ∧
      (∀ (a : Fin n → K) j, ‖a j‖ ≤ ‖∑ l, a l • e l‖) ∧ ∀ x ∈ S, ∃ a : Fin n → K, x = ∑ l, a l • e l := by
  obtain ⟨e, he, hb⟩ := exists_supNorm_orthonormal_basis _ (Submodule.span K S) rfl
  have : ∀ j, ∃ y ∈ S, ‖y - e j‖ < 1 / 2 := by
    intro j
    obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 (lt_dense D hD S h0 hadd hs _ (he j).1) (1 / 2) (by norm_num)
    exact ⟨y, hy, by rwa [dist_comm, dist_eq_norm] at hd⟩
  choose y hy hd using this
  have key : ∀ (a : Fin _ → K) j, ‖a j‖ ≤ ‖∑ l, a l • y l‖ := by
    intro a j
    refine (norm_le_pi_norm a j).trans ?_
    have h1 : ‖a‖ ≤ ‖∑ l, a l • e l‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (hb a)
    have h2 : ‖∑ l, a l • (e l - y l)‖ ≤ ‖a‖ / 2 := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun l _ => ?_
      rw [norm_smul, norm_sub_rev, div_eq_mul_one_div]
      exact mul_le_mul (norm_le_pi_norm a l) (hd l).le (norm_nonneg _) (norm_nonneg _)
    have h3 : ∑ l, a l • e l = ∑ l, a l • y l + ∑ l, a l • (e l - y l) := by
      rw [← Finset.sum_add_distrib]; simp [smul_sub]
    rw [h3] at h1
    have h4 := h1.trans (IsUltrametricDist.norm_add_le_max _ _)
    rcases le_max_iff.1 h4 with h5 | h5
    · exact h5
    · have := norm_nonneg (∑ l, a l • y l)
      linarith
  refine ⟨_, y, fun j => ⟨hy j, ?_⟩, key, fun x hx => ?_⟩
  · have : y j = (y j - e j) + e j := by abel
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by linarith [hd j]) (he j).2)
  · have hli : LinearIndependent K y := by
      refine Fintype.linearIndependent_iff.2 fun a ha j => ?_
      have := key a j
      rw [ha, norm_zero] at this
      exact norm_le_zero_iff.1 this
    have hsp : Submodule.span K (Set.range y) = Submodule.span K S := by
      refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono ?_) ?_
      · rintro _ ⟨j, rfl⟩; exact hy j
      · rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hx' : x ∈ Submodule.span K (Set.range y) := by rw [hsp]; exact Submodule.subset_span hx
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hx'
    exact ⟨a, ha.symm⟩

end AbsoluteGrothendieck.TM.HolonomyTower.Lat
