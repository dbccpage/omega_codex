import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.RankinSelbergConvergence

open scoped BigOperators

noncomputable section
namespace GeneralLinearForms.GodementJacquet.GenericDualLatticePoint

theorem dense_rat_pi (r : ℕ) : Dense {y : Fin r → ℝ | ∀ j, ∃ q : ℚ, y j = q} := by
  have e : {y : Fin r → ℝ | ∀ j, ∃ q : ℚ, y j = q} =
      Set.pi Set.univ (fun _ => Set.range ((↑) : ℚ → ℝ)) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_range]
    exact forall_congr' fun j => exists_congr fun q => eq_comm
  rw [e]
  exact dense_pi _ (fun _ _ => Rat.denseRange_cast)

theorem isOpen_good {ι : Type*} [Finite ι] :
    IsOpen {s : ι → ℝ | (∀ i, s i ≠ 0) ∧ ∀ i j, i ≠ j → s i ≠ s j} := by
  have e : {s : ι → ℝ | (∀ i, s i ≠ 0) ∧ ∀ i j, i ≠ j → s i ≠ s j} =
      (⋂ i, {s : ι → ℝ | s i ≠ 0}) ∩ ⋂ i, ⋂ j, {s : ι → ℝ | i ≠ j → s i ≠ s j} := by
    ext s; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [e]
  refine (isOpen_iInter_of_finite fun i => isOpen_ne_fun (continuous_apply i) continuous_const).inter
    (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_)
  by_cases h : i = j
  · simp [h]
  · simpa [h] using isOpen_ne_fun (continuous_apply i) (continuous_apply j)

theorem good_nonempty {ι : Type*} [Fintype ι] :
    {s : ι → ℝ | (∀ i, s i ≠ 0) ∧ ∀ i j, i ≠ j → s i ≠ s j}.Nonempty := by
  classical
  refine ⟨fun i => ((Fintype.equivFin ι i : ℕ) : ℝ) + 1, fun i => by positivity, fun i j hij h => hij ?_⟩
  have h' : ((Fintype.equivFin ι i : ℕ) : ℝ) = ((Fintype.equivFin ι j : ℕ) : ℝ) := by
    simp only at h; linarith
  exact (Fintype.equivFin ι).injective (Fin.ext (by exact_mod_cast h'))

theorem lattice_pt {ι : Type*} [Fintype ι] {r : ℕ} (B : Module.Basis (Fin r) ℝ (ι → ℝ)) :
    ∃ s : ι → ℝ, (∀ i, s i ≠ 0) ∧ (∀ i j, i ≠ j → s i ≠ s j) ∧
      ∀ j, ∃ n : ℤ, ∑ i, s i * B j i = 2 * Real.pi * n := by
  classical
  let Φ : (ι → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
    { toFun := fun s j => ∑ i, s i * B j i
      map_add' := fun s t => by ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c s => by ext j; simp [mul_assoc, Finset.mul_sum] }
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro s hs
    have h0 : ∀ j, ∑ i, s i * B j i = 0 := fun j => congrFun hs j
    have key : ∑ i, s i * s i = ∑ j, B.repr s j * ∑ i, s i * B j i := by
      conv_lhs => enter [2, i, 2]; rw [← B.sum_repr s]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    have hss : ∑ i, s i * s i = 0 := by rw [key]; simp [h0]
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (s i))).1 hss
    funext i; exact mul_self_eq_zero.1 (h3 i (Finset.mem_univ i))
  have hsurj : Function.Surjective Φ := by
    have hd : Module.finrank ℝ (ι → ℝ) = Module.finrank ℝ (Fin r → ℝ) := by
      rw [Module.finrank_eq_card_basis B, Module.finrank_fin_fun, Fintype.card_fin]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1 hinj
  have hdense := (dense_rat_pi r).preimage (LinearMap.isOpenMap_of_finiteDimensional Φ hsurj)
  obtain ⟨s0, hgood, hq⟩ := hdense.inter_open_nonempty _ isOpen_good good_nonempty
  choose q hq using hq
  obtain ⟨D, hDpos, hdvd⟩ : ∃ D : ℕ, 0 < D ∧ ∀ j, (q j).den ∣ D :=
    ⟨∏ j, (q j).den, Finset.prod_pos (fun j _ => (q j).den_pos),
      fun j => Finset.dvd_prod_of_mem _ (Finset.mem_univ j)⟩
  have hD : (0 : ℝ) < D := by exact_mod_cast hDpos
  have hc : (2 * Real.pi * D) ≠ 0 := by have := Real.pi_pos; positivity
  refine ⟨fun i => 2 * Real.pi * D * s0 i, fun i => mul_ne_zero hc (hgood.1 i),
    fun i j hij h => hgood.2 i j hij (mul_left_cancel₀ hc h), fun j => ?_⟩
  obtain ⟨m, hm⟩ := hdvd j
  refine ⟨(q j).num * m, ?_⟩
  have h1 : ∑ i, s0 i * B j i = q j := hq j
  have h2 : ((q j : ℚ) : ℝ) * ((q j).den : ℝ) = ((q j).num : ℝ) := by
    exact_mod_cast Rat.mul_den_eq_num (q j)
  have hm' : (D : ℝ) = ((q j).den : ℝ) * (m : ℝ) := by exact_mod_cast hm
  calc ∑ i, 2 * Real.pi * D * s0 i * B j i = 2 * Real.pi * D * ∑ i, s0 i * B j i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    _ = 2 * Real.pi * (((q j).num * m : ℤ) : ℝ) := by
        rw [h1, hm']; push_cast; rw [← h2]; ring

theorem dot_int {ι : Type*} [Fintype ι] {r : ℕ} (s : ι → ℝ) (b : Fin r → ι → ℝ)
    (hb : ∀ j, ∃ n : ℤ, ∑ i, s i * b j i = 2 * Real.pi * n) (e : Fin r → ℤ) :
    ∃ n : ℤ, ∑ i, s i * (∑ j, e j • b j) i = 2 * Real.pi * n := by
  choose m hm using hb
  refine ⟨∑ j, e j * m j, ?_⟩
  have h1 : ∀ i, (∑ j, e j • b j) i = ∑ j, (e j : ℝ) * b j i := fun i => by
    simp [Finset.sum_apply, zsmul_eq_mul]
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 : ∑ i, s i * ((e j : ℝ) * b j i) = (e j : ℝ) * ∑ i, s i * b j i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2, hm j]; ring

end GeneralLinearForms.GodementJacquet.GenericDualLatticePoint
