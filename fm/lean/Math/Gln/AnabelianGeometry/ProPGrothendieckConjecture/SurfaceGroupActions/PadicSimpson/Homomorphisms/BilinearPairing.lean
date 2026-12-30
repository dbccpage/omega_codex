import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GraphClassStatements

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
section
variable {C : Type} [NormedField C] [IsUltrametricDist C]
theorem exists_small_extension_of_functional {ι : Type} [Fintype ι] (φ : (ι → C) →ₗ[C] C) (η : ℝ) (d : ℕ) : ∀ K : Submodule C (ι → C), Module.finrank C K = d →
    (∀ a ∈ K, ‖a‖ ≤ 1 → ‖φ a‖ ≤ η) → ∃ c : ι → C, ‖c‖ ≤ η ∧ ∀ a ∈ K, φ a = ∑ i, c i * a i := by
  classical
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro K hd h
  have h0 : 0 ≤ η := by simpa using h 0 K.zero_mem (by simp)
  by_cases hK : K = ⊥
  · exact ⟨0, by simpa, fun a m => by rw [hK, Submodule.mem_bot] at m; simp [m]⟩
  obtain ⟨b, hb, nb⟩ := (Submodule.ne_bot_iff K).1 hK
  obtain ⟨j, hj⟩ := Function.ne_iff.1 nb
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖b i‖) ⟨j, by simp⟩
  have bi : b i ≠ 0 := norm_pos_iff.1 ((norm_pos_iff.2 hj).trans_le (hi j (by simp)))
  obtain ⟨a, ha, a1, an⟩ : ∃ a ∈ K, a i = 1 ∧ ∀ k, ‖a k‖ ≤ 1 := ⟨(b i)⁻¹ • b, K.smul_mem _ hb, by simp [bi], fun k => by
    simpa [inv_mul_le_iff₀ (norm_pos_iff.2 bi)] using hi k (by simp)⟩
  have lt : K ⊓ LinearMap.ker (LinearMap.proj i) < K := lt_of_le_of_ne inf_le_left fun e => by
    rw [← e] at ha; simpa [a1] using ha.2
  obtain ⟨c, hc, e⟩ := ih _ (hd ▸ Submodule.finrank_lt_finrank_of_lt lt) (K ⊓ LinearMap.ker (LinearMap.proj i)) rfl fun x m => h x m.1
  refine ⟨c + Pi.single i (φ a - ∑ k, c k * a k), (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hc ?_), fun x m => ?_⟩
  · rw [Pi.norm_single, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h a ha ((pi_norm_le_iff_of_nonneg zero_le_one).2 an)) ?_)
    rw [norm_neg]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun k _ => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (an k)).trans ((norm_le_pi_norm c k).trans hc)
  · have := e (x - x i • a) ⟨K.sub_mem m (K.smul_mem _ ha), by simp [a1]⟩
    simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib] at this
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have s : ∑ k, c k * (x i * a k) = (∑ k, c k * a k) * x i := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [s] at this
    linear_combination this
end
def symplecticPairingForm (C : Type) [Field C] (g : ℕ) : LinearMap.BilinForm C (Ix g → C) := LinearMap.mk₂ C sy
  (fun a b c => by simp only [sy, Pi.add_apply, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring)
  (fun a b c => by simp only [sy, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring)
  (fun a b c => by simp only [sy, Pi.add_apply, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring)
  (fun a b c => by simp only [sy, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring)
theorem symplecticPairingForm_apply {C : Type} [Field C] {g : ℕ} (a b : Ix g → C) : symplecticPairingForm C g a b = sy a b := rfl
theorem sy_swap_eq_sum_mul {C : Type} [Field C] {g : ℕ} (a c : Ix g → C) : sy a (Sum.elim (fun k => -c (.inr k)) fun k => c (.inl k)) = ∑ i, c i * a i := by
  simp only [sy, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
theorem symplecticPairingForm_isAlt (C : Type) [Field C] (g : ℕ) : (symplecticPairingForm C g).IsAlt := fun a => by
  simp only [symplecticPairingForm_apply, sy]; exact Finset.sum_eq_zero fun _ _ => by ring
theorem symplecticPairingForm_nondegenerate (C : Type) [Field C] (g : ℕ) : (symplecticPairingForm C g).Nondegenerate := by
  classical
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft (symplecticPairingForm_isAlt C g).isRefl).2 fun a h => funext fun i => ?_
  simpa [Pi.single_apply] using (sy_swap_eq_sum_mul a (Pi.single i 1)).symm.trans (h _)
theorem isotropicSubspace_holds : IsotropicSubspaceStatement := by
  intro C _ _ g K h
  have le : K ≤ (symplecticPairingForm C g).orthogonal K := fun b hb a ha => h a ha b hb
  have e := LinearMap.BilinForm.finrank_orthogonal (symplecticPairingForm_nondegenerate C g) K
  have l := Submodule.finrank_mono le
  have l' := K.finrank_le
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at e l'
  refine ⟨by omega, fun d w η hw => ?_⟩
  have eq := Submodule.eq_of_le_of_finrank_le le (by omega)
  obtain ⟨c, hc, k⟩ := exists_small_extension_of_functional ((symplecticPairingForm C g).flip w) η _ K rfl hw
  refine ⟨w - Sum.elim (fun k => -c (.inr k)) fun k => c (.inl k), ?_, ?_⟩
  · rw [eq]
    intro a ha
    change symplecticPairingForm C g a _ = 0
    rw [map_sub, symplecticPairingForm_apply a (Sum.elim _ _), sy_swap_eq_sum_mul, ← k a ha]
    exact sub_self _
  · rw [sub_sub_cancel, pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hc)]
    rintro (i | i)
    · simpa using (norm_le_pi_norm c _).trans hc
    · simpa using (norm_le_pi_norm c _).trans hc
end ProPGrothendieck.PadicSimpsonCocycles
