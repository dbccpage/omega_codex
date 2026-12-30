import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.CuspNormalizer

noncomputable section
namespace ProPGrothendieck.IR.J2
open Module
theorem exists_finsupp_linearExtension_eq {C G : Type} [Field C] [Group G] (O : Subgroup G) {k : ℕ} (c : Fin k → C) {x m : Fin k → G} {y : G} (hx : ∀ i, x i ∈ O) (hm : ∀ i, m i ∈ O) (hy : y ∈ O) :
    ∃ a : G →₀ C, (∀ z ∈ a.support, z ∈ O) ∧ ∀ (W : Type) [AddCommGroup W] [Module C W] (f : G → W), ex f a = f y - f 1 - ∑ i, c i • (f (m i) - f y - f (x i) + f 1) := by
  have s : ∀ z ∈ O, Finsupp.single z (1 : C) ∈ Finsupp.supported C C (O : Set G) := fun z o => Finsupp.single_mem_supported C 1 o
  refine ⟨_, sub_mem (sub_mem (s y hy) (s 1 O.one_mem)) (sum_mem (t := Finset.univ) fun i _ => Submodule.smul_mem _ (c i) (add_mem (sub_mem (sub_mem (s _ (hm i)) (s y hy)) (s _ (hx i))) (s 1 O.one_mem))),
    fun W _ _ f => ?_⟩
  simp only [ex, map_sub, map_sum, map_smul, map_add, Finsupp.linearCombination_single, one_smul]
theorem v3_holds : ProPGrothendieck.IR.J2.V3 := by
  intro p _ g n X O _ _ W _ _ _ ρ ⟨_, r1, r2⟩ nt
  obtain ⟨k, c, t, e⟩ := Submodule.mem_span_set'.1 (nt O le_rfl)
  choose x hx ht using fun i => (t i).2
  replace e : ∑ i, c i • (ρ (x i) - 1) = 1 := by simpa only [← ht] using e
  have kl : ∀ (m : Fin k → X.F) y, (∀ i, m i ∈ O) → y ∈ O → ∑ i, c i • (ρ (m i) - ρ y - ρ (x i) + 1) = ρ y - 1 → ∃ a, KillsModuleAndUnit O ρ a ∧
      ∀ (V : Type) [AddCommGroup V] [Module ℂ_[p] V] (f : X.F → V), ex f a = f y - f 1 - ∑ i, c i • (f (m i) - f y - f (x i) + f 1) := fun m y a b h =>
    (exists_finsupp_linearExtension_eq O.toSubgroup c hx a b).imp fun _ o => ⟨⟨o.1, by rw [o.2, r1, h, sub_self], by simp [o.2]⟩, o.2⟩
  refine ⟨fun v K ⟨_, cv⟩ h => ⟨∑ i, c i • v (x i), fun y o => ?_⟩, fun v ⟨_, cv⟩ h => ⟨-∑ i, c i • v (x i) ∘ₗ ρ (x i), fun y o => ?_⟩⟩
  · obtain ⟨a, a1, a2⟩ := kl (y * x ·) y (fun i => mul_mem o (hx i)) o (by
      rw [← mul_one (ρ y - 1), ← e, Finset.mul_sum, e]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, r2 y o _ (hx i)]; congr 1; noncomm_ring)
    have v1 : v 1 = 0 := by simpa [r1] using cv 1 O.one_mem 1 O.one_mem
    convert h a a1 using 1
    rw [a2, v1, sub_zero, map_sum, ← Finset.sum_sub_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [cv y o _ (hx i), map_smul, ← smul_sub, add_sub_cancel_left, add_zero])
  · obtain ⟨a, a1, a2⟩ := kl (x · * y) y (fun i => mul_mem (hx i) o) o (by
      rw [← one_mul (ρ y - 1), ← e, Finset.sum_mul, e]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_mul_assoc, r2 _ (hx i) y o]; congr 1; noncomm_ring)
    replace cv : ∀ a ∈ O, ∀ b ∈ O, v (a * b) = v a + v b ∘ₗ ρ a⁻¹ := cv
    have iv : ∀ a ∈ O, ∀ w, ρ a⁻¹ (ρ a w) = w := fun a m w => by rw [← End.mul_apply, ← r2 _ (inv_mem m) a m, inv_mul_cancel, r1, End.one_apply]
    have v1 : v 1 = 0 := by simpa [r1, End.one_eq_id] using cv 1 O.one_mem 1 O.one_mem
    ext w
    obtain ⟨w, rfl⟩ : ∃ u, w = ρ y u := ⟨_, by simpa using (iv _ (inv_mem o) w).symm⟩
    have := LinearMap.congr_fun ((a2 _ _).symm.trans (h a a1)) w
    simp only [cv _ (hx _) y o, r2 _ (hx _) y o, v1, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, End.mul_apply,
      iv _ (hx _), add_sub_cancel_right, add_zero, sub_zero, sub_eq_zero, smul_sub, Finset.sum_sub_distrib] at this
    show _ = (-∑ i, c i • v (x i) ∘ₗ ρ (x i)) (ρ y⁻¹ (ρ y w)) - (-∑ i, c i • v (x i) ∘ₗ ρ (x i)) (ρ y w)
    simp only [this, iv y o, LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, neg_sub_neg]
end ProPGrothendieck.IR.J2
