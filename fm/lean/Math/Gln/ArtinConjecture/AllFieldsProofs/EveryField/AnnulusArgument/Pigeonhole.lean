import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.CoefficientLiftEvaluation

section Pig
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra (ZMod p) k] {n : ℕ}

theorem exists_trace_zero (hN : ((n + 1 : ℕ) : k) ≠ 0) (f : Module.Dual k (Matrix (Fin (n + 1)) (Fin (n + 1)) k)) (h1 : f 1 = 0) {Z : (Matrix (Fin (n + 1)) (Fin (n + 1)) k)}
    (hZ : f Z ≠ 0) : ∃ E : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod p), E.trace = 0 ∧
      f (E.map (algebraMap (ZMod p) k)) ≠ 0 := by
  by_contra H
  push Not at H
  have hmap : ∀ E : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod p),
      E.map (algebraMap (ZMod p) k) = (algebraMap (ZMod p) k).mapMatrix E := fun E => rfl
  have hs : ∀ a b, f (Matrix.single a b 1) = if a = b then f (Matrix.single 0 0 1) else 0 := by
    intro a b
    split_ifs with hab
    · subst hab
      have := H (Matrix.single a a 1 - Matrix.single 0 0 1) (by
        rw [Matrix.trace_sub, Matrix.trace_single_eq_same, Matrix.trace_single_eq_same, sub_self])
      rw [hmap, map_sub, map_sub, sub_eq_zero] at this
      simpa [Matrix.map_single] using this
    · have := H (Matrix.single a b 1) (Matrix.trace_single_eq_of_ne a b 1 hab)
      simpa [Matrix.map_single] using this
  have hκ : f (Matrix.single 0 0 1) = 0 := by
    rw [← Matrix.sum_single_one, map_sum] at h1
    rw [Finset.sum_congr rfl (fun a _ => by rw [hs a a, if_pos rfl])] at h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left (by simpa using hN)
  apply hZ
  rw [Matrix.matrix_eq_sum_single Z]
  simp only [map_sum]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  rw [show Matrix.single a b (Z a b) = Z a b • Matrix.single a b 1 by rw [Matrix.smul_single, smul_eq_mul, mul_one],
    map_smul, hs]
  split_ifs <;> simp [hκ]

theorem pigeon {G : Type} {r N : ℕ} (hr : r ≤ N) (hN : ((n + 1 : ℕ) : k) ≠ 0) (u : G → Fin r → k)
    (w : Fin (N + 1) → G → (Matrix (Fin (n + 1)) (Fin (n + 1)) k)) (Abar : Submodule k (Matrix (Fin (n + 1)) (Fin (n + 1)) k)) (h1 : (1 : (Matrix (Fin (n + 1)) (Fin (n + 1)) k)) ∈ Abar)
    (hsurj : ∀ X : Fin (N + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod p), (∀ i, (X i).trace = 0) →
      ∃ g, ∀ i, w i g = (X i).map (algebraMap (ZMod p) k)) :
    ∃ i, ∀ Z : (Matrix (Fin (n + 1)) (Fin (n + 1)) k), Z ∈ Abar ⊔ (LinearMap.ker (Finsupp.linearCombination k u)).map
      (Finsupp.linearCombination k (w i)) := by
  by_contra H
  push Not at H
  choose Z hZ using H
  have hf : ∀ i, ∃ f : Module.Dual k (Matrix (Fin (n + 1)) (Fin (n + 1)) k), f (Z i) ≠ 0 ∧ ∀ x ∈ Abar ⊔ (LinearMap.ker (Finsupp.linearCombination k u)).map
      (Finsupp.linearCombination k (w i)), f x = 0 := by
    intro i
    obtain ⟨f, hf1, hf2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (hZ i) inferInstance
    exact ⟨f, hf1, fun x hx => by
      have := Submodule.mem_map_of_mem (f := f) hx
      rw [hf2] at this; simpa using this⟩
  choose f hfZ hfv using hf
  set Lu := Finsupp.linearCombination k u
  have hμ : ∀ i, ∃ μ : Module.Dual k (Fin r → k), ∀ c, f i (Finsupp.linearCombination k (w i) c) = μ (Lu c) := by
    intro i
    set lam := (f i).comp (Finsupp.linearCombination k (w i))
    have hker : LinearMap.ker Lu ≤ LinearMap.ker lam := fun c hc => by
      simp only [LinearMap.mem_ker, lam, LinearMap.comp_apply]
      exact hfv i _ (Submodule.mem_sup_right (Submodule.mem_map_of_mem hc))
    set q := (LinearMap.ker Lu).liftQ lam hker
    set ν := q.comp (Lu.quotKerEquivRange.symm : LinearMap.range Lu →ₗ[k] _)
    obtain ⟨μ, hμ⟩ := LinearMap.exists_extend ν
    refine ⟨μ, fun c => ?_⟩
    have := congrArg (fun F => F ⟨Lu c, LinearMap.mem_range_self Lu c⟩) hμ
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at this
    rw [this]
    simp [ν, q, lam, LinearMap.quotKerEquivRange_symm_apply_image]
  choose μ hμ using hμ
  have hdep : ¬ LinearIndependent k μ := fun hli => by
    have := hli.fintype_card_le_finrank
    rw [Fintype.card_fin, Subspace.dual_finrank_eq, Module.finrank_fin_fun] at this
    omega
  obtain ⟨a, ha, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1 hdep
  have hzero : ∀ g, ∑ i, a i * f i (w i g) = 0 := by
    intro g
    have := congrArg (fun F => F (Lu (Finsupp.single g 1))) ha
    simp only [LinearMap.zero_apply] at this
    rw [← this, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply, smul_eq_mul, ← hμ i]; simp
  obtain ⟨E, hE, hfE⟩ := exists_trace_zero (p := p) hN (f i₀) (hfv i₀ 1 (Submodule.mem_sup_left h1)) (hfZ i₀)
  obtain ⟨g, hg⟩ := hsurj (fun i => if i = i₀ then E else 0) (fun i => by split_ifs <;> simp [hE])
  have := hzero g
  rw [Finset.sum_eq_single i₀ (fun i _ hi => by rw [hg i, if_neg hi]; simp) (by simp), hg i₀, if_pos rfl] at this
  exact (mul_ne_zero hi₀ hfE) this

end Pig
end ArtinAllFieldsProofs.CoefficientLiftEvaluation
