import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.TraceDeterminantStatements

noncomputable section
namespace ProPGrothendieck.IR
open Matrix

private lemma eq_zero_of_sum_trace_mul_eq_zero {K I : Type} [Field K] [Fintype I] {r : ℕ} (a : I → Matrix (Fin r) (Fin r) K)
    (h : ∀ b : I → Matrix (Fin r) (Fin r) K, ∑ i, (a i * b i).trace = 0) : a = 0 := by
  classical
  funext i
  ext j k
  have := h (Pi.single i (single k j 1))
  rw [Finset.sum_eq_single i] at this
  · simpa [trace_mul_single] using this
  · intro l _ hl
    simp [Pi.single_eq_of_ne hl]
  · simp

private lemma b1_col {K : Type} [Field K] {r : ℕ} (m : Matrix (Fin r) (Fin r) K) (j z : Fin r) :
    m * single j z 1 = ∑ k, m k j • single k z (1 : K) := by
  ext a b
  by_cases hb : z = b
  · subst hb
    simp [Matrix.sum_apply, single_apply]
  · simp [Matrix.sum_apply, hb, mul_single_apply_of_ne _ _ _ _ _ (Ne.symm hb)]

private lemma b1_row {K : Type} [Field K] {r : ℕ} (m : Matrix (Fin r) (Fin r) K) (k z : Fin r) :
    single z k 1 * m = ∑ j, m k j • single z j (1 : K) := by
  ext a b
  by_cases hb : z = a
  · subst hb
    simp [Matrix.sum_apply, single_apply]
  · simp [Matrix.sum_apply, hb, single_mul_apply_of_ne _ _ _ _ _ (Ne.symm hb)]

theorem b1_holds : B1 := by
  intro K N I _ _ _ r ρ D hs hD ht i
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨0, fun u => Subsingleton.elim _ _⟩
  let z : Fin r := ⟨0, hr⟩
  let P := Finsupp.linearCombination K (fun u i => ρ i u : N → I → Matrix (Fin r) (Fin r) K)
  let Q := Finsupp.linearCombination K (fun u i => D i u : N → I → Matrix (Fin r) (Fin r) K)
  have hP : LinearMap.range P = ⊤ := by rw [Finsupp.range_linearCombination]; exact hs
  have h1 : ∀ c v, ∑ i, (Q c i * ρ i v).trace + ∑ i, (P c i * D i v).trace = 0 := by
    intro c v
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      simp only [map_add, Pi.add_apply, add_mul, trace_add, Finset.sum_add_distrib]
      linear_combination hf + hg
    | single u a =>
      have := ht (u * v)
      simp only [hD, trace_add, Finset.sum_add_distrib] at this
      simp only [P, Q, Finsupp.linearCombination_single, Pi.smul_apply, smul_mul_assoc, trace_smul, smul_eq_mul, ← Finset.mul_sum]
      linear_combination a * this
  have h2 : ∀ c, P c = 0 → Q c = 0 := by
    intro c hc
    refine eq_zero_of_sum_trace_mul_eq_zero _ fun b => ?_
    have hb : b ∈ Submodule.span K (Set.range fun u i => ρ i u) := hs ▸ Submodule.mem_top
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, rfl⟩ := hx
      simpa [hc] using h1 c v
    | zero => simp
    | add x y _ _ hx hy => simp only [Pi.add_apply, mul_add, trace_add, Finset.sum_add_distrib, hx, hy, add_zero]
    | smul a x _ hx => simp only [Pi.smul_apply, mul_smul_comm, trace_smul, ← Finset.smul_sum, hx, smul_zero]
  obtain ⟨s, hs'⟩ := P.exists_rightInverse_of_surjective hP
  let δ := Q ∘ₗ s
  have h3 : ∀ u, δ (fun i => ρ i u) = fun i => D i u := by
    intro u
    have e : P (s fun i => ρ i u) = fun i => ρ i u := LinearMap.congr_fun hs' _
    have := h2 (s (fun i => ρ i u) - Finsupp.single u 1) (by rw [map_sub, e]; simp [P])
    rw [map_sub, sub_eq_zero] at this
    simpa [δ, Q] using this
  have h4 : ∀ u b, δ ((fun i => ρ i u) * b) i = D i u * b i + ρ i u * δ b i := by
    intro u b
    have hb : b ∈ Submodule.span K (Set.range fun u i => ρ i u) := hs ▸ Submodule.mem_top
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, rfl⟩ := hx
      have : ((fun i => ρ i u) * fun i => ρ i v) = fun i => ρ i (u * v) := by
        funext l; simp
      rw [this, h3, h3]
      exact hD i u v
    | zero => simp
    | add x y _ _ hx hy => simp only [Pi.add_apply, mul_add, map_add, hx, hy]; abel
    | smul a x _ hx => simp only [Pi.smul_apply, mul_smul_comm, map_smul, hx, smul_add]
  let W : Fin r → Matrix (Fin r) (Fin r) K := fun j => δ (Pi.single i (single j z 1)) i
  refine ⟨∑ j, W j * single z j 1, fun u => ?_⟩
  have h5 : ∀ j, ∑ k, ρ i u k j • W k = D i u * single j z 1 + ρ i u * W j := by
    intro j
    have e : (fun i => ρ i u) * Pi.single i (single j z (1 : K)) = ∑ k, ρ i u k j • (Pi.single i (single k z (1 : K)) : I → _) := by
      funext l
      by_cases hl : l = i
      · subst hl
        simp only [Pi.mul_apply, Pi.single_eq_same, Finset.sum_apply, Pi.smul_apply, b1_col]
      · simp [Pi.single_eq_of_ne hl]
    have := h4 u (Pi.single i (single j z 1))
    rw [e, map_sum] at this
    simpa only [map_smul, Finset.sum_apply, Pi.smul_apply, Pi.single_eq_same] using this
  have h6 : ∑ j : Fin r, single j z (1 : K) * single z j (1 : K) = 1 := by
    simp only [single_mul_single_same, mul_one]
    exact sum_single_one
  have h7 : (∑ j, W j * single z j 1) * ρ i u = ∑ j, (∑ k, ρ i u k j • W k) * single z j 1 := by
    simp only [Finset.sum_mul, mul_assoc, b1_row, Finset.mul_sum, mul_smul_comm, smul_mul_assoc]
    exact Finset.sum_comm
  rw [h7]
  simp only [h5, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, h6]
  simp

end ProPGrothendieck.IR
