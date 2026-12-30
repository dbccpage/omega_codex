import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.StepStatements

namespace AbsoluteGrothendieck.ConstantClassPlane.Orth
noncomputable section

section Norm
variable {Φ : Type} [NormedField Φ] {R : ℕ} {N : (Fin R → Φ) → ℝ}
  (hN1 : ∀ (c : Φ) v, N (c • v) = ‖c‖ * N v) (hN2 : ∀ v w, N (v + w) ≤ max (N v) (N w))
include hN1

theorem or_N0 : N 0 = 0 := by
  have h := hN1 0 0
  simpa using h

theorem vectorNorm_neg (v : Fin R → Φ) : N (-v) = N v := by
  have h := hN1 (-1) v
  simpa using h

include hN2

theorem norm_sub_le_max_vector (v w : Fin R → Φ) : N (v - w) ≤ max (N v) (N w) := by
  rw [sub_eq_add_neg]
  have h := hN2 v (-w)
  rwa [vectorNorm_neg hN1] at h

theorem vectorNorm_sum_le {ι : Type} (s : Finset ι) (f : ι → Fin R → Φ) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ i ∈ s, N (f i) ≤ M) : N (∑ i ∈ s, f i) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [or_N0 hN1, hM]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hN2 _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

end Norm

section Sep
variable {Φ : Type} [NormedField Φ] {R : ℕ} {N : (Fin R → Φ) → ℝ}

theorem or_form {m : ℕ} {e : Fin (m + 1) → Fin R → Φ} (he : LinearIndependent Φ e) :
    ∃ L : (Fin R → Φ) →ₗ[Φ] Φ, L (e (Fin.last m)) = 1 ∧ ∀ j : Fin m, L (e (Fin.castSucc j)) = 0 := by
  classical
  let B := Module.Basis.span he
  obtain ⟨L, hL⟩ := LinearMap.exists_extend (B.coord (Fin.last m))
  have key : ∀ i, L (e i) = if i = Fin.last m then 1 else 0 := by
    intro i
    have h1 : (B i : Fin R → Φ) = e i := by
      rw [show B i = _ from Module.Basis.span_apply he i]
    have h2 : L (e i) = B.coord (Fin.last m) (B i) := by
      rw [← hL, LinearMap.comp_apply, Submodule.subtype_apply, h1]
    rw [h2, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  refine ⟨L, by simpa using key (Fin.last m), fun j => ?_⟩
  rw [key]
  simp [Fin.castSucc_ne_last]

theorem or_sep
    (hc : ∃ c1 : ℝ, 0 < c1 ∧ ∀ v, c1 * ‖v‖ ≤ N v) {m : ℕ} {e : Fin (m + 1) → Fin R → Φ}
    (he : LinearIndependent Φ e) : ∃ δ : ℝ, 0 < δ ∧
      ∀ x : Fin m → Φ, δ ≤ N (e (Fin.last m) - ∑ j, x j • e (Fin.castSucc j)) := by
  classical
  obtain ⟨c1, hc1, hcN⟩ := hc
  obtain ⟨L, hL1, hL0⟩ := or_form he
  set M : ℝ := ∑ r : Fin R, ‖L (fun j => if r = j then 1 else 0)‖ with hMdef
  have hM : 0 ≤ M := Finset.sum_nonneg fun r _ => norm_nonneg _
  have hLw : ∀ w : Fin R → Φ, ‖L w‖ ≤ ‖w‖ * M := by
    intro w
    rw [LinearMap.pi_apply_eq_sum_univ L w, hMdef, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (norm_le_pi_norm w r) (norm_nonneg _)
  refine ⟨c1 / (M + 1), by positivity, fun x => ?_⟩
  set w := e (Fin.last m) - ∑ j, x j • e (Fin.castSucc j)
  have hw1 : L w = 1 := by
    simp [w, map_sub, map_sum, hL1, hL0]
  have h1 : 1 ≤ ‖w‖ * (M + 1) := by
    have := hLw w
    rw [hw1, norm_one] at this
    nlinarith [norm_nonneg w]
  rw [div_le_iff₀ (by positivity)]
  nlinarith [hcN w]

end Sep

end
end AbsoluteGrothendieck.ConstantClassPlane.Orth
