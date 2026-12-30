import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Examples.Statement

namespace AbsoluteGrothendieck.ResiduesAndForms.C.NondegenerateWitnesses

theorem existsIsotropyData_mem (i : Fin 2) (v : Fin 2 → ℚ) :
    v ∈ (ℚ ∙ (Pi.single i 1 : Fin 2 → ℚ)) ↔ ∀ j, j ≠ i → v j = 0 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩ j hj
    simp [hj]
  · intro h
    refine ⟨v i, funext fun j => ?_⟩
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, h j hj]

theorem existsIsotropyData_ne (i : Fin 2) : (Pi.single i 1 : Fin 2 → ℚ) ≠ 0 := by
  intro h
  have := congrFun h i
  simp at this

theorem existsIsotropyData_sup {N : Type} [AddCommGroup N] [Module ℚ N] (Nx : Fin 2 → Submodule ℚ N)
    (i : Fin 2) : Nx i = ⨆ x, Nx i ⊓ Nx x :=
  le_antisymm (le_iSup_of_le i (le_inf le_rfl le_rfl)) (iSup_le fun _ => inf_le_left)

theorem existsIsotropyData_int :
    DirectSum.IsInternal (fun i : Fin 2 => (ℚ ∙ (Pi.single i 1 : Fin 2 → ℚ))) := by
  rw [DirectSum.isInternal_submodule_iff_isCompl _ (i := 0) (j := 1) (by decide)
    (by ext k; fin_cases k <;> simp)]
  refine ⟨Submodule.disjoint_def.mpr fun v h0 h1 => ?_, codisjoint_iff.mpr ?_⟩
  · rw [existsIsotropyData_mem] at h0 h1
    funext j
    fin_cases j
    · exact h1 0 (by decide)
    · exact h0 1 (by decide)
  · refine eq_top_iff.mpr fun v _ => Submodule.mem_sup.mpr
      ⟨Pi.single 0 (v 0), ?_, Pi.single 1 (v 1), ?_, ?_⟩
    · rw [existsIsotropyData_mem]; intro j hj; simp [hj]
    · rw [existsIsotropyData_mem]; intro j hj; simp [hj]
    · funext j
      fin_cases j <;> simp

def standardPairingRatTwo : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun v w => v 0 * w 0 + v 1 * w 1)
    (by intros; simp only [Pi.add_apply]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (by intros; simp only [Pi.add_apply]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)

theorem existsIsotropyData_thm :
    ∃ (k : Type) (_ : Field k) (X : Type) (_ : Fintype X) (_ : DecidableEq X)
      (N N' : Type) (_ : AddCommGroup N) (_ : Module k N) (_ : AddCommGroup N') (_ : Module k N')
      (_ : FiniteDimensional k N) (_ : FiniteDimensional k N')
      (Nx : X → Submodule k N) (Nx' : X → Submodule k N') (b : N →ₗ[k] N' →ₗ[k] k)
      (K : Submodule k N) (K' : Submodule k N') (x : X),
      DirectSum.IsInternal Nx ∧ DirectSum.IsInternal Nx' ∧
      (∀ n, (∀ n', b n n' = 0) → n = 0) ∧ (∀ n', (∀ n, b n n' = 0) → n' = 0) ∧
      (∀ x y, x ≠ y → ∀ n ∈ Nx x, ∀ n' ∈ Nx' y, b n n' = 0) ∧
      K = (⨆ x, K ⊓ Nx x) ∧ K' = (⨆ x, K' ⊓ Nx' x) ∧
      (∀ n, (∀ n' ∈ K', b n n' = 0) → n ∈ K) ∧
      Module.finrank k (Nx x) = 1 ∧ Module.finrank k (Nx' x) = 1 ∧ K' ⊓ Nx' x = ⊥ ∧
      K ≠ ⊤ ∧ K' ≠ ⊥ ∧ ∃ y, y ≠ x := by
  refine ⟨ℚ, inferInstance, Fin 2, inferInstance, inferInstance, Fin 2 → ℚ, Fin 2 → ℚ,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    fun i => (ℚ ∙ (Pi.single i 1 : Fin 2 → ℚ)), fun i => (ℚ ∙ (Pi.single i 1 : Fin 2 → ℚ)),
    standardPairingRatTwo, (ℚ ∙ (Pi.single 0 1 : Fin 2 → ℚ)), (ℚ ∙ (Pi.single 1 1 : Fin 2 → ℚ)), 0,
    existsIsotropyData_int, existsIsotropyData_int, ?_, ?_, ?_,
    existsIsotropyData_sup (fun i => (ℚ ∙ (Pi.single i 1 : Fin 2 → ℚ))) 0,
    existsIsotropyData_sup (fun i => (ℚ ∙ (Pi.single i 1 : Fin 2 → ℚ))) 1, ?_,
    finrank_span_singleton (existsIsotropyData_ne 0), finrank_span_singleton (existsIsotropyData_ne 0), ?_, ?_, ?_,
    ⟨1, by decide⟩⟩
  · intro n h
    have h0 := h (Pi.single 0 1)
    have h1 := h (Pi.single 1 1)
    simp [standardPairingRatTwo] at h0 h1
    funext j
    fin_cases j
    · exact h0
    · exact h1
  · intro n h
    have h0 := h (Pi.single 0 1)
    have h1 := h (Pi.single 1 1)
    simp [standardPairingRatTwo] at h0 h1
    funext j
    fin_cases j
    · exact h0
    · exact h1
  · intro x y hxy n hn n' hn'
    rw [existsIsotropyData_mem] at hn hn'
    simp only [standardPairingRatTwo, LinearMap.mk₂_apply]
    fin_cases x <;> fin_cases y
    · exact absurd rfl hxy
    · rw [hn 1 (by decide), hn' 0 (by decide)]; ring
    · rw [hn 0 (by decide), hn' 1 (by decide)]; ring
    · exact absurd rfl hxy
  · intro n h
    have h1 := h (Pi.single 1 1) (Submodule.mem_span_singleton_self _)
    simp [standardPairingRatTwo] at h1
    rw [existsIsotropyData_mem]
    intro j hj
    fin_cases j
    · exact absurd rfl hj
    · exact h1
  · rw [Submodule.eq_bot_iff]
    intro v hv
    rw [Submodule.mem_inf, existsIsotropyData_mem, existsIsotropyData_mem] at hv
    funext j
    fin_cases j
    · exact hv.1 0 (by decide)
    · exact hv.2 1 (by decide)
  · intro h
    have h1 : (Pi.single 1 1 : Fin 2 → ℚ) ∈ (ℚ ∙ (Pi.single 0 1 : Fin 2 → ℚ)) :=
      h ▸ Submodule.mem_top
    rw [existsIsotropyData_mem] at h1
    simpa using h1 1 (by decide)
  · intro h
    have h1 : (Pi.single 1 1 : Fin 2 → ℚ) ∈ (ℚ ∙ (Pi.single 1 1 : Fin 2 → ℚ)) :=
      Submodule.mem_span_singleton_self _
    rw [h, Submodule.mem_bot] at h1
    exact existsIsotropyData_ne 1 h1

example : existsIsotropyData := @existsIsotropyData_thm

end AbsoluteGrothendieck.ResiduesAndForms.C.NondegenerateWitnesses
