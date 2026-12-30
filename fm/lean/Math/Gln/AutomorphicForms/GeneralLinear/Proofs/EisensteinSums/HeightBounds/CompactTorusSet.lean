import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.FourierWhittakerExpansion
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Integrability.Measurability
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.Continuity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeightFiniteness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums

theorem down {α : Type} {n : ℕ} (Pd : ℕ → α → Prop) (t : Fin n → α) (h0 : ∀ j : Fin n, ¬ j.val + 1 < n → Pd 0 (t j))
    (hs : ∀ d (j : Fin n) (h : j.val + 1 < n), Pd d (t ⟨j.val + 1, h⟩) → Pd (d + 1) (t j)) : ∀ d (j : Fin n), j.val + d + 1 = n → Pd d (t j) := by
  intro d
  induction d with
  | zero => intro j hj; exact h0 j (by omega)
  | succ d ih => intro j hj; exact hs d j (by omega) (ih ⟨j.val + 1, by omega⟩ (by simp only; omega))

theorem root_last₂ {R : Type} [CommRing R] {n : ℕ} (t : Fin n → Rˣ) (j : Fin n) (h : ¬ j.val + 1 < n) : rt t j = t j := by simp [rt, h]
theorem eq_root_mul_succ {R : Type} [CommRing R] {n : ℕ} (t : Fin n → Rˣ) (j : Fin n) (h : j.val + 1 < n) : t j = rt t j * t ⟨j.val + 1, h⟩ := by simp [rt, h]

variable {k : Type} [Field k] [NumberField k]

theorem exists_isCompact_torus_of_bounded_roots (hl : IdeleLogNormProperties k) (hcpt : St_cpt) (n : ℕ) (C L₀ : ℝ) (M : (Ad k)ˣ) : ∃ T : Set (Fin n → (Ad k)ˣ), IsCompact T ∧
    ∀ t, (∀ i, IsIntegralAdele₂ (M.val * (rt t i).val) ∧ ‖pinf (rt t i).val‖ ≤ C) → L₀ ≤ ∑ i, ln (t i) → t ∈ T := by
  obtain ⟨C', hC'⟩ : ∃ C', C' = ‖pinf M.val‖ * C := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = max (Module.finrank ℚ k * Real.log C' - ln M) 0 := ⟨_, rfl⟩
  have c0 : 0 ≤ c := hc ▸ le_max_right _ _
  have nc0 : 0 ≤ n * c := by positivity
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = L₀ - n * (n * c) - n * c := ⟨_, rfl⟩
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : Set (Ad k)ˣ, K₁ = (M⁻¹ * ·) '' {a : (Ad k)ˣ | a.val ∈ box C' ∧ ln M + c₂ ≤ ln a} := ⟨_, rfl⟩
  have cK₁ : IsCompact K₁ := hK₁ ▸ (hcpt k C' (ln M + c₂)).image (continuous_const.mul continuous_id)
  let P : ℕ → Set (Ad k)ˣ := fun d => Nat.rec K₁ (fun _ X => K₁ * X) d
  have cP : ∀ d, IsCompact (P d) := by
    intro d
    induction d with
    | zero => exact cK₁
    | succ d ih => exact cK₁.mul ih
  refine ⟨Set.pi Set.univ fun j : Fin n => P (n - 1 - j.val), isCompact_univ_pi fun j => cP _, fun t ht hL => ?_⟩
  have hbox : ∀ i, (M * rt t i).val ∈ box C' := fun i => by
    refine ⟨?_, (ht i).1⟩
    rw [Units.val_mul, map_mul, hC']
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (ht i).2 (norm_nonneg _))
  have h1 : ∀ i, ln (rt t i) ≤ c := fun i => by
    have := hl.le _ _ (hbox i)
    rw [hl.mul] at this
    rw [hc]; exact le_trans (by linarith) (le_max_left _ _)
  have h2' := down (fun d x => ln x ≤ (d + 1) * c) t (fun j hj => by rw [← root_last₂ t j hj]; simpa using h1 j)
    (fun d j h ih => by
      rw [eq_root_mul_succ t j h, hl.mul]
      have := h1 j
      push_cast; linarith)
  have h2 : ∀ j, ln (t j) ≤ n * c := fun j => by
    have := h2' (n - 1 - j.val) j (by have := j.2; omega)
    refine this.trans (mul_le_mul_of_nonneg_right ?_ c0)
    have : ((n - 1 - j.val : ℕ) : ℝ) + 1 = ((n - 1 - j.val + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [this]; exact_mod_cast (by have := j.2; omega)
  have h3 : ∀ j, L₀ - n * (n * c) ≤ ln (t j) := fun j => by
    have e := Finset.add_sum_erase Finset.univ (fun i => ln (t i)) (Finset.mem_univ j)
    have : ∑ i ∈ Finset.univ.erase j, ln (t i) ≤ n * (n * c) := by
      calc _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin n)).erase j, n * c := Finset.sum_le_sum fun i _ => h2 i
        _ = ((Finset.univ : Finset (Fin n)).erase j).card * (n * c) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ n * (n * c) := by
          refine mul_le_mul_of_nonneg_right ?_ nc0
          exact_mod_cast (Finset.card_le_univ _).trans (by simp)
    linarith
  have h4 : ∀ j, c₂ ≤ ln (rt t j) := fun j => by
    by_cases h : j.val + 1 < n
    · have e := eq_root_mul_succ t j h
      have e' := congrArg ln e
      rw [hl.mul] at e'
      have := h3 j
      have := h2 ⟨j.val + 1, h⟩
      rw [hc₂]; linarith
    · rw [root_last₂ t j h, hc₂]
      have := h3 j
      linarith
  have h5 : ∀ j, rt t j ∈ K₁ := fun j => by
    rw [hK₁]
    refine ⟨M * rt t j, ⟨hbox j, ?_⟩, by simp⟩
    rw [hl.mul]; linarith [h4 j]
  have h6 := down (fun d x => x ∈ P d) t (fun j hj => by rw [← root_last₂ t j hj]; exact h5 j)
    (fun d j h ih => by rw [eq_root_mul_succ t j h]; exact Set.mul_mem_mul (h5 j) ih)
  exact fun j _ => h6 _ j (by have := j.2; omega)

end GeneralLinearForms.Proofs₂.HeightFiniteness
