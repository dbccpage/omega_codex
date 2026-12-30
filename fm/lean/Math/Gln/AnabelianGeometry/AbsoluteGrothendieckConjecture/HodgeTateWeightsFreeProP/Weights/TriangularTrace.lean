import Mathlib

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open Matrix Module

variable {K : Type} [Field K]

theorem trace_basis {ι : Type} [Fintype ι] [DecidableEq ι] {e : ℕ}
    (b : Basis ι K (Fin e → K)) (f : (Fin e → K) →ₗ[K] (Fin e → K)) (l : ι → K)
    (h : ∀ j, b.repr (f (b j)) j = l j) : LinearMap.trace K _ f = ∑ j, l j := by
  rw [LinearMap.trace_eq_matrix_trace K b f, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, h]

theorem vecMul_sq {e : ℕ} (T : Matrix (Fin e) (Fin e) K) (v : Fin e → K) :
    v ᵥ* (T * T - T) = (v ᵥ* T) ᵥ* T - v ᵥ* T := by
  rw [Matrix.vecMul_sub, Matrix.vecMul_vecMul]

theorem trace_sq_sub_eq_sum_of_triangular {e d : ℕ} (T : Matrix (Fin e) (Fin e) K) (w : Fin d → Fin e → K)
    (u : Fin e → K) (k a : Fin d → K)
    (hw : ∀ i, w i ᵥ* T = k i • w i + a i • u) (hu : u ᵥ* T = 0)
    (hind : ∀ (c : Fin d → K) (b : K), ∑ i, c i • w i + b • u = 0 → c = 0 ∧ b • u = 0)
    (hspan : ∀ v : Fin e → K, ∃ (c : Fin d → K) (b : K), v = ∑ i, c i • w i + b • u) :
    Matrix.trace (T * T - T) = ∑ i, k i * (k i - 1) := by
  classical
  set f : (Fin e → K) →ₗ[K] (Fin e → K) := Matrix.toLin' (T * T - T)ᵀ with hf
  have hfv : ∀ v, f v = v ᵥ* (T * T - T) := fun v => by
    rw [hf, Matrix.toLin'_apply, Matrix.mulVec_transpose]
  have htr : Matrix.trace (T * T - T) = LinearMap.trace K _ f := by
    rw [hf, Matrix.trace_toLin'_eq, Matrix.trace_transpose]
  have hfw : ∀ i, f (w i) = (k i * (k i - 1)) • w i + ((k i - 1) * a i) • u := fun i => by
    rw [hfv, vecMul_sq, hw i, Matrix.add_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul,
      hw i, hu]
    module
  have hfu : f u = 0 := by rw [hfv, vecMul_sq, hu, Matrix.zero_vecMul, sub_zero]
  rw [htr]
  by_cases hu0 : u = 0
  ·
    have hli : LinearIndependent K w := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have := (hind c 0 (by rw [hc, zero_smul, add_zero])).1
      exact fun i => congrFun this i
    have hsp : ⊤ ≤ Submodule.span K (Set.range w) := by
      intro v _
      obtain ⟨c, b, rfl⟩ := hspan v
      rw [hu0, smul_zero, add_zero]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    set bw := Basis.mk hli hsp
    refine trace_basis bw f _ fun j => ?_
    rw [Basis.mk_apply, hfw j, hu0, smul_zero, add_zero, ← Basis.mk_apply hli hsp,
      LinearEquiv.map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one]
  ·
    set v : Option (Fin d) → Fin e → K := fun o => Option.elim o u w with hv
    have hli : LinearIndependent K v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fintype.sum_option] at hc
      have h2 := hind (fun i => c (some i)) (c none) (by rw [add_comm]; simpa [hv] using hc)
      have hb : c none = 0 := by
        by_contra hne
        exact hu0 ((smul_eq_zero.1 h2.2).resolve_left hne)
      intro o
      cases o with
      | none => exact hb
      | some i => exact congrFun h2.1 i
    have hsp : ⊤ ≤ Submodule.span K (Set.range v) := by
      intro x _
      obtain ⟨c, b, rfl⟩ := hspan x
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => ?_) ?_
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨some i, rfl⟩)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨none, rfl⟩)
    set bv := Basis.mk hli hsp
    have hbv : ∀ o, bv o = v o := fun o => Basis.mk_apply hli hsp o
    rw [show (∑ i, k i * (k i - 1)) =
        ∑ o : Option (Fin d), Option.elim o 0 (fun i => k i * (k i - 1)) by
      rw [Fintype.sum_option]; simp]
    refine trace_basis bv f _ fun o => ?_
    cases o with
    | none =>
      rw [hbv, show v none = u from rfl, hfu, map_zero, Finsupp.zero_apply]
      rfl
    | some i =>
      rw [hbv, show v (some i) = w i from rfl, hfw i, show w i = bv (some i) from (hbv (some i)).symm,
        show u = bv none from (hbv none).symm, map_add, LinearEquiv.map_smul, LinearEquiv.map_smul,
        Basis.repr_self, Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.smul_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by simp)]
      simp

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
