import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.TriangularTrace

namespace AbsoluteGrothendieck.SenOperatorFreeProP.SenMatrix

open Matrix Module

variable {K : Type} [Field K]

theorem trace_tri {e d : ℕ} (S : Matrix (Fin e) (Fin e) K) (w : Fin d → Fin e → K)
    (u : Fin e → K) (l a : Fin d → K)
    (hw : ∀ i, w i ᵥ* S = l i • w i + a i • u) (hu : u ᵥ* S = 0)
    (hind : ∀ (c : Fin d → K) (b : K), ∑ i, c i • w i + b • u = 0 → c = 0 ∧ b • u = 0)
    (hspan : ∀ v : Fin e → K, ∃ (c : Fin d → K) (b : K), v = ∑ i, c i • w i + b • u) :
    Matrix.trace S = ∑ i, l i := by
  classical
  set f : (Fin e → K) →ₗ[K] (Fin e → K) := Matrix.toLin' Sᵀ with hf
  have hfv : ∀ v, f v = v ᵥ* S := fun v => by
    rw [hf, Matrix.toLin'_apply, Matrix.mulVec_transpose]
  have htr : Matrix.trace S = LinearMap.trace K _ f := by
    rw [hf, Matrix.trace_toLin'_eq, Matrix.trace_transpose]
  have hfw : ∀ i, f (w i) = l i • w i + a i • u := fun i => by rw [hfv, hw i]
  have hfu : f u = 0 := by rw [hfv, hu]
  rw [htr]
  by_cases hu0 : u = 0
  · have hli : LinearIndependent K w := by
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
    refine AbsoluteGrothendieck.FreeProPHodgeTateWeights.trace_basis bw f _ fun j => ?_
    rw [Basis.mk_apply, hfw j, hu0, smul_zero, add_zero, ← Basis.mk_apply hli hsp,
      LinearEquiv.map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one]
  · set v : Option (Fin d) → Fin e → K := fun o => Option.elim o u w with hv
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
    rw [show (∑ i, l i) = ∑ o : Option (Fin d), Option.elim o 0 (fun i => l i) by
      rw [Fintype.sum_option]; simp]
    refine AbsoluteGrothendieck.FreeProPHodgeTateWeights.trace_basis bv f _ fun o => ?_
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

theorem vecMul_pow_succ_triangular {e : ℕ} (T : Matrix (Fin e) (Fin e) K) (w u : Fin e → K) (k a : K)
    (hw : w ᵥ* T = k • w + a • u) (hu : u ᵥ* T = 0) (m : ℕ) :
    ∃ b : K, w ᵥ* T ^ (m + 1) = k ^ (m + 1) • w + b • u := by
  induction m with
  | zero => exact ⟨a, by rw [zero_add, pow_one, pow_one, hw]⟩
  | succ m ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨k ^ (m + 1) * a, ?_⟩
    rw [pow_succ T, ← Matrix.vecMul_vecMul, hb, Matrix.add_vecMul, Matrix.smul_vecMul,
      Matrix.smul_vecMul, hw, hu, pow_succ k]
    module

theorem pow_zero_vec {e : ℕ} (T : Matrix (Fin e) (Fin e) K) (u : Fin e → K)
    (hu : u ᵥ* T = 0) (m : ℕ) : u ᵥ* T ^ (m + 1) = 0 := by
  rw [pow_succ', ← Matrix.vecMul_vecMul, hu, Matrix.zero_vecMul]

theorem trace_pow_tri {e d : ℕ} (T : Matrix (Fin e) (Fin e) K) (w : Fin d → Fin e → K)
    (u : Fin e → K) (k a : Fin d → K)
    (hw : ∀ i, w i ᵥ* T = k i • w i + a i • u) (hu : u ᵥ* T = 0)
    (hind : ∀ (c : Fin d → K) (b : K), ∑ i, c i • w i + b • u = 0 → c = 0 ∧ b • u = 0)
    (hspan : ∀ v : Fin e → K, ∃ (c : Fin d → K) (b : K), v = ∑ i, c i • w i + b • u)
    (j : ℕ) (hj : 1 ≤ j) :
    Matrix.trace (T ^ j) = ∑ i, k i ^ j := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  choose b hb using fun i => vecMul_pow_succ_triangular T (w i) u (k i) (a i) (hw i) hu m
  exact trace_tri (T ^ (m + 1)) w u (fun i => k i ^ (m + 1)) b hb (pow_zero_vec T u hu m)
    hind hspan

end AbsoluteGrothendieck.SenOperatorFreeProP.SenMatrix
