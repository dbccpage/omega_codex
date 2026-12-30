import Mathlib

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces

open Matrix Module Polynomial

variable {K : Type} [Field K]

theorem trace_eq_sum_of_triangular_spanning {M : Type} [AddCommGroup M] [Module K M] {d : ℕ} (S : M →ₗ[K] M)
    (w : Fin d → M) (u : M) (l a : Fin d → K)
    (hw : ∀ i, S (w i) = l i • w i + a i • u) (hu : S u = 0)
    (hind : ∀ (c : Fin d → K) (b : K), ∑ i, c i • w i + b • u = 0 → c = 0 ∧ b • u = 0)
    (hspan : ∀ v : M, ∃ (c : Fin d → K) (b : K), v = ∑ i, c i • w i + b • u) :
    LinearMap.trace K M S = ∑ i, l i := by
  classical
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
    rw [LinearMap.trace_eq_matrix_trace K bw S, Matrix.trace]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Basis.mk_apply, hw j, hu0, smul_zero,
      add_zero, ← Basis.mk_apply hli hsp, LinearEquiv.map_smul, Basis.repr_self,
      Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · set v : Option (Fin d) → M := fun o => Option.elim o u w with hv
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
    rw [LinearMap.trace_eq_matrix_trace K bv S, Matrix.trace]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    cases o with
    | none =>
      rw [hbv, show v none = u from rfl, hu, map_zero, Finsupp.zero_apply]
      rfl
    | some i =>
      rw [hbv, show v (some i) = w i from rfl, hw i, show w i = bv (some i) from (hbv (some i)).symm,
        show u = bv none from (hbv none).symm, map_add, LinearEquiv.map_smul, LinearEquiv.map_smul,
        Basis.repr_self, Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.smul_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by simp)]
      simp

theorem poly_tri {M : Type} [AddCommGroup M] [Module K M] (S : M →ₗ[K] M) (w u : M)
    (k a : K) (hw : S w = k • w + a • u) (hu : S u = 0) (f : K[X]) :
    (∃ b : K, aeval S f w = f.eval k • w + b • u) ∧ aeval S f u = f.eval 0 • u := by
  induction f using Polynomial.induction_on with
  | C c =>
    refine ⟨⟨0, ?_⟩, ?_⟩
    · simp [Module.algebraMap_end_apply]
    · simp [Module.algebraMap_end_apply]
  | add f g hf hg =>
    obtain ⟨⟨b1, h1⟩, h1u⟩ := hf
    obtain ⟨⟨b2, h2⟩, h2u⟩ := hg
    refine ⟨⟨b1 + b2, ?_⟩, ?_⟩
    · rw [map_add, LinearMap.add_apply, h1, h2, eval_add]
      module
    · rw [map_add, LinearMap.add_apply, h1u, h2u, eval_add, add_smul]
  | monomial n c ih =>
    obtain ⟨⟨b, hb⟩, hbu⟩ := ih
    have hX : C c * X ^ (n + 1) = X * (C c * X ^ n) := by ring
    refine ⟨⟨(c * k ^ n) * a, ?_⟩, ?_⟩
    · rw [hX, map_mul, aeval_X, Module.End.mul_apply, hb, map_add, map_smul, map_smul, hw, hu]
      simp only [eval_mul, eval_X, eval_C, eval_pow, smul_zero, add_zero]
      module
    · rw [hX, map_mul, aeval_X, Module.End.mul_apply, hbu, map_smul, hu, smul_zero, eval_mul,
        eval_X, zero_mul, zero_smul]

theorem aeval_apply_mem_of_eval_one_eq_zero {M : Type} [AddCommGroup M] [Module K M] (L : M →ₗ[K] M)
    (Z : Submodule K M) (hL : ∀ v, L v - v ∈ Z) (f : K[X]) (h1 : f.eval 1 = 0) (v : M) :
    aeval L f v ∈ Z := by
  have hZ : ∀ x ∈ Z, L x ∈ Z := fun x hx => by
    have := Z.add_mem (hL x) hx
    rwa [sub_add_cancel] at this
  have hZq : ∀ q : K[X], ∀ x ∈ Z, aeval L q x ∈ Z := by
    intro q
    induction q using Polynomial.induction_on with
    | C c => intro x hx; simpa [Module.algebraMap_end_apply] using Z.smul_mem c hx
    | add f g hf hg => intro x hx; rw [map_add, LinearMap.add_apply]; exact Z.add_mem (hf x hx) (hg x hx)
    | monomial n c ih =>
      intro x hx
      rw [show C c * X ^ (n + 1) = X * (C c * X ^ n) by ring, map_mul, aeval_X,
        Module.End.mul_apply]
      exact hZ _ (ih x hx)
  obtain ⟨q, hq⟩ : (X - C 1) ∣ f := by
    rw [Polynomial.dvd_iff_isRoot]
    exact h1
  rw [hq, mul_comm, map_mul, Module.End.mul_apply, map_sub, aeval_X, aeval_C]
  refine hZq q _ ?_
  rw [map_one, LinearMap.sub_apply, Module.End.one_apply]
  exact hL v

theorem cusp_end {M : Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (L : M →ₗ[K] M) (Z : Submodule K M) (hL : ∀ v, L v - v ∈ Z) {d : ℕ} (w : Fin d → M)
    (u : M) (k a : Fin d → K) (hwZ : ∀ i, w i ∈ Z) (huZ : u ∈ Z)
    (hw : ∀ i, L (w i) = k i • w i + a i • u) (hu : L u = 0)
    (hind : ∀ (c : Fin d → K) (b : K), ∑ i, c i • w i + b • u = 0 → c = 0 ∧ b • u = 0)
    (hspan : ∀ v ∈ Z, ∃ (c : Fin d → K) (b : K), v = ∑ i, c i • w i + b • u)
    (f : K[X]) (h0 : f.eval 0 = 0) (h1 : f.eval 1 = 0) :
    LinearMap.trace K M (aeval L f) = ∑ i, f.eval (k i) := by
  classical
  have hmem := aeval_apply_mem_of_eval_one_eq_zero L Z hL f h1
  rw [← LinearMap.trace_restrict_eq_of_forall_mem Z _ hmem]
  have htri := fun i => poly_tri L (w i) u (k i) (a i) (hw i) hu f
  choose b hb using fun i => (htri i).1
  refine trace_eq_sum_of_triangular_spanning _ (fun i => ⟨w i, hwZ i⟩) ⟨u, huZ⟩ (fun i => f.eval (k i)) b
    (fun i => Subtype.ext ?_) (Subtype.ext ?_) ?_ ?_
  · simp only [LinearMap.restrict_apply, Submodule.coe_add, Submodule.coe_smul]
    exact hb i
  · simp only [LinearMap.restrict_apply, Submodule.coe_zero]
    rw [(poly_tri L u u 0 0 (by simp [hu]) hu f).2, h0, zero_smul]
  · intro c b' hcb
    have h := hind c b' (by
      have := congrArg Subtype.val hcb
      simpa [Submodule.coe_sum] using this)
    refine ⟨h.1, Subtype.ext ?_⟩
    simpa using h.2
  · intro v
    obtain ⟨c, b', hv⟩ := hspan v v.2
    refine ⟨c, b', Subtype.ext ?_⟩
    simpa [Submodule.coe_sum] using hv

end AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces
