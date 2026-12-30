import Mathlib

namespace AbsoluteGrothendieck.SenOperatorFreeProP.WeightIdentity

theorem id_trace {K M : Type*} [Field K] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (A e : Module.End K M) (P : M → Prop) {d : ℕ} (f : Fin d → M) (k : Fin d → K)
    (he1 : ∀ x, P (e x)) (he2 : ∀ x, P x → e x = x)
    (hP : ∀ x, P x ↔ ∃ c : Fin d → K, x = ∑ i, c i • f i)
    (hind : LinearIndependent K f) (hA : ∀ i, A (f i) = k i • f i) (j : ℕ) :
    LinearMap.trace K M (A ^ j * e) = ∑ i, k i ^ j := by
  classical
  set W := Submodule.span K (Set.range f) with hWdef
  have hPW : ∀ x, P x ↔ x ∈ W := by
    intro x
    rw [hP, hWdef, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, rfl⟩; exact ⟨c, rfl⟩
    · rintro ⟨c, hc⟩; exact ⟨c, hc.symm⟩
  have hfW : ∀ i, f i ∈ W := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hef : ∀ i, e (f i) = f i := fun i => he2 _ ((hPW _).2 (hfW i))
  have hAjf : ∀ i, (A ^ j) (f i) = k i ^ j • f i := by
    intro i
    induction j with
    | zero => simp
    | succ m ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hA, smul_smul, pow_succ]
  have hmap : ∀ x, (A ^ j * e) x ∈ W := by
    intro x
    rw [Module.End.mul_apply]
    have hx : e x ∈ W := (hPW _).1 (he1 x)
    refine Submodule.span_induction (p := fun y _ => (A ^ j) y ∈ W) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩; rw [hAjf]; exact W.smul_mem _ (hfW i)
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact W.add_mem hx hy
    · intro a x _ hx; rw [map_smul]; exact W.smul_mem a hx
  rw [← LinearMap.trace_restrict_eq_of_forall_mem W _ hmap]
  let b := Module.Basis.span hind
  rw [LinearMap.trace_eq_matrix_trace K b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  have hb : (A ^ j * e).restrict (fun x _ => hmap x) (b i) = k i ^ j • b i := by
    apply Subtype.ext
    show (A ^ j * e) (b i : M) = ((k i ^ j • b i : W) : M)
    rw [Submodule.coe_smul, Module.Basis.coe_span_apply, Module.End.mul_apply, hef, hAjf]
  rw [hb, map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]

end AbsoluteGrothendieck.SenOperatorFreeProP.WeightIdentity
