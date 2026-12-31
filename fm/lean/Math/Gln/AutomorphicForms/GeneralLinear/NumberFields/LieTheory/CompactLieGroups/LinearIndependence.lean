import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.SimpleRoots
import Mathlib.LinearAlgebra.QuadraticForm.Dual

open Matrix Function Complex Module
open scoped Classical ComplexOrder

noncomputable section
namespace GeneralLinearForms.Unique.IndepP
attribute [local instance 100] LieRing.ofAssociativeRing
open CompactLieGroupWeights SimpleP
variable {d r : ℕ} {T : RealCoordinateSpace₂ r → Mat d} {c : RealWeightSpace r} {x e : Mat d} {h : RealCoordinateSpace₂ r}

theorem low (k : HasWt T c x) (he : ⁅e, eᴴ⁆ = T h) (z : ⁅x, eᴴ⁆ = 0) (n : x ≠ 0) : c h ≤ 0 := by
  have E : (c h : ℂ) * (xᴴ * x).trace = -(⁅e, x⁆ᴴ * ⁅e, x⁆).trace := by
    rw [← real_smul, ← trace_smul, ← mul_smul_comm, ← k, ← he, lie_lie, ← lie_skew eᴴ x, z, lie_adj, tr_lie, neg_zero, lie_zero, zero_sub, mul_neg, trace_neg]
  have p : 0 < (xᴴ * x).trace := (posSemidef_conjTranspose_mul_self x).trace_nonneg.lt_of_ne' (mt trace_conjTranspose_mul_self_eq_zero_iff.1 n)
  refine not_lt.1 fun g => (mul_pos (zero_lt_real.2 g) p).not_ge ?_
  rw [E]; exact neg_nonpos.2 (posSemidef_conjTranspose_mul_self _).trace_nonneg

def form (t : Toral T) : LinearMap.BilinForm ℝ (RealCoordinateSpace₂ r) :=
  .mk₂ ℝ (fun Z Z' => (T Z * T Z').trace.re) (by simp [t.1.map_add, add_mul]) (by simp [t.1.map_smul]) (by simp [t.1.map_add, mul_add]) (by simp [t.1.map_smul])
theorem form_pos (t : Toral T) (i : Injective T) {Z} (n : Z ≠ 0) : 0 < form t Z Z := by
  have p : 0 < ((T Z)ᴴ * T Z).trace := (posSemidef_conjTranspose_mul_self _).trace_nonneg.lt_of_ne'
    (mt trace_conjTranspose_mul_self_eq_zero_iff.1 fun z => n (i (z.trans t.1.map_zero.symm)))
  rw [(t.2 Z).1.eq] at p
  exact (pos_iff.1 p).1

theorem range_sub {l l' : ℕ} {a : Fin l → RealWeightSpace r} {a' : Fin l' → RealWeightSpace r} (h : LinearIndependent ℝ a) (e : cone a = cone a') : Set.range a ⊆ Set.range a' := by
  obtain ⟨φ, hφ⟩ : ∃ φ : RealWeightSpace r →ₗ[ℝ] ℝ, ∀ i, φ (a i) = 1 := by
    obtain ⟨φ, k⟩ := ((Basis.span h).constr ℝ fun _ => (1 : ℝ)).exists_extend
    exact ⟨φ, fun i => by simpa using LinearMap.congr_fun k (Basis.span h i)⟩
  have one : ∀ x ∈ cone a, x = 0 ∨ 1 ≤ φ x := fun x m => by
    induction m using AddSubmonoid.closure_induction with
    | mem _ k => obtain ⟨i, rfl⟩ := k; exact .inr (hφ i).ge
    | zero => exact .inl rfl
    | add x y _ _ p q =>
      rcases p with rfl | p
      · rwa [zero_add]
      rcases q with rfl | q
      · rw [add_zero]; exact .inr p
      · rw [map_add]; exact .inr (by linarith)
  have key : ∀ x ∈ cone a', φ x = 1 → x ∈ Set.range a' := fun x m => by
    induction m using AddSubmonoid.closure_induction with
    | mem _ k => exact fun _ => k
    | zero => simp
    | add x y hx hy p q =>
      rcases one x (e ▸ hx) with rfl | p'
      · rwa [zero_add]
      rcases one y (e ▸ hy) with rfl | q'
      · rwa [add_zero]
      · rw [map_add]; exact fun _ => by linarith
  rintro _ ⟨i, rfl⟩
  exact key _ (e ▸ AddSubmonoid.subset_closure ⟨i, rfl⟩) (hφ i)

end IndepP
open CompactLieGroupWeights SimpleP IndepP
attribute [local instance 100] LieRing.ofAssociativeRing
theorem s_indep : St_indep := by
  refine ⟨fun d r l T L H a h e C ⟨t, ew, cr⟩ N p => ?_, fun r l l' a a' i i' e => ?_⟩
  · have fa : ∀ i, form t (h i) = a i := fun i => LinearMap.ext fun Z => congrArg re (N i Z)
    have h0 : ∀ i, h i ≠ 0 := fun i z => (p i).2.ne' (by rw [← fa, z]; simp)
    have he : ∀ i, ⁅e i, (e i)ᴴ⁆ = T (h i) := fun i => by simp [cr]
    have e0 : ∀ i, e i ≠ 0 := fun i z => h0 i (C.2.1 (by rw [← he, z, t.1.map_zero, zero_lie]))
    have ah : ∀ i, 0 < a i (h i) := fun i => fa i ▸ form_pos t C.2.1 (h0 i)
    refine ⟨?_, fun i => ⟨ah i, fun x m k => ?_⟩⟩
    · have := (form t).linearIndependent_of_pairwise_le_zero (fun Z n => form_pos t C.2.1 n) ((form t).flip H) h (fun i => by simpa [fa] using (p i).2)
        fun i k n => by beta_reduce; rw [fa]; exact low (ew i) (he k) (by simp [cr, n]) (e0 i)
      have := this.map' (form t) (LinearMap.ker_eq_bot'.2 fun Z z => by_contra fun n => by simpa [z] using form_pos t C.2.1 n)
      exact (funext fa : form t ∘ h = a) ▸ this
    · set s := (x * (e i)ᴴ).trace / (e i * (e i)ᴴ).trace with hs
      refine Submodule.mem_span_singleton.2 ⟨s, (sub_eq_zero.1 (by_contra fun n => (ah i).not_ge ?_)).symm⟩
      have k' : HasWt T (a i) (x - s • e i) := hasWt_iff.2 (sub_mem (hasWt_iff.1 k) (Submodule.smul_mem _ _ (hasWt_iff.1 (ew i))))
      refine low k' (he i) (zero_of_orth C (L.lie_mem (sub_mem m (L.smul_mem _ (p i).1)) (C.2.2.2.1 _ (p i).1)) (wt_lie k' (wt_adj t (ew i))) (by simp) fun Z => ?_) n
      rw [tr_lie_T k', sub_mul, smul_mul_assoc, trace_sub, trace_smul, hs, smul_eq_mul,
        div_mul_cancel₀ _ (mt trace_mul_conjTranspose_self_eq_zero_iff.1 (e0 i)), sub_self, mul_zero]
  · refine ⟨(Equiv.ofInjective a i.injective).trans ((Equiv.subtypeEquivRight (Set.ext_iff.1 ((range_sub i e).antisymm (range_sub i' e.symm)))).trans (Equiv.ofInjective a' i'.injective).symm),
      funext fun k => ?_⟩
    exact Equiv.apply_ofInjective_symm i'.injective _

end GeneralLinearForms.Unique
