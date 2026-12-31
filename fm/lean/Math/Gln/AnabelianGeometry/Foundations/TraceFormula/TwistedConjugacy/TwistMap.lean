import Gln.AnabelianGeometry.Foundations.TraceFormula.TwistedConjugacy.Hilbert90
import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.CoprimeDegrees
noncomputable section
open Classical TensorProduct
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange

theorem exists_dual_families_cyclic_extension {F F' : Type} [Field F] [Field F'] [Finite F'] [Algebra F F'] (s : F' ≃ₐ[F] F') (hs : Subgroup.zpowers s = ⊤) :
    s ^ Module.finrank F F' = 1 ∧ (∀ y, algebraMap F F' (Algebra.trace F F' y) = ∑ a ∈ Finset.range (Module.finrank F F'), (s ^ a) y) ∧
    ∃ b b' : Fin (Module.finrank F F') → F', ∀ a < Module.finrank F F', ∑ j, b j * (s ^ a) (b' j) = if a = 0 then 1 else 0 := by
  have h : orderOf s = Module.finrank F F' := by
    rw [← IsGalois.card_aut_eq_finrank, ← Nat.card_zpowers, hs, Subgroup.card_top]
  refine ⟨h ▸ pow_orderOf_eq_one s, fun y => ?_, (Module.finBasis F F').traceDual, Module.finBasis F F', fun a ha => ?_⟩
  · rw [trace_eq_sum_automorphisms, ← h, ← Finset.sum_image (g := fun a => s ^ a) (f := fun g => g y)
      (by simpa using pow_injOn_Iio_orderOf)]
    exact Finset.sum_congr (Finset.eq_univ_of_forall fun g => mem_zpowers_iff_mem_range_orderOf.1 (hs ▸ trivial)).symm fun _ _ => rfl
  · have li := (linearIndependent_toLinearMap F F' F').comp (fun g : F' ≃ₐ[F] F' => (g : F' →ₐ[F] F')) AlgEquiv.coe_toAlgHom_injective
    have := Fintype.linearIndependent_iff.1 li (fun g => ∑ j, (Module.finBasis F F').traceDual j * g (Module.finBasis F F' j) -
      if g = 1 then 1 else 0) (LinearMap.ext fun m => by
        have := (Module.finBasis F F').traceDual.sum_repr m
        simp only [Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply, Algebra.smul_def, trace_eq_sum_automorphisms,
          Finset.sum_mul, map_mul] at this
        rw [Finset.sum_comm] at this
        simp [sub_mul, Finset.sum_mul, sub_eq_zero]
        exact (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring).trans this) (s ^ a)
    rw [sub_eq_zero.1 this]
    exact if_congr ⟨fun e => Nat.eq_zero_of_dvd_of_lt (orderOf_dvd_of_pow_eq_one e) (h ▸ ha), fun e => by simp [e]⟩ rfl rfl

attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable {F F' E : Type} [Field F] [Field F'] [Field E] [Algebra F F'] [Algebra F E] (s : F' ≃ₐ[F] F')

def TensorTwistAlgHom : F' ⊗[F] E →ₐ[E] F' ⊗[F] E := { (tt (E := E) s).toRingHom with
  commutes' := fun y => by simp [tt, Algebra.TensorProduct.right_algebraMap_apply] }

theorem baseChange_submodule_induction {Y : Submodule F E} {p : F' ⊗[F] E → Prop} (h1 : ∀ a, ∀ y ∈ Y, p (a ⊗ₜ y)) (h2 : ∀ y z, p y → p z → p (y + z)) :
    ∀ y ∈ Y.baseChange F', p y := by
  rintro _ ⟨y, rfl⟩
  induction y with
  | zero => simpa using h1 0 0 (zero_mem _)
  | tmul a y => exact h1 a _ y.2
  | add a b h h' => rw [map_add]; exact h2 _ _ h h'

theorem exists_cyclicCoverData_tensor [Finite F'] (hs : Subgroup.zpowers s = ⊤) : ∃ (tr : F' ⊗[F] E →ₗ[E] E) (b b' : Fin (Module.finrank F F') → F') (κ : F'),
    ∀ A : Subalgebra F E, CyclicCoverData (TensorTwistAlgHom s) (Module.finrank F F') tr (b · ⊗ₜ 1) (b' · ⊗ₜ 1) (κ ⊗ₜ 1) A.toSubring (A.baseChange F').toSubring := by
  obtain ⟨h1, h2, b, b', h3⟩ := exists_dual_families_cyclic_extension s hs
  obtain ⟨κ, hκ⟩ := Algebra.trace_surjective F F' 1
  have p : ∀ (a : ℕ) c (y : E), (TensorTwistAlgHom s ^ a) (c ⊗ₜ y) = (s ^ a) c ⊗ₜ y := fun a c y => by
    induction a with
    | zero => rfl
    | succ a ih => rw [← apply_pow_apply, ih, pow_succ']; rfl
  let T : F' ⊗[F] E →ₗ[F] E := TensorProduct.lid F E ∘ₗ (Algebra.trace F F').rTensor E
  let tr : F' ⊗[F] E →ₗ[E] E := { T.toAddHom with
    map_smul' := fun c y => by
      show T (1 ⊗ₜ c * y) = c * T y
      induction y with
      | zero => simp
      | tmul a y => simp [T]
      | add a b h h' => simp only [mul_add, map_add, h, h'] }
  have q : ∀ c y, tr (c ⊗ₜ y) = Algebra.trace F F' c • y := fun _ _ => rfl
  refine ⟨tr, b, b', κ, fun A => ⟨Module.finrank_pos, AlgHom.ext fun y => ?_, fun y => ?_, fun a ha => ?_, by rw [q, hκ, one_smul],
    fun y h => Subalgebra.tmul_mem_baseChange h 1, baseChange_submodule_induction (Y := A.toSubmodule) (fun a y h => Subalgebra.tmul_mem_baseChange h _)
      fun y z h h' => map_add (TensorTwistAlgHom s) y z ▸ add_mem h h', baseChange_submodule_induction (Y := A.toSubmodule) (fun a y h => A.smul_mem h _)
      fun y z h h' => map_add tr y z ▸ add_mem h h', fun j => ⟨Subalgebra.tmul_mem_baseChange A.one_mem _,
      Subalgebra.tmul_mem_baseChange A.one_mem _⟩, Subalgebra.tmul_mem_baseChange A.one_mem _⟩⟩
  · induction y with
    | zero => simp
    | tmul a y => rw [p, h1]; rfl
    | add a b h h' => simp only [map_add, h, h']
  · induction y with
    | zero => simp
    | tmul a y =>
      simp only [p, q, ← sum_tmul, ← h2, Algebra.TensorProduct.right_algebraMap_apply]
      rw [← smul_tmul, Algebra.algebraMap_eq_smul_one]
    | add a b h h' => simp only [map_add, h, h', Finset.sum_add_distrib]
  · simp only [p, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← sum_tmul, h3 a ha]
    split_ifs; exacts [rfl, zero_tmul _ _]

theorem exists_denominator_baseChange (A : Subalgebra F E) [IsFractionRing A E] (y : F' ⊗[F] E) : ∃ d ∈ A, d ≠ 0 ∧ 1 ⊗ₜ d * y ∈ A.baseChange F' := by
  induction y with
  | zero => exact ⟨1, one_mem _, one_ne_zero, by simp⟩
  | tmul a y =>
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := A) y
    have : q.1 ≠ 0 := fun e => nonZeroDivisors.ne_zero hq (Subtype.ext e)
    refine ⟨q, q.2, this, ?_⟩
    rw [Algebra.TensorProduct.tmul_mul_tmul, show q.1 * (algebraMap A E p / algebraMap A E q) = p from mul_div_cancel₀ _ this]
    exact Subalgebra.tmul_mem_baseChange p.2 _
  | add a b h h' =>
    obtain ⟨d, h1, h2, h3⟩ := h
    obtain ⟨e, k1, k2, k3⟩ := h'
    refine ⟨d * e, mul_mem h1 k1, mul_ne_zero h2 k2, ?_⟩
    convert add_mem (mul_mem (Subalgebra.tmul_mem_baseChange k1 1) h3) (mul_mem (Subalgebra.tmul_mem_baseChange h1 1) k3) using 1
    rw [show (1 : F') ⊗ₜ[F] (d * e) = 1 ⊗ₜ d * 1 ⊗ₜ e by simp]; ring

theorem hilbertNinetyModulo_of_norm : Lo.Nrm → HilbertNinetyModulo := by
  intro _ F F' E _ _ _ _ _ _ s R hs ⟨h1, h2, _⟩ h3 c hc ε r hr h
  obtain ⟨tr, b, b', κ, D⟩ := exists_cyclicCoverData_tensor (E := E) s hs
  exact @CyclicCoverData.h90 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (D R) h3 h1 (exists_denominator_baseChange R) c hc ε r hr h
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
