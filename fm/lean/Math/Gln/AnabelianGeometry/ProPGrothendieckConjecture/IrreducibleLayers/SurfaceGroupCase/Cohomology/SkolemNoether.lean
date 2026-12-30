import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CohomologyStatements

noncomputable section
namespace ProPGrothendieck.IR
open Matrix
variable {K A n : Type} [Field K] [Ring A] [Algebra K A] [Fintype n] [DecidableEq n]
theorem algHom_eq_of_trace_eq {a a' : A →ₐ[K] Matrix n n K} (s : Function.Surjective a) (t : ∀ x, (a x).trace = (a' x).trace) {x y} (e : a' x = a' y) : a x = a y :=
  ext_iff_trace_mul_right.2 (s.forall.2 fun z => by rw [← map_mul, ← map_mul, t, t, map_mul, map_mul, e])
theorem matrix_algEquiv_inner (φ : Matrix n n K ≃ₐ[K] Matrix n n K) : ∃ f : GL n K, ∀ x, f.1 * x = φ x * f.1 := by
  obtain ⟨T, h⟩ := ((toLinAlgEquiv'.symm.trans φ).trans toLinAlgEquiv').eq_linearEquivConjAlgEquiv
  refine ⟨Units.map (toLinAlgEquiv' (R := K) (n := n)).symm.toMonoidHom (LinearMap.GeneralLinearGroup.ofLinearEquiv T), fun x => toLinAlgEquiv'.injective (LinearMap.ext fun v => ?_)⟩
  have := DFunLike.congr_fun (DFunLike.congr_fun h (toLinAlgEquiv' x)) (T v)
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply] at this
  have e : ∀ y, toLinAlgEquiv' (Units.map (toLinAlgEquiv' (R := K) (n := n)).symm.toMonoidHom y).1 = y.1 := fun y => AlgEquiv.apply_symm_apply _ _
  rw [map_mul, map_mul, e]
  exact (this.trans (by simp)).symm
theorem exists_gl_intertwiner_of_trace_eq {a a' : A →ₐ[K] Matrix n n K} (s : Function.Surjective a) (t : ∀ x, (a x).trace = (a' x).trace) : ∃ f : GL n K, ∀ x, f.1 * a x = a' x * f.1 := by
  obtain ⟨σ, h⟩ := a.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 s)
  replace h : ∀ m, a (σ m) = m := DFunLike.congr_fun h
  have i : Function.Injective (a'.toLinearMap ∘ₗ σ) := fun x y e => by rw [← h x, ← h y]; exact algHom_eq_of_trace_eq s t e
  have j := LinearMap.surjective_of_injective i
  have k : ∀ x, LinearEquiv.ofBijective _ ⟨i, j⟩ (a x) = a' x := fun x => algHom_eq_of_trace_eq (Function.Surjective.of_comp (g := σ) j) (fun x => (t x).symm) (h _)
  obtain ⟨f, e⟩ := matrix_algEquiv_inner (.ofLinearEquiv (.ofBijective _ ⟨i, j⟩) (by rw [← map_one a, k, map_one, map_one]) (s.forall₂.2 fun x y => by rw [← map_mul, k, k, k, map_mul]))
  exact ⟨f, fun x => (e _).trans (congrArg (· * f.1) (k x))⟩
theorem equalTracesIntertwiner_holds : ProPGrothendieck.IR.EqualTracesIntertwiner := by
  intro K N _ _ r ρ ρ' s t
  have l : ∀ (σ : N →* Matrix (Fin r) (Fin r) K) u, MonoidAlgebra.lift K _ N σ (.of K N u) = σ u := fun σ u => MonoidAlgebra.lift_of σ u
  obtain ⟨f, h⟩ := exists_gl_intertwiner_of_trace_eq (a := MonoidAlgebra.lift K _ N ρ) (a' := MonoidAlgebra.lift K _ N ρ')
    (fun m => (Submodule.span_le (p := (MonoidAlgebra.lift K _ N ρ).toLinearMap.range)).2 (by rintro _ ⟨u, rfl⟩; exact ⟨_, l ρ u⟩) (s.ge trivial)) fun x => by
      induction x using MonoidAlgebra.induction_on with
      | of u => rw [l, l, t]
      | add x y a b => simp only [map_add, trace_add, a, b]
      | smul c x a => simp only [map_smul, trace_smul, a]
  replace h : ∀ u, f.1 * ρ u = ρ' u * f.1 := fun u => by simpa only [l] using h (.of K N u)
  refine ⟨f, fun g => ⟨fun e => ?_, by rintro ⟨c, rfl⟩ u; simp [h]⟩⟩
  have c : ∀ m, Commute m (f⁻¹.1 * g) := fun m => by
    have : m ∈ Submodule.span K (Set.range ρ) := s.ge trivial
    induction this using Submodule.span_induction with
    | mem _ a =>
      obtain ⟨u, rfl⟩ := a
      refine (Units.mul_right_inj f).1 ?_
      simp only [← mul_assoc, h, Units.mul_inv_cancel_right, Units.mul_inv, one_mul, e]
    | zero => exact .zero_left _
    | add _ _ _ _ a b => exact a.add_left b
    | smul c _ _ a => exact a.smul_left c
  obtain ⟨d, e⟩ := mem_range_scalar_iff_commute_single'.2 fun i j => c (single i j 1)
  exact ⟨d, by rw [← f.mul_inv_cancel_left g, ← e, scalar_apply, ← smul_one_eq_diagonal, mul_smul_comm, mul_one]⟩
end ProPGrothendieck.IR
