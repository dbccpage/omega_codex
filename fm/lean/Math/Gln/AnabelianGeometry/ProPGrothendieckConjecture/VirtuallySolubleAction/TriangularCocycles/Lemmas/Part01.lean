import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Cocycles

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.IR Filter Polynomial
theorem bounded_apply_mem_bot_of_finiteOrder {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] [CompactSpace V] {ψ : Pt p V} (c : Continuous ψ) (h : ψ ∈ FiniteOrderCharacters₂ p V) {φ} (m : φ ∈ BoundedCharacterFunctions p V) :
    φ ψ ∈ (⊥ : Subalgebra (PadicAlgCl p) ℂ_[p]) := by
  have f : (Set.range ψ).Finite := IsLocallyConstant.range_finite h
  have a y : ψ y ∈ (⊥ : Subalgebra (PadicAlgCl p) ℂ_[p]) := by
    obtain ⟨n, n0, e⟩ := isOfFinOrder_iff_pow_eq_one.1 ((finite_powers (a := ψ.toHomUnits y)).1 ((f.preimage Units.val_injective.injOn).subset (by
      rintro _ ⟨k, rfl⟩; exact ⟨y ^ k, by simp⟩)))
    have i : IsIntegral (PadicAlgCl p) (ψ y) := .of_pow n0 (by rw [show ψ y ^ n = 1 by simpa using congrArg Units.val e]; exact isIntegral_one)
    exact Algebra.mem_bot.2 (minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible i)))
  induction m using Submodule.span_induction with
  | mem φ k =>
    obtain ⟨u, k⟩ := k
    have := FiniteDimensional.span_of_finite ℚ_[p] f
    refine (Submodule.span_le (p := (Subalgebra.toSubmodule (⊥ : Subalgebra (PadicAlgCl p) ℂ_[p])).restrictScalars ℚ_[p])).2 (Set.range_subset_iff.2 a)
      ((Submodule.closed_of_finiteDimensional _).mem_of_tendsto (k ψ c) (.of_forall fun n => Submodule.sum_mem _ fun y _ => ?_))
    simpa using zsmul_mem (Submodule.subset_span (R := ℚ_[p]) (Set.mem_range_self (f := ψ) y)) (u n y)
  | zero => exact zero_mem _
  | add _ _ _ _ a b => exact add_mem a b
  | smul r _ _ a => exact Subalgebra.smul_mem _ a r
theorem triangular_cocycle_lemma_holds : AV' := by
  intro p _ V _ _ _ ⟨_, _⟩ Ψ h
  have A (f : Br p V) : vl Ψ f ∈ Set.range (algebraMap (PadicAlgCl p) ℂ_[p]) := by
    have : Br p V ≤ (⊥ : Subalgebra (PadicAlgCl p) ℂ_[p]).comap (Pi.evalAlgHom _ _ Ψ) := Algebra.adjoin_le (by rintro _ ⟨φ, m, rfl⟩; exact bounded_apply_mem_bot_of_finiteOrder Ψ.2 h m)
    exact Algebra.mem_bot.1 ((Subalgebra.mem_comap _ _ _).1 (this f.2))
  refine ⟨A, fun J W c m k => ?_⟩
  obtain ⟨π, e⟩ := (Algebra.linearMap (PadicAlgCl p) ℂ_[p]).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap (PadicAlgCl p) ℂ_[p]).injective)
  have e1 : π 1 = 1 := by simpa using DFunLike.congr_fun e 1
  have e2 q a : π (a * algebraMap _ _ q) = π a * q := by rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  suffices ∀ a, ∃ s ∈ W, ∀ j, vl Ψ (s j) = algebraMap _ _ (π (a * c j)) by
    obtain ⟨s, u, v⟩ := this 1
    refine ⟨s, u, funext fun j => ?_⟩
    obtain ⟨q, o⟩ := k j
    rw [Function.comp, v, ← o, e2, e1, one_mul]
  clear k
  induction m using Submodule.span_induction with
  | mem c k =>
    obtain ⟨s, u, rfl⟩ := k
    refine fun a => ⟨_, W.smul_mem (algebraMap _ _ (π a)) u, fun j => ?_⟩
    obtain ⟨q, o⟩ := A (s j)
    show vl Ψ (_ * s j) = algebraMap _ _ (π (a * vl Ψ (s j)))
    rw [map_mul, ← o, e2, map_mul]
    rfl
  | zero => exact fun a => ⟨0, zero_mem _, by simp⟩
  | add _ _ _ _ u v =>
    intro a
    obtain ⟨s, s1, s2⟩ := u a
    obtain ⟨t, t1, t2⟩ := v a
    exact ⟨_, add_mem s1 t1, fun j => by rw [Pi.add_apply, map_add, s2, t2, Pi.add_apply, mul_add, map_add, map_add]⟩
  | smul r _ _ u => exact fun a => by simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using u (a * r)
end ProPGrothendieck.VirtuallySolubleAction
