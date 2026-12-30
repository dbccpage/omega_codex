import Mathlib

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Irreducibility

open Matrix Module

variable {p n : ℕ} [Fact p.Prime] {P : Type} [Group P] (π : P →* Matrix (Fin n) (Fin n) (PadicAlgCl p))
  (X D : Type) [AddCommGroup X] [Module (PadicAlgCl p) X] [AddCommGroup D] [Module ℤ_[p] D]

structure DualLattice where
  act : Representation ℤ_[p] P D
  toHom : D →ₗ[ℤ_[p]] X →ₗ[PadicAlgCl p] Fin n → PadicAlgCl p
  injective : Function.Injective toHom
  toHom_act : ∀ a d z, toHom (act a d) z = π a *ᵥ toHom d z
  separates : ∀ z, (∀ d, toHom d z = 0) → z = 0

namespace DualLattice

variable {π X D} (M : DualLattice π X D)

def functionals : Submodule (ZMod p) (D →+ ZMod p) where
  carrier := {ℓ | ∀ a d, ℓ (M.act a d) = ℓ d}
  zero_mem' _ _ := rfl
  add_mem' h h' a d := congrArg₂ (· + ·) (h a d) (h' a d)
  smul_mem' c _ h a d := congrArg (c • ·) (h a d)

def operators (Z : Submodule (PadicAlgCl p) X) : Subalgebra ℤ_[p] (End ℤ_[p] D) where
  carrier := {T | ∃ T' : End (PadicAlgCl p) X, (∀ z ∈ Z, T' z ∈ Z) ∧
    ∀ d z, M.toHom (T d) z = M.toHom d (T' z)}
  mul_mem' := fun ⟨S, hS, eS⟩ ⟨T, hT, eT⟩ =>
    ⟨T * S, fun z hz => hT _ (hS z hz), fun _ _ => (eS _ _).trans (eT _ _)⟩
  add_mem' := fun ⟨S, hS, eS⟩ ⟨T, hT, eT⟩ =>
    ⟨S + T, fun z hz => add_mem (hS z hz) (hT z hz), fun _ _ => by simp [eS, eT]⟩
  algebraMap_mem' c :=
    ⟨algebraMap ℤ_[p] (PadicAlgCl p) c • 1, fun z hz => Z.smul_mem _ hz, fun _ _ => by simp⟩

theorem ext_apply {d d' : D} (h : ∀ z, M.toHom d z = M.toHom d' z) : d = d' :=
  M.injective (LinearMap.ext h)

theorem apply_act {Z : Submodule (PadicAlgCl p) X} {T : End ℤ_[p] D} (hT : T ∈ M.operators Z) (a : P)
    (d : D) : T (M.act a d) = M.act a (T d) := by
  obtain ⟨T', -, e⟩ := hT
  exact M.ext_apply fun z => by simp only [e, M.toHom_act]

end DualLattice

variable {D}

theorem functional_smul (ℓ : D →+ ZMod p) (c : ℤ_[p]) (d : D) : ℓ (c • d) = c.toZMod * ℓ d := by
  have h := PadicInt.toZMod_spec c
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton, ZMod.cast_eq_val] at h
  obtain ⟨e, he⟩ := h
  conv_lhs => rw [sub_eq_iff_eq_add.1 he]
  rw [add_smul, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_add, map_nsmul, map_nsmul,
    nsmul_eq_mul, nsmul_eq_mul, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_mul, zero_add]

theorem functional_eq_zero (ℓ : D →+ ZMod p) {S : Set D} (h : ∀ d ∈ S, ℓ d = 0) {d : D}
    (hd : d ∈ Submodule.span ℤ_[p] S) : ℓ d = 0 := by
  induction hd using Submodule.span_induction <;> simp [functional_smul, *]

variable (p D) in
theorem finite_addMonoidHom [Module.Finite ℤ_[p] D] : Finite (D →+ ZMod p) := by
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := ℤ_[p]) (M := D)
  refine .of_injective (fun ℓ (d : S) => ℓ d) fun ℓ ℓ' h => AddMonoidHom.ext fun d => ?_
  exact sub_eq_zero.1 (functional_eq_zero (ℓ - ℓ') (S := S)
    (fun d hd => sub_eq_zero.2 (congrFun h ⟨d, hd⟩)) (hS ▸ Submodule.mem_top))

instance instFiniteSubtypeAddMonoidHomZModMemSubmoduleFunctionalsOfFinitePadicInt {π X} [AddCommGroup X] [Module (PadicAlgCl p) X] [Module.Finite ℤ_[p] D]
    (M : DualLattice (p := p) (n := n) (P := P) π X D) : Finite M.functionals :=
  have := finite_addMonoidHom p D
  Subtype.finite

end MainClauses.AnabelianReciprocity.Tower.Exact.Irreducibility
