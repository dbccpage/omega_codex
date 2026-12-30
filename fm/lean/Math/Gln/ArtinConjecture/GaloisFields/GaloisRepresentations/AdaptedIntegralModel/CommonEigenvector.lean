import Mathlib
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.SchurConjugationElimination
section fixv
variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {m : ℕ}

theorem fixed_vec (P : Subgroup (GL (Fin m) k)) [Finite P] (hP : IsPGroup p P) (w : Fin m → k) (hw : w ≠ 0) :
    ∃ v : Fin m → k, v ≠ 0 ∧ ∀ x ∈ P, (x : GL (Fin m) k).val *ᵥ v = v := by
  classical
  let O : Set (Fin m → k) := Set.range fun x : P => (x : GL (Fin m) k).val *ᵥ w
  have hO : O.Finite := Set.finite_range _
  let S : Submodule ℤ (Fin m → k) := Submodule.span ℤ O
  have stab : ∀ x ∈ P, ∀ s ∈ S, (x : GL (Fin m) k).val *ᵥ s ∈ S := by
    intro x hx s hs
    induction hs using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨z, rfl⟩ := hy
      rw [Matrix.mulVec_mulVec]
      exact Submodule.subset_span ⟨⟨x, hx⟩ * z, by simp⟩
    | zero => rw [Matrix.mulVec_zero]; exact S.zero_mem
    | add a b _ _ ha hb => rw [Matrix.mulVec_add]; exact S.add_mem ha hb
    | smul n a _ ha =>
      have : (x : GL (Fin m) k).val *ᵥ (n • a) = n • ((x : GL (Fin m) k).val *ᵥ a) :=
        map_zsmul (Matrix.toLin' (x : GL (Fin m) k).val).toAddMonoidHom n a
      rw [this]; exact S.smul_mem n ha
  have hfin : Module.Finite ℤ S := Module.Finite.span_of_finite ℤ hO
  have htor : Module.IsTorsion ℤ S := fun s => by
    refine ⟨⟨(p : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast (Fact.out : p.Prime).ne_zero)⟩, ?_⟩
    ext i
    show ((p : ℤ) • (s : Fin m → k)) i = 0
    simp [CharP.cast_eq_zero]
  have : Finite S := Module.finite_of_fg_torsion S htor
  let act : MulAction P S :=
    { smul := fun x s => ⟨(x : GL (Fin m) k).val *ᵥ s.1, stab x x.2 s.1 s.2⟩
      one_smul := fun s => Subtype.ext (show (1 : GL (Fin m) k).val *ᵥ s.1 = s.1 by simp)
      mul_smul := fun x y s => Subtype.ext (show ((x * y : P) : GL (Fin m) k).val *ᵥ s.1 =
        (x : GL (Fin m) k).val *ᵥ ((y : GL (Fin m) k).val *ᵥ s.1) by simp [Matrix.mulVec_mulVec]) }
  have hwS : w ∈ S := Submodule.subset_span ⟨1, by simp⟩
  have hord : addOrderOf (⟨w, hwS⟩ : S) = p := by
    refine addOrderOf_eq_prime ?_ ?_
    · ext i; simp [CharP.cast_eq_zero]
    · intro h; exact hw (congrArg Subtype.val h)
  have hdvd : p ∣ Nat.card S := hord ▸ addOrderOf_dvd_natCard _
  have h0 : (0 : S) ∈ MulAction.fixedPoints P S := fun x => Subtype.ext (by
    show (x : GL (Fin m) k).val *ᵥ (0 : Fin m → k) = 0; simp)
  obtain ⟨b, hb, hb0⟩ := hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point S hdvd h0
  refine ⟨b.1, fun e => hb0 (Subtype.ext e.symm), fun x hx => ?_⟩
  have := congrArg Subtype.val (hb ⟨x, hx⟩)
  exact this

theorem fixed_eig (hp2 : p ≠ 2) (P : Subgroup (GL (Fin m) k)) [Finite P] (hP : IsPGroup p P)
    (σ : GL (Fin m) k) (hσ : σ * σ = 1) (hN : ∀ x ∈ P, σ * x * σ ∈ P) (hm : 0 < m) :
    ∃ v : Fin m → k, v ≠ 0 ∧ (∀ x ∈ P, (x : GL (Fin m) k).val *ᵥ v = v) ∧
      (σ.val *ᵥ v = v ∨ σ.val *ᵥ v = -v) := by
  obtain ⟨w, hw0, hw⟩ := fixed_vec P hP (Pi.single ⟨0, hm⟩ 1) (by simp [funext_iff, Pi.single_apply])
  have hσσ : σ.val * σ.val = 1 := by rw [← Units.val_mul, hσ, Units.val_one]
  have hσw : ∀ x ∈ P, (x : GL (Fin m) k).val *ᵥ (σ.val *ᵥ w) = σ.val *ᵥ w := fun x hx => by
    have h1 := hw _ (hN x hx)
    have e : x = σ * (σ * x * σ) * σ := by
      rw [← mul_assoc, ← mul_assoc, hσ, one_mul, mul_assoc, hσ, mul_one]
    have e2 : (σ * (σ * x * σ) * σ).val *ᵥ (σ.val *ᵥ w) = σ.val *ᵥ ((σ * x * σ).val *ᵥ w) := by
      rw [Units.val_mul, Units.val_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc, hσσ, Matrix.mul_one,
        ← Matrix.mulVec_mulVec]
    conv_lhs => rw [e]
    rw [e2, h1]
  have h2 : (2 : k) ≠ 0 := by
    intro h
    have := (CharP.cast_eq_zero_iff k p 2).1 (by exact_mod_cast h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 this)
  by_cases hplus : w + σ.val *ᵥ w = 0
  · refine ⟨w - σ.val *ᵥ w, ?_, fun x hx => ?_, Or.inr ?_⟩
    · intro h
      have hs : σ.val *ᵥ w = w := (sub_eq_zero.1 h).symm
      have : (2 : k) • w = 0 := by rw [hs] at hplus; rw [two_smul]; exact hplus
      exact hw0 ((smul_eq_zero.1 this).resolve_left h2)
    · rw [Matrix.mulVec_sub, hw x hx, hσw x hx]
    · rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hσσ, Matrix.one_mulVec, neg_sub]
  · refine ⟨w + σ.val *ᵥ w, hplus, fun x hx => ?_, Or.inl ?_⟩
    · rw [Matrix.mulVec_add, hw x hx, hσw x hx]
    · rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hσσ, Matrix.one_mulVec, add_comm]
end fixv
end ArtinGaloisProofs.SchurConjugationElimination
