import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace RootsOfUnityCharacters

theorem zpow_val_add {k : Type} [Field k] {n : ℕ} {ζ : k} (hζ : IsPrimitiveRoot ζ n) [NeZero n]
    (a b : ZMod n) : ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
  rw [← pow_add, ZMod.val_add]
  conv_rhs => rw [← Nat.div_add_mod (a.val + b.val) n, pow_add, pow_mul, hζ.pow_eq_one, one_pow,
    one_mul]

theorem zpow_val_nsmul {k : Type} [Field k] {n : ℕ} {ζ : k} (hζ : IsPrimitiveRoot ζ n) [NeZero n]
    (m : ℕ) (a : ZMod n) : ζ ^ (m • a).val = (ζ ^ a.val) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [succ_nsmul, zpow_val_add hζ, ih, pow_succ]

theorem zpow_val_neg {k : Type} [Field k] {n : ℕ} {ζ : k} (hζ : IsPrimitiveRoot ζ n) [NeZero n]
    (a : ZMod n) : ζ ^ (-a).val = (ζ ^ a.val)⁻¹ := by
  have h0 : ζ ≠ 0 := hζ.ne_zero (NeZero.ne n)
  have h := zpow_val_add hζ (-a) a
  rw [neg_add_cancel, ZMod.val_zero, pow_zero] at h
  exact eq_inv_of_mul_eq_one_left h.symm

theorem zpow_val_sub {k : Type} [Field k] {n : ℕ} {ζ : k} (hζ : IsPrimitiveRoot ζ n) [NeZero n]
    (a b : ZMod n) : ζ ^ (a - b).val = ζ ^ a.val / ζ ^ b.val := by
  rw [sub_eq_add_neg, zpow_val_add hζ, zpow_val_neg hζ, div_eq_mul_inv]

theorem exists_prim {k : Type} [Field k] [IsAlgClosed k] (n : ℕ) (hn : 0 < n) (hnk : (n : k) ≠ 0) :
    ∃ ζ : k, IsPrimitiveRoot ζ n := by
  have : NeZero (n : k) := ⟨hnk⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic n k)
    (Polynomial.degree_cyclotomic_pos n k hn).ne'
  exact ⟨z, (Polynomial.isRoot_cyclotomic_iff).1 hz⟩

theorem restr_ex {K F' Om : Type} [Field K] [Field F'] [Field Om] [Algebra K F'] [Algebra K Om]
    [IsAlgClosure K Om] [IsGalois K F'] (j : F' →ₐ[K] Om) :
    ∃ rs : (Om ≃ₐ[K] Om) → (F' ≃ₐ[K] F'),
      (∀ σ (x : F'), σ (j x) = j (rs σ x)) ∧ Function.Surjective rs := by
  let _ : Algebra F' Om := j.toRingHom.toAlgebra
  have : IsScalarTower K F' Om := IsScalarTower.of_algebraMap_eq (fun x => (j.commutes x).symm)
  have : Normal K F' := IsGalois.to_normal
  have : Normal K Om := IsAlgClosure.normal K Om
  refine ⟨fun σ => σ.restrictNormal F', fun σ x => (AlgEquiv.restrictNormal_commutes σ F' x).symm,
    fun τ => ?_⟩
  obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := F') Om τ
  exact ⟨σ, hσ⟩

end RootsOfUnityCharacters
end G
end PadicSections
