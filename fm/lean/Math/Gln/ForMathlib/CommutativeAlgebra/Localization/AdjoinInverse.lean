import Gln.ForMathlib.Compatibility02.Lemmas

open scoped Pointwise

namespace Subalgebra

variable {k K : Type*} [CommRing k] [Field K] [Algebra k K] {A : Subalgebra k K} {b c : K}

abbrev adjoinInv (A : Subalgebra k K) (c : K) : Subalgebra k K :=
  Algebra.adjoin k (insert c⁻¹ (A : Set K))

theorem le_adjoinInv : A ≤ A.adjoinInv c := fun _ h ↦ Algebra.subset_adjoin (.inr h)

theorem inv_mem_adjoinInv : c⁻¹ ∈ A.adjoinInv c := Algebra.subset_adjoin (.inl rfl)

theorem mem_adjoinInv_of_pow_mul_mem (hc : c ≠ 0) {n : ℕ} (hb : c ^ n * b ∈ A) :
    b ∈ A.adjoinInv c := by
  have mem := mul_mem (pow_mem (inv_mem_adjoinInv (c := c)) n) (le_adjoinInv hb)
  rwa [inv_pow, inv_mul_cancel_left₀ (pow_ne_zero n hc)] at mem

theorem eventually_pow_mul_mem (hc : c ∈ A) (hc0 : c ≠ 0) (hb : b ∈ A.adjoinInv c) :
    ∀ᶠ n : ℕ in .atTop, c ^ n * b ∈ A :=
  have generators : c • insert c⁻¹ (A : Set K) ⊆ A :=
    Set.smul_set_subset_iff.2 (Set.forall_mem_insert.2 ⟨by simp [hc0], fun _ ↦ mul_mem hc⟩)
  Filter.eventually_atTop.2
    (Algebra.pow_smul_mem_of_smul_subset_of_mem_adjoin c _ A generators hb hc)

theorem isLocalization_away {R : Type*} [CommRing R] [Algebra k R] {B : Subalgebra k K}
    (f : R →ₐ[k] B) (injective : Function.Injective f) {c : R} (hc : (f c : K) ≠ 0)
    (eq : B = Algebra.adjoin k (insert (f c : K)⁻¹ (Set.range fun a ↦ (f a : K)))) :
    letI := f.toAlgebra
    IsLocalization.Away c B := by
  let := f.toAlgebra
  have unit : IsUnit (f c) :=
    .of_mul_eq_one ⟨(f c : K)⁻¹, eq.ge (Algebra.subset_adjoin (.inl rfl))⟩
      (Subtype.ext (mul_inv_cancel₀ hc))
  have fraction (b : B) : ∃ (n : ℕ) (a : R), b * f c ^ n = f a := by
    obtain ⟨n, a, ha⟩ :=
      (eventually_pow_mul_mem (A := (B.val.comp f).range) (c := f c) ⟨c, rfl⟩ hc (eq.le b.2)).exists
    exact ⟨n, a, Subtype.ext (by simpa [mul_comm] using ha.symm)⟩
  exact .mk c unit fraction fun a a' h ↦ ⟨0, by rw [injective h]⟩

theorem etale_inclusion_adjoinInv (hc : c ∈ A) (hc0 : c ≠ 0) :
    (inclusion (A.le_adjoinInv (c := c))).toRingHom.Etale := by
  let f := inclusion (A.le_adjoinInv (c := c))
  algebraize [f.toRingHom]
  have : IsLocalization.Away (⟨c, hc⟩ : A) (A.adjoinInv c) :=
    isLocalization_away f (inclusion_injective _) hc0 (by simp [f])
  exact Algebra.Etale.of_isLocalizationAway (⟨c, hc⟩ : A)

end Subalgebra
