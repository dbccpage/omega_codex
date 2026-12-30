import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.TensorQuotient
noncomputable section
open Classical TensorProduct
namespace PadicSections.G.RamifiedWittLift
open PadicSections.G.IdempotentQuotientTorsionFree PadicSections.G.RamifiedWittQuotient

section S
variable (l : ℕ) [hl : Fact l.Prime] {W M O : Type} [CommRing W] [CommRing M] [CommRing O]
  [Algebra ℤ_[l] W] [Algebra ℤ_[l] M]
  (te0 : O →* W) (ζ : M) (zb : O) (n : ℕ) (nu : ℤ_[l])

theorem phiE {X : Type} [CommRing X] (φ : W ⊗[ℤ_[l]] M →+* X) (hw : φ (wT l te0 ζ zb n) = 1)
    (hu : φ (uT l (W := W) (M := M) nu) * n = 1) : φ (E l te0 ζ zb n nu) = 1 := by
  unfold E ei
  rw [map_mul, map_sum]
  simp only [map_pow, hw, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact hu

def tensorQuotientLift {X : Type} [CommRing X] (φ : W ⊗[ℤ_[l]] M →+* X) (hw : φ (wT l te0 ζ zb n) = 1)
    (hu : φ (uT l (W := W) (M := M) nu) * n = 1) : AA l te0 ζ zb n nu →+* X :=
  Ideal.Quotient.lift _ φ (fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, map_sub, map_one, phiE l te0 ζ zb n nu φ hw hu, sub_self, mul_zero])

theorem tensorQuotientLift_mk {X : Type} [CommRing X] (φ : W ⊗[ℤ_[l]] M →+* X) (hw : φ (wT l te0 ζ zb n) = 1)
    (hu : φ (uT l (W := W) (M := M) nu) * n = 1) (t : W ⊗[ℤ_[l]] M) :
    tensorQuotientLift l te0 ζ zb n nu φ hw hu (mkA l te0 ζ zb n nu t) = φ t := rfl

def ιW : W →+* AA l te0 ζ zb n nu := (mkA l te0 ζ zb n nu).comp Algebra.TensorProduct.includeLeftRingHom

def a0A : M →+* AA l te0 ζ zb n nu :=
  (mkA l te0 ζ zb n nu).comp (Algebra.TensorProduct.includeRight (R := ℤ_[l]) (A := W)).toRingHom

theorem ιW_apply (x : W) : ιW l te0 ζ zb n nu x = mkA l te0 ζ zb n nu (x ⊗ₜ[ℤ_[l]] (1 : M)) := rfl
theorem a0A_apply (c : M) : a0A l te0 ζ zb n nu c = mkA l te0 ζ zb n nu ((1 : W) ⊗ₜ[ℤ_[l]] c) := rfl

theorem dec (hz : zb ^ n = 1) (hζ : ζ ^ n = 1) (hn : 0 < n) (hnu : nu * n = 1) (π : M)
    (hdec : ∀ c : M, ∃ i : ℕ, ∃ c', c = ζ ^ i + π * c' ∨ c = π * c') (a : AA l te0 ζ zb n nu) :
    ∃ x : W, ∃ a', a = ιW l te0 ζ zb n nu x + a0A l te0 ζ zb n nu π * a' := by
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective a
  show ∃ x : W, ∃ a', mkA l te0 ζ zb n nu t = _
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | tmul x c =>
    obtain ⟨i, c', h | h⟩ := hdec c
    · refine ⟨x * te0 zb ^ i, mkA l te0 ζ zb n nu (x ⊗ₜ c'), ?_⟩
      have e1 : x ⊗ₜ[ℤ_[l]] c = (x ⊗ₜ[ℤ_[l]] (1 : M)) * ((1 : W) ⊗ₜ[ℤ_[l]] ζ) ^ i +
          ((1 : W) ⊗ₜ[ℤ_[l]] π) * (x ⊗ₜ[ℤ_[l]] c') := by
        rw [Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, h, mul_one, one_mul, one_mul, TensorProduct.tmul_add]
      rw [e1, map_add, map_mul, map_pow, mk_zeta l te0 ζ zb n nu hz hζ hn hnu, ← map_pow, ← map_mul,
        Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul, mul_one, map_mul]
      rfl
    · refine ⟨0, mkA l te0 ζ zb n nu (x ⊗ₜ c'), ?_⟩
      have e1 : x ⊗ₜ[ℤ_[l]] c = ((1 : W) ⊗ₜ[ℤ_[l]] π) * (x ⊗ₜ[ℤ_[l]] c') := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, h, one_mul]
      rw [e1, map_mul, map_zero, zero_add]
      rfl
  | add t t' ht ht' =>
    obtain ⟨x, a, ha⟩ := ht
    obtain ⟨x', a', ha'⟩ := ht'
    refine ⟨x + x', a + a', ?_⟩
    rw [map_add, ha, ha', map_add]; ring
end S
end PadicSections.G.RamifiedWittLift
