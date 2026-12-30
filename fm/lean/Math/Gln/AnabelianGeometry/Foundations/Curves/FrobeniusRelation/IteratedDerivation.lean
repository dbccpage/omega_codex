import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicForms.PBasisJets

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

variable {k F : Type} [Field k] [Field F] [Algebra k F]

noncomputable def coeffInDifferentialBasis (t : F) (ht : dd (k := k) t ≠ 0)
    (hs : ∀ ω : KaehlerDifferential k F, ∃ h : F, ω = h • dd (k := k) t) :
    KaehlerDifferential k F →ₗ[F] F :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton F _ (dd (k := k) t))
    ⟨smul_left_injective F ht, fun ω => by obtain ⟨h, e⟩ := hs ω; exact ⟨h, e.symm⟩⟩).symm.toLinearMap

theorem coeffInDifferentialBasis_smul (t : F) (ht : dd (k := k) t ≠ 0)
    (hs : ∀ ω : KaehlerDifferential k F, ∃ h : F, ω = h • dd (k := k) t) (h : F) :
    coeffInDifferentialBasis t ht hs (h • dd (k := k) t) = h := by
  unfold coeffInDifferentialBasis
  exact (LinearEquiv.ofBijective _ _).symm_apply_apply h

theorem derivByElement_eq (t : F) (ht : dd (k := k) t ≠ 0)
    (hs : ∀ ω : KaehlerDifferential k F, ∃ h : F, ω = h • dd (k := k) t)
    (ω : KaehlerDifferential k F) : ω = coeffInDifferentialBasis t ht hs ω • dd (k := k) t := by
  obtain ⟨h, rfl⟩ := hs ω
  rw [coeffInDifferentialBasis_smul]

noncomputable def derivByElement (t : F) (ht : dd (k := k) t ≠ 0)
    (hs : ∀ ω : KaehlerDifferential k F, ∃ h : F, ω = h • dd (k := k) t) : Derivation k F F :=
  (coeffInDifferentialBasis t ht hs).compDer (KaehlerDifferential.D k F)

theorem derivByElement_apply (t : F) (ht : dd (k := k) t ≠ 0)
    (hs : ∀ ω : KaehlerDifferential k F, ∃ h : F, ω = h • dd (k := k) t) (f : F) :
    derivByElement t ht hs f = coeffInDifferentialBasis t ht hs (dd (k := k) f) := rfl

theorem derivByElement_t (t : F) (ht : dd (k := k) t ≠ 0)
    (hs : ∀ ω : KaehlerDifferential k F, ∃ h : F, ω = h • dd (k := k) t) :
    derivByElement t ht hs t = 1 := by
  rw [derivByElement_apply, ← one_smul F (dd (k := k) t), coeffInDifferentialBasis_smul]

theorem derivation_iterate_sum₂ (D : Derivation k F F) (n : ℕ) {ι : Type} (s : Finset ι) (x : ι → F) :
    (⇑D)^[n] (∑ i ∈ s, x i) = ∑ i ∈ s, (⇑D)^[n] (x i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sum]

theorem derivation_pow_char_eq_zero₂ (p : ℕ) [CharP F p] (D : Derivation k F F) (u : F) : D (u ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

theorem iter_mon (D : Derivation k F F) (t c : F) (hDt : D t = 1) (hc : D c = 0)
    (s m : ℕ) : (⇑D)^[m] (c * t ^ s) = (s.descFactorial m : F) * (c * t ^ (s - m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Nat.descFactorial_succ]
    simp only [Derivation.leibniz, Derivation.leibniz_pow, hDt, hc, Derivation.map_natCast,
      smul_eq_mul, nsmul_eq_mul, mul_one, mul_zero, add_zero, Nat.cast_mul, Nat.sub_sub]
    ring

end G
end PadicSections
