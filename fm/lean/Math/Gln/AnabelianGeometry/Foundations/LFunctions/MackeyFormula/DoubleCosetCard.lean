import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.MackeyFormula.DoubleCosetTerms

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem card_doubleCoset_powers_eq_card_mul {Q : Type} [Group Q] [Fintype Q] [DecidableEq Q] (C : Subgroup Q)
    [DecidablePred (· ∈ C)] (h F : Q) (f : ℕ) (hf1 : 1 ≤ f) (hfC : h * F ^ f * h⁻¹ ∈ C)
    (hmin : ∀ f', 1 ≤ f' → f' < f → h * F ^ f' * h⁻¹ ∉ C) (P : Q → Prop) [DecidablePred P]
    (hP : ∀ x, P x ↔ ∃ c ∈ C, ∃ a : ℕ, x = c * h * F ^ a) :
    (Finset.univ.filter P).card = Fintype.card C * f := by
  have himg : Finset.univ.filter P =
      (Finset.univ : Finset (C × Fin f)).image fun p => (p.1 : Q) * h * F ^ (p.2 : ℕ) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hP]
    constructor
    · rintro ⟨c, hc, a, rfl⟩
      refine ⟨⟨⟨c * (h * F ^ f * h⁻¹) ^ (a / f), C.mul_mem hc (C.pow_mem hfC _)⟩,
        ⟨a % f, Nat.mod_lt _ hf1⟩⟩, ?_⟩
      simp only
      rw [conj_pow, ← pow_mul]
      conv_rhs => rw [← Nat.div_add_mod a f]
      rw [pow_add]
      simp only [mul_assoc, inv_mul_cancel_left]
    · rintro ⟨⟨c, a⟩, rfl⟩
      exact ⟨c, c.2, a, rfl⟩
  rw [himg, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  rintro ⟨c, a⟩ ⟨c', a'⟩ heq
  simp only at heq
  have heq' : (c : Q) = c' * h * F ^ (a' : ℕ) * (h * F ^ (a : ℕ))⁻¹ := by
    rw [← heq]
    group
  have e : h * F ^ ((a' : ℤ) - (a : ℕ)) * h⁻¹ = (c' : Q)⁻¹ * c := by
    rw [heq']
    group
  have hmem : h * F ^ ((a' : ℤ) - (a : ℕ)) * h⁻¹ ∈ C := by
    rw [e]
    exact C.mul_mem (C.inv_mem c'.2) c.2
  have hd := (conj_zpow_mem_iff_dvd C h F f hf1 hfC hmin _).1 hmem
  have ha := a.2
  have ha' := a'.2
  have h0 : ((a' : ℕ) : ℤ) - (a : ℕ) = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd hd
    rw [abs_sub_lt_iff]
    constructor <;> omega
  have haa : a = a' := Fin.ext (by omega)
  subst haa
  have hcc : (c : Q) = c' := by
    have := heq
    exact mul_right_cancel (mul_right_cancel this)
  rw [Subtype.ext hcc]

end FunctionFieldLFunctionRoots
end G
end PadicSections
