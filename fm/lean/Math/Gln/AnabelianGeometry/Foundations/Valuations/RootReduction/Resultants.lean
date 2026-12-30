import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem resultant_ne_zero_of_isCoprime {E : Type} [Field E] (f g : E[X]) (m n : ℕ) (hf : f.Monic)
    (hm : f.natDegree = m) (hg : g.natDegree ≤ n) (H : IsCoprime f g) :
    resultant f g m n ≠ 0 := by
  subst hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hg
  rw [resultant_add_right_deg (f := f) (g := g) (m := f.natDegree) (n := g.natDegree) k le_rfl,
    hf.coeff_natDegree, one_pow, one_mul]
  exact resultant_ne_zero f g H

theorem isCoprime_map_of_isCoprime_map {k O E : Type} [Field k] [Field O] [Field E]
    (τ : k[X] →+* O) (hτ : ∀ q : k[X], q ≠ 0 → τ q ≠ 0) (Φ : k[X] →+* E)
    (P Q : (k[X])[X]) (hP : P.Monic) (H : IsCoprime (P.map Φ) (Q.map Φ)) :
    IsCoprime (P.map τ) (Q.map τ) := by
  have hr : resultant P Q P.natDegree Q.natDegree ≠ 0 := by
    intro h0
    have := resultant_ne_zero_of_isCoprime (P.map Φ) (Q.map Φ) P.natDegree Q.natDegree (hP.map Φ)
      (hP.natDegree_map Φ) natDegree_map_le H
    rw [resultant_map_map, h0, map_zero] at this
    exact this rfl
  have hτr := hτ _ hr
  by_cases hm0 : P.natDegree = 0
  · have : P = 1 := eq_one_of_monic_natDegree_zero hP hm0
    simp [this, isCoprime_one_left]
  · obtain ⟨a, b, -, -, e⟩ := exists_mul_add_mul_eq_C_resultant (P.map τ) (Q.map τ)
      (m := P.natDegree) (n := Q.natDegree) (hP.natDegree_map τ).le natDegree_map_le (Or.inl hm0)
    rw [resultant_map_map] at e
    refine ⟨C (τ (resultant P Q P.natDegree Q.natDegree))⁻¹ * a,
      C (τ (resultant P Q P.natDegree Q.natDegree))⁻¹ * b, ?_⟩
    calc _ = C (τ (resultant P Q P.natDegree Q.natDegree))⁻¹ * (P.map τ * a + Q.map τ * b) := by
          ring
      _ = 1 := by rw [e, ← C_mul, inv_mul_cancel₀ hτr, C_1]

theorem resultantSpecialization_factor {L : Type} [Field L] (Q : L[X]) (hQ : Q.Monic) :
    ∃ l : List L[X], (∀ f ∈ l, f.Monic ∧ Irreducible f) ∧ l.prod = Q := by
  classical
  have hmem : ∀ f ∈ UniqueFactorizationMonoid.normalizedFactors Q, f.Monic ∧ Irreducible f := by
    intro f hf
    have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor f hf
    refine ⟨?_, hirr⟩
    rw [← UniqueFactorizationMonoid.normalize_normalized_factor f hf]
    exact monic_normalize hirr.ne_zero
  refine ⟨(UniqueFactorizationMonoid.normalizedFactors Q).toList, fun f hf => hmem f
    (Multiset.mem_toList.1 hf), ?_⟩
  rw [Multiset.prod_toList]
  refine eq_of_monic_of_associated ?_ hQ
    (UniqueFactorizationMonoid.prod_normalizedFactors hQ.ne_zero)
  have := monic_multiset_prod_of_monic (UniqueFactorizationMonoid.normalizedFactors Q) id
    (fun f hf => (hmem f hf).1)
  simpa using this

end G
end PadicSections
