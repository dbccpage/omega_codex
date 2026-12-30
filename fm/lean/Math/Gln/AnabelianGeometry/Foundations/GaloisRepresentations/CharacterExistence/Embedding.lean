import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace ConstantFieldEmbedding

theorem emb {Om : Type} [Field Om] {p : ℕ} (hp : p.Prime) (T : Set Om)
    (hT : ∀ x ∈ T, ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x)
    (hnu : ¬ IsUnit ((p : ℕ) : Subring.closure T))
    (C : Type) [Field C] [IsAlgClosed C] [CharP C p] :
    Nonempty (Subring.closure T →+* C) := by
  have := Fact.mk hp
  set A := Subring.closure T
  have hI : Ideal.span {((p : ℕ) : A)} ≠ ⊤ := by
    rwa [Ne, Ideal.span_singleton_eq_top]
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hI
  letI : Field (A ⧸ M) := Ideal.Quotient.field M
  have hc : ((p : ℕ) : A ⧸ M) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk M), Ideal.Quotient.eq_zero_iff_mem]
    exact hle (Ideal.subset_span rfl)
  haveI : CharP (A ⧸ M) p := (CharP.charP_iff_prime_eq_zero hp).mpr hc
  letI : Algebra (ZMod p) (A ⧸ M) := ZMod.algebra _ p
  letI : Algebra (ZMod p) C := ZMod.algebra _ p
  have hint : ∀ a : A, IsIntegral (ZMod p) (Ideal.Quotient.mk M a) := by
    rintro ⟨a, ha⟩
    induction ha using Subring.closure_induction with
    | mem x hx =>
      obtain ⟨n, hn, hxn⟩ := hT x hx
      refine ⟨Polynomial.X ^ (p ^ n) - Polynomial.X, ?_, ?_⟩
      · apply Polynomial.monic_X_pow_sub
        rw [Polynomial.degree_X]
        exact_mod_cast Nat.one_lt_pow (by omega) hp.one_lt
      · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X]
        rw [← map_pow, sub_eq_zero]
        congr 1
        exact Subtype.ext hxn
    | zero => exact (show (⟨0, Subring.zero_mem _⟩ : A) = 0 from rfl) ▸ (map_zero (Ideal.Quotient.mk M)).symm ▸ isIntegral_zero
    | one => exact (show (⟨1, Subring.one_mem _⟩ : A) = 1 from rfl) ▸ (map_one (Ideal.Quotient.mk M)).symm ▸ isIntegral_one
    | add x y hx hy ihx ihy =>
      have : (⟨x + y, Subring.add_mem _ hx hy⟩ : A) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [this, map_add]; exact ihx.add ihy
    | neg x hx ihx =>
      have : (⟨-x, Subring.neg_mem _ hx⟩ : A) = -⟨x, hx⟩ := rfl
      rw [this, map_neg]; exact ihx.neg
    | mul x y hx hy ihx ihy =>
      have : (⟨x * y, Subring.mul_mem _ hx hy⟩ : A) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
      rw [this, map_mul]; exact ihx.mul ihy
  haveI : Algebra.IsAlgebraic (ZMod p) (A ⧸ M) := by
    refine ⟨fun q => ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact (hint a).isAlgebraic
  exact ⟨(IsAlgClosed.lift : (A ⧸ M) →ₐ[ZMod p] C).toRingHom.comp (Ideal.Quotient.mk M)⟩

end ConstantFieldEmbedding
end G
end PadicSections
