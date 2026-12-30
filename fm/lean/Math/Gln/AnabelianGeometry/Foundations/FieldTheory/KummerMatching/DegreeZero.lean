import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerMatching.Statements

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem same_degree_trivial_on_constants : SameDegreeTrivialOnConstants := by
  intro p _ E E' _ _ _ _ g x a hg hx hfix c hc
  obtain ⟨n, hn, hcn⟩ := hc
  have hp : p.Prime := Fact.out
  set N : ℕ+ := ⟨n, by omega⟩ with hN
  set k := (a.1 N).val with hk
  have hkn : k < n := by
    haveI : NeZero (N : ℕ) := ⟨N.ne_zero⟩
    exact ZMod.val_lt (a.1 N)
  have hk0 : k = 0 := by
    by_contra hk0
    letI : Algebra (ZMod p) (HE.Cl E) := ZMod.algebra _ _
    let φ : GaloisField p n →ₐ[ZMod p] HE.Cl E := IsAlgClosed.lift
    have hcard : Nat.card (GaloisField p n) = p ^ n := GaloisField.card p n (by omega)
    haveI : Fintype (GaloisField p n) := Fintype.ofFinite _
    have hall : ∀ s : GaloisField p n, s ^ (p ^ k) = s := by
      intro s
      have hsn : s ^ (p ^ n) = s := by
        have := FiniteField.pow_card s
        rwa [← Nat.card_eq_fintype_card, hcard] at this
      have hφn : (φ s) ^ (p ^ (N : ℕ)) = φ s := by
        show (φ s) ^ (p ^ n) = φ s
        rw [← map_pow, hsn]
      have h1 := hg N (φ s) ⟨n, hn, hφn⟩ hφn
      rw [hfix _ ⟨n, hn, hφn⟩] at h1
      apply φ.toRingHom.injective
      change φ (s ^ (p ^ k)) = φ s
      rw [map_pow]
      exact h1.symm
    have hq : 1 < p ^ k := Nat.one_lt_pow hk0 hp.one_lt
    have hne : (X ^ (p ^ k) - X : (GaloisField p n)[X]) ≠ 0 :=
      FiniteField.X_pow_card_sub_X_ne_zero _ hq
    have hsub : (Finset.univ : Finset (GaloisField p n)).val ⊆ (X ^ (p ^ k) - X : (GaloisField p n)[X]).roots := by
      intro s _
      rw [Polynomial.mem_roots hne]
      simp [hall s]
    have hle := Polynomial.card_le_degree_of_subset_roots hsub
    rw [FiniteField.X_pow_card_sub_X_natDegree_eq _ hq, Finset.card_univ,
      ← Nat.card_eq_fintype_card, hcard] at hle
    have := Nat.pow_lt_pow_right hp.one_lt hkn
    omega
  have h2 := hx N c ⟨n, hn, hcn⟩ hcn
  rw [← hk, hk0, pow_zero, pow_one] at h2
  exact h2

end G
end PadicSections
