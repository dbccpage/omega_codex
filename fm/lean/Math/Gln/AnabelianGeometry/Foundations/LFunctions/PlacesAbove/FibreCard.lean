import Mathlib

namespace PadicSections
namespace G
namespace CyclicDoubleCosetCardinality

variable {Q : Type} [Group Q]

theorem mem_of_pow (C : Subgroup Q) (s γ : Q) (f : ℕ) (hfC : s * γ ^ f * s⁻¹ ∈ C) (t : ℕ) :
    s * γ ^ (f * t) * s⁻¹ ∈ C := by
  have : s * γ ^ (f * t) * s⁻¹ = (s * γ ^ f * s⁻¹) ^ t := by
    rw [pow_mul, ← conj_pow]
  rw [this]; exact C.pow_mem hfC t

theorem card_fib [Finite Q] (C : Subgroup Q) (s γ : Q) (f : ℕ) (hf : 1 ≤ f)
    (hfC : s * γ ^ f * s⁻¹ ∈ C) (hmin : ∀ f', 1 ≤ f' → f' < f → s * γ ^ f' * s⁻¹ ∉ C) :
    Nat.card {q : Q // ∃ c ∈ C, ∃ n : ℕ, q = c * s * γ ^ n} = f * Nat.card C := by
  let φ : C × Fin f → {q : Q // ∃ c ∈ C, ∃ n : ℕ, q = c * s * γ ^ n} :=
    fun p => ⟨(p.1 : Q) * s * γ ^ (p.2 : ℕ), p.1, p.1.2, p.2, rfl⟩
  have hinj : Function.Injective φ := by
    have key : ∀ (c c' : C) (i j : ℕ), i ≤ j → j < f →
        (c : Q) * s * γ ^ i = (c' : Q) * s * γ ^ j → c = c' ∧ i = j := by
      intro c c' i j hij hj h
      by_cases hij' : i = j
      · subst hij'
        refine ⟨Subtype.ext ?_, rfl⟩
        simpa using h
      · exfalso
        apply hmin (j - i) (by omega) (by omega)
        have e : s * γ ^ (j - i) * s⁻¹ = (c' : Q)⁻¹ * c := by
          have h2 : γ ^ j = γ ^ i * γ ^ (j - i) := by rw [← pow_add]; congr 1; omega
          rw [h2] at h
          have : (c : Q) = (c' : Q) * (s * γ ^ (j - i) * s⁻¹) * (s * γ ^ i) * (s * γ ^ i)⁻¹ := by
            rw [mul_inv_cancel_right]
            calc (c : Q) = (c : Q) * s * γ ^ i * (s * γ ^ i)⁻¹ := by group
              _ = _ := by rw [h]; group
          rw [this]; group
        rw [e]; exact C.mul_mem (C.inv_mem c'.2) c.2
    rintro ⟨c, i⟩ ⟨c', j⟩ h
    have h' : (c : Q) * s * γ ^ (i : ℕ) = (c' : Q) * s * γ ^ (j : ℕ) := congrArg Subtype.val h
    rcases le_total (i : ℕ) j with hij | hij
    · obtain ⟨h1, h2⟩ := key c c' i j hij j.2 h'
      exact Prod.ext h1 (Fin.ext h2)
    · obtain ⟨h1, h2⟩ := key c' c j i hij i.2 h'.symm
      exact Prod.ext h1.symm (Fin.ext h2.symm)
  have hsurj : Function.Surjective φ := by
    rintro ⟨q, c, hc, n, rfl⟩
    have hf0 : 0 < f := hf
    have hm := mem_of_pow C s γ f hfC (n / f)
    refine ⟨(⟨c * (s * γ ^ (f * (n / f)) * s⁻¹), C.mul_mem hc hm⟩, ⟨n % f, Nat.mod_lt _ hf0⟩), ?_⟩
    apply Subtype.ext
    change c * (s * γ ^ (f * (n / f)) * s⁻¹) * s * γ ^ (n % f) = c * s * γ ^ n
    have : γ ^ n = γ ^ (f * (n / f)) * γ ^ (n % f) := by rw [← pow_add, Nat.div_add_mod]
    rw [this]; group
  rw [← Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩), Nat.card_prod, Nat.card_eq_fintype_card (α := Fin f),
    Fintype.card_fin, mul_comm]

end CyclicDoubleCosetCardinality
end G
end PadicSections
