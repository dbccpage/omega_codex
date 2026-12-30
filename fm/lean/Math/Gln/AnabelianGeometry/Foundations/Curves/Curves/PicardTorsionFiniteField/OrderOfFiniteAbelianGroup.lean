import Mathlib

namespace PadicSections
namespace K

theorem card_eq_card_torsion_mul_not_dvd {K : Type} [AddCommGroup K] [Finite K] (l : ℕ) (hl : l.Prime)
    (h : ∀ (n : ℕ) (y : K), l ^ n • y = 0 → l • y = 0) :
    ∃ c : ℕ, ¬ l ∣ c ∧ Nat.card K = Nat.card {y : K | l • y = 0} * c := by
  classical
  obtain ⟨e, c, hc, hN⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.card_pos (α := K)).ne' l hl.ne_one
  let φ : K →+ K := nsmulAddMonoidHom c
  have hφ : ∀ y : K, φ y = c • y := fun _ => rfl
  refine ⟨Nat.card φ.ker, ?_, ?_⟩
  · intro hdvd
    have : Fact l.Prime := ⟨hl⟩
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' l hdvd
    have h1 : c • (x : K) = 0 := by rw [← hφ]; exact x.2
    have h2 : addOrderOf (x : K) = l := by rw [AddSubgroup.addOrderOf_coe]; exact hx
    exact hc (h2 ▸ addOrderOf_dvd_of_nsmul_eq_zero h1)
  · have hmem : ∀ y : K, y ∈ φ.range ↔ y ∈ {y : K | l • y = 0} := by
      intro y
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, rfl⟩
        refine h e _ ?_
        rw [hφ, smul_smul, ← hN]
        exact card_nsmul_eq_zero'
      · intro hy
        have hco : IsCoprime (c : ℤ) (l : ℤ) :=
          Nat.isCoprime_iff_coprime.2 (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hl).2 hc))
        obtain ⟨u, v, huv⟩ := hco
        refine ⟨u • y, ?_⟩
        rw [hφ]
        have hy' : (l : ℤ) • y = 0 := by rw [natCast_zsmul]; exact hy
        calc c • u • y = ((u * c : ℤ)) • y := by rw [mul_comm, mul_zsmul, natCast_zsmul]
          _ = (u * c + v * l : ℤ) • y := by rw [add_zsmul, ← smul_smul v, hy', smul_zero, add_zero]
          _ = y := by rw [huv, one_zsmul]
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv,
      Nat.card_congr (Equiv.subtypeEquivRight hmem)]

end K
end PadicSections
