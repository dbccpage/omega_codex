import Gln.AnabelianGeometry.Foundations.Curves.PlaneNets.PrimeFactor

namespace PadicSections
namespace G

open MvPolynomial

private theorem X_dvd_of_prime_factor_dvd_X_sub_C {k : Type} [Field k] (La f : MvPolynomial (Fin 2) k)
    (hLa : Prime La) (hLf : La ∣ f) (h0 : eval 0 La = 0) (i : Fin 2) (al : k)
    (hd : La ∣ X i - C al) : X i ∣ f := by
  obtain ⟨r, hr⟩ := hd
  have hal : al = 0 := by
    have := congrArg (eval 0) hr
    rw [map_sub, map_mul, eval_X, eval_C, h0, zero_mul, Pi.zero_apply] at this
    linear_combination -this
  subst hal
  have hX : La ∣ X i := ⟨r, by simpa using hr⟩
  have hass := hLa.associated_of_dvd (X_prime (R := k) (i := i)) hX
  exact hass.symm.dvd.trans hLf

theorem eval_zero_eq_zero_of_affine_zeros_subset {k : Type} [Field k] [IsAlgClosed k] (f g : MvPolynomial (Fin 2) k)
    (A B : Finset k) (h00 : eval 0 f = 0) (h10 : eval ![1, 0] f ≠ 0) (h01 : eval ![0, 1] f ≠ 0)
    (hfg : ∀ v : Fin 2 → k, eval v f = 0 → v 0 ∉ A → v 1 ∉ B → eval v g = 0) :
    eval 0 g = 0 := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact h10 (map_zero _)
  obtain ⟨La, hLam, hLa0⟩ : ∃ La ∈ UniqueFactorizationMonoid.factors f, eval 0 La = 0 := by
    have hprod := UniqueFactorizationMonoid.factors_prod hf0
    obtain ⟨r, hr⟩ := hprod.symm.dvd
    have he : eval 0 (UniqueFactorizationMonoid.factors f).prod = 0 := by
      rw [hr, map_mul, h00, zero_mul]
    rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at he
    obtain ⟨La, hm, he⟩ := he
    exact ⟨La, hm, he⟩
  have hLp : Prime La := UniqueFactorizationMonoid.prime_of_factor La hLam
  have hLf : La ∣ f := UniqueFactorizationMonoid.dvd_of_mem_factors hLam
  have hX0 : ¬ X 0 ∣ f := by
    rintro ⟨r, hr⟩
    apply h01
    rw [hr, map_mul]
    simp
  have hX1 : ¬ X 1 ∣ f := by
    rintro ⟨r, hr⟩
    apply h10
    rw [hr, map_mul]
    simp
  let P : MvPolynomial (Fin 2) k := (∏ a ∈ A, (X 0 - C a)) * ∏ b ∈ B, (X 1 - C b)
  have hP : ¬ La ∣ P := by
    intro hd
    rcases hLp.dvd_or_dvd hd with hd | hd
    · obtain ⟨a, -, ha⟩ := (hLp.dvd_finsetProd_iff _).1 hd
      exact hX0 (X_dvd_of_prime_factor_dvd_X_sub_C La f hLp hLf hLa0 0 a ha)
    · obtain ⟨b, -, hb⟩ := (hLp.dvd_finsetProd_iff _).1 hd
      exact hX1 (X_dvd_of_prime_factor_dvd_X_sub_C La f hLp hLf hLa0 1 b hb)
  have hLg : La ∣ g := by
    refine primeDvdOfVanishingOff_holds k (Fin 2) La P g hLp.irreducible hP ?_
    intro v hv hPv
    have hA : v 0 ∉ A := by
      intro ha
      apply hPv
      simp only [P, map_mul, map_prod]
      rw [Finset.prod_eq_zero ha (by simp), zero_mul]
    have hB : v 1 ∉ B := by
      intro hb
      apply hPv
      simp only [P, map_mul, map_prod]
      rw [Finset.prod_eq_zero hb (by simp), mul_zero]
    obtain ⟨r, hr⟩ := hLf
    exact hfg v (by rw [hr, map_mul, hv, zero_mul]) hA hB
  obtain ⟨r, hr⟩ := hLg
  rw [hr, map_mul, hLa0, zero_mul]

end G
end PadicSections
