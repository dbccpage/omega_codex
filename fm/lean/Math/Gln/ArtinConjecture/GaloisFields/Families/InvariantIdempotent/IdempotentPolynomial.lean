import Gln.ArtinConjecture.GaloisFields.Statements.Families.CommutativeAlgebraLemmas
set_option autoImplicit false
open Polynomial
namespace ArtinGaloisProofs.IdempotentChainMapExistence

theorem poly_idem (hL : ArtinGalois.Fam.CoprimeFactorizationEtaleLift) {A K : Type} [CommRing A] [Field K] (ρ0 : A →+* K) (P : A[X]) (hP : P.Monic)
    (c : A) (hc : ρ0 c ≠ 0) (hdiv : X * (X - C c) ∣ P) :
    ∃ (A' : Type) (_ : CommRing A') (_ : Algebra A A') (_ : Algebra.Etale A A') (ρ : A' →+* K),
      ρ.comp (algebraMap A A') = ρ0 ∧ ∃ E W : A'[X], E * E - E = P.map (algebraMap A A') * W ∧
        (E.map ρ).eval 0 = 0 ∧ (E.map ρ).eval (ρ0 c) = 1 := by
  classical
  set 𝔯 := RingHom.ker ρ0
  haveI : 𝔯.IsPrime := RingHom.ker_isPrime ρ0
  let ι : 𝔯.ResidueField →+* K := Ideal.ResidueField.lift 𝔯 ρ0 le_rfl (fun a ha => by
    simp only [Submonoid.mem_comap, IsUnit.mem_submonoid_iff]
    exact isUnit_iff_ne_zero.2 (fun h => ha (RingHom.mem_ker.2 h)))
  have hι : ∀ a, ι (algebraMap A 𝔯.ResidueField a) = ρ0 a := fun a => Ideal.ResidueField.lift_algebraMap _ _ _ _ a
  set π := algebraMap A 𝔯.ResidueField
  set Pb := P.map π
  have hPb : Pb.Monic := hP.map π
  have hPb0 : Pb ≠ 0 := hPb.ne_zero
  set cb := π c
  have hcb : cb ≠ 0 := fun h => hc (by rw [← hι]; exact (congrArg ι h).trans (map_zero ι))
  obtain ⟨Q, hQ, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd Pb hPb0 cb
  set a := Pb.rootMultiplicity cb
  have hdivb : X * (X - C cb) ∣ Pb := by
    have := Polynomial.map_dvd π hdiv; simpa [Polynomial.map_mul] using this
  have ha : 0 < a := by
    rw [Polynomial.rootMultiplicity_pos hPb0, ← Polynomial.dvd_iff_isRoot]
    exact dvd_trans (dvd_mul_left _ _) hdivb
  have hm : ((X - C cb) ^ a).Monic := (monic_X_sub_C cb).pow a
  have hQm : Q.Monic := hm.of_mul_monic_left (hQ ▸ hPb)
  have hcop : IsCoprime ((X - C cb) ^ a) Q :=
    ((Polynomial.irreducible_X_sub_C cb).coprime_iff_not_dvd.2 hnd).pow_left
  have hQ0 : Q.eval 0 = 0 := by
    have hX : X ∣ (X - C cb) ^ a * Q := hQ ▸ dvd_trans (dvd_mul_right _ _) hdivb
    rcases (Polynomial.prime_X).dvd_or_dvd hX with h | h
    · have h1 := (Polynomial.prime_X).dvd_of_dvd_pow h
      rw [Polynomial.X_dvd_iff] at h1; simp at h1; exact absurd h1 hcb
    · rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero] at h; exact h
  obtain ⟨A', i1, i2, i3, ρ', hρ', P1, P2, hP1, hP2, hc12, hfac, hP1m, hP2m⟩ :=
    hL A 𝔯 P ((X - C cb) ^ a) Q hP hm hQm hcop hQ
  obtain ⟨u, v, huv⟩ := hc12
  refine ⟨A', i1, i2, i3, ι.comp ρ', ?_, v * P2, -(u * v), ?_, ?_, ?_⟩
  · ext x; simp only [RingHom.comp_apply]
    rw [show ρ' (algebraMap A A' x) = (ρ'.comp (algebraMap A A')) x from rfl, hρ']; exact hι x
  · rw [hfac]; linear_combination (v * P2) * huv
  · rw [← Polynomial.map_map, Polynomial.eval_map, show (0 : K) = ι 0 from (map_zero ι).symm,
      Polynomial.eval₂_at_apply, Polynomial.map_mul, hP2m, Polynomial.eval_mul, hQ0, mul_zero, map_zero]
  · have h1 := congrArg (fun p => (p.map ρ').eval cb) huv
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, hP1m, hP2m, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_pow ha.ne', mul_zero, zero_add] at h1
    rw [← hι, ← Polynomial.map_map, Polynomial.eval_map, Polynomial.eval₂_at_apply, Polynomial.map_mul, hP2m,
      Polynomial.eval_mul, h1, map_one]

end ArtinGaloisProofs.IdempotentChainMapExistence
