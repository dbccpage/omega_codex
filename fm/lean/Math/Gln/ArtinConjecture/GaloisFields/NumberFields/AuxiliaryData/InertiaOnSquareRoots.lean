import Gln.ArtinConjecture.GaloisFields.Statements.Families.DataSlopesBreaks

set_option autoImplicit false

open scoped NumberField Pointwise
open Polynomial NumberField DworkFamily.St

noncomputable section
namespace ArtinGaloisProofs.InertPrimePairs

theorem sq_sq (c : ℚ) : ArtinGalois.Data.sq c ^ 2 = algebraMap ℚ Qb c :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ Qb c) two_pos)

theorem g_sq (g : AbsGaloisRat) (c : ℚ) : g (ArtinGalois.Data.sq c) = ArtinGalois.Data.sq c ∨ g (ArtinGalois.Data.sq c) = - ArtinGalois.Data.sq c := by
  have h : (g (ArtinGalois.Data.sq c)) ^ 2 = (ArtinGalois.Data.sq c) ^ 2 := by rw [← map_pow, sq_sq, AlgEquiv.commutes]
  exact sq_eq_sq_iff_eq_or_eq_neg.1 h

theorem sq_sq' (c : ℚ) (m : ℤ) (hc : c = 4 * m + 1) : ArtinGalois.Data.sq c ^ 2 = 4 * (m : Qb) + 1 := by
  rw [sq_sq, hc]; simp

theorem exU (c : ℚ) (m : ℤ) (hc : c = 4 * m + 1) :
    ∃ U : Zb, (U : Qb) = (1 + ArtinGalois.Data.sq c) / 2 ∧ U * U - U = (m : Zb) := by
  have hs := sq_sq' c m hc
  have hint : IsIntegral ℤ ((1 + ArtinGalois.Data.sq c) / 2 : Qb) := by
    refine ⟨X ^ 2 - X - Polynomial.C m, ?_, ?_⟩
    · monicity!
    · simp only [eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C]
      simp only [algebraMap_int_eq, eq_intCast]
      linear_combination (1 / 4 : Qb) * hs
  refine ⟨⟨(1 + ArtinGalois.Data.sq c) / 2, (mem_integralClosure_iff ℤ Qb).2 hint⟩, rfl, ?_⟩
  ext
  have hm : (((m : ℤ) : Zb) : Qb) = (m : Qb) := by simp
  push_cast
  rw [hm]
  change (1 + ArtinGalois.Data.sq c) / 2 * ((1 + ArtinGalois.Data.sq c) / 2) - (1 + ArtinGalois.Data.sq c) / 2 = _
  linear_combination (1 / 4 : Qb) * hs

theorem coe_smul (g : AbsGaloisRat) (x : Zb) : ((g • x : Zb) : Qb) = g (x : Qb) := rfl

theorem neg_U (g : AbsGaloisRat) (c : ℚ) (U : Zb) (hU : (U : Qb) = (1 + ArtinGalois.Data.sq c) / 2)
    (hg : g (ArtinGalois.Data.sq c) = - ArtinGalois.Data.sq c) : g • U = 1 - U := by
  ext
  rw [coe_smul, hU, map_div₀, map_add, map_one, hg, map_ofNat]
  have h1 : ((1 - U : Zb) : Qb) = 1 - (U : Qb) := by simp
  rw [h1, hU]
  ring

theorem sq_ne (c : ℚ) (m : ℤ) (hc : c = 4 * m + 1) : ArtinGalois.Data.sq c ≠ 0 := by
  intro h
  have := sq_sq' c m hc
  rw [h] at this
  have h2 : ((4 * m + 1 : ℤ) : Qb) = 0 := by push_cast; linear_combination -this
  have h3 : (4 * m + 1 : ℤ) = 0 := by exact_mod_cast h2
  omega

theorem split_fix (g : AbsGaloisRat) (P : Ideal Zb) (hP : P.IsPrime) (hg : g • P = P) (c : ℚ) (m l : ℤ)
    (hc : c = 4 * m + 1) (hl : (l : Zb) ∈ P) (hlm : l ∣ m) : g (ArtinGalois.Data.sq c) = ArtinGalois.Data.sq c := by
  rcases g_sq g c with h | h
  · exact h
  exfalso
  obtain ⟨U, hU, hUm⟩ := exU c m hc
  have hgU := neg_U g c U hU h
  have hmP : (m : Zb) ∈ P := by
    obtain ⟨k, rfl⟩ := hlm
    push_cast
    exact P.mul_mem_right _ hl
  have hsm : ∀ x ∈ P, g • x ∈ P := fun x hx => by
    rw [← hg]; exact Ideal.smul_mem_pointwise_smul g x P hx
  have h1 : U * (U - 1) ∈ P := by rw [mul_sub, mul_one, hUm]; exact hmP
  apply hP.ne_top
  rw [Ideal.eq_top_iff_one]
  rcases hP.mem_or_mem h1 with hu | hu
  · have h2 := hsm U hu
    rw [hgU] at h2
    have h3 := P.add_mem hu h2
    rwa [add_sub_cancel] at h3
  · have h2 := hsm _ hu
    rw [smul_sub, hgU, smul_one] at h2
    have h3 := P.neg_mem (P.add_mem hu h2)
    have h4 : -((U - 1) + (1 - U - 1)) = (1 : Zb) := by ring
    rwa [h4] at h3

theorem inert_mem (g : AbsGaloisRat) (P : Ideal Zb) (hg : g ∈ P.inertia AbsGaloisRat) (c : ℚ) (m a : ℤ)
    (hc : c = 4 * m + 1) (ha : a = 4 * m + 1) (h : g (ArtinGalois.Data.sq c) ≠ ArtinGalois.Data.sq c) : (a : Zb) ∈ P := by
  have h' : g (ArtinGalois.Data.sq c) = - ArtinGalois.Data.sq c := (g_sq g c).resolve_left h
  obtain ⟨U, hU, hUm⟩ := exU c m hc
  have hgU := neg_U g c U hU h'
  have h1 : g • U - U ∈ P := hg U
  rw [hgU] at h1
  have h2 : (a : Zb) = (1 - U - U) * (1 - U - U) := by
    rw [ha]; push_cast; linear_combination (-4 : Zb) * hUm
  rw [h2]
  exact P.mul_mem_left _ h1

theorem pair_fix (g : AbsGaloisRat) (P : Ideal Zb) (hP : P ≠ ⊤) (hg : g ∈ P.inertia AbsGaloisRat) (ca cb cab : ℚ)
    (a b ma mb : ℤ) (hca : ca = 4 * ma + 1) (ha : a = 4 * ma + 1) (hcb : cb = 4 * mb + 1)
    (hb : b = 4 * mb + 1) (hab : cab = ca * cb) (hcop : IsCoprime a b)
    (ht : g (ArtinGalois.Data.sq cab) = ArtinGalois.Data.sq cab) : g (ArtinGalois.Data.sq ca) = ArtinGalois.Data.sq ca := by
  by_contra hne
  have hA := inert_mem g P hg ca ma a hca ha hne
  have hsa : g (ArtinGalois.Data.sq ca) = - ArtinGalois.Data.sq ca := (g_sq g ca).resolve_left hne
  rcases g_sq g cb with hb' | hb'
  · exfalso
    have hprod : (ArtinGalois.Data.sq ca * ArtinGalois.Data.sq cb) ^ 2 = (ArtinGalois.Data.sq cab) ^ 2 := by
      rw [mul_pow, sq_sq, sq_sq, sq_sq, hab, map_mul]
    have hg2 : g (ArtinGalois.Data.sq ca * ArtinGalois.Data.sq cb) = ArtinGalois.Data.sq ca * ArtinGalois.Data.sq cb := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hprod with e | e
      · rw [e, ht]
      · rw [e, map_neg, ht]
    rw [map_mul, hsa, hb'] at hg2
    have h0 : ArtinGalois.Data.sq ca * ArtinGalois.Data.sq cb = 0 := by linear_combination (-1 / 2 : Qb) * hg2
    rcases mul_eq_zero.1 h0 with h0 | h0
    · exact sq_ne ca ma hca h0
    · exact sq_ne cb mb hcb h0
  · have hne' : g (ArtinGalois.Data.sq cb) ≠ ArtinGalois.Data.sq cb := by
      rw [hb']; intro e
      have : ArtinGalois.Data.sq cb = 0 := by linear_combination (-1 / 2 : Qb) * e
      exact sq_ne cb mb hcb this
    have hB := inert_mem g P hg cb mb b hcb hb hne'
    obtain ⟨u, v, huv⟩ := hcop
    apply hP
    rw [Ideal.eq_top_iff_one]
    have h1 : ((u * a + v * b : ℤ) : Zb) ∈ P := by
      push_cast
      exact P.add_mem (P.mul_mem_left _ hA) (P.mul_mem_left _ hB)
    rwa [huv, Int.cast_one] at h1

end ArtinGaloisProofs.InertPrimePairs
