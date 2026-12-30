import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.GenericPoint
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.FiniteOrbit
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.AutomorphismMatrix
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.Basis
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionCharZero.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Main

noncomputable section
open Classical

namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.ArtinSchreierPicard Matrix

private theorem map_eq_zero_of_torsion_not_dvd {G : Type} [AddCommGroup G] (A : G →+ G) (l : ℕ)
    (hp : ∀ p : ℕ, p.Prime → p ≠ l → ∀ (r : ℕ) (x : G), p ^ r • x = 0 → A x = 0) :
    ∀ (N : ℕ), ¬ l ∣ N → ∀ x : G, N • x = 0 → A x = 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hlN x hx
    rcases Nat.lt_or_ge N 2 with hN | hN
    · interval_cases N
      · exact absurd (dvd_zero l) hlN
      · rw [one_smul] at hx; rw [hx, map_zero]
    · have hN0 : N ≠ 0 := by omega
      have hpr : N.minFac.Prime := Nat.minFac_prime (by omega)
      have hpN : N.minFac ∣ N := Nat.minFac_dvd N
      have hpl : N.minFac ≠ l := fun h => hlN (h ▸ hpN)
      obtain ⟨k, m, hm, hNe⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN0 N.minFac hpr.ne_one
      have hk : k ≠ 0 := by
        rintro rfl
        rw [pow_zero, one_mul] at hNe
        exact hm (hNe ▸ hpN)
      have hm0 : m ≠ 0 := by rintro rfl; simp at hNe; exact hN0 hNe
      have hpk : 2 ≤ N.minFac ^ k := le_trans hpr.two_le (Nat.le_self_pow hk _)
      have hmN : m < N := by
        rw [hNe]
        have : 0 < m := Nat.pos_of_ne_zero hm0
        nlinarith
      have hlm : ¬ l ∣ m := fun h => hlN (hNe ▸ Dvd.dvd.mul_left h _)
      have hcop : Nat.Coprime (N.minFac ^ k) m :=
        Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hpr).2 hm)
      have hbez := Nat.gcd_eq_gcd_ab (N.minFac ^ k) m
      rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
      set a := Nat.gcdA (N.minFac ^ k) m
      set b := Nat.gcdB (N.minFac ^ k) m
      have hxs : x = ((m : ℤ) * b) • x + (((N.minFac ^ k : ℕ) : ℤ) * a) • x := by
        rw [← add_smul, add_comm, ← hbez, one_smul]
      have hNz : ((N : ℤ)) • x = 0 := by rw [natCast_zsmul]; exact hx
      have hNc : (N : ℤ) = ((N.minFac ^ k : ℕ) : ℤ) * (m : ℤ) := by exact_mod_cast hNe
      have h1 : N.minFac ^ k • (((m : ℤ) * b) • x) = 0 := by
        rw [← natCast_zsmul, smul_smul, show ((N.minFac ^ k : ℕ) : ℤ) * ((m : ℤ) * b) = b * (N : ℤ) by
          rw [hNc]; ring, mul_smul, hNz, smul_zero]
      have h2 : m • ((((N.minFac ^ k : ℕ) : ℤ) * a) • x) = 0 := by
        rw [← natCast_zsmul, smul_smul, show (m : ℤ) * (((N.minFac ^ k : ℕ) : ℤ) * a) = a * (N : ℤ) by
          rw [hNc]; ring, mul_smul, hNz, smul_zero]
      rw [hxs, map_add, hp _ hpr hpl k _ h1, ih m hmN hlm _ h2, add_zero]

private theorem aeval_pic_basis_eq_aeval_mulVec {l : ℕ} [Fact l.Prime] {k F : Type} [Field k] [Field F] [Algebra k F] (T : PicardTorsionBasis l k F)
    (φ : Pic k F →+ Pic k F) (M : Matrix (Fin T.w) (Fin T.w) ℚ_[l]) (hM : ∀ v, φ (T.b v) = T.b (M *ᵥ v))
    (Q : Polynomial ℤ) : ∀ v, Polynomial.aeval (φ.toIntLinearMap : Module.End ℤ (Pic k F)) Q (T.b v) =
      T.b (Polynomial.aeval M Q *ᵥ v) := by
  induction Q using Polynomial.induction_on with
  | C a =>
    intro v
    rw [Polynomial.aeval_C, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, Module.End.one_apply, Matrix.smul_mulVec, Matrix.one_mulVec, map_zsmul]
  | add p q hp hq =>
    intro v
    rw [map_add, map_add, LinearMap.add_apply, hp, hq, Matrix.add_mulVec, map_add]
  | monomial n a ih =>
    intro v
    rw [pow_succ, ← mul_assoc, map_mul (Polynomial.aeval _) (Polynomial.C a * Polynomial.X ^ n) Polynomial.X,
      map_mul (Polynomial.aeval _) (Polynomial.C a * Polynomial.X ^ n) Polynomial.X, Polynomial.aeval_X, Polynomial.aeval_X, Module.End.mul_apply,
      AddMonoidHom.coe_toIntLinearMap, hM, ih, Matrix.mulVec_mulVec]

private theorem aeval_eq_zero_of_charpoly_map_eq {l : ℕ} [Fact l.Prime] {w : ℕ} (M : Matrix (Fin w) (Fin w) ℚ_[l]) (P : Polynomial ℤ)
    (h : (M.map (algebraMap ℚ_[l] ℂ_[l])).charpoly = P.map (Int.castRingHom ℂ_[l])) : Polynomial.aeval M P = 0 := by
  have e : M.charpoly = P.map (Int.castRingHom ℚ_[l]) := by
    apply Polynomial.map_injective (algebraMap ℚ_[l] ℂ_[l]) (algebraMap ℚ_[l] ℂ_[l]).injective
    rw [← Matrix.charpoly_map, h, Polynomial.map_map]
    congr 1
    ext
    simp
  have hCH := Matrix.aeval_self_charpoly M
  rw [e, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap] at hCH
  exact hCH

theorem picardFrobeniusEigenpart_of_weilSchmidt (hW1 : PadicSections.G.HR.WeilSchmidtFrobenius) (hTB : ArtinSchreierPicard.PicardTorsionBasisExists) : PadicSections.G.LocalCurveModels.H.FrobeniusPolynomialAllPrimes := by
  intro l f κ F _ _ _ s hXt hf hFo
  obtain ⟨hl, hch, hac, hFb, -, hF, -, -, -⟩ := hXt
  have : Fact l.Prime := ⟨hl⟩
  have := hch
  have := hac
  obtain ⟨⟨gen, hgen⟩, -⟩ := PadicSections.V.CBaseT_base κ F hF
  have hDeg : PadicSections.V.PrincipalDivisorDegreeZero₄.{0} := PadicSections.V.principalDegreeZeroOfBaseFacts_holds PadicSections.V.CBaseT_base PadicSections.K.riemannRoch_algClosed
  have hCount : PadicSections.V.PicTorsionCardCharZeroOrAlgOverFinite := PadicSections.K.picTorsionCard_of_card_finiteFieldClosure PadicSections.K.picZero_torsion_card_finiteField_closure
  have hSc : PadicSections.V.IsCharZeroOrAlgOverFinite κ := Or.inr hFb
  have hfb' : ∀ x : κ, ∃ n : ℕ, 1 ≤ n ∧ x ^ (l ^ n) = x := fun x => exists_pow_prime_pow_eq_self_of_isIntegral l x (hFb x)
  have horb' : ∀ x : F, {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y}.Finite := fun x => by
    obtain ⟨-, N, hN, hNx⟩ := hFo.2 x
    exact finite_orbit_of_ringEquiv_pow_fixes s.σ x N hN (by simpa using hNx)
  obtain ⟨P, hmon, -, -, -, htl⟩ := hW1 l hl κ F hfb' hF gen hgen f hf s hFo.1 horb'
  refine ⟨P, hmon, ?_⟩
  let A : Pic κ F →+ Pic κ F :=
    (Polynomial.aeval ((Pic.push s).toIntLinearMap : Module.End ℤ (Pic κ F)) P).toAddMonoidHom
  have hpp : ∀ p : ℕ, p.Prime → p ≠ l → ∀ (r : ℕ) (x : Pic κ F), p ^ r • x = 0 → A x = 0 := by
    intro p hp hpl r x hx
    have : Fact p.Prime := ⟨hp⟩
    have hp0 : (p : κ) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff κ l p]
      intro h
      exact hpl ((Nat.prime_dvd_prime_iff_eq hl hp).1 h).symm
    have hpic0 : ∀ (x : Pic κ F) (r : ℕ), (p ^ r : ℕ) • x = 0 → x ∈ PadicSections.G.HR.pic0Set κ F := by
      intro x r hx
      obtain ⟨x0, rfl⟩ := tors_range hDeg hF p hp.ne_zero x r hx
      induction x0 using QuotientAddGroup.induction_on with
      | H D => exact ⟨D, rfl⟩
    have hcp : ∀ T : PicardTorsionBasis p κ F, (T.m s).charpoly = P.map (Int.castRingHom ℂ_[p]) := by
      intro T
      have hw := torsionBasis_rank_eq_two_mul_genus hDeg hCount hSc hF gen hgen hp0 T
      obtain ⟨w, b, hker, hrng⟩ := T
      change w = 2 * gen at hw
      subst hw
      exact charpoly_eq_map_of_charpoly_mod_pow _ s P hpic0 (fun c hc1 x M h1 h2 h3 h4 =>
        htl p c hp hpl hc1 x M h1 h2 h3 h4)
    obtain ⟨T⟩ := hTB p κ F hSc hF hp0
    have hM := map_b_eq_b_matrix_mulVec T (Pic.push s)
    have hM0 := aeval_eq_zero_of_charpoly_map_eq _ P (hcp T)
    obtain ⟨v, rfl⟩ := T.rng x r hx
    show Polynomial.aeval ((Pic.push s).toIntLinearMap : Module.End ℤ (Pic κ F)) P (T.b v) = 0
    rw [aeval_pic_basis_eq_aeval_mulVec T _ _ hM P v, hM0, Matrix.zero_mulVec, map_zero]
  exact fun x N hN hx => map_eq_zero_of_torsion_not_dvd A l hpp N hN x hx

end PadicSections.G.LocalCurveModels
