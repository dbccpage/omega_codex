import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.QuaternionToUnitary.UnitaryDatum
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.BlockStructures
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.GroupTheoryStatements
import Gln.Functoriality.SmallRank.NumberFields.Towers.SplitPrimes
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.SplitFrobeniusDensity
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCM.TameCharacterRoots
section

open CharactersWithLocalConditions LocalLiftingRing NumberField IsDedekindDomain
open AutomorphyLiftingStatement hiding Pl

noncomputable section
namespace DerivedPatching
namespace PrimeOneModFiftyThree

theorem res_nat {K : Type*} [CommRing K] {p : ℕ} (hp : p.Prime) (hc : Nat.card K = p) (x : K) :
    ∃ n : ℕ, x = (n : K) := by
  have : Finite K := Nat.finite_of_card_ne_zero (hc ▸ hp.ne_zero)
  have := Fintype.ofFinite K
  have : NeZero p := ⟨hp.ne_zero⟩
  let e := ZMod.ringEquivOfPrime K hp (by rw [← Nat.card_eq_fintype_card, hc])
  refine ⟨(e.symm x).val, ?_⟩
  rw [← map_natCast e, ZMod.natCast_zmod_val, e.apply_symm_apply]

theorem fix_of_prime {F : Fld} {P : Ideal Zb} {p : ℕ} (hp : p.Prime)
    (hc : Nat.card (𝓞 F ⧸ P.under (𝓞 F)) = p) {g : G} (hg : g ∈ Dec P) (a : 𝓞 F) :
    g • algebraMap (𝓞 F) Zb a - algebraMap (𝓞 F) Zb a ∈ P := by
  obtain ⟨n, hn⟩ := res_nat hp hc (Ideal.Quotient.mk _ a)
  have h : a - (n : 𝓞 F) ∈ P.under (𝓞 F) := Ideal.Quotient.eq.1 (by simpa using hn)
  have h1 : algebraMap (𝓞 F) Zb a - (n : Zb) ∈ P := by simpa using h
  have h2 := (smul_mem_iff_of_Dec hg _).2 h1
  have hnat : g • (n : Zb) = n := map_natCast (MulSemiringAction.toRingHom G Zb g) n
  have e : g • algebraMap (𝓞 F) Zb a - algebraMap (𝓞 F) Zb a =
      g • (algebraMap (𝓞 F) Zb a - (n : Zb)) - (algebraMap (𝓞 F) Zb a - (n : Zb)) := by
    rw [smul_sub, hnat]; ring
  rw [e]
  exact sub_mem h2 h1

theorem split_deg1 : LocalGlobalTorsion.AdmissibleCharacterExistence.SplitDeg1 := by
  intro F _ _ w hp hun
  obtain ⟨P, o⟩ := QuaternionJacquetLanglands.UnitaryDatumLevels.exists_prime_over_place₃ w
  have := o.1.isPrime
  have hpP : (LocalGlobalTorsion.qw w : Zb) ∈ P := by
    have h : (LocalGlobalTorsion.qw w : 𝓞 F) ∈ P.under (𝓞 F) := by rw [o.2]; exact Ideal.absNorm_mem _
    simpa using h
  refine (QuaternionJacquetLanglands.UnitaryDatumLevels.spl_iff o).1 fun g hg => ?_
  have hc : Nat.card (𝓞 F ⧸ P.under (𝓞 F)) = LocalGlobalTorsion.qw w := TameTaylorWilesSystems.HeckeEigensystems.residueCard_eq_absNorm₆ o
  obtain ⟨h, hh, hI⟩ := CharactersWithLocalConditions.exists_mul_mem_inertia₄ F P g (fix_of_prime hp hc hg.1)
  simpa using mul_mem (hun P o.1 hpP hI) (inv_mem hh)

end PrimeOneModFiftyThree
end DerivedPatching
end
end
section

open CharactersWithLocalConditions LocalLiftingRing NumberField IsDedekindDomain
open AutomorphyLiftingStatement hiding Pl
open scoped Pointwise

noncomputable section
namespace DerivedPatching
namespace PrimeOneModFiftyThree

theorem card_down (M : Fld) (P : Ideal Zb) [P.IsPrime] {φ : G} (hφ : φ ∈ Gal M) (h : IsFrob ⊥ P φ) {r : ℕ}
    (hr : r.Prime) (hrP : (r : Zb) ∈ P) : Nat.card (𝓞 M ⧸ P.under (𝓞 M)) = r := by
  have hb := DworkFamily.M.MonodromyResidueSums.card_bot P r hr hrP
  refine DworkFamily.M.MonodromyResidueSums.card_res M P r hr hrP fun y => ?_
  have h1 := h.2 (algebraMap (𝓞 M) Zb y)
  rw [hb] at h1
  have hfix : φ • algebraMap (𝓞 M) Zb y = algebraMap (𝓞 M) Zb y := by
    apply NumberField.RingOfIntegers.ext
    show φ ((y : M) : Qb) = ((y : M) : Qb)
    exact (IntermediateField.mem_fixingSubgroup_iff M φ).1 hφ _ (y : M).2
  have := P.neg_mem_iff.2 h1
  rwa [neg_sub, hfix] at this

theorem under_eq (P : Ideal Zb) [hP : P.IsPrime] {r : ℕ} (hr : r.Prime) (h : (r : Zb) ∈ P) :
    P.under ℤ = Ideal.span {(r : ℤ)} := by
  have : Fact r.Prime := ⟨hr⟩
  refine ((Int.ideal_span_isMaximal_of_prime r).eq_of_le (Ideal.IsPrime.ne_top inferInstance) ?_).symm
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
  simpa using h

theorem modEq_one_53_of_frobenius_mem_cyclotomic {φ : G} {P : Ideal Zb} (hP : P.IsMaximal) (hφ : IsFrob ⊥ P φ) (h53 : φ ∈ Gal (cyc 53)) {r : ℕ}
    (hr : r.Prime) (hrP : (r : Zb) ∈ P) (hne : r ≠ 53) : r ≡ 1 [MOD 53] := by
  have : NeZero ((53 : ℕ) : Qb) := ⟨by norm_num⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic 53 Qb)
    (Polynomial.degree_cyclotomic_pos _ Qb (by norm_num)).ne.symm
  have hz' : IsPrimitiveRoot z 53 := (Polynomial.isRoot_cyclotomic_iff).1 hz
  have h1 : φ z = z ^ r := LocalLiftingRing.B.frob_fix hP hr hrP
    ((Nat.coprime_primes (by norm_num) hr).2 hne.symm) hz'.pow_eq_one hφ
  have h2 : φ z = z := (IntermediateField.mem_fixingSubgroup_iff _ _).1 h53 z
    (IntermediateField.subset_adjoin _ _ hz'.pow_eq_one)
  have hz0 : z ≠ 0 := hz'.ne_zero (by norm_num)
  have h3 : z ^ (r - 1) = 1 := by
    have e' : z ^ (r - 1) * z = 1 * z := by
      rw [← pow_succ, Nat.sub_add_cancel hr.one_le, ← h1, h2, one_mul]
    exact mul_right_cancel₀ hz0 e'
  exact ((Nat.modEq_iff_dvd' hr.one_le).2 (hz'.dvd_of_pow_eq_one _ h3)).symm

theorem prime_ex : LocalGlobalTorsion.AdmissibleCharacterExistence.PrimeEx := by
  intro l _ E F _ _ ρb hR B
  obtain ⟨N₀, fd₀, hN₀⟩ := hR.ovr.2.1
  have fdC : FiniteDimensional ℚ (cyc 53) := fd_cyc (by norm_num)
  obtain ⟨N, fdN, gN, h1, h2⟩ := DworkFamily.M.MonodromyResidueSums.gal_closure (F ⊔ cyc 53) N₀
    (IntermediateField.finiteDimensional_sup _ _) fd₀
  have gF := DworkFamily.M.MonodromyResidueSums.gal_anti (le_sup_left.trans h1)
  have gC := DworkFamily.M.MonodromyResidueSums.gal_anti (le_sup_right.trans h1)
  obtain ⟨P, hP, hB, hI, φ, hφ, hφN⟩ := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂ ⊥ N fdN gN 1 (one_mem _)
    (insert 53 (B.filter Nat.Prime)) (fun p hp => by
      rcases Finset.mem_insert.1 hp with rfl | hp
      · norm_num
      · exact (Finset.mem_filter.1 hp).2)
  have hφ' : φ ∈ Gal N := by simpa using hφN
  have := hP
  have := hP.isPrime
  obtain ⟨r, hr, hrP⟩ := CharactersWithLocalConditions.exists_prime_under P
  have hr53 : r ≠ 53 := by rintro rfl; exact hB 53 (by simp) hrP
  have hrB : r ∉ B := fun h => hB r (by simp [h, hr]) hrP
  refine ⟨r, (PolarisedDeformation.pt F P hP).v, hr, hrB, modEq_one_53_of_frobenius_mem_cyclotomic hP hφ (gC hφ') hr hrP hr53,
    (TameTaylorWilesSystems.HeckeEigensystems.residueCard_eq_absNorm₆ (TameTaylorWilesSystems.UnitaryFormTowers.liesOver_place₂ hP)).symm.trans (card_down F P (gF hφ') hφ hr hrP), fun P' hP' hrP' => ?_⟩
  have := hP'.isPrime
  obtain ⟨g, rfl⟩ := AutomorphyLifting.SplitPrimesAndLiftingRestatement.trans_G P P' (by rw [under_eq P hr hrP, under_eq P' hr hrP'])
  have key : ∀ x ∈ Ine (g • P), x ∈ Gal N := fun x hx => by
    have := hI ⟨mem_Ine_smul.1 hx, DworkFamily.M.MonodromyResidueSums.mem_gal_bot _⟩
    simpa [mul_assoc] using gN.2 g (DworkFamily.M.MonodromyResidueSums.mem_gal_bot g) _ this
  exact ⟨fun x hx => gF (key x hx), fun x hx => hN₀ x (gF (key x hx)) (DworkFamily.M.MonodromyResidueSums.gal_anti h2 (key x hx))⟩

end PrimeOneModFiftyThree
end DerivedPatching
end
end
section

namespace LocalGlobalTorsion
namespace AdmissibleCharacterExistence

theorem splitDeg1_holds : SplitDeg1 := DerivedPatching.PrimeOneModFiftyThree.split_deg1

theorem primeEx_holds : PrimeEx := DerivedPatching.PrimeOneModFiftyThree.prime_ex

theorem splitPlace_localStatement_holds : TameCharacterOrder53 := fun _ _ q _ h => DerivedPatching.PrimeOneModFiftyThree.exists_tame_ramified_character_zmod_53 q h

end AdmissibleCharacterExistence
end LocalGlobalTorsion
end
