import Gln.ArtinConjecture.GaloisFields.Statements.LevelComparison.SymmetricOperators
import Gln.ArtinConjecture.GaloisFields.Families.BlockPolynomials.DegreeOnePlaces
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.AuxiliaryOperators.Compatibility
import Gln.ArtinConjecture.GaloisFields.LocalFields.CompletionEmbeddings.Uniformizer
import Gln.ArtinConjecture.GaloisFields.LocalFields.CompletionEmbeddings.ResidueDegreeOne
import Gln.ArtinConjecture.GaloisFields.Families.FittingDecomposition.CohomologyParts
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BlockSymmetricOperators
open ArtinGalois.Fam
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)} {cc : ℕ}

lemma prime_pow_eq_zero_of_mem₂ (hp : (B.p : LevelWeightDiamondAlgebra D c 0) ^ n ∈ 𝔞) : (B.p : Rb D c n 𝔞) ^ n = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk (bI D c n 𝔞)), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  show toLevelZeroQuotient n 𝔞 _ = 0
  rw [map_pow, map_natCast, ← map_natCast (Ideal.Quotient.mk 𝔞), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact hp

lemma two_unit (hp : (B.p : LevelWeightDiamondAlgebra D c 0) ^ n ∈ 𝔞) : IsUnit (2 : Rb D c n 𝔞) := by
  have hodd : B.p ≠ 2 := by have := B.hp; omega
  have h : IsCoprime (2 : ℤ) ((B.p : ℤ) ^ n) := by
    refine IsCoprime.pow_right ?_
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact (Nat.coprime_primes Nat.prime_two B.fp.out).mpr (Ne.symm hodd)
  obtain ⟨u, v, huv⟩ := h
  have := congrArg (fun x : ℤ => (x : Rb D c n 𝔞)) huv
  push_cast at this
  rw [prime_pow_eq_zero_of_mem₂ hp, mul_zero, add_zero] at this
  exact IsUnit.of_mul_eq_one _ (show (2 : Rb D c n 𝔞) * (u : Rb D c n 𝔞) = 1 by rw [mul_comm]; exact this)

lemma absNorm_eq_of_liesOver {i : Fin D.r} {m : ℕ} {w : RamanujanSelberg.Pl D.K} (h : PlaceLiesAbove w (D.q i m)) :
    Ideal.absNorm w.asIdeal = Ideal.absNorm (D.q i m).asIdeal := by
  have := w.isMaximal
  have := (D.q i m).isMaximal
  haveI : w.asIdeal.LiesOver (D.q i m).asIdeal := ⟨by rw [← ArtinGaloisProofs.F8_blocks.under_q h]; rfl⟩
  rw [Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver w.asIdeal (D.q i m).asIdeal (D.q i m).isPrime (D.q i m).ne_bot,
    Ideal.inertiaDeg'_algebraMap, ← Ideal.inertiaDeg_eq_of_isMaximal (D.q i m).asIdeal w.asIdeal,
    ArtinGaloisProofs.F8_blocks.inert_one h, pow_one]

lemma q_one (hp : (B.p : LevelWeightDiamondAlgebra D c 0) ^ n ∈ 𝔞) (w : AuxiliaryLevelPlace D n) :
    ((Ideal.absNorm w.1.asIdeal : ℕ) : Rb D c n 𝔞) = 1 := by
  obtain ⟨j, hj⟩ := ArtinGaloisProofs.AuxiliaryPlaceOperator.rn_above w.2
  have h1 : (((Ideal.absNorm w.1.asIdeal : ℤ) - 1 : ℤ) : ZMod (B.p ^ n)) = 0 := by
    rw [absNorm_eq_of_liesOver hj]; push_cast; rw [D.qnorm j n, sub_self]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
  obtain ⟨k, hk⟩ := h1
  have := congrArg (fun x : ℤ => (x : Rb D c n 𝔞)) hk
  push_cast at this
  rw [prime_pow_eq_zero_of_mem₂ hp, zero_mul, sub_eq_zero] at this
  exact this

lemma zpowTerm_one {R : Type} [CommRing R] (e : ℤ) : ringZPow (1 : R) e = 1 := by
  unfold ringZPow
  split_ifs <;> simp

lemma heckeCoefficient_eq_neg_one_pow (hp : (B.p : LevelWeightDiamondAlgebra D c 0) ^ n ∈ 𝔞) (w : AuxiliaryLevelPlace D n) (j : ℕ) : sP c 𝔞 w j = (-1) ^ j := by
  rw [sP, q_one hp, zpowTerm_one, mul_one]

lemma sM_eq_neg_one_pow (hp : (B.p : LevelWeightDiamondAlgebra D c 0) ^ n ∈ 𝔞) (w : AuxiliaryLevelPlace D n) (j : ℕ) : sM c 𝔞 w j = (-1) ^ j := by
  rw [sM, q_one hp, zpowTerm_one, mul_one]

lemma cohomologyOperator_eq_one_of_index_zero (hop' : OpHyp D c W0 n (bI D c n 𝔞) cc) (w : AuxiliaryLevelPlace D n) (ψ : LevelCoefficientEndomorphisms D c W0 n 𝔞 cc)
    (hψ : IsPositiveDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc) w.1 0 (positiveMonoidAction D c W0 n (bI D c n 𝔞)) ψ) (i : ℕ) :
    hop ψ i = 1 := by
  obtain ⟨j, hj⟩ := ArtinGaloisProofs.AuxiliaryPlaceOperator.rn_above w.2
  obtain ⟨⟨e, he⟩, -⟩ := ArtinGalois.Fam.eUnif_holds B D j n w.1 hj
  have hloc : IsLocAt D w.1 (Matrix.diagonal fun j' : Fin D.N => if j'.val < 0 then
      (if Str D w.1 then e (D.unif j n) else (e (D.unif j n))⁻¹) else 1) 1 := by
    refine ⟨?_, fun w' _ => map_one _⟩
    rw [map_one]
    simp
  have hG : ArtinGaloisProofs.AuxiliaryPlaceOperator.Good D w.1 0 1 := ⟨n, j, hj, e, he, hloc⟩
  have hC := ArtinGaloisProofs.AuxiliaryPlaceOperator.cmp ArtinGalois.Fam.eUnif_holds ArtinGalois.Fam.resOne_holds hop' w.2 0 hG 1 1
  have hdc := hψ.2 n j hj e he 1 hloc
  have hR : IsReps D (LevelSubgroup D n cc) 1 {1} := by
    refine ⟨fun x hx => ⟨1, one_mem _, 1, one_mem _, by simpa using hx⟩, ?_⟩
    rintro y ⟨u, hu, u', hu', rfl⟩
    refine ⟨1, ⟨Finset.mem_singleton_self _, ?_⟩, fun x hx => Finset.mem_singleton.mp hx.1⟩
    simpa using mul_mem hu hu'
  have hid : ψ = 𝟙 _ := by
    refine Rep.hom_ext ?_
    apply Representation.IntertwiningMap.ext
    refine LinearMap.ext fun f => Subtype.ext (funext fun g => ?_)
    have := hdc {1} hR f g
    rw [Finset.sum_singleton, mul_one] at this
    have h1 : positiveMonoidAction D c W0 n (bI D c n 𝔞) 1 = LinearMap.id := by
      simp only [Subgroup.coe_one, one_mul, mul_one, map_one] at hC
      exact hC
    rw [h1, LinearMap.id_apply] at this
    exact this
  have hm : cochainMapOfHom D ψ = 𝟙 (LevelQuotientCochains D c W0 n 𝔞 cc) := by rw [hid]; exact CategoryTheory.Functor.map_id _ _
  rw [hop, hm, HomologicalComplex.homologyMap_id, ModuleCat.hom_id]
  rfl

end ArtinGaloisProofs.BlockSymmetricOperators
