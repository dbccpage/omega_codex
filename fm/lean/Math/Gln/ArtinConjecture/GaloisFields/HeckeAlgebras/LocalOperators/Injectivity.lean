import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.LocalOperators.UnitModuloRadical
import Gln.ArtinConjecture.GaloisFields.Families.FittingDecomposition.CohomologyParts
import Gln.ArtinConjecture.GaloisFields.Families.BlockPolynomials.DegreeOnePlaces
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckePolynomialInjective
open ArtinGalois.Fam

variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)} {cc : ℕ}

lemma p_pow_zero (hp : (B.p : LevelWeightDiamondAlgebra D c 0) ^ n ∈ 𝔞) : ((B.p ^ n : ℕ) : Rb D c n 𝔞) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk (bI D c n 𝔞)), Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker, map_natCast,
    ← map_natCast (Ideal.Quotient.mk 𝔞), Ideal.Quotient.eq_zero_iff_mem, Nat.cast_pow]
  exact hp

lemma two_unit (hp : (B.p : LevelWeightDiamondAlgebra D c 0) ^ n ∈ 𝔞) : IsUnit (2 : Rb D c n 𝔞) := by
  obtain ⟨k, hk⟩ : Odd (B.p ^ n) := Odd.pow ⟨B.b, B.hp⟩
  have h := p_pow_zero (D := D) (c := c) (𝔞 := 𝔞) hp
  rw [hk] at h
  push_cast at h
  exact IsUnit.of_mul_eq_one (-(k : Rb D c n 𝔞)) (by linear_combination -h)

lemma q_one (hp : (B.p : LevelWeightDiamondAlgebra D c 0) ^ n ∈ 𝔞) (w : AuxiliaryLevelPlace D n) :
    ((Ideal.absNorm w.1.asIdeal : ℕ) : Rb D c n 𝔞) = 1 := by
  obtain ⟨v, hv, hw⟩ := w.2
  unfold Datum.AuxiliaryPlaceSet₂ at hv
  split at hv
  · exact absurd hv (Set.notMem_empty v)
  obtain ⟨i, rfl⟩ := hv
  have h : Ideal.absNorm w.1.asIdeal = Ideal.absNorm (D.q i n).asIdeal := by
    have := w.1.isMaximal
    have := (D.q i n).isMaximal
    haveI : w.1.asIdeal.LiesOver (D.q i n).asIdeal := ⟨by rw [← ArtinGaloisProofs.F8_blocks.under_q hw]; rfl⟩
    rw [Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver w.1.asIdeal (D.q i n).asIdeal (D.q i n).isPrime (D.q i n).ne_bot,
      Ideal.inertiaDeg'_algebraMap, ← Ideal.inertiaDeg_eq_of_isMaximal (D.q i n).asIdeal w.1.asIdeal,
      ArtinGaloisProofs.F8_blocks.inert_one hw, pow_one]
  have h1 : (((Ideal.absNorm (D.q i n).asIdeal : ℤ) - 1 : ℤ) : ZMod (B.p ^ n)) = 0 := by
    push_cast; rw [D.qnorm i n, sub_self]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
  obtain ⟨k, hk⟩ := h1
  have h2 := congrArg (fun z : ℤ => (z : Rb D c n 𝔞)) hk
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one, p_pow_zero hp, zero_mul] at h2
  rw [h]; exact sub_eq_zero.mp h2

lemma zpowTerm_one {R : Type} [CommRing R] (e : ℤ) : ringZPow (1 : R) e = 1 := by
  unfold ringZPow; split <;> simp

lemma evH_eq_evA (ψP ψM : AuxiliaryLevelPlace D n → ℕ → LevelCoefficientEndomorphisms D c W0 n 𝔞 cc) (i : ℕ) (F : List (GeneratorWordTerm (AuxiliaryLevelPlace D n) B.b)) :
    evH ψP ψM i F = evA (heckeGeneratorOperator ψP ψM i) F := by
  simp [evH, evA, Int.cast_smul_eq_zsmul, zsmul_eq_mul]

theorem injective (hp : (B.p : LevelWeightDiamondAlgebra D c 0) ^ n ∈ 𝔞)
    (ψU : DistinguishedPlace₃ D → LevelCoefficientEndomorphisms D c W0 n 𝔞 cc) (ψP ψM : AuxiliaryLevelPlace D n → ℕ → LevelCoefficientEndomorphisms D c W0 n 𝔞 cc) (i : ℕ)
    (hH : ∀ a b, Commute (bas ψU ψP ψM i a) (bas ψU ψP ψM i b))
    (M K : ℕ) (F G : Fin K → List (GeneratorWordTerm (AuxiliaryLevelPlace D n) B.b)) (hΦ : ∑ k, evT (F k) * evT (G k) = twistedResultantProduct M) :
    ∀ y ∈ P3b ψU ψP ψM i, ∑ k, evH ψP ψM i (F k) (evH ψP ψM i (G k) y) = 0 → y = 0 := by
  intro y hy h0
  let A := GeneratedOperatorAlgebra₂ ψU ψP ψM i
  letI : CommRing A :=
    { (inferInstance : Ring A) with
      mul_comm := fun a b => Subtype.ext (ArtinGaloisProofs.FittingPartsCommutingFamily.comm_adj (s := Set.range (bas ψU ψP ψM i))
        (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact hH a b) a.2 b.2).eq }
  let e : A →ₐ[Rb D c n 𝔞] Module.End (Rb D c n 𝔞) ((LevelQuotientCochains D c W0 n 𝔞 cc).homology i) := A.val
  let J : Ideal A := (ann e y).radical
  let P : AuxiliaryLevelPlace D n → Fin (B.b + 2) → A := fun w j =>
    ⟨hop (ψP w j.val) i, ArtinGaloisProofs.FittingPartsCommutingFamily.bas_mem ψU ψP ψM i (Sum.inr (Sum.inl (w, j)))⟩
  let Q : AuxiliaryLevelPlace D n → Fin (B.b + 1) → A := fun w j =>
    ⟨hop (ψM w j.val) i, ArtinGaloisProofs.FittingPartsCommutingFamily.bas_mem ψU ψP ψM i (Sum.inr (Sum.inr (w, j)))⟩
  let g : BlockGeneratorIndex (AuxiliaryLevelPlace D n) B.b → A := fun a => match a with
    | (w, Sum.inl j) => P w ⟨j.val + 1, by omega⟩
    | (w, Sum.inr j) => Q w ⟨j.val + 1, by omega⟩
  have hge : (fun a => e (g a)) = heckeGeneratorOperator ψP ψM i := by
    funext a; rcases a with ⟨w, j | j⟩ <;> rfl
  let am : Rb D c n 𝔞 →+* A := algebraMap (Rb D c n 𝔞) A
  have hN := fun j => (Submodule.mem_iInf _).mp hy.2 j
  have hP : ∀ w (j : Fin (B.b + 2)), P w j - am ((B.b + 1).choose j.val : Rb D c n 𝔞) ∈ J := by
    intro w j
    obtain ⟨k, hk⟩ := (ArtinGaloisProofs.FittingPartsCommutingFamily.mem_fittingNilpotentPart _ _).mp (hN (Sum.inl (w, j)))
    dsimp only [N3] at hk
    rw [ArtinGaloisProofs.FittingPartsCommutingFamily.homologyMap_smul_sub_smul_hom, HomologicalComplex.homologyMap_id, ModuleCat.hom_id, q_one hp, zpowTerm_one, mul_one] at hk
    have h : am ((-1) ^ j.val) * (P w j - am ((B.b + 1).choose j.val : Rb D c n 𝔞)) ∈ J := by
      refine (mem_rad e y _).mpr ⟨k, ?_⟩
      convert hk using 3
      rw [map_mul, map_sub, AlgHom.commutes, AlgHom.commutes, ← Algebra.smul_def, smul_sub, Algebra.algebraMap_eq_smul_one,
        smul_smul]
      rfl
    exact (Ideal.unit_mul_mem_iff_mem J ((isUnit_one.neg.pow _).map am)).mp h
  have hz : ∀ w, P w ⟨B.b + 1, by omega⟩ - 1 ∈ J := by
    intro w
    have h := hP w ⟨B.b + 1, by omega⟩
    rw [Nat.choose_self, Nat.cast_one, map_one] at h
    exact h
  have hQ : ∀ w (j : Fin (B.b + 1)), Q w j - am ((B.b.choose j.val : Rb D c n 𝔞) * (-1) ^ j.val) ∈ J := by
    intro w j
    obtain ⟨k, hk⟩ := (ArtinGaloisProofs.FittingPartsCommutingFamily.mem_fittingNilpotentPart _ _).mp (hN (Sum.inr (w, j)))
    dsimp only [N3] at hk
    rw [ArtinGaloisProofs.FittingPartsCommutingFamily.homologyMap_smul_sub_smul_hom, q_one hp, zpowTerm_one, mul_one] at hk
    have h : am ((-1) ^ j.val) * Q w j - am (B.b.choose j.val : Rb D c n 𝔞) * P w ⟨B.b + 1, by omega⟩ ∈ J := by
      refine (mem_rad e y _).mpr ⟨k, ?_⟩
      convert hk using 3
      rw [map_sub, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes, ← Algebra.smul_def, ← Algebra.smul_def]
      rfl
    have h3 := J.add_mem h (J.mul_mem_left (am (B.b.choose j.val : Rb D c n 𝔞)) (hz w))
    rw [← Ideal.unit_mul_mem_iff_mem J ((isUnit_one.neg.pow j.val).map am)]
    have h4 : am ((-1) ^ j.val) * am ((-1) ^ j.val) = 1 := by rw [← map_mul, ← mul_pow]; simp
    have e1 : am ((-1) ^ j.val) * (Q w j - am ((B.b.choose j.val : Rb D c n 𝔞) * (-1) ^ j.val)) =
        am ((-1) ^ j.val) * Q w j - am (B.b.choose j.val : Rb D c n 𝔞) * P w ⟨B.b + 1, by omega⟩ +
          am (B.b.choose j.val : Rb D c n 𝔞) * (P w ⟨B.b + 1, by omega⟩ - 1) := by
      rw [map_mul am (B.b.choose j.val : Rb D c n 𝔞)]
      linear_combination -(am (B.b.choose j.val : Rb D c n 𝔞)) * h4
    rw [e1]; exact h3
  refine kills e y g ?_ F G (twistedResultantProduct M) hΦ (phi_unit (two_unit hp) M) ?_
  · rintro ⟨w, j | j⟩
    · exact hP w ⟨j.val + 1, by omega⟩
    · exact hQ w ⟨j.val + 1, by omega⟩
  · rw [map_sum, LinearMap.sum_apply, ← h0]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, Module.End.mul_apply, evH_eq_evA, evH_eq_evA, ← hge]
    have hm := fun L => evA_map e.toRingHom g L
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hm
    rw [hm, hm]

theorem main : OpsIn2 → LevelCohomologyFiniteLength → HeckeHom → ForAllLevelComparisonData fun {B} D _ _ n _ _ ψU ψP ψM _ i =>
    ∀ (M K : ℕ) (F G : Fin K → List (GeneratorWordTerm (AuxiliaryLevelPlace D n) B.b)), ∑ k, evT (F k) * evT (G k) = twistedResultantProduct M →
      ∀ y ∈ P3b ψU ψP ψM i, ∑ k, evH ψP ψM i (F k) (evH ψP ψM i (G k) y) = 0 → y = 0 := by
  intro _ _ hH B D c W0 n 𝔞 hp hk
  obtain ⟨c1, h1⟩ := hH B D c W0 n 𝔞 hp hk
  exact ⟨c1, fun cc hcc πU hπ ψU ψP ψM ψΥ hu hP hM hΥ i =>
    injective hp ψU ψP ψM i (h1 cc hcc πU hπ ψU ψP ψM ψΥ hu hP hM hΥ i)⟩

end ArtinGaloisProofs.HeckePolynomialInjective

theorem ArtinGalois.Fam.local_operator_injective : ArtinGalois.Fam.TwistedResultantOperatorInjective := by
  unfold ArtinGalois.Fam.TwistedResultantOperatorInjective
  exact ArtinGaloisProofs.HeckePolynomialInjective.main
