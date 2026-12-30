import Gln.ForMathlib.Field.Automorphism.Complex
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open Polynomial NumberField

open IntermediateField in
theorem IsPrimitiveRoot.exists_algEquiv_apply_eq_pow {K : Type} [Field K] [CharZero K] [Algebra K ℂ]
    {n y : ℕ} [NeZero n] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (irreducible : Irreducible (cyclotomic n K)) (coprime : y.Coprime n) :
    ∃ σ : Gal(ℂ/K), σ ζ = ζ ^ y := by
  have integral : IsIntegral K ζ := (hζ.isIntegral (NeZero.pos n)).tower_top
  have root : ζ ^ y ∈ (minpoly K ζ).aroots ℂ := by
    rw [← hζ.minpoly_eq_cyclotomic_of_irreducible irreducible]
    simpa [cyclotomic_ne_zero, aeval_def, ← eval_map] using
      (hζ.pow_of_coprime y coprime).isRoot_cyclotomic (NeZero.pos n)
  have := isAlgebraic_adjoin_simple integral
  obtain ⟨σ, extends_embedding⟩ := exists_algEquiv_extend_of_isAlgebraic
    ((algHomAdjoinIntegralEquiv K integral).symm ⟨_, root⟩)
  exact ⟨σ, (extends_embedding (AdjoinSimple.gen K ζ)).trans
    (algHomAdjoinIntegralEquiv_symm_apply_gen ..)⟩

open IntermediateField in
theorem NumberField.irreducible_cyclotomic_of_not_dvd_discr {K : Type} [Field K] [NumberField K]
    {l : ℕ} [Fact l.Prime] (not_dvd : ¬(l : ℤ) ∣ discr K) : Irreducible (cyclotomic l K) := by
  have prime : l.Prime := Fact.out
  let L := CyclotomicField l K
  obtain ⟨ζ, hζ⟩ : ∃ ζ : L, IsPrimitiveRoot ζ l := ⟨_, IsCyclotomicExtension.zeta_spec l K L⟩
  have : IsCyclotomicExtension {l} ℚ ℚ⟮ζ⟯ := by
    convert! hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have := IsCyclotomicExtension.isGalois {l} ℚ ℚ⟮ζ⟯
  let ι := IsScalarTower.toAlgHom ℚ K L
  have coprime : IsCoprime (discr ℚ⟮ζ⟯) (discr ι.fieldRange) := by
    rw [IsCyclotomicExtension.Rat.discr_prime l, ← discr_eq_discr_of_algEquiv K ι.equivFieldRange]
    exact isCoprime_one_left.neg_left.pow_left.mul_left
      ((Nat.prime_iff_prime_int.1 prime).coprime_iff_not_dvd.2 not_dvd).pow_left
  have disjoint : ℚ⟮ζ⟯.LinearDisjoint K :=
    linearDisjoint_iff'.1 (linearDisjoint_of_isGalois_isCoprime_discr L _ _ coprime)
  have degree : Module.finrank K K⟮ζ⟯ = Module.finrank ℚ ℚ⟮ζ⟯ := by
    rw [← adjoin_adjoin_right (K := ℚ) K {ζ}]
    exact congrArg Cardinal.toNat disjoint.adjoin_rank_eq_rank_left_of_isAlgebraic_left
  have integral : IsIntegral K ζ := .of_finite K ζ
  rw [adjoin.finrank integral, IsCyclotomicExtension.Rat.finrank l] at degree
  convert minpoly.irreducible integral
  exact eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic integral) (cyclotomic.monic l K)
    (minpoly.dvd K ζ (by simpa [aeval_def, ← eval_map] using hζ.isRoot_cyclotomic prime.pos))
    (by rw [natDegree_cyclotomic, degree])
