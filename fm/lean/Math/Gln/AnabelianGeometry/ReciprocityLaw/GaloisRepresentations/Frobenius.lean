import Gln.AnabelianGeometry.ReciprocityLaw.Defs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Galois
open NumberField
open scoped Pointwise

variable {K : Type} [Field K] [NumberField K]

theorem exists_prime_liesOver (v : Place K) :
    ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.IsPrime ∧ 𝔓.LiesOver v.asIdeal := by
  obtain ⟨𝔓, h, h'⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 (AlgebraicClosure K)) v.asIdeal
  exact ⟨𝔓, h.isPrime, h'⟩

omit [NumberField K] in
private theorem smulCommClass :
    SMulCommClass (GaloisGroup K) (𝓞 K) (𝓞 (AlgebraicClosure K)) := by
  refine ⟨fun σ a x => ?_⟩
  rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
  congr 1
  exact RingOfIntegers.ext (σ.commutes (a : K))

private theorem isInvariant :
    Algebra.IsInvariant (𝓞 K) (𝓞 (AlgebraicClosure K)) (GaloisGroup K) := by
  refine ⟨fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K)
    (x : AlgebraicClosure K)).2 fun σ => congrArg RingOfIntegers.val (hx σ)
  have hint : IsIntegral ℤ (algebraMap K (AlgebraicClosure K) a) := ha ▸ x.isIntegral_coe
  exact ⟨⟨a, hint.tower_bot (algebraMap K (AlgebraicClosure K)).injective⟩, RingOfIntegers.ext ha⟩

omit [NumberField K] in
private theorem continuousSMul [TopologicalSpace (𝓞 (AlgebraicClosure K))]
    [DiscreteTopology (𝓞 (AlgebraicClosure K))] :
    ContinuousSMul (GaloisGroup K) (𝓞 (AlgebraicClosure K)) := by
  refine continuousSMul_iff_stabilizer_isOpen.2 fun x => ?_
  exact Subgroup.isOpen_mono (fun σ h => RingOfIntegers.ext h)
    (stabilizer_isOpen_of_isIntegral (K := K) (x : AlgebraicClosure K))

theorem exists_smul_eq_of_liesOver (v : Place K) (𝔓 𝔔 : Ideal (𝓞 (AlgebraicClosure K)))
    [𝔓.IsPrime] [𝔓.LiesOver v.asIdeal] [𝔔.IsPrime] [𝔔.LiesOver v.asIdeal] :
    ∃ σ : GaloisGroup K, 𝔔 = σ • 𝔓 := by
  let _ : TopologicalSpace (𝓞 (AlgebraicClosure K)) := ⊥
  have : DiscreteTopology (𝓞 (AlgebraicClosure K)) := ⟨rfl⟩
  have := smulCommClass (K := K)
  have := isInvariant (K := K)
  have := continuousSMul (K := K)
  exact Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := 𝓞 K) 𝔓 𝔔
    ((𝔓.over_def v.asIdeal).symm.trans (𝔔.over_def v.asIdeal))

theorem exists_frobenius_of_liesOver (v : Place K) (𝔓 : Ideal (𝓞 (AlgebraicClosure K)))
    [𝔓.IsPrime] [𝔓.LiesOver v.asIdeal] :
    ∃ σ : GaloisGroup K, ∀ x, σ • x - x ^ v.asIdeal.absNorm ∈ 𝔓 := by
  let _ : TopologicalSpace (𝓞 (AlgebraicClosure K)) := ⊥
  have : DiscreteTopology (𝓞 (AlgebraicClosure K)) := ⟨rfl⟩
  have := smulCommClass (K := K)
  have := isInvariant (K := K)
  have := continuousSMul (K := K)
  have : 𝔓.IsMaximal := .of_liesOver_isMaximal 𝔓 v.asIdeal
  let _ := Ideal.Quotient.field v.asIdeal
  let _ := Ideal.Quotient.field 𝔓
  let _ := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  obtain ⟨σ, hσ⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := GaloisGroup K)
    v.asIdeal 𝔓 (FiniteField.frobeniusAlgEquivOfAlgebraic _ _)
  refine ⟨σ, fun x => Ideal.Quotient.eq.1 ?_⟩
  rw [map_pow, Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  exact DFunLike.congr_fun hσ (Ideal.Quotient.mk 𝔓 x)

theorem exists_isFrobenius (v : Place K) : ∃ σ, IsFrobenius v σ := by
  obtain ⟨𝔓, h, h'⟩ := exists_prime_liesOver v
  obtain ⟨σ, hσ⟩ := exists_frobenius_of_liesOver v 𝔓
  exact ⟨σ, 𝔓, h, h', hσ⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Galois
