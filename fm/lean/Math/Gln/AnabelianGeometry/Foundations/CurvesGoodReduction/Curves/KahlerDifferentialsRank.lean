import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

universe u

namespace PadicSections
namespace V

open B

section Om

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem finrank_kaehlerDifferential_eq_card {ι : Type u} [Fintype ι] {x : ι → F} (hx : AlgebraicIndependent k x)
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range x)) F] :
    Module.finrank F (Ω[F⁄k]) = Fintype.card ι := by
  classical
  let xK : ι → IntermediateField.adjoin k (Set.range x) :=
    fun i => ⟨x i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  let : Algebra (MvPolynomial ι k) (IntermediateField.adjoin k (Set.range x)) :=
    (MvPolynomial.aeval xK).toRingHom.toAlgebra
  have hcoe : ∀ p : MvPolynomial ι k,
      ((algebraMap (MvPolynomial ι k) (IntermediateField.adjoin k (Set.range x)) p :
        IntermediateField.adjoin k (Set.range x)) : F) = MvPolynomial.aeval x p := by
    intro p
    change (IntermediateField.adjoin k (Set.range x)).val (MvPolynomial.aeval xK p) = _
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
  have : FaithfulSMul (MvPolynomial ι k) (IntermediateField.adjoin k (Set.range x)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 fun p q h =>
      (algebraicIndependent_iff_injective_aeval.1 hx) (by rw [← hcoe, ← hcoe, h])
  have : IsFractionRing (MvPolynomial ι k) (IntermediateField.adjoin k (Set.range x)) :=
    IsFractionRing.of_field _ _ fun z => by
      obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_range_iff k x (z : F)).1 z.2
      refine ⟨r, s, Subtype.ext ?_⟩
      rw [IntermediateField.coe_div, hcoe, hcoe]
      exact hrs
  have : Algebra.FormallyEtale (MvPolynomial ι k) (IntermediateField.adjoin k (Set.range x)) :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := IntermediateField.adjoin k (Set.range x))
      (nonZeroDivisors (MvPolynomial ι k))
  have : Algebra.FormallyEtale (IntermediateField.adjoin k (Set.range x)) F :=
    Algebra.FormallyEtale.of_isSeparable _ F
  let : Algebra (MvPolynomial ι k) F :=
    ((algebraMap (IntermediateField.adjoin k (Set.range x)) F).comp
      (algebraMap (MvPolynomial ι k) (IntermediateField.adjoin k (Set.range x)))).toAlgebra
  have : IsScalarTower (MvPolynomial ι k) (IntermediateField.adjoin k (Set.range x)) F :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FormallyEtale (MvPolynomial ι k) F :=
    Algebra.FormallyEtale.comp (MvPolynomial ι k) (IntermediateField.adjoin k (Set.range x)) F
  have : IsScalarTower k (MvPolynomial ι k) F := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap k F c = ((algebraMap (MvPolynomial ι k) (IntermediateField.adjoin k
      (Set.range x)) (MvPolynomial.C c) : IntermediateField.adjoin k (Set.range x)) : F)
    rw [hcoe, MvPolynomial.aeval_C]
  rw [← (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (MvPolynomial ι k) F).finrank_eq,
    Module.finrank_eq_card_basis ((KaehlerDifferential.mvPolynomialBasis k ι).baseChange F)]

end Om


section KaehlerRankOne₂

theorem finrank_kaehler_funField_eq_one_univ : ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
    IsFunField k F → Module.finrank F (Ω[F⁄k]) = 1 := by
  intro k F _ _ _ _ hF
  have : Algebra.EssFiniteType k F := IntermediateField.fg_top_iff.1 hF.1
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k F
  have hsep' : Algebra.IsSeparable (IntermediateField.adjoin k (Set.range ((↑) : s → F))) F := by
    convert! hsep <;> simp
  rw [finrank_kaehlerDifferential_eq_card hs.1]
  obtain ⟨-, ⟨x, hx, halg⟩, -⟩ := hF
  have h1 : Algebra.IsAlgebraic (Algebra.adjoin k {x}) F :=
    IntermediateField.isAlgebraic_adjoin_iff_top.1 halg
  have htb : IsTranscendenceBasis k (fun _ : PUnit.{u+1} => x) := by
    refine (algebraicIndependent_unique_type_iff.2 hx).isTranscendenceBasis_iff_isAlgebraic.2 ?_
    rw [Set.range_const]; exact h1
  have h3 : Cardinal.mk s = 1 := by
    rw [hs.cardinalMk_eq_trdeg, ← htb.cardinalMk_eq_trdeg, Cardinal.mk_punit]
  have h4 := Cardinal.mk_fintype s
  rw [h3] at h4
  exact_mod_cast h4.symm

theorem finrank_kaehler_funField_eq_one : ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
    IsFunField k F → Module.finrank F (Ω[F⁄k]) = 1 := finrank_kaehler_funField_eq_one_univ

end KaehlerRankOne₂

end V
end PadicSections
