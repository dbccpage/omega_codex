import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.DivisorNorm.PrincipalDivisors
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Statement
import Gln.AnabelianGeometry.Foundations.Curves.DivisorNorm.ConjugateValues
import Gln.AnabelianGeometry.Foundations.Curves.DivisorNorm.FinitenessLemmas
import Gln.AnabelianGeometry.Foundations.FunctionFields.DivisorNorm.Restriction

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem normOfPrincipalPullback_holds : NormOfPrincipalPullback := by
  classical
  intro k F _ _ _ p l n hs K₁ _ _ hK z D D' hpull hprin
  obtain ⟨hk, -, -, -, -, hF, -⟩ := hs
  obtain ⟨g, hg0, hgD⟩ := hprin
  let _ : Algebra F K₁ := z.toRingHom.toAlgebra
  have hzA : ∀ a : F, algebraMap F K₁ a = z a := fun _ => rfl
  have : IsScalarTower k F K₁ := IsScalarTower.of_algebraMap_eq fun c => by
    rw [hzA, AlgHom.commutes]
  have hfr : Module.finrank F K₁ = Module.finrank z.fieldRange K₁ :=
    Algebra.finrank_eq_of_equiv_equiv (AlgEquiv.ofInjectiveField z).toRingEquiv (RingEquiv.refl K₁)
      (by ext a; rfl)
  have hpos : 0 < Module.finrank F K₁ := hfr ▸ VNormA_finrank_pos hF hK z
  have : FiniteDimensional F K₁ := Module.finite_of_finrank_pos hpos
  have hIF : Algebra.IsAlgebraic F (AlgebraicClosure K₁) := Algebra.IsAlgebraic.trans F K₁ _
  refine ⟨Algebra.norm F g, Algebra.norm_ne_zero_iff.2 hg0, fun V t ht => ?_⟩
  obtain ⟨W, hW⟩ := PadicSections.H.LNormA_exists_above (K := k) (F' := F) (F := AlgebraicClosure K₁) V
  have hW' : W.1.comap (algebraMap F (AlgebraicClosure K₁)) = V.1 := congrArg Subtype.val hW
  have hspl : ∀ s : K₁, IsIntegral F s ∧
      ((minpoly F s).map (algebraMap F (AlgebraicClosure K₁))).Splits :=
    fun s => ⟨Algebra.IsIntegral.isIntegral s, IsAlgClosed.splits _⟩
  set c := W.1.valuation (algebraMap F (AlgebraicClosure K₁) t) ^ D V with hc
  have hroot : ∀ r ∈ (minpoly F g).aroots (AlgebraicClosure K₁), W.1.valuation r = c := by
    intro r hr
    have hr0 : Polynomial.aeval r (minpoly F g) = 0 := (Polynomial.mem_aroots.1 hr).2
    obtain ⟨σ, hσ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval hspl hr0
    have hWσ : W.1.comap (σ.toRingHom.comp z.toRingHom) = V.1 := by
      rw [← hW']
      congr 1
      ext a
      exact σ.commutes a
    have e := valuation_conjugate_eq_zpow_of_pullback hK z hpull hg0 hgD σ.toRingHom W.1 V hWσ ht
    rw [← hσ, hc]
    convert e using 3 <;> first | rfl | exact (σ.commutes t).symm
  have hcard : Multiset.card ((minpoly F g).aroots (AlgebraicClosure K₁)) =
      Module.finrank F (IntermediateField.adjoin F ({g} : Set K₁)) := by
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral g), Polynomial.aroots_def,
      IsAlgClosed.card_roots_eq_natDegree, Polynomial.natDegree_map]
  have hmul := Module.finrank_mul_finrank F (IntermediateField.adjoin F ({g} : Set K₁)) K₁
  have hprod := Algebra.norm_eq_prod_roots (K := F) (L := K₁) (F := AlgebraicClosure K₁) (x := g)
    (IsAlgClosed.splits _)
  have hWN : W.1.valuation (algebraMap F (AlgebraicClosure K₁) (Algebra.norm F g)) =
      W.1.valuation (algebraMap F (AlgebraicClosure K₁) t) ^
        (((Module.finrank F K₁ : ℕ) : ℤ) * D V) := by
    have hm : ((minpoly F g).aroots (AlgebraicClosure K₁)).map W.1.valuation =
        ((minpoly F g).aroots (AlgebraicClosure K₁)).map (fun _ => c) := Multiset.map_congr rfl hroot
    rw [hprod, map_pow, map_multiset_prod, hm, Multiset.map_const', Multiset.prod_replicate, hcard,
      hc, ← hmul, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
    congr 1
    push_cast
    ring
  have ht0 : t ≠ 0 := by
    intro h0; apply Voc_unif_ne_zero V ht; rw [h0, map_zero]
  have hN0 : Algebra.norm F g ≠ 0 := Algebra.norm_ne_zero_iff.2 hg0
  rw [Finsupp.smul_apply, smul_eq_mul, ← hfr]
  have hte : t ^ (((Module.finrank F K₁ : ℕ) : ℤ) * D V) ≠ 0 := zpow_ne_zero _ ht0
  have u : W.1.valuation (algebraMap F (AlgebraicClosure K₁)
      (Algebra.norm F g / t ^ (((Module.finrank F K₁ : ℕ) : ℤ) * D V))) = 1 := by
    rw [map_div₀, map_zpow₀]
    exact valuation_div_eq_one_of_eq _ (zpow_ne_zero _ ((map_ne_zero _).2 ht0)) (by rw [hWN, map_zpow₀])
  have u2 := comap_valuation_eq_one (algebraMap F (AlgebraicClosure K₁)) W.1 (div_ne_zero hN0 hte) u
  rw [hW'] at u2
  rw [valuation_eq_of_valuation_div_eq_one V.1 hte u2, map_zpow₀]

end G
end PadicSections

end
