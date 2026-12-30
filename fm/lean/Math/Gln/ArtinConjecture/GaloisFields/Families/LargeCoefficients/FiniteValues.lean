import Gln.ArtinConjecture.GaloisFields.Families.LargeCoefficients.Statements
import Gln.ArtinConjecture.GaloisFields.Families.EigenSystemBounds.CharacterValueField
set_option autoImplicit false
open scoped Classical
noncomputable section

namespace ArtinGaloisProofs.AnchorFiniteValues
open ArtinGalois.Fam
open DworkFamily.St (Ql)

section vals
variable {B : Base} {D : Datum B} {c : Coef B}

theorem evSr_mem (χ : Arith D) (hμ : IsOfFinOrder χ.μ) {f : WeightDiamondIwasawaAlgebra D c →+* Ql B.p} (hf : EvSr χ f) (x : WeightDiamondIwasawaAlgebra D c) :
    f x ∈ ArtinGaloisProofs.ComplexRankBound.characterValueField₂ c χ := by
  have := ArtinGaloisProofs.ComplexRankBound.finiteDimensional_characterValueField c χ hμ
  have : FiniteDimensional ℚ_[B.p] (ArtinGaloisProofs.ComplexRankBound.characterValueField₂ c χ).toSubalgebra.toSubmodule := this
  have hcl : IsClosed ((ArtinGaloisProofs.ComplexRankBound.characterValueField₂ c χ).toSubalgebra.toSubmodule : Set (Ql B.p)) :=
    Submodule.closed_of_finiteDimensional _
  refine hcl.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  have hp : ((B.p : ℝ)⁻¹) < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : B.p.Prime).one_lt)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hp
  obtain ⟨v, hv, h, -⟩ := ArtinGaloisProofs.ComplexRankBound.gen_approx (ArtinGaloisProofs.ComplexRankBound.characterValueField₂ c χ).toSubalgebra.toSubring
    (fun a : c.O => (a : Ql B.p)) (fun g : WeightGroup D × Dg D => (χ.μ g.1 : Ql B.p) * χ.δ g.2)
    (fun a => le_sup_left (a := c.Ep) a.2.1)
    (fun g => mul_mem (le_sup_right (a := c.Ep) (IntermediateField.subset_adjoin _ _ (Or.inl ⟨g.1, rfl⟩)))
      (le_sup_right (a := c.Ep) (IntermediateField.subset_adjoin _ _ (Or.inr ⟨g.2, rfl⟩))))
    f f hf.1 hf.1 hf.2.1 hf.2.1 _ (hf.2.2 k) (hf.2.2 k) x
  exact ⟨v, hv, by rw [dist_eq_norm]; exact lt_of_le_of_lt h hk⟩
end vals

theorem fin_vals {p : ℕ} [Fact p.Prime] {R T : Type} [CommRing R] [CommRing T] [Algebra R T] [Module.Finite R T]
    (x : T →+* Ql p) (V : IntermediateField ℚ_[p] (Ql p)) [FiniteDimensional ℚ_[p] V]
    (hR : ∀ r, x (algebraMap R T r) ∈ V) :
    ∃ E : IntermediateField ℚ_[p] (Ql p), FiniteDimensional ℚ_[p] E ∧ ∀ u, x u ∈ E := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := T)
  have hfin : (x '' (s : Set T)).Finite := s.finite_toSet.image _
  have := hfin.to_subtype
  have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] (x '' (s : Set T))) :=
    IntermediateField.finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y
  refine ⟨V ⊔ IntermediateField.adjoin ℚ_[p] (x '' (s : Set T)), IntermediateField.finiteDimensional_sup _ _, ?_⟩
  intro u
  have hu : u ∈ Submodule.span R (s : Set T) := by rw [hs]; trivial
  induction hu using Submodule.span_induction with
  | mem y hy => exact le_sup_right (a := V) (IntermediateField.subset_adjoin _ _ ⟨y, hy, rfl⟩)
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [Algebra.smul_def, map_mul]; exact mul_mem (le_sup_left (a := V) (hR r)) ha

example (p : ℕ) [Fact p.Prime] : Normal ℚ_[p] (Ql p) := inferInstance

end ArtinGaloisProofs.AnchorFiniteValues
