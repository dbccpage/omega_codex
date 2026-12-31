import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.DecompositionGroups.ResidueAction
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.ThricePuncturedLine
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Pointwise IsLocalRing
noncomputable section
variable {L M : Type} [Field L] [Field M] [Algebra L M]

theorem exists_decomposition_lift_residue_aut [IsGalois L M] (O : ValuationSubring M) (ψ : ResidueField O ≃+* ResidueField O)
    (hψ : ∀ z : O, (∃ x : L, algebraMap L M x = z) → ψ (residue O z) = residue O z) :
    ∃ δ : M ≃ₐ[L] M, (∀ z : M, z ∈ O ↔ δ z ∈ O) ∧
      ∀ z w : O, (w : M) = δ z → residue O w = ψ (residue O z) := by
  let _ : TopologicalSpace (valuationRingsOverInter L O) := ⊥
  have _ : DiscreteTopology (valuationRingsOverInter L O) := ⟨rfl⟩
  have _ : ContinuousSMul (M ≃ₐ[L] M) (valuationRingsOverInter L O) := by
    rw [continuousSMul_iff_stabilizer_isOpen]
    intro r
    convert stabilizer_isOpen_of_isIntegral (K := L) (r : M) using 1
    ext g
    simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Subtype.ext_iff, coe_smul_valuationRingsOverInter]
    rfl
  have _ : Algebra.IsInvariant (galoisInvariantSubring L O) (valuationRingsOverInter L O) (M ≃ₐ[L] M) := ⟨fun b hb ↦ ⟨⟨b, hb⟩, rfl⟩⟩
  have _ : Algebra.IsIntegral (galoisInvariantSubring L O) (valuationRingsOverInter L O) :=
    Algebra.IsInvariant.isIntegral_of_profinite (G := M ≃ₐ[L] M)
  set Q := RingHom.ker (residueMapOnSubring L O) with hQd
  have _ : Q.IsPrime := RingHom.ker_isPrime _
  have hQ : Q.IsMaximal := CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := galoisInvariantSubring L O) Q ker_rho_under_isMaximal
  have hs := rho_surjective_of_ker_isMaximal hQ
  let e : (valuationRingsOverInter L O ⧸ Q) ≃+* ResidueField O := RingHom.quotientKerEquivOfSurjective hs
  have he : ∀ r : valuationRingsOverInter L O, e (Ideal.Quotient.mk Q r) = residueMapOnSubring L O r := fun r => rfl
  let ψ' : (valuationRingsOverInter L O ⧸ Q) ≃ₐ[galoisInvariantSubring L O ⧸ Q.under (galoisInvariantSubring L O)] (valuationRingsOverInter L O ⧸ Q) :=
    { (e.trans ψ).trans e.symm with
      commutes' := by
        rintro ⟨a⟩
        show e.symm (ψ (e (Ideal.Quotient.mk Q (a : valuationRingsOverInter L O)))) = Ideal.Quotient.mk Q (a : valuationRingsOverInter L O)
        rw [RingEquiv.symm_apply_eq, he, rho_eq_residue]
        exact hψ _ (exists_algebraMap_eq_of_A a) }
  obtain ⟨g, hg⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := M ≃ₐ[L] M)
    (Q.under (galoisInvariantSubring L O)) Q ψ'
  have h1 : ∀ r : valuationRingsOverInter L O, residueMapOnSubring L O (g.1 • r) = ψ (residueMapOnSubring L O r) := fun r => by
    have h2 := congrArg (fun f => e (f (Ideal.Quotient.mk Q r))) hg
    simp only [Ideal.Quotient.stabilizerHom_apply] at h2
    have h3 : e (ψ' (Ideal.Quotient.mk Q r)) = ψ (residueMapOnSubring L O r) := by
      show e (e.symm (ψ (e (Ideal.Quotient.mk Q r)))) = _
      rw [RingEquiv.apply_symm_apply, he]
    rw [← h3, ← h2]
    rfl
  have hv : ∀ r : valuationRingsOverInter L O, O.valuation (g.1 r) < 1 ↔ O.valuation (r : M) < 1 := fun r => by
    rw [← coe_smul_valuationRingsOverInter, ← rho_eq_zero_iff_valuation_lt_one, ← rho_eq_zero_iff_valuation_lt_one, h1, map_eq_zero_iff ψ ψ.injective]
  refine ⟨g.1, fun z => ⟨algEquiv_mem_valuationSubring g.1 fun r => (hv r).1, fun hz => ?_⟩, fun z w hw => ?_⟩
  · have h4 := algEquiv_mem_valuationSubring g.1.symm (fun r hr => by
      have h5 := (hv ⟨g.1.symm r, algEquiv_mem_valuationRingsOverInter _ r.2⟩).2 hr
      rwa [AlgEquiv.apply_symm_apply] at h5) hz
    rwa [AlgEquiv.symm_apply_apply] at h4
  · obtain ⟨c, d, hc, e1, e2⟩ := exists_residue_mul_rho_eq (L := L) z
    have h6 : residue O w * residueMapOnSubring L O (g.1 • c) = residueMapOnSubring L O (g.1 • d) := by
      rw [rho_eq_residue, rho_eq_residue, ← map_mul]
      congr 1
      apply Subtype.ext
      show (w : M) * g.1 c = g.1 d
      rw [hw, ← map_mul, e1]
    rw [h1, h1, ← e2, map_mul] at h6
    exact mul_right_cancel₀ ((map_ne_zero_iff ψ ψ.injective).2 hc) h6

end
end AbsoluteGrothendieck.ThricePuncturedLine
