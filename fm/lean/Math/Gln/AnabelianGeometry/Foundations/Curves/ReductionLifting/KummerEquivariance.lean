import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionLifting.ReducedPlaces
import Gln.AnabelianGeometry.Foundations.Curves.ReductionLifting.TwoKummerGenerators
import Gln.AnabelianGeometry.Foundations.Curves.ReductionLifting.PowerRelationLift

noncomputable section
namespace PadicSections
namespace G
open Polynomial PadicSections.B PadicSections.V IntermediateField

set_option linter.unusedVariables false in
theorem exists_algEquiv_apply_eq_pow_mul_pow (hN : ReductionOfNonPowerIsNonPower) (hD : UnramifiedLTowerHasGoodReduction) (E : Type) [Field E]
    (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F] (Fb : Type) [Field Fb]
    [Algebra (IsLocalRing.ResidueField O) Fb] (S : Set (HPlace E F)) (l : ℕ) (hE : IsClosedEquicharRankOneValuedField E O)
    (hl : l.Prime) (hl0 : (l : IsLocalRing.ResidueField O) ≠ 0) (R : GoodReductionWithPlaces E O F Fb S)
    (K : Type) [Field K] [Algebra Fb K] [Algebra (IsLocalRing.ResidueField O) K]
    (Fb' : Type) [Field Fb'] [Algebra Fb Fb'] [Algebra K Fb'] [IsScalarTower Fb K Fb']
    [Normal Fb Fb'] [FiniteDimensional K Fb'] [IsGalois K Fb']
    (hKl : Module.finrank K Fb' = l) {ζ : K} (hζ : IsPrimitiveRoot ζ l)
    (F'' : Type) [Field F''] [Algebra F F''] [Algebra E F''] [IsScalarTower E F F'']
    [FiniteDimensional F F''] [IsGalois F F''] (hdeg : ∃ a : ℕ, Module.finrank F F'' = l ^ a)
    (hunr'' : IsUnramifiedOffPlaces S F'') (R'' : GoodReductionWithPlaces E O F'' K (PlacesOverSet S))
    (hc'' : R''.Gr.A.comap (algebraMap F F'') = R.Gr.A)
    (hred'' : ∀ a : F, a ∈ R.Gr.A → R''.Gr.red (algebraMap F F'' a) = algebraMap Fb K (R.Gr.red a))
    (f : F'') (hf : f ∈ R''.Gr.A) (hfu : IsDivisorDivisibleOff (PlacesOverSet (F := F) (F' := F'') S) l f)
    (hr : R''.Gr.red f ≠ 0) (yb : Fb') (hyb : yb ^ l = algebraMap K Fb' (R''.Gr.red f))
    (hgen : K⟮yb⟯ = ⊤) :
    ∀ σ : F'' ≃ₐ[F] F'', ∃ j : ℕ, ∃ u : F'', σ f = f ^ j * u ^ l := by
  obtain ⟨Fb1, _, _, _, _, R1, hc1, -, -, huniq1, hred1, -, -, -, -, φ, hφ⟩ :=
    hD E O F Fb S l hE hl hl0 R F'' hdeg hunr''
  have hA : R1.Gr.A = R''.Gr.A := (huniq1 _ hc'').symm
  have hmem : ∀ x, x ∈ R1.Gr.A ↔ x ∈ R''.Gr.A := fun x => by rw [hA]
  obtain ⟨θ, hθ⟩ := exists_algEquiv_red_eq_of_ring_eq R1.Gr R''.Gr hA
  have halg := residue_algEquiv_algebraMap_of_red_compat R.Gr R1.Gr R''.Gr θ hθ hc1 hred1 hred''
  have huniq'' : ∀ B : ValuationSubring F'', B.comap (algebraMap F F'') = R.Gr.A → B = R''.Gr.A :=
    fun B hB => (huniq1 B hB).trans hA
  have hkeep := algEquiv_mem_goodRed_ring_of_unique R.Gr R''.Gr huniq'' hc''
  intro σ
  obtain ⟨ψ, hψ⟩ := galoisKeepsReduction_psi R1.Gr R''.Gr θ hθ halg hmem φ hφ hkeep σ
  have hτ : ∀ x, ψ.liftNormal Fb' (algebraMap K Fb' x) = algebraMap K Fb' (ψ x) :=
    AlgEquiv.liftNormal_commutes ψ Fb'
  have hβ : (ψ.liftNormal Fb' yb) ^ l = algebraMap K Fb' (ψ (R''.Gr.red f)) := by
    rw [← map_pow, hyb, hτ]
  obtain ⟨j, c, hjc⟩ := exists_eq_pow_mul_of_kummer_generators hl hKl hζ hyb hgen hβ
  have hrel : ψ (R''.Gr.red f) = R''.Gr.red f ^ j * c ^ l := by
    apply (algebraMap K Fb').injective
    rw [← hβ, hjc, mul_pow, ← pow_mul, mul_comm j l, pow_mul, hyb, map_mul, map_pow, map_pow]
  have hsf := hkeep σ f hf
  have hg0 : R''.Gr.red (σ f) ≠ 0 := by
    rw [hψ f hf]; exact (_root_.map_ne_zero ψ).2 hr
  exact ⟨j, exists_eq_pow_mul_pow_of_red_eq hN hE hl hl0 R'' hf hfu hr hsf (isDivisorDivisibleOff_algEquiv_apply S l σ hfu) hg0 j c
    (by rw [hψ f hf, hrel])⟩

end G
end PadicSections
