import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralCount.SatakeCardinality
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange
open DefiniteUnitaryGroup (FiniteAdelicUnitaryGroup₄ LocalUnitarySubgroup₂ prG Datum Frame Hyp Comp HasNonzeroFixedVector act IsUnramifiedTwist splitPlaceProjection)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryTraceFormula (PrincipalCongruenceSubgroup₆)
open AutomorphyLiftingStatement (Ql conjPlace)
open LocalLiftingRing (Cf OE)
open ArtinGalois.UnitaryFormCount ArtinGalois.DC
noncomputable section
namespace ArtinGaloisProofs.B3spec

section good
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {N : ℕ} {S : Finset (Pl k)}

def Good (S : Finset (Pl k)) (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (κ f : ℕ) (w₀ w₁ : Pl k)
    (σ₀ σ : ∀ w : Pl k, Rp (GLv (Fin N) w)) : Prop :=
  (∀ w ∉ S, conjPlace k w ≠ w → w ≠ w₁ → w ≠ conjPlace k w₁ → ((p : RingOfIntegers k) ∉ w.asIdeal →
        ∀ i, ‖ι.symm ((AutomorphicTensorProduct.sat (σ w)).esymm i - (AutomorphicTensorProduct.sat (σ₀ w)).esymm i)‖ < 1)) ∧
      ∀ i ≤ N, ‖(p : Ql p) ^ (f * (κ * i * (N - i) / 2)) *
        ι.symm (((AutomorphicTensorProduct.sat (σ w₀)).map (·⁻¹)).esymm i - ((AutomorphicTensorProduct.sat (σ₀ w₀)).map (·⁻¹)).esymm i)‖ < 1

theorem witness_of_not_good (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (κ f : ℕ) (w₀ w₁ : Pl k)
    (σ₀ σ : ∀ w : Pl k, Rp (GLv (Fin N) w)) (hN : Odd N) (hq : (SymplecticTransfer.qv w₀ : ℝ) = p ^ f) (hκ : 0 < κ)
    (hp0 : (p : RingOfIntegers k) ∈ w₀.asIdeal) (hw0S : w₀ ∉ S) (hconjNeZeroPlace : conjPlace k w₀ ≠ w₀) (h01 : w₀ ≠ w₁)
    (h01c : w₀ ≠ conjPlace k w₁)
    (hcard : ∀ w ∉ S, conjPlace k w ≠ w → w ≠ w₁ → w ≠ conjPlace k w₁ → Multiset.card (AutomorphicTensorProduct.sat (σ w)) = N)
    (hcard0 : ∀ w ∉ S, conjPlace k w ≠ w → Multiset.card (AutomorphicTensorProduct.sat (σ₀ w)) = N)
    (hbad : ¬ Good (N := N) S p ι κ f w₀ w₁ σ₀ σ) :
    ∃ b : Pl k × ℕ, IsAdmissibleHeckeIndex (N := N) (S := S) p w₀ w₁ b ∧
      ¬ ‖nv (N := N) p ι κ f w₀ b (ev0 w₀ σ b) - nv (N := N) p ι κ f w₀ b (ev0 w₀ σ₀ b)‖ < 1 := by
  unfold Good at hbad
  rw [not_and_or] at hbad
  rcases hbad with h | h
  · simp only [not_forall] at h
    obtain ⟨w, hwS, hsp, h1, h1c, hp, i, hi⟩ := h
    have hw0 : w ≠ w₀ := fun e => hp (e ▸ hp0)
    by_cases hiN : i ≤ N
    · refine ⟨(w, i), ⟨hwS, hsp, h1, h1c, hiN, Or.inl hp⟩, ?_⟩
      unfold ev0
      rw [if_neg hw0, if_neg hw0, norm_normalizedEigenvalue_off_p p ι κ f w₀ (w, i) hw0 hp hN]
      exact hi
    · exfalso
      apply hi
      rw [esymm_big _ N i (hcard w hwS hsp h1 h1c) (by omega), esymm_big _ N i (hcard0 w hwS hsp) (by omega),
        sub_zero, map_zero, norm_zero]
      exact one_pos
  · simp only [not_forall] at h
    obtain ⟨i, hiN, hi⟩ := h
    refine ⟨(w₀, i), ⟨hw0S, hconjNeZeroPlace, h01, h01c, hiN, Or.inr rfl⟩, ?_⟩
    unfold ev0
    rw [if_pos rfl, if_pos rfl, normalizedEigenvalue_at_w0 p ι κ f w₀ (w₀, i) rfl hq hκ hN]
    exact hi

end good
end ArtinGaloisProofs.B3spec
