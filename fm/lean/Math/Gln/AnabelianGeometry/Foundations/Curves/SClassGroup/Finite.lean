import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.Places.Discrete
import Gln.AnabelianGeometry.Foundations.FunctionFields.Genus.DivisorExistence
import Gln.AnabelianGeometry.Foundations.Curves.SClassGroup.PrincipalDivisorDegree
import Gln.AnabelianGeometry.Foundations.Curves.SClassGroup.EffectiveDivisorsFinite

noncomputable section

namespace PadicSections
namespace G

open B

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem exists_isUnif_of_isFunField₃ (hF : IsFunField ka K) : ∀ V : HPlace ka K, ∃ t : K, IsUnif V t :=
  fun V => by
    obtain ⟨⟨t, ht, -⟩, -⟩ := PadicSections.H.placesDiscreteFiniteDegree_holds ka K hF V
    exact ⟨t, ht⟩

theorem finite_sClassGroup [Finite ka] (hF : IsFunField ka K) (S : Set (ValuationSubring K))
    (P0 : HPlace ka K) (hP0 : P0.1 ∈ S) :
    Finite (HDiv ka K ⧸ (Prin ka K ⊔ DivisorsSupportedOn (ka := ka) S)) := by
  classical
  obtain ⟨g, hg⟩ := exists_nat_isGenus hF
  have hd : 1 ≤ P0.deg := (PadicSections.H.placesDiscreteFiniteDegree_holds ka K hF P0).2
  have hfin := finite_effective_divisors_deg_le hF (g + P0.deg)
  have := hfin.to_subtype
  have hsurj : Function.Surjective
      (fun E : {E : HDiv ka K | 0 ≤ E ∧ HDiv.deg E ≤ ((g + P0.deg : ℕ) : ℤ)} =>
        (QuotientAddGroup.mk E.1 : HDiv ka K ⧸ (Prin ka K ⊔ DivisorsSupportedOn (ka := ka) S))) := by
    intro c
    induction c using QuotientAddGroup.induction_on with
    | H D =>
    have hdiv := Int.mul_ediv_add_emod (-((g : ℤ) - HDiv.deg D)) (P0.deg : ℤ)
    have hr0 := Int.emod_nonneg (-((g : ℤ) - HDiv.deg D)) (by omega : (P0.deg : ℤ) ≠ 0)
    have hr1 := Int.emod_lt_of_pos (-((g : ℤ) - HDiv.deg D)) (by omega : (0 : ℤ) < P0.deg)
    set q : ℤ := (-((g : ℤ) - HDiv.deg D)) / (P0.deg : ℤ)
    set r : ℤ := (-((g : ℤ) - HDiv.deg D)) % (P0.deg : ℤ)
    set A : HDiv ka K := D + Finsupp.single P0 (-q) with hAdef
    have hA : HDiv.deg A = HDiv.deg D + (-q) * P0.deg := by
      rw [hAdef, divisor_deg_add₁₅, divisor_deg_single₈]
    have hAlo : (g : ℤ) ≤ HDiv.deg A := by rw [hA]; linarith
    have hAhi : HDiv.deg A ≤ g + P0.deg := by rw [hA]; linarith
    have hl := (hg.1 A).2
    have hne : LSp A ≠ ⊥ := by
      intro h; rw [h, finrank_bot] at hl; push_cast at hl; omega
    obtain ⟨f, hfA, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨Df, hDf⟩ := PadicSections.H.exists_divisor_of_ne_zero ka K hF f hf0
    have hE0 : 0 ≤ A + Df := by
      rw [Finsupp.le_def]; intro V
      exact DivisorDegreeElementary.add_effective_of_inRiemannRoch (DivisorDegreeElementary.inRiemannRoch_of_mem hfA) hDf (exists_isUnif_of_isFunField₃ hF) V
    have hdeg := deg_nonpos_of_isDivOf hF hf0 hDf
    refine ⟨⟨A + Df, hE0, ?_⟩, ?_⟩
    · rw [divisor_deg_add₁₅]; push_cast; linarith
    · show (QuotientAddGroup.mk (A + Df) : HDiv ka K ⧸ _) = QuotientAddGroup.mk D
      rw [QuotientAddGroup.eq]
      have e : -(A + Df) + D = -Df + -(Finsupp.single P0 (-q)) := by rw [hAdef]; abel
      rw [e]
      refine add_mem (AddSubgroup.mem_sup_left (neg_mem (show Df ∈ Prin ka K from ⟨f, hf0, hDf⟩)))
        (AddSubgroup.mem_sup_right (neg_mem ?_))
      intro V hV
      rw [Finsupp.single_apply, if_neg]
      rintro rfl; exact hV hP0
  exact Finite.of_surjective _ hsurj

end G
end PadicSections
