import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.LPolynomialDivisibility.ExceptionalSet

noncomputable section

namespace PadicSections
namespace G
namespace SUnitExceptionalSet

open KummerReductionSourceData HE Polynomial

variable {F : Type} [Field F]

instance isAlgebraic_over_kz (p : ℕ) : Algebra.IsAlgebraic (kz (F := F) p) (Cl (RatFunc F)) :=
  Algebra.IsAlgebraic.tower_top (K := RatFunc F) _

instance normal_over_kz (p : ℕ) : Normal (kz (F := F) p) (Cl (RatFunc F)) := by
  rw [normal_iff]
  intro x
  exact ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩

theorem kummerIndependence_move (p N : ℕ) (hN : (N : Cl (RatFunc F)) ≠ 0) (Y : Cl (RatFunc F))
    (a : kz (F := F) p) (ha0 : a ≠ 0) (hYa : Y ^ N = a) (hY : Y ∉ kz (F := F) p) :
    ∃ σ : Cl (RatFunc F) ≃ₐ[kz (F := F) p] Cl (RatFunc F), σ Y ≠ Y := by
  have hint : IsIntegral (kz (F := F) p) Y := Algebra.IsIntegral.isIntegral Y
  have hdvd : minpoly (kz (F := F) p) Y ∣ X ^ N - C a :=
    minpoly.dvd _ Y (by simp [hYa])
  have hNK : (N : kz (F := F) p) ≠ 0 := fun h => hN (by
    have := congrArg (algebraMap (kz (F := F) p) (Cl (RatFunc F))) h
    simpa using this)
  have hsep : (minpoly (kz (F := F) p) Y).Separable :=
    (separable_X_pow_sub_C a hNK ha0).of_dvd hdvd
  have hdeg : 2 ≤ (minpoly (kz (F := F) p) Y).natDegree := by
    have h1 : (minpoly (kz (F := F) p) Y).natDegree ≠ 1 := fun h => hY (by
      obtain ⟨x, hx⟩ := minpoly.natDegree_eq_one_iff.1 h
      rw [← hx]
      exact x.2)
    have h0 : 0 < (minpoly (kz (F := F) p) Y).natDegree := minpoly.natDegree_pos hint
    omega
  have hcard := card_rootSet_eq_natDegree (K := Cl (RatFunc F)) hsep (IsAlgClosed.splits _)
  have hmem : Y ∈ (minpoly (kz (F := F) p) Y).rootSet (Cl (RatFunc F)) :=
    mem_rootSet.2 ⟨minpoly.ne_zero hint, minpoly.aeval _ Y⟩
  have hlt : 1 < Fintype.card ((minpoly (kz (F := F) p) Y).rootSet (Cl (RatFunc F))) := by omega
  obtain ⟨⟨Y', hY'⟩, hne⟩ := Fintype.exists_ne_of_one_lt_card (by convert hlt) (⟨Y, hmem⟩ :
    (minpoly (kz (F := F) p) Y).rootSet (Cl (RatFunc F)))
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' hint.isAlgebraic (mem_rootSet.1 hY').2
  refine ⟨σ, ?_⟩
  rw [hσ]
  exact fun h => hne (Subtype.ext h)

theorem kummerIndependence_stab (p : ℕ) (c : F) (σ : Cl (RatFunc F) ≃ₐ[kz (F := F) p] Cl (RatFunc F))
    {x : Cl (RatFunc F)} (hx : x ∈ MaximalSolvablePrimeToPExtension₂ p c) : σ x ∈ MaximalSolvablePrimeToPExtension₂ p c := by
  let τ : Cl (RatFunc F) ≃ₐ[RatFunc F] Cl (RatFunc F) := σ.restrictScalars (RatFunc F)
  have hle : MaximalSolvablePrimeToPExtension₂ p c ≤ (MaximalSolvablePrimeToPExtension₂ p c).map (τ.symm : Cl (RatFunc F) →ₐ[RatFunc F] Cl (RatFunc F)) := by
    unfold MaximalSolvablePrimeToPExtension₂
    refine iSup_le fun E => ?_
    intro y hy
    haveI : Normal (kz (F := F) p) E.1 := E.2.2.1.to_normal
    have hσy : σ y ∈ E.1 := by
      rw [← AlgHom.fieldRange_of_normal (E := E.1) ((σ : Cl (RatFunc F) →ₐ[kz (F := F) p]
        Cl (RatFunc F)).comp E.1.val)]
      exact ⟨⟨y, hy⟩, rfl⟩
    refine (IntermediateField.mem_map _).2 ⟨σ y, ?_, ?_⟩
    · exact (le_iSup (fun E' : {E : IntermediateField (kz (F := F) p) (Cl (RatFunc F)) // _} =>
        E'.1.restrictScalars (RatFunc F)) E) hσy
    · show σ.symm (σ y) = y
      exact σ.symm_apply_apply y
  obtain ⟨y, hy, hyx⟩ := (IntermediateField.mem_map _).1 (hle hx)
  have : σ x = y := by
    rw [← hyx]
    exact σ.apply_symm_apply y
  rw [this]
  exact hy

end SUnitExceptionalSet
end G
end PadicSections
