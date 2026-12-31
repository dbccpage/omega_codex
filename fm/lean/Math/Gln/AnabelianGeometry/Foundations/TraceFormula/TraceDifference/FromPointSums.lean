import Gln.AnabelianGeometry.Foundations.TraceFormula.TraceDifference.WordProduct

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

theorem traceSum_eq_add_pointCharacters {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (X : Src K) (om : TeichmullerMapData X.k p)
    (S1 S2 : Set (ValuationSubring K)) (Md Mu : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X))
    (h1 : TraceFormulaOnWittModel X om S1 Md) (h2 : TraceFormulaOnWittModel X om S2 Mu)
    (hnorm : ∀ (κ : ℕ) (x : WittRingOfSource X om), ‖(x : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p) ^ κ‖ →
      (p : WittRingOfSource X om) ^ κ ∣ x)
    (PP : Type) [Fintype PP] (la : PP → LetterTuple X → (WittRingOfSource X om)ˣ) (hla : ∀ P d, la P d ^ (qq X - 1) = 1)
    (hsplit : ∀ u : List (LetterTuple X), 1 ≤ u.length →
      sm X.k om S1 (qq X ^ u.length) 1 (hx X (xu X u)) =
        sm X.k om S2 (qq X ^ u.length) 1 (hx X (xu X u)) +
          (((∑ P, ((wordCharacterProduct la P u : (WittRingOfSource X om)ˣ) : WittRingOfSource X om)) : WittRingOfSource X om) : PadicAlgCl p)) :
    TrDiff (qq X) Md Mu := by
  refine ⟨PP, inferInstance, la, hla, ?_⟩
  intro κ u hu hh1 hh2
  have hn : 1 ≤ u.length := le_trans (le_max_right _ _) hu
  have hk : κ ≤ u.length := le_trans (le_max_left _ _) hu
  have e1 : ∀ x ∈ Md.L κ, (Md.ModelWordOperator κ u ^ 1) x ∈ Md.L κ := by simpa using hh1
  have e2 : ∀ x ∈ Mu.L κ, (Mu.ModelWordOperator κ u ^ 1) x ∈ Mu.L κ := by simpa using hh2
  obtain ⟨t1, ht1, hn1⟩ := h1 κ u hk 1 le_rfl e1
  obtain ⟨t2, ht2, hn2⟩ := h2 κ u hk 1 le_rfl e2
  have r1 : (Md.ModelWordOperator κ u ^ 1).restrict e1 = (Md.ModelWordOperator κ u).restrict hh1 := by
    ext x; simp [LinearMap.restrict_apply]
  have r2 : (Mu.ModelWordOperator κ u ^ 1).restrict e2 = (Mu.ModelWordOperator κ u).restrict hh2 := by
    ext x; simp [LinearMap.restrict_apply]
  rw [r1] at ht1
  rw [r2] at ht2
  rw [ht1, ht2, ← map_sum, ← map_sub, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  apply hnorm
  have hs := hsplit u hn
  set σ : WittRingOfSource X om := ∑ P, ((wordCharacterProduct la P u : (WittRingOfSource X om)ˣ) : WittRingOfSource X om) with hσ
  have eq : (((t1 - (t2 - σ) : WittRingOfSource X om)) : PadicAlgCl p) =
      ((t1 : PadicAlgCl p) + sm X.k om S1 (qq X ^ u.length) 1 (hx X (xu X u))) -
        ((t2 : PadicAlgCl p) + sm X.k om S2 (qq X ^ u.length) 1 (hx X (xu X u))) := by
    rw [hs]; push_cast; ring
  rw [eq, sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hn1 (by rwa [norm_neg]))

end Hzk
end G
end PadicSections
