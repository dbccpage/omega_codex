import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.HarmonicAnalysis.AdelicFourier.Part01
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2

theorem adelicFourier_mean_variant_holds : F1b := by
  intro ka K Om _ _ _ _ gen K0 om ψ k h0 I _ I' _ f ⟨D, hf⟩
  have ex := exists_isRep_of_isGlobalCharacterFrame h0
  obtain ⟨_, _, _, _, hW, _⟩ := h0
  change HasDivisorLevel D f at hf
  obtain ⟨R, hR⟩ := ex D
  have hl : ∀ u y a (u' : PlaceIndexedVector ka K I'), AdV u → InV D a → AdV u' → f (Sum.elim (u + cV y + a) u') = f (Sum.elim u u') := by
    intro u y a u' hu ha hu'
    rw [← hf (Sum.elim u u') (Sum.elim y 0) (Sum.elim a 0) (by rintro (i | i); exacts [hu i, hu' i])
      (by rintro (i | i); exacts [ha i, Submodule.zero_mem _])]
    congr 1
    funext i V
    rcases i with i | i <;> simp [cV]
  have hb : ∀ u y a, AdV u → InV D a → HasDivisorLevel D fun u' : PlaceIndexedVector ka K I' => f (Sum.elim (u + cV y + a) u') := by
    intro u y a hu ha u' y' a' hu' ha'
    show f _ = f _
    rw [hl u y a u' hu ha hu', ← hf (Sum.elim u u') (Sum.elim y y') (Sum.elim a a') (by rintro (i | i); exacts [hu i, hu' i])
      (by rintro (i | i); exacts [ha i, ha' i])]
    congr 1
    funext i V
    rcases i with i | i <;> simp [cV]
  have hr : ∀ u, AdV u → HasDivisorLevel D fun u' : PlaceIndexedVector ka K I' => f (Sum.elim u u') := by
    intro u hu
    have h := hb u 0 0 hu fun _ => Submodule.zero_mem _
    rwa [show u + cV 0 + 0 = u by funext i V; simp [cV]] at h
  have hg : HasDivisorLevel D fun u : PlaceIndexedVector ka K I => av fun u' : PlaceIndexedVector ka K I' => f (Sum.elim u u') := by
    intro u y a hu ha
    show av _ = av _
    rw [average_eq_mean_representatives ex (hb u y a hu ha) hR, average_eq_mean_representatives ex (hr u hu) hR]
    congr 1
    exact Finset.sum_congr rfl fun v _ => hl u y a _ hu ha fun i => hR.1 _ (v i).2
  refine ⟨⟨D, hg⟩, ?_⟩
  rw [average_eq_mean_representatives ex hf hR, average_eq_mean_representatives ex hg hR,
    Finset.sum_congr rfl fun (v : I → R) _ => average_eq_mean_representatives ex (hr (fun i => (v i).1) fun i => hR.1 _ (v i).2) hR,
    ← Finset.sum_div, div_div, ← pow_add, Fintype.card_sum, add_comm (Fintype.card I), ← Fintype.sum_prod_type']
  congr 1
  refine Finset.sum_equiv (Equiv.sumArrowEquivProdArrow I I' R) (fun _ => by simp) fun w _ => ?_
  congr 1
  funext i
  rcases i with i | i <;> rfl
end PadicSections.G.FunctionFieldLanglands.B2
