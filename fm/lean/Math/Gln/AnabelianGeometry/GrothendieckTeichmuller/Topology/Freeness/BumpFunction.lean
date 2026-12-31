import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Part04

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

private lemma exists_pos_le_norm_sub_of_injective (n : ℕ) (t : Fin n → ℂ) (ht : Function.Injective t) :
    ∃ d > (0 : ℝ), ∀ i j, i ≠ j → d ≤ ‖t i - t j‖ := by
  classical
  let f : Fin n × Fin n → ℝ := fun p => if p.1 = p.2 then 1 else ‖t p.1 - t p.2‖
  let s : Finset ℝ := insert 1 (Finset.univ.image f)
  have hs : s.Nonempty := Finset.insert_nonempty _ _
  have hpos : ∀ x ∈ s, 0 < x := by
    intro x hx
    rcases Finset.mem_insert.1 hx with h | h
    · rw [h]; exact one_pos
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 h
      by_cases hp : p.1 = p.2
      · simp only [f, if_pos hp]; exact one_pos
      · simp only [f, if_neg hp]
        exact norm_pos_iff.2 (sub_ne_zero.2 (fun h' => hp (ht h')))
  refine ⟨s.min' hs, hpos _ (Finset.min'_mem _ _), fun i j hij => ?_⟩
  have hm : f (i, j) ∈ s := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have := Finset.min'_le s _ hm
  simpa only [f, if_neg hij] using this

theorem bumpFunctionStatement_holds : bumpFunctionStatement := by
  intro hB n t ht ε hε
  obtain ⟨d, hd, hsep⟩ := exists_pos_le_norm_sub_of_injective n t ht
  set δ : ℝ := min ε (d / 2) with hδdef
  have hδ : 0 < δ := lt_min hε (by linarith)
  have hδε : δ ≤ ε := min_le_left _ _
  have hδd : δ ≤ d / 2 := min_le_right _ _
  refine ⟨δ / 8, by positivity, fun t' ht' => ?_⟩
  have hA : T.SeparatedContinuousMotion δ (fun (_ : Unit) (j : Fin n) => t j) := by
    refine ⟨hδ, fun _ j l hjl => le_trans (by linarith) (hsep j l hjl), fun z e he => ?_⟩
    exact Filter.Eventually.of_forall (fun _ j => by simpa using he)
  have hB' : T.SeparatedContinuousMotion δ (fun (_ : Unit) (j : Fin n) => t' j) := by
    refine ⟨hδ, fun _ j l hjl => ?_, fun z e he => ?_⟩
    · have h1 := hsep j l hjl
      have h2 := ht' j
      have h3 := ht' l
      have key : ‖t j - t l‖ ≤ ‖t' j - t' l‖ + ‖t' j - t j‖ + ‖t' l - t l‖ := by
        calc ‖t j - t l‖ = ‖(t' j - t' l) - (t' j - t j) + (t' l - t l)‖ := by ring_nf
          _ ≤ ‖(t' j - t' l) - (t' j - t j)‖ + ‖t' l - t l‖ := norm_add_le _ _
          _ ≤ ‖t' j - t' l‖ + ‖t' j - t j‖ + ‖t' l - t l‖ := by
              gcongr; exact norm_sub_le _ _
      linarith
    · exact Filter.Eventually.of_forall (fun _ j => by simpa using he)
  obtain ⟨Φ, -, hmap, hfix⟩ := hB Unit (Fin n) δ _ _ hA hB' (fun _ j => (ht' j).le)
  refine ⟨Φ (), fun i => hmap () i, fun z hz => hfix () z (fun j _ => ?_)⟩
  have := hz j
  linarith

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
