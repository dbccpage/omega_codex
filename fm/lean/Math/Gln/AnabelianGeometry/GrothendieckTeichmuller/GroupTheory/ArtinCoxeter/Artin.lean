import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.GroupTheory.BraidRelations.Kernel

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
open PadicSections.GrothendieckTeichmullerTheory.K

private theorem exists_loop_Turn_univ (tc : T.ClusterTurnsExistAndConjugate) (n : ℕ) :
    ∃ γ : Path (e0 (n + 1)) (e0 (n + 1)), Turn Set.univ γ := by
  have h1 : ∀ i ∈ (Set.univ : Set (Fin (n + 1))), ‖(e0 (n + 1)).1 i - 0‖ < ((n : ℝ) + 1) := by
    intro i _
    simp only [e0, sub_zero, Complex.norm_natCast]
    exact_mod_cast i.2
  have h2 : ∀ i ∉ (Set.univ : Set (Fin (n + 1))), ((n : ℝ) + 1) < ‖(e0 (n + 1)).1 i - 0‖ :=
    fun i hi => (hi (Set.mem_univ i)).elim
  obtain ⟨γ, hγ⟩ := (tc (Fin (n + 1)) Set.univ).1 (e0 (n + 1)) 0 ((n : ℝ) + 1) h1 h2
  exact ⟨γ, 0, (n : ℝ) + 1, h1, h2, hγ⟩

theorem artinOf_holds : ArtinOf := by
  intro w1 cnn mkk tc a1 a2
  obtain ⟨hbij, hrel, hall, hfgt⟩ := a1
  obtain ⟨htw, htri⟩ := a2
  refine ⟨fun n => (cnn (Fin n)).1, hbij, hrel, hall, hfgt, htw, ?_, ?_, ?_⟩
  · intro b γ δ h e
    refine ⟨1, ?_, ?_⟩
    · rw [(htri b γ δ h e).1]; simp
    · rw [(htri b γ δ h e).2]; simp
  · intro n h hh
    obtain ⟨g, hg, rfl⟩ :=
      (mkk (Fin n) (e0 n) (e0 n) (Path.refl _) (Path.refl _)).2.1 (mem_Pi.1 hh)
    exact ⟨g, mem_Pi.2 hg, rfl⟩
  · intro n g hg
    obtain ⟨γ, hγ⟩ := exists_loop_Turn_univ tc n
    have hk := ((mkk (Fin (n + 1)) (e0 (n + 1)) (e0 (n + 1)) γ γ).2.2 hγ).2.1
    have hom : bh n (cls γ) = om (sb n) (n + 1) := by
      obtain ⟨c, hc⟩ := isConj_iff.1 (htw n Set.univ _ γ hγ)
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hc
      rw [← hc, (commute_om_sb w1 n c).eq, mul_inv_cancel_right]
    have hg' := mem_Pi.1 hg
    constructor
    · intro h1
      have hm : g ∈ {g ∈ P (e0 (n + 1)) (e0 (n + 1)) | profinitePathMap mk g = 1} := ⟨hg', h1⟩
      rw [hk] at hm
      obtain ⟨m, rfl⟩ := hm
      exact ⟨m, by rw [map_profinitePow, hom]⟩
    · rintro ⟨m, hm⟩
      have hm' : zp (cls γ) m ∈ {g ∈ P (e0 (n + 1)) (e0 (n + 1)) | profinitePathMap mk g = 1} := by
        rw [hk]; exact ⟨m, rfl⟩
      have heq : zp (cls γ) m = g :=
        (hbij n).injOn (mem_Pi.2 hm'.1) hg (by rw [map_profinitePow, hom, hm])
      rw [← heq]
      exact hm'.2

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
