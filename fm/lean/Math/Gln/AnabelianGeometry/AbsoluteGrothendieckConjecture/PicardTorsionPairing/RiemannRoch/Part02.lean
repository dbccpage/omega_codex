import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.RiemannRoch.Part01

namespace AbsoluteGrothendieck.PicTorsionPairing
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg LL dm Dv IsRiemannGenus)
open AbsoluteGrothendieck.ClassGroupPTorsion.C
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem rc_caseA (D : Dv k F) (P : Place k F)
    (h : dm k (LL (D + Finsupp.single P 1)) = dm k (LL D) + 1) :
    rc_W (D + Finsupp.single P 1) = rc_W D := by
  classical
  have hle := rc_le_step D P
  have hlt : RiemannRochSubmodule₅ D < RiemannRochSubmodule₅ (D + Finsupp.single P 1) := by
    refine lt_of_le_of_ne (riemannRochSpace_mono₁₂ hle) fun he => ?_
    have : dm k (LL D) = dm k (LL (D + Finsupp.single P 1)) := by rw [riemannRochDim_eq_finrank, riemannRochDim_eq_finrank, he]
    omega
  obtain ⟨f, hf', hf⟩ := SetLike.exists_of_lt hlt
  have hfL : f ∈ LL (D + Finsupp.single P 1) := (mem_riemannRochSpace _ f).mp hf'
  rw [mem_riemannRochSpace] at hf
  push Not at hf
  obtain ⟨hf0, V0, hV0⟩ := hf
  have hf'' : ∀ V : Place k F, -(D + Finsupp.single P 1 : Dv k F) V ≤ ord V f := hfL.resolve_left hf0
  have hV0P : V0 = P := by
    by_contra hne
    have := hf'' V0
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne, add_zero] at this
    omega
  rw [hV0P] at hV0
  have hfP : ord P f = -D P - 1 := by
    have := hf'' P
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at this
    omega
  refine le_antisymm ?_ (rc_W_mono hle)
  intro α hα
  obtain ⟨a, ha, z, ⟨g, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hα
  obtain ⟨c, hc⟩ := rc_split D P ha ((rc_i_mem f _).mpr hfL) hf0 hfP
  have e : a + rc_i k g = (a - c • rc_i k f) + rc_i k (c • f + g) := by
    rw [map_add, map_smul]; abel
  rw [e]
  exact Submodule.add_mem_sup hc (LinearMap.mem_range_self _ _)

theorem rc_caseB (D : Dv k F) (P : Place k F) (h : dm k (LL (D + Finsupp.single P 1)) = dm k (LL D)) :
    ∃ β : functionFieldAdeles k F, rc_W (D + Finsupp.single P 1) = rc_W D ⊔ k ∙ β ∧ β ∉ rc_W D := by
  classical
  have hle := rc_le_step D P
  have hLS : RiemannRochSubmodule₅ (D + Finsupp.single P 1) = RiemannRochSubmodule₅ D := by
    have := finiteDimensional_riemannRochSpace₂ (D + Finsupp.single P 1)
    exact (Submodule.eq_of_le_of_finrank_eq (riemannRochSpace_mono₁₂ hle) (by rw [← riemannRochDim_eq_finrank, ← riemannRochDim_eq_finrank, h])).symm
  obtain ⟨g, hg0, hg⟩ := exists_ord_eq P (-D P - 1)
  let β : functionFieldAdeles k F := ⟨(Pi.single P g : Place k F → F), by
    show {V : Place k F | (Pi.single P g : Place k F → F) V ∉ V.1}.Finite
    exact (Set.finite_singleton P).subset fun V hV => by
      by_contra hne
      apply hV
      rw [Pi.single_eq_of_ne hne]
      exact zero_mem _⟩
  have hβP : β.1 P = g := by
    show (Pi.single P g : Place k F → F) P = g; exact Pi.single_eq_same _ _
  have hβV : ∀ V, V ≠ P → β.1 V = 0 := fun V hV => by
    show (Pi.single P g : Place k F → F) V = 0; exact Pi.single_eq_of_ne hV _
  have hβA : β ∈ rc_A (D + Finsupp.single P 1) := by
    refine (rc_mem_A _ _).mpr fun V => ?_
    by_cases hV : V = P
    · subst hV
      right
      rw [hβP, hg, Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    · exact Or.inl (hβV V hV)
  have hβn : β ∉ rc_A D := by
    intro hm
    rcases (rc_mem_A D β).mp hm P with h1 | h1
    · exact hg0 (hβP ▸ h1)
    · rw [hβP, hg] at h1; omega
  have hβW : β ∉ rc_W D := by
    intro hm
    obtain ⟨a, ha, z, ⟨f, rfl⟩, he⟩ := Submodule.mem_sup.mp hm
    have hf : rc_i k f ∈ rc_A (D + Finsupp.single P 1) := by
      have : rc_i k f = β - a := by rw [← he]; abel
      rw [this]
      exact sub_mem hβA (rc_A_mono hle ha)
    have hfS : f ∈ RiemannRochSubmodule₅ D := hLS ▸ Submodule.subset_span ((rc_i_mem f _).mp hf)
    have hfD : rc_i k f ∈ rc_A D := (rc_i_mem f D).mpr ((mem_riemannRochSpace D f).mp hfS)
    exact hβn (he ▸ add_mem ha hfD)
  refine ⟨β, le_antisymm ?_ ?_, hβW⟩
  · intro α hα
    obtain ⟨a, ha, z, ⟨f, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hα
    obtain ⟨c, hc⟩ := rc_split D P ha hβA (by rw [hβP]; exact hg0) (by rw [hβP]; exact hg)
    have e : a + rc_i k f = ((a - c • β) + rc_i k f) + c • β := by abel
    rw [e]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.add_mem_sup hc (LinearMap.mem_range_self _ _)))
      (Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self β)))
  · exact sup_le (rc_W_mono hle) ((Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.mem_sup_left hβA))

theorem rc_step (D : Dv k F) (P : Place k F)
    (hf : FiniteDimensional k (functionFieldAdeles k F ⧸ rc_W (D + Finsupp.single P 1))) :
    FiniteDimensional k (functionFieldAdeles k F ⧸ rc_W D) ∧ (Module.finrank k (functionFieldAdeles k F ⧸ rc_W D) : ℤ) =
      Module.finrank k (functionFieldAdeles k F ⧸ rc_W (D + Finsupp.single P 1)) + 1 -
        ((dm k (LL (D + Finsupp.single P 1)) : ℤ) - dm k (LL D)) := by
  have h1 := riemannRochDim_add_single_le D P
  have h2 := riemannRochDim_mono (rc_le_step D P)
  rcases Nat.lt_or_ge (dm k (LL (D + Finsupp.single P 1))) (dm k (LL D) + 1) with hlt | hge
  · have he : dm k (LL (D + Finsupp.single P 1)) = dm k (LL D) := by omega
    obtain ⟨β, hW, hβ⟩ := rc_caseB D P he
    obtain ⟨h3, h4⟩ := rc_codim1 _ _ β hW hβ hf
    refine ⟨h3, ?_⟩
    rw [h4, he]; push_cast; ring
  · have he : dm k (LL (D + Finsupp.single P 1)) = dm k (LL D) + 1 := by omega
    have hW := rc_caseA D P he
    rw [hW] at hf ⊢
    refine ⟨hf, ?_⟩
    rw [he]; push_cast; ring

end
end AbsoluteGrothendieck.PicTorsionPairing
