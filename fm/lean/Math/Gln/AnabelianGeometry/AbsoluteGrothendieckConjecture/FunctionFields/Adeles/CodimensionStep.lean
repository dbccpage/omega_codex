import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Adeles.DiagonalEmbedding

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem ad_caseA (D : Dv k F) (P : Place k F)
    (h : dm k (LL (D + Finsupp.single P 1)) = dm k (LL D) + 1) :
    ad_W (D + Finsupp.single P 1) = ad_W D := by
  classical
  have hle := ad_le_step D P
  have hlt : RiemannRochSubspace₄ D < RiemannRochSubspace₄ (D + Finsupp.single P 1) := by
    refine lt_of_le_of_ne (riemannRochSpace_mono₁₁ hle) fun he => ?_
    have : dm k (LL D) = dm k (LL (D + Finsupp.single P 1)) := by rw [dim_eq_finrank_riemannRochSpace, dim_eq_finrank_riemannRochSpace, he]
    omega
  obtain ⟨f, hf', hf⟩ := SetLike.exists_of_lt hlt
  have hfL : f ∈ LL (D + Finsupp.single P 1) := (mem_riemannRochSpace_iff₆ _ f).mp hf'
  rw [mem_riemannRochSpace_iff₆] at hf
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
  refine le_antisymm ?_ (ad_W_mono hle)
  intro α hα
  obtain ⟨a, ha, z, ⟨g, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hα
  obtain ⟨c, hc⟩ := ad_split D P ha ((ad_i_mem f _).mpr hfL) hf0 hfP
  have e : a + ad_i k g = (a - c • ad_i k f) + ad_i k (c • f + g) := by
    rw [map_add, map_smul]; abel
  rw [e]
  exact Submodule.add_mem_sup hc (LinearMap.mem_range_self _ _)

theorem ad_caseB (D : Dv k F) (P : Place k F) (h : dm k (LL (D + Finsupp.single P 1)) = dm k (LL D)) :
    ∃ β : AA k F, ad_W (D + Finsupp.single P 1) = ad_W D ⊔ k ∙ β ∧ β ∉ ad_W D := by
  classical
  have hle := ad_le_step D P
  have hLS : RiemannRochSubspace₄ (D + Finsupp.single P 1) = RiemannRochSubspace₄ D := by
    have := riemannRochSpace_finiteDimensional (D + Finsupp.single P 1)
    exact (Submodule.eq_of_le_of_finrank_eq (riemannRochSpace_mono₁₁ hle) (by rw [← dim_eq_finrank_riemannRochSpace, ← dim_eq_finrank_riemannRochSpace, h])).symm
  obtain ⟨g, hg0, hg⟩ := exists_ord_eq P (-D P - 1)
  let β : AA k F := ⟨(Pi.single P g : Place k F → F), by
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
  have hβA : β ∈ ad_A (D + Finsupp.single P 1) := by
    refine (ad_mem_A _ _).mpr fun V => ?_
    by_cases hV : V = P
    · subst hV
      right
      rw [hβP, hg, Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    · exact Or.inl (hβV V hV)
  have hβn : β ∉ ad_A D := by
    intro hm
    rcases (ad_mem_A D β).mp hm P with h1 | h1
    · exact hg0 (hβP ▸ h1)
    · rw [hβP, hg] at h1; omega
  have hβW : β ∉ ad_W D := by
    intro hm
    obtain ⟨a, ha, z, ⟨f, rfl⟩, he⟩ := Submodule.mem_sup.mp hm
    have hf : ad_i k f ∈ ad_A (D + Finsupp.single P 1) := by
      have : ad_i k f = β - a := by rw [← he]; abel
      rw [this]
      exact sub_mem hβA (ad_A_mono hle ha)
    have hfS : f ∈ RiemannRochSubspace₄ D := hLS ▸ Submodule.subset_span ((ad_i_mem f _).mp hf)
    have hfD : ad_i k f ∈ ad_A D := (ad_i_mem f D).mpr ((mem_riemannRochSpace_iff₆ D f).mp hfS)
    exact hβn (he ▸ add_mem ha hfD)
  refine ⟨β, le_antisymm ?_ ?_, hβW⟩
  · intro α hα
    obtain ⟨a, ha, z, ⟨f, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hα
    obtain ⟨c, hc⟩ := ad_split D P ha hβA (by rw [hβP]; exact hg0) (by rw [hβP]; exact hg)
    have e : a + ad_i k f = ((a - c • β) + ad_i k f) + c • β := by abel
    rw [e]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.add_mem_sup hc (LinearMap.mem_range_self _ _)))
      (Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self β)))
  · exact sup_le (ad_W_mono hle) ((Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.mem_sup_left hβA))

theorem ad_step (D : Dv k F) (P : Place k F)
    (hf : FiniteDimensional k (AA k F ⧸ ad_W (D + Finsupp.single P 1))) :
    FiniteDimensional k (AA k F ⧸ ad_W D) ∧ (Module.finrank k (AA k F ⧸ ad_W D) : ℤ) =
      Module.finrank k (AA k F ⧸ ad_W (D + Finsupp.single P 1)) + 1 -
        ((dm k (LL (D + Finsupp.single P 1)) : ℤ) - dm k (LL D)) := by
  have h1 := dim_riemannRoch_add_single_le D P
  have h2 := dim_riemannRoch_mono (ad_le_step D P)
  rcases Nat.lt_or_ge (dm k (LL (D + Finsupp.single P 1))) (dm k (LL D) + 1) with hlt | hge
  · have he : dm k (LL (D + Finsupp.single P 1)) = dm k (LL D) := by omega
    obtain ⟨β, hW, hβ⟩ := ad_caseB D P he
    obtain ⟨h3, h4⟩ := ad_codim1 _ _ β hW hβ hf
    refine ⟨h3, ?_⟩
    rw [h4, he]; push_cast; ring
  · have he : dm k (LL (D + Finsupp.single P 1)) = dm k (LL D) + 1 := by omega
    have hW := ad_caseA D P he
    rw [hW] at hf ⊢
    refine ⟨hf, ?_⟩
    rw [he]; push_cast; ring

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
