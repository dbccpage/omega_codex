import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.QuotientHomomorphisms

noncomputable section

open Classical

namespace PadicSections.G.ProductGeneratingPoints

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem prod_gc {p h h' : ℕ} {T T' : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (hT' : T'.IsThetaVariety p k h')
    {r r' : ℕ} (E : Fin r → IntermediateField k Ω) (E' : Fin r' → IntermediateField k Ω)
    (z : Fin r → T.M) (z' : Fin r' → T'.M) (hG : PointsGenerateAfterReduction k T E z) (hG' : PointsGenerateAfterReduction k T' E' z') :
    PointsGenerateAfterReduction k (T.prod T') (Fin.append E E')
      (Fin.append (fun j => ((z j, 0) : T.M × T'.M)) (fun j => ((0, z' j) : T.M × T'.M))) := by
  have f0 : T.fl 0 = ⊥ := hT.o5c 0 T.Λ.zero_mem
  have f0' : T'.fl 0 = ⊥ := hT'.o5c 0 T'.Λ.zero_mem
  set w : Fin (r + r') → (T.prod T').M := Fin.append (α := (T.prod T').M)
    (fun j => ((z j, 0) : T.M × T'.M)) (fun j => ((0, z' j) : T.M × T'.M)) with hw
  have hwl : ∀ j, w (Fin.castAdd r' j) = ((z j, 0) : T.M × T'.M) := fun j => Fin.append_left _ _ j
  have hwr : ∀ j, w (Fin.natAdd r j) = ((0, z' j) : T.M × T'.M) := fun j => Fin.append_right _ _ j
  refine ⟨fun i => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left E E' j, hwl j]
      obtain ⟨h1, h2, s, hs, hz⟩ := hG.1 j
      refine ⟨h1, ?_, s, hs, ?_⟩
      · show ((T.fl (z j) ⊔ T'.fl 0 : IntermediateField K Ω) : Set Ω) ⊆ E j
        rw [f0', sup_bot_eq]; exact h2
      · show (T.red s (z j), T'.red s 0) ∈ T.Λ.prod T'.Λ
        rw [map_zero]; exact AddSubgroup.mem_prod.2 ⟨hz, T'.Λ.zero_mem⟩
    · rw [Fin.append_right E E' j, hwr j]
      obtain ⟨h1, h2, s, hs, hz⟩ := hG'.1 j
      refine ⟨h1, ?_, s, hs, ?_⟩
      · show ((T.fl 0 ⊔ T'.fl (z' j) : IntermediateField K Ω) : Set Ω) ⊆ E' j
        rw [f0, bot_sup_eq]; exact h2
      · show (T.red s 0, T'.red s (z' j)) ∈ T.Λ.prod T'.Λ
        rw [map_zero]; exact AddSubgroup.mem_prod.2 ⟨T.Λ.zero_mem, hz⟩
  · set G := AddSubgroup.closure {x | ∃ (s : Sp Ω) (i : Fin (r + r')), s.IsSpecializationOver (k0 K k Ω) ∧
        x = (T.prod T').red s (w i)} ⊔ (T.prod T').Λ with hGdef
    have hl : ⊤ ≤ G.comap (AddMonoidHom.inl T.M T'.M) := by
      rw [← hG.2]
      refine sup_le ((AddSubgroup.closure_le _).2 ?_) ?_
      · rintro x ⟨s, j, hs, rfl⟩
        apply AddSubgroup.mem_sup_left
        apply AddSubgroup.subset_closure
        refine ⟨s, Fin.castAdd r' j, hs, ?_⟩
        rw [hwl j]
        show ((T.red s (z j), 0) : T.M × T'.M) = (T.red s (z j), T'.red s 0)
        rw [map_zero]
      · intro x hx
        apply AddSubgroup.mem_sup_right
        exact AddSubgroup.mem_prod.2 ⟨hx, T'.Λ.zero_mem⟩
    have hr : ⊤ ≤ G.comap (AddMonoidHom.inr T.M T'.M) := by
      rw [← hG'.2]
      refine sup_le ((AddSubgroup.closure_le _).2 ?_) ?_
      · rintro x ⟨s, j, hs, rfl⟩
        apply AddSubgroup.mem_sup_left
        apply AddSubgroup.subset_closure
        refine ⟨s, Fin.natAdd r j, hs, ?_⟩
        rw [hwr j]
        show ((0, T'.red s (z' j)) : T.M × T'.M) = (T.red s 0, T'.red s (z' j))
        rw [map_zero]
      · intro x hx
        apply AddSubgroup.mem_sup_right
        exact AddSubgroup.mem_prod.2 ⟨T.Λ.zero_mem, hx⟩
    rw [eq_top_iff]
    rintro ⟨X, X'⟩ -
    have e : ((X, X') : T.M × T'.M) = AddMonoidHom.inl T.M T'.M X + AddMonoidHom.inr T.M T'.M X' := by
      simp
    rw [e]
    exact G.add_mem (hl (AddSubgroup.mem_top X)) (hr (AddSubgroup.mem_top X'))

end PadicSections.G.ProductGeneratingPoints
