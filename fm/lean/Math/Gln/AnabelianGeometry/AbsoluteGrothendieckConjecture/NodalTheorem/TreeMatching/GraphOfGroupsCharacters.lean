import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.TreeMatching.MatchingSystems

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem.TreeMatching
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k n : ℕ} {P : Type} [CommGroup P]

omit [TopologicalSpace F] [IsTopologicalGroup F] in
theorem prod_character_cusps_eq_one (χ : F →* P) {g m : ℕ} {α β : Fin g → F} {z : Fin m → F} (h : rel α β z = 1) :
    ∏ j : Fin m, χ (z j) = 1 := by
  have h1 := congrArg χ h
  unfold rel at h1
  rw [map_mul, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn, List.prod_ofFn, List.prod_ofFn,
    map_one, Finset.prod_eq_one, one_mul] at h1
  · exact h1
  · intro i _
    simp only [Function.comp_apply, map_mul, map_inv]
    rw [mul_comm (χ (α i)), mul_inv_cancel_right, mul_inv_cancel]

theorem prod_character_eq_one_of_mem_procyclic (χ : F →* P) (hχ : IsLocallyConstant χ) {m : ℕ} {y z : Fin m → F} (h : y ∈ Cyc z)
    (hz : ∏ j : Fin m, χ (z j) = 1) : ∏ j : Fin m, χ (y j) = 1 := by
  have h1 : ∀ w : Fin m → F, (∏ j : Fin m, χ.comp (Pi.evalMonoidHom (fun _ : Fin m => F) j)) w =
      ∏ j : Fin m, χ (w j) := fun w => MonoidHom.finsetProd_apply _ _ _
  rw [← h1] at hz ⊢
  refine map_eq_one_of_mem_procyclic _ ?_ hz h
  rw [funext h1]
  let _ : TopologicalSpace P := ⊥
  have : DiscreteTopology P := ⟨rfl⟩
  exact (IsLocallyConstant.iff_continuous _).2
    (continuous_finsetProd _ fun j _ => hχ.continuous.comp (continuous_apply j))

variable {G : CuspidalGraphOfGroups F k n} {x : Fin n → F}
theorem matching_at_vertex_of_wk (hW : HasCompatibleGeneratingSystems G x) (v : Fin (G.r + 1)) : isUnitPowerOfCuspsAt G v G.y := ⟨yG G v, (hW.1 v).2.2.2, fun _ => rfl⟩

theorem prod_character_flags_eq_one (hW : HasCompatibleGeneratingSystems G x) (χ : F →* P) (hχ : IsLocallyConstant χ) : ∏ b : GraphFlag k n, χ (G.y b) = 1 := by
  rw [← Fintype.prod_fiberwise G.vx]
  refine Finset.prod_eq_one fun v _ => ?_
  rw [← Equiv.prod_comp (G.ev v)]
  obtain ⟨-, -, h1, h2⟩ := hW.1 v
  exact prod_character_eq_one_of_mem_procyclic (χ.comp (G.D v).subtype) (hχ.comp_continuous continuous_subtype_val) (y := yG G v)
    (h2 ▸ self_mem_procyclic₂ _) (prod_character_cusps_eq_one _ h1.1)

def characterFlagDefect (G : CuspidalGraphOfGroups F k n) (x : Fin n → F) (χ : F →* P) : Fin k ⊕ Fin n → P
  | Sum.inl e => χ (G.y (Sum.inl (e, false))) * χ (G.y (Sum.inl (e, true)))
  | Sum.inr j => χ (G.y (Sum.inr j)) * (χ (x j))⁻¹

theorem df_prod (hW : HasCompatibleGeneratingSystems G x) (χ : F →* P) (hχ : IsLocallyConstant χ) (hx : ∏ j : Fin n, χ (x j) = 1) :
    ∏ i : Fin k ⊕ Fin n, characterFlagDefect G x χ i = 1 := by
  have h := prod_character_flags_eq_one hW χ hχ
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type] at h
  rw [Fintype.prod_sum_type]
  simp only [characterFlagDefect, Finset.prod_mul_distrib, Finset.prod_inv_distrib, hx, inv_one, mul_one]
  simp only [Fintype.prod_bool, Finset.prod_mul_distrib] at h
  rw [mul_comm (∏ e : Fin k, χ (G.y (Sum.inl (e, false))))]
  exact h

def flagOfEdgeOrLeg : Fin k ⊕ Fin n → GraphFlag k n
  | Sum.inl e => Sum.inl (e, false)
  | Sum.inr j => Sum.inr j

theorem edgeOrLegToFlag_injective : Function.Injective (flagOfEdgeOrLeg : Fin k ⊕ Fin n → GraphFlag k n) := by
  rintro (a | a) (b | b) h <;> cases h <;> rfl

theorem characterFlagDefect_eq_one_of_cusp (hW : HasCompatibleGeneratingSystems G x) (χ : F →* P) (hχ : IsLocallyConstant χ) (i : Fin k ⊕ Fin n)
    (h : χ (zb G (flagOfEdgeOrLeg i)) = 1) : characterFlagDefect G x χ i = 1 := by
  have h1 : χ (G.y (flagOfEdgeOrLeg i)) = 1 := map_eq_one_of_mem_procyclic χ hχ h (good_cyc (matching_at_vertex_of_wk hW) _ ▸ self_mem_procyclic₂ _)
  rcases i with e | j
  · have h2 : χ (G.y (Sum.inl (e, false))) = 1 := h1
    have h3 : χ (G.y (Sum.inl (e, true))) = 1 :=
      map_eq_one_of_mem_procyclic χ hχ (a := G.t e * G.y (Sum.inl (e, false)) * (G.t e)⁻¹) (by simp [h2]) (hW.2.1 e ▸ self_mem_procyclic₂ _)
    simp only [characterFlagDefect, h2, h3, mul_one]
  · have h2 : χ (G.y (Sum.inr j)) = 1 := h1
    obtain ⟨s, hs⟩ := hW.2.2 j
    have h3 : χ (s * x j * s⁻¹) = 1 := map_eq_one_of_mem_procyclic χ hχ h2 (hs ▸ self_mem_procyclic₂ _)
    rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm] at h3
    simp only [characterFlagDefect, h2, h3, mul_one, inv_one]

theorem characterFlagDefect_eq_one_of_other_freeFlags {j0 : Fin n} {b0 : Fin (G.r + 1) → GraphFlag k n} (hW : HasCompatibleGeneratingSystems G x) (χ : F →* P) (hχ : IsLocallyConstant χ)
    (hx : ∏ j : Fin n, χ (x j) = 1) (hT : ∀ e : Fin k, IsTreeEdge G b0 e → EdgeRelation G e) (h0 : IsConj (G.y (Sum.inr j0)) (x j0))
    (i : Fin k ⊕ Fin n) (h : ∀ b : GraphFlag k n, Free G j0 b0 b → b ≠ flagOfEdgeOrLeg i → χ (zb G b) = 1) : characterFlagDefect G x χ i = 1 := by
  rw [← df_prod hW χ hχ hx]
  refine (Finset.prod_eq_single i (fun i' _ hi => ?_) fun h => absurd (Finset.mem_univ _) h).symm
  by_cases hF : Free G j0 b0 (flagOfEdgeOrLeg i')
  · exact characterFlagDefect_eq_one_of_cusp hW χ hχ i' (h _ hF fun h => hi (edgeOrLegToFlag_injective h))
  · rcases i' with e | j
    · have h1 : IsTreeEdge G b0 e := by
        by_contra h1
        exact hF (Or.inr ⟨e, h1, rfl⟩)
      have h2 := congrArg χ (hT e h1)
      rw [map_mul, map_mul, map_mul, map_inv, mul_inv_cancel_comm, map_one] at h2
      exact h2
    · have h1 : j = j0 := by
        by_contra h1
        exact hF (Or.inl ⟨j, h1, rfl⟩)
      subst h1
      have h2 := isConj_iff_eq.1 (χ.map_isConj h0)
      simp only [characterFlagDefect, h2, mul_inv_cancel]
end

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem.TreeMatching
