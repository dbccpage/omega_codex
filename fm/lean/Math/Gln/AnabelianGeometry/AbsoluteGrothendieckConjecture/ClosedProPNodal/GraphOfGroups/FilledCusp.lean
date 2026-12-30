import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProPNodal.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.RelatorNormalForm.MarkedSystem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.ProPCompletion.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Double.OneRelatorUniversalProperty

namespace AbsoluteGrothendieck.ClosedProPSurfaceNodal
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem surfaceRelator_eq_mul_last {G : Type} [Group G] {g m : ℕ} (a b : Fin g → G) (z : Fin (m + 1) → G) :
    rel a b z = rel a b (fun j : Fin m => z j.castSucc) * z (Fin.last m) := by
  rw [rel, rel, quo_prod_last, mul_assoc]

theorem exists_proP_markSys (g m : ℕ) (h : 2 ≤ g + g + m) : ∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F)
    (_ : IsTopologicalGroup F) (_ : CompactSpace F) (_ : T2Space F) (_ : TotallyDisconnectedSpace F)
    (a b : Fin g → F) (z : Fin (m + 1) → F), ProP p F ∧ MarkSys p a b z := by
  obtain ⟨F, _, _, _, _, _, _, x, hP, hx⟩ := OpenSubgroupsFreeSurfaceProP.ProPCompletion₂.freeProPGroupExists_holds p (Fintype.card (Fin g ⊕ Fin g ⊕ Fin m))
  have h1 := a3_free_reindex p (Fintype.equivFin (Fin g ⊕ Fin g ⊕ Fin m)) _ (a3_free_of_sys p x hx)
  obtain ⟨u, hu⟩ : ∃ u : Fin g ⊕ Fin g ⊕ Fin m → F, a3_Free p u := ⟨_, h1⟩
  let a : Fin g → F := fun i => u (Sum.inl i)
  let b : Fin g → F := fun i => u (Sum.inr (Sum.inl i))
  let c : Fin m → F := fun i => u (Sum.inr (Sum.inr i))
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, a, b,
    Fin.lastCases (motive := fun _ => F) (rel a b c)⁻¹ c, hP, a3_mark p a b _ ?_ ?_ h⟩
  · convert hu using 1
    funext k
    rcases k with i | i | i
    · rfl
    · rfl
    · simp only [Sum.elim_inr, Fin.lastCases_castSucc, c]
  · rw [surfaceRelator_eq_mul_last]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
    exact mul_inv_cancel _

theorem filledCusp_existsUnique_locallyConstant_hom {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
    [TotallyDisconnectedSpace D] {g m : ℕ} {α β : Fin g → D} {x : Fin m → D} (hP : ProP p D)
    (hM : MarkSys p α β x) : ∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F)
    (_ : IsTopologicalGroup F) (_ : CompactSpace F) (_ : T2Space F) (_ : TotallyDisconnectedSpace F)
    (a b : Fin g → F) (z : Fin (m + 1) → F) (c : F →* D), (ProP p F ∧ MarkSys p a b z) ∧ Continuous c ∧
      (∀ j : Fin m, c (z j.castSucc) = x j) ∧ c (z (Fin.last m)) = 1 ∧
      ∀ (P : Type) [Group P] [Finite P], IsPGroup p P →
        (∀ T : F →* P, IsLocallyConstant T → T (z (Fin.last m)) = 1 →
          ∃ φ : D →* P, IsLocallyConstant φ ∧ ∀ d, φ (c d) = T d) ∧
        ∀ φ φ' : D →* P, IsLocallyConstant φ → IsLocallyConstant φ' → (∀ d, φ (c d) = φ' (c d)) → φ = φ' := by
  obtain ⟨F, _, _, _, _, _, _, a, b, z, hF, hz⟩ := exists_proP_markSys (p := p) g m (by have := hM.2.1; omega)
  obtain ⟨c, hc, ha, hb, hx⟩ := SurfaceGroupDouble.dbl_markLim p a b z hz D hP α β (Fin.lastCases (motive := fun _ => D) 1 x) (by
    rw [surfaceRelator_eq_mul_last]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last, mul_one]
    exact hM.2.2.1)
  have h1 : ∀ j : Fin m, c (z j.castSucc) = x j := fun j => by rw [hx, Fin.lastCases_castSucc]
  have h2 : c (z (Fin.last m)) = 1 := by rw [hx, Fin.lastCases_last]
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, a, b, z, c,
    ⟨hF, hz⟩, hc, h1, h2, fun P _ _ hp => ⟨fun T hT h0 => ?_, fun φ φ' k1 k2 h => ?_⟩⟩
  · have hr : rel (fun i => T (a i)) (fun i => T (b i)) (fun j => T (z j)) = 1 := by
      rw [← quo_rel_map, hz.2.2.1, map_one]
    have hr' := hr
    rw [surfaceRelator_eq_mul_last, h0, mul_one] at hr'
    obtain ⟨φ, ⟨k0, k1, k2, k3⟩, -⟩ := hM.2.2.2 P hp _ _ _ hr'
    have := (hz.2.2.2 P hp _ _ _ hr).unique (y₁ := φ.comp c) (y₂ := T)
      ⟨k0.comp_continuous hc, fun i => by rw [MonoidHom.comp_apply, ha, k1],
        fun i => by rw [MonoidHom.comp_apply, hb, k2], Fin.lastCases (by rw [MonoidHom.comp_apply, h2, map_one, h0])
          fun j => by rw [MonoidHom.comp_apply, h1, k3]⟩ ⟨hT, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    exact ⟨φ, k0, fun d => DFunLike.congr_fun this d⟩
  · have hr : rel (fun i => φ (α i)) (fun i => φ (β i)) (fun j => φ (x j)) = 1 := by
      rw [← quo_rel_map, hM.2.2.1, map_one]
    exact (hM.2.2.2 P hp _ _ _ hr).unique ⟨k1, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
      ⟨k2, fun i => by rw [← ha, h], fun i => by rw [← hb, h], fun j => by rw [← h1, h]⟩

theorem surfSys_top_of_universal {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {g : ℕ} (a b : Fin g → F)
    (hg : 2 ≤ g) (h1 : (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod = 1)
    (h2 : ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ α β : Fin g → P,
      (List.ofFn fun i => α i * β i * (α i)⁻¹ * (β i)⁻¹).prod = 1 →
      ∃! t : F →* P, IsLocallyConstant t ∧ (∀ i, t (a i) = α i) ∧ ∀ i, t (b i) = β i) :
    SurfSys p (⊤ : Subgroup F) g (fun i => ⟨a i, trivial⟩) (fun i => ⟨b i, trivial⟩) := by
  refine ⟨hg, ?_, fun P _ _ hPp α β hrel => ?_⟩
  · apply (⊤ : Subgroup F).subtype_injective
    rw [map_list_prod, List.map_ofFn, map_one]
    exact h1
  · obtain ⟨t, ⟨htl, hta, htb⟩, htu⟩ := h2 P hPp α β hrel
    refine ⟨t.comp (⊤ : Subgroup F).subtype, ⟨htl.comp_continuous continuous_subtype_val, hta, htb⟩, ?_⟩
    rintro t' ⟨ht'l, ht'a, ht'b⟩
    have e : t'.comp (OpenSubgroupsFreeSurfaceProP.ProPCompletion₂.co_up F) = t := htu _ ⟨ht'l.comp_continuous (OpenSubgroupsFreeSurfaceProP.ProPCompletion₂.co_up_cont F), ht'a, ht'b⟩
    ext z
    exact DFunLike.congr_fun e (z : F)

end
end AbsoluteGrothendieck.ClosedProPSurfaceNodal
