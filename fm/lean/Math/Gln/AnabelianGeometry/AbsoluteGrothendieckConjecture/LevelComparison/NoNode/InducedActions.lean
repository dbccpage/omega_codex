import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.NoNode.OpenStabilisers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Subgroups.Conjugation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Transport.QuotientAction

namespace AbsoluteGrothendieck.LevelTreeComparison.NoNodeOpenStabilisers
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.LevelTreeComparison.Ba AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
noncomputable section

theorem isClosed_normaliser_of_isClosed₂ {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {X : Subgroup F}
    (h : IsClosed (X : Set F)) : IsClosed (nz X : Set F) := by
  have e : (nz X : Set F) = (⋂ a : X, {s : F | s * a * s⁻¹ ∈ X}) ∩ ⋂ a : X, {s : F | s⁻¹ * a * s ∈ X} := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe]
    refine ⟨fun hs => ⟨fun a => conj_mem_of_mem_normaliser₂ hs a.2, fun a => ?_⟩, fun hs => mem_normaliser_iff_conj_eq.2 (le_antisymm ?_ fun a ha => ?_)⟩
    · simpa using conj_mem_of_mem_normaliser₂ ((nz X).inv_mem hs) a.2
    · rintro _ ⟨a, ha, rfl⟩
      exact hs.1 ⟨a, ha⟩
    · exact mem_cj_iff.2 (hs.2 ⟨a, ha⟩)
  rw [e]
  exact (isClosed_iInter fun a => h.preimage (by fun_prop)).inter (isClosed_iInter fun a => h.preimage (by fun_prop))

theorem exists_induced_mulAut_action {F1 D A : Type} [Group F1] [Group D] [Group A] (af : F1 →* A) (hi : Function.Injective af)
    (Φ : D →* A) (h : ∀ (d : D) (f : F1), ∃ f' : F1, Φ d * af f * (Φ d)⁻¹ = af f') :
    ∃ κ : D →* MulAut F1, ∀ (d : D) (f : F1), Φ d * af f * (Φ d)⁻¹ = af (κ d f) := by
  choose k hk using h
  let _ : MulDistribMulAction D F1 :=
    { smul := k
      one_smul := fun f => hi (by
        show af (k 1 f) = _
        rw [← hk, map_one]; group)
      mul_smul := fun d d' f => hi (by
        show af (k (d * d') f) = af (k d (k d' f))
        rw [← hk, ← hk, ← hk, map_mul]; group)
      smul_mul := fun d f f' => hi (by
        show af (k d (f * f')) = af (k d f * k d f')
        rw [map_mul, ← hk, ← hk, ← hk, map_mul]; group)
      smul_one := fun d => hi (by
        show af (k d 1) = _
        rw [← hk, map_one]; group) }
  exact ⟨MulDistribMulAction.toMulAut D F1, hk⟩

section Gt
variable {k G KK : Type} [Field k] [CharZero k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Field KK] [Algebra k KK] {af : G →* RingAut KK}
omit [CharZero k] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem place_moves_trans {f g : G} {A B C : Place k KK} (h : MapsPlaceTo af f A B) (h' : MapsPlaceTo af g B C) : MapsPlaceTo af (g * f) A C :=
  fun z => by rw [h z, h', map_mul]; rfl
omit [CharZero k] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem place_moves_symm {f : G} {A B : Place k KK} (h : MapsPlaceTo af f A B) : MapsPlaceTo af f⁻¹ B A := fun z => by
  rw [h (af f⁻¹ z), map_inv]
  exact iff_of_eq (congrArg (· ∈ B.1) ((af f).apply_symm_apply z).symm)
omit [CharZero k] [IsTopologicalGroup G] in
theorem exists_place_moved_to (hL : Lin k af) (f : G) (A : Place k KK) : ∃ B : Place k KK, MapsPlaceTo af f A B := by
  refine ⟨⟨A.1.comap ((af f).symm : KK →+* KK), fun c => ?_, fun ht => A.2.2 (top_unique fun z _ => ?_)⟩, fun z => ?_⟩
  · show (af f).symm _ ∈ A.1
    rw [← hL.1 f c, RingEquiv.symm_apply_apply]
    exact A.2.1 c
  · have : af f z ∈ A.1.comap ((af f).symm : KK →+* KK) := by
      rw [show A.1.comap ((af f).symm : KK →+* KK) = ⊤ from ht]
      exact ValuationSubring.mem_top _
    have h2 : (af f).symm (af f z) ∈ A.1 := this
    rwa [RingEquiv.symm_apply_apply] at h2
  · show _ ↔ (af f).symm (af f z) ∈ A.1
    rw [RingEquiv.symm_apply_apply]
theorem surfaceType_of_conjCyc_generators [CompactSpace G] [T2Space G] {n g : ℕ} {w w' : Fin n → G} (h : IsGaloisTowerRamifiedAtCusps k af ⊥ w g)
    (hw : ∀ i : Fin n, ConjCyc (w i) (w' i)) : IsGaloisTowerRamifiedAtCusps k af ⊥ w' g := by
  obtain ⟨hL, h2, h3, O, h4, h5⟩ := h
  choose t ht using hw
  choose O' hO' using fun i : Fin n => exists_place_moved_to hL (t i) (O i)
  refine ⟨hL, h2, h3, O', fun c f => ?_, fun P => (h5 P).imp_left ?_⟩
  · have e : Cyc (t c * w c * (t c)⁻¹) = cj (t c) (Cyc (w c)) :=
      CuspedSurfaceGroupWeights.CuspGroups₂.grp_cyc_map (MulAut.conj (t c)).toMonoidHom (IsTopologicalGroup.continuous_conj _) _
    rw [sup_bot_eq, ht, e, mem_cj_iff, ← sup_bot_eq (Cyc (w c)), ← h4]
    refine ⟨fun hf => ?_, fun hf => ?_⟩
    · rw [mul_assoc]
      exact place_moves_trans (place_moves_trans (hO' c) hf) (place_moves_symm (hO' c))
    · have := place_moves_trans (place_moves_trans (place_moves_symm (hO' c)) hf) (hO' c)
      rwa [show t c * ((t c)⁻¹ * f * t c * (t c)⁻¹) = f by group] at this
  · rintro ⟨c, f, hf⟩
    exact ⟨c, _, place_moves_trans (place_moves_symm (hO' c)) hf⟩
end Gt

end
end AbsoluteGrothendieck.LevelTreeComparison.NoNodeOpenStabilisers
