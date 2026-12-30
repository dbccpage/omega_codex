import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.QuotientComparison.CyclicStabilisers

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.QuotientComparison
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality
noncomputable section

section
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] {F : Type} [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {n : ℕ} {x : Fin n → F}
  {U : Subgroup F} {F1 : Type} [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1]
  [T2Space F1] [TotallyDisconnectedSpace F1] {q : U →* F1} {g1 n1 : ℕ} {α1 β1 : Fin g1 → F1} {y : Fin n1 → F1}
  {cb : Fin n1 → Fin n} {tb : Fin n1 → F} {KK : Type} [Field KK] [Algebra k KK] {ac : F →* RingAut KK}
  {af : F1 →* RingAut KK} {O1 : Fin n1 → Place k KK} (H : TowerActionHypotheses p k x U q α1 β1 y cb tb ac af O1)
include H

theorem moved_place_eq_cusp_place_of_stabiliser (b : Fin n1) (P : Place k KK) (hP : ∀ u : U, MapsPlaceTo ac (u : F) P P ↔ (u : F) ∈ Cyc (x (cb b)) ⊔ QuotientKernel q) :
    cm_mv H.hk (tb b) P = O1 b := by
  haveI := normal_Nq H
  refine eq_quotientCuspPlace_of_stabiliser_procyclic H _ b fun f1 => ?_
  obtain ⟨u, rfl⟩ := H.hq f1
  let w : U := ⟨(tb b)⁻¹ * u * tb b, by simpa using H.hUn.conj_mem u u.2 (tb b)⁻¹⟩
  calc MapsPlaceTo af (q u) (cm_mv H.hk (tb b) P) (cm_mv H.hk (tb b) P) ↔ MapsPlaceTo ac (u : F) (cm_mv H.hk (tb b) P) (cm_mv H.hk (tb b) P) :=
        (movesPlace_subgroup_iff_quotient H u _ _).symm
    _ ↔ MapsPlaceTo ac ((tb b)⁻¹ * u * tb b) P P := cm_conj H.hk _ _ _
    _ ↔ (tb b)⁻¹ * u * tb b ∈ Cyc (x (cb b)) ⊔ QuotientKernel q := hP w
    _ ↔ (u : F) ∈ Cyc (tb b * x (cb b) * (tb b)⁻¹) ⊔ QuotientKernel q := (mem_procyclic_conj_sup_iff _ _ _ _).symm
    _ ↔ q u ∈ Cyc (y b) := (H.hM2 b u).symm

def cm_b0 (c : Fin n) : Fin n1 := (H.hL c 1).exists.choose

theorem cm_b0_spec (c : Fin n) :
    cb (cm_b0 H c) = c ∧ ∃ u ∈ U, ∃ z ∈ Cyc (x c), 1 = u * tb (cm_b0 H c) * z :=
  (H.hL c 1).exists.choose_spec

def cm_O (c : Fin n) : Place k KK := cm_mv H.hk (tb (cm_b0 H c))⁻¹ (O1 (cm_b0 H c))

theorem subgroup_fixes_cuspPlace_iff_mem_sup_quotientKernel (c : Fin n) (u : U) : MapsPlaceTo ac (u : F) (cm_O H c) (cm_O H c) ↔ (u : F) ∈ Cyc (x c) ⊔ QuotientKernel q := by
  haveI := normal_Nq H
  obtain ⟨hb, -⟩ := cm_b0_spec H c
  set b := cm_b0 H c
  set t := tb b
  let w : U := ⟨t * u * t⁻¹, H.hUn.conj_mem u u.2 t⟩
  have e : t⁻¹ * (t * (u : F) * t⁻¹) * t = u := by group
  calc MapsPlaceTo ac (u : F) (cm_O H c) (cm_O H c) ↔ MapsPlaceTo ac (t⁻¹⁻¹ * u * t⁻¹) (O1 b) (O1 b) := cm_conj H.hk _ _ _
    _ ↔ MapsPlaceTo af (q w) (O1 b) (O1 b) := by rw [inv_inv]; exact movesPlace_subgroup_iff_quotient H w _ _
    _ ↔ q w ∈ Cyc (y b) := fixes_quotientCuspPlace_iff_mem_procyclic H _ _
    _ ↔ t * u * t⁻¹ ∈ Cyc (t * x (cb b) * t⁻¹) ⊔ QuotientKernel q := H.hM2 b w
    _ ↔ t⁻¹ * (t * u * t⁻¹) * t ∈ Cyc (x (cb b)) ⊔ QuotientKernel q := mem_procyclic_conj_sup_iff _ _ _ _
    _ ↔ (u : F) ∈ Cyc (x c) ⊔ QuotientKernel q := by rw [e, hb]

theorem translate_cuspPlace_eq_quotientCuspPlace (b : Fin n1) : cm_mv H.hk (tb b) (cm_O H (cb b)) = O1 b :=
  moved_place_eq_cusp_place_of_stabiliser H b _ (subgroup_fixes_cuspPlace_iff_mem_sup_quotientKernel H (cb b))

theorem cm_cyc (c : Fin n) (z : F) (hz : z ∈ Cyc (x c)) : cm_mv H.hk z (cm_O H c) = cm_O H c := by
  haveI := normal_Nq H
  obtain ⟨hb, -⟩ := cm_b0_spec H c
  have hzA : z ∈ Cyc (x c) ⊔ QuotientKernel q := Subgroup.mem_sup_left hz
  apply cm_mv_inj H.hk (tb (cm_b0 H c))
  refine (moved_place_eq_cusp_place_of_stabiliser H (cm_b0 H c) _ fun u => ?_).trans
    (moved_place_eq_cusp_place_of_stabiliser H (cm_b0 H c) _ (by rw [hb]; exact subgroup_fixes_cuspPlace_iff_mem_sup_quotientKernel H c)).symm
  let w : U := ⟨z⁻¹ * u * z, by simpa using H.hUn.conj_mem u u.2 z⁻¹⟩
  rw [cm_conj H.hk, hb]
  refine (subgroup_fixes_cuspPlace_iff_mem_sup_quotientKernel H c w).trans ?_
  show z⁻¹ * (u : F) * z ∈ Cyc (x c) ⊔ QuotientKernel q ↔ _
  rw [Subgroup.mul_mem_cancel_right _ hzA, Subgroup.mul_mem_cancel_left _ (inv_mem hzA)]

theorem fixes_cuspPlace_iff_mem_sup_quotientKernel (c : Fin n) (f : F) : MapsPlaceTo ac f (cm_O H c) (cm_O H c) ↔ f ∈ Cyc (x c) ⊔ QuotientKernel q := by
  haveI := normal_Nq H
  rw [cm_st H.hk]
  constructor
  · intro hf
    obtain ⟨b, ⟨hb, u, hu, z, hz, rfl⟩, -⟩ := H.hL c f
    obtain ⟨hb0, u0, hu0, z0, hz0, h1⟩ := cm_b0_spec H c
    have e1 : cm_mv H.hk (tb b) (cm_O H c) = O1 b := by have := translate_cuspPlace_eq_quotientCuspPlace H b; rwa [hb] at this
    have e0 : cm_mv H.hk (tb (cm_b0 H c)) (cm_O H c) = O1 (cm_b0 H c) := by
      have := translate_cuspPlace_eq_quotientCuspPlace H (cm_b0 H c); rwa [hb0] at this
    have ht : tb (cm_b0 H c) = u0⁻¹ * z0⁻¹ := by
      calc tb (cm_b0 H c) = u0⁻¹ * (u0 * tb (cm_b0 H c) * z0) * z0⁻¹ := by group
        _ = u0⁻¹ * z0⁻¹ := by rw [← h1]; group
    have hf' := hf
    rw [cm_mv_mul, cm_mv_mul, cm_cyc H c z hz, e1] at hf
    rw [ht, cm_mv_mul, cm_cyc H c _ (inv_mem hz0), ← hf, ← cm_mv_mul] at e0
    have hw : u0⁻¹ * u ∈ U := mul_mem (inv_mem hu0) hu
    have e2 : cm_mv H.hk1 (q ⟨_, hw⟩) (O1 b) = O1 (cm_b0 H c) :=
      (cm_mv_eq H.hk H.hk1 (H.hac ⟨_, hw⟩) _).symm.trans e0
    obtain ⟨hbb, -⟩ := eq_and_mem_procyclic_of_moves_quotientCuspPlace H ((cm_Mv_iff H.hk1 _ _ _).2 e2.symm)
    rw [hbb] at ht
    have e3 : u * tb b * z = (u * u0⁻¹) * (z0⁻¹ * z) := by rw [ht]; group
    rw [e3, cm_mv_mul, cm_cyc H c _ (mul_mem (inv_mem hz0) hz)] at hf'
    have hw2 := (subgroup_fixes_cuspPlace_iff_mem_sup_quotientKernel H c ⟨u * u0⁻¹, mul_mem hu (inv_mem hu0)⟩).1 ((cm_st H.hk _ _).2 hf')
    rw [e3]
    exact mul_mem hw2 (Subgroup.mem_sup_left (mul_mem (inv_mem hz0) hz))
  · intro hf
    obtain ⟨z, hz, m, hm, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hf
    rw [cm_mv_mul, cm_mv_ker H.hk ((H.hN m).2 hm), cm_cyc H c z hz]

theorem cm_over (c : Fin n) (f : F) :
    ∃ (b : Fin n1) (u : U), cb b = c ∧ cm_mv H.hk f (cm_O H c) = cm_mv H.hk (u : F) (O1 b) := by
  obtain ⟨b, ⟨hb, u, hu, z, hz, rfl⟩, -⟩ := H.hL c f
  refine ⟨b, ⟨u, hu⟩, hb, ?_⟩
  have e1 : cm_mv H.hk (tb b) (cm_O H c) = O1 b := by have := translate_cuspPlace_eq_quotientCuspPlace H b; rwa [hb] at this
  rw [cm_mv_mul, cm_mv_mul, cm_cyc H c z hz, e1]

theorem conj_cuspPlace_or_stabiliser_le_quotientKernel (P : Place k KK) :
    (∃ (c : Fin n) (f : F), MapsPlaceTo ac f (cm_O H c) P) ∨ ∀ u : U, MapsPlaceTo ac (u : F) P P → (u : F) ∈ QuotientKernel q := by
  rcases H.hP1.2 P with ⟨b, f1, h⟩ | h
  · left
    obtain ⟨u, rfl⟩ := H.hq f1
    refine ⟨cb b, u * tb b, ?_⟩
    rw [cm_Mv_iff H.hk, cm_mv_mul, translate_cuspPlace_eq_quotientCuspPlace H b]
    rw [cm_Mv_iff H.hk1] at h
    rw [h]; exact (cm_mv_eq H.hk H.hk1 (H.hac u) _).symm
  · right
    intro u hu
    exact (coe_mem_quotientKernel_iff u).2 (Subgroup.mem_bot.1 (h _ ((movesPlace_subgroup_iff_quotient H u _ _).1 hu)))

end

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.QuotientComparison
