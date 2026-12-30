import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.Statements

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions IntermediateField

theorem sp_of_lc_free {p : ℕ} [Fact p.Prime] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {ι : algebraicClosure K Ω →+* PadicAlgCl p}
    (h : Lc p ι) : IsSubPadic p K := by
  have : FiniteDimensional ℚ_[p] _ := h
  exact ⟨adjoin ℚ_[p] (Set.range fun c : K => ι (algebraMap K _ c)), _, _, intermediateField_fg_of_finiteDimensional ⊤,
    ⟨(ι.comp (algebraMap K _)).codRestrict _ fun c => subset_adjoin _ _ ⟨c, rfl⟩⟩⟩

theorem cf_of_open_subgroup {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] {j : Q →* E} (j2 : Function.Injective j) {D : Subgroup Q}
    (hD : IsOpen (D : Set Q)) {P : Subgroup D → Prop} (h : ∀ N : OpenSubgroup Q, ∃ O : Subgroup Q, O ≤ N ∧ IsOpen (O : Set Q) ∧
      (O.map j).Normal ∧ (O ≤ D → P (O.subgroupOf D))) : HoldsForCofinalOpenNormal P := fun N hN => by
  obtain ⟨O, o1, o2, o3, o4⟩ := h ⟨N.map D.subtype, hD.isOpenMap_subtype_val _ hN⟩
  have : O.Normal := Subgroup.comap_map_eq_self_of_injective j2 O ▸ o3.comap j
  exact ⟨_, fun x hx => (Subgroup.mem_map_iff_mem D.subtype_injective).1 (o1 hx), o2.preimage continuous_subtype_val,
    inferInstance, o4 (o1.trans (Subgroup.map_subtype_le N))⟩

example : (∀ (p : ℕ) [Fact p.Prime] (r : ℕ) (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (L : IntermediateField K Ω) (C : Set (ValuationSubring L)), Cv L C → p ≠ 2 →
    ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] (φ : (Ω ≃ₐ[L] Ω) →* E), Continuous φ →
    IsOpen (Set.range φ) → (∀ s : Ge L, s ∈ MaxProPUnramifiedKernel L C p → s.1 ∈ φ.ker) →
    ∀ (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] (a : Fin r → Q),
    IsFreeProPOn₃ p a → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → ∀ j : Q →* E, Function.Injective j → Continuous j →
    j.range.Normal → j.range ⊔ φ.range = ⊤ → j.range.comap φ = Ge L → ∀ ι : algebraicClosure K Ω →+* PadicAlgCl p,
    Module.Finite ℚ_[p] (adjoin ℚ_[p] (Set.range (ι.comp (algebraMap K _)))) → (Ce p j φ ↔ ∀ N : OpenSubgroup Q, ∃ (O : Subgroup Q) (w : ℕ),
      O ≤ N.toSubgroup ∧ IsOpen (O : Set Q) ∧ (O.map j).Normal ∧ rk O r < 2 * w ∧ ActsOnTopPowerByCyclotomicPower p r j φ (IsInducedByPadicInertia₂ p ι) O w)) ↔ PadicSubfieldFreeCriterion :=
  ⟨fun H p _ K Ω Q E _ _ _ _ _ L C _ _ _ _ _ _ _ _ _ r a j φ h2 hc hF hP j1 j2 j3 f1 e1 e2 f2 f3 ι hι =>
    (H p r K Ω L C hc h2 E φ f1 f2 f3 Q a hF hP j j2 j1 j3 e1 e2 ι hι).trans (iff_exists_open_actsOnTopPowerByCyclotomicPower ..).symm,
   fun H p _ r K Ω _ _ _ _ _ L C hc h2 E _ _ _ _ φ f1 f2 f3 Q _ _ _ _ _ a hF hP j j2 j1 j3 e1 e2 ι hι =>
    (H p K Ω Q E L C r a j φ h2 hc hF hP j1 j2 j3 f1 e1 e2 f2 f3 ι hι).trans (iff_exists_open_actsOnTopPowerByCyclotomicPower ..)⟩

theorem fl_of_localTowerTheorem (hs : allFreeProPSchreier) (ht : allLocalTowerTheorem) (hq : ExtensionTowerCorrespondence) (ho : FreeExtensionSubPadicProperty) : PadicSubfieldFreeCriterion := by
  intro p _ K Ω Q E _ _ _ _ _ L C _ _ _ _ _ _ _ _ _ r a j φ h2 hc hF hP j1 j2 j3 f1 e1 e2 f2 f3 ι hι
  have : T2Space Q := .of_injective_continuous j2 j1
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨q1, hD, q2, q3, q4⟩ := hq p K Ω Q E L C r a j φ h2 hc hF hP j1 j2 j3 f1 e1 e2 f2 f3
  obtain ⟨⟨h, T, e, hh, hR⟩, q4⟩ := @q4 _ _
  obtain ⟨q4, q5⟩ := q4 h T e hh hR
  have : CompactSpace (φ.range.comap j) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ hD).isCompact
  obtain ⟨-, t1, t2, -⟩ := ht p _ _ _ K ((hs p Q r q1).2.2 _ hD) ι T hι (q4 _ fun _ _ _ => trivial)
  rw [ho p K Ω Q E L C r a j φ h2 hc hF hP j1 j2 j3 f1 e1 e2 f2 f3 (sp_of_lc_free hι) h T e hh hR, iff_exists_open_actsOnTopPowerByCyclotomicPower]
  refine ⟨fun ⟨K1, h1⟩ N => ?_, fun H => t1 (cf_of_open_subgroup j2 hD fun N => ?_)⟩
  · obtain ⟨N0, n1, n2⟩ := t2 K1 h1
    obtain ⟨O, o1, o2, o3⟩ := q2 (N.toSubgroup ⊓ N0.map (Subgroup.subtype _)) (N.isOpen.inter (hD.isOpenMap_subtype_val _ n1))
    have o4 := o1.trans (inf_le_right.trans (Subgroup.map_subtype_le N0))
    obtain ⟨w, w1, w2⟩ := n2 (O.subgroupOf _) (fun x hx => (Subgroup.mem_map_iff_mem (Subgroup.subtype_injective _)).1 (o1 hx).2)
      (o2.preimage continuous_subtype_val)
    rw [(q3 _ O o4).1] at w1 w2
    exact ⟨O, w, o1.trans inf_le_left, o2, o3, w1, (q5 ι hι O w o4 o2 o3).1 w2⟩
  · obtain ⟨O, w, o1, o2, o3, w1, w2⟩ := H N
    refine ⟨O, o1, o2, o3, fun o4 => ⟨w, ?_⟩⟩
    rw [(q3 _ O o4).1]
    exact ⟨w1, (q5 ι hι O w o4 o2 o3).2 w2⟩
end ProPGrothendieck.FreeGroupTowers
