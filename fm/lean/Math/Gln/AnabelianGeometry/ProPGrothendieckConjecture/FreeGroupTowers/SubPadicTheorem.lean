import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.LocalTheorem
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.TopExteriorPower

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions IntermediateField

theorem pow_sub_one_eq_of_eq_on_openSubgroup {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2) {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (η χ : G →* ℤ_[p]ˣ) (U : OpenSubgroup G) (h : ∀ s ∈ U, η s = χ s) (s : G) : η s ^ (p - 1) = χ s ^ (p - 1) := by
  have := Subgroup.quotient_finite_of_isOpen _ U.isOpen
  obtain ⟨n, h0, -, hn⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.index_ne_zero_of_finite (H := U.toSubgroup)) s
  rw [← div_eq_one, ← div_pow]
  exact units_pow_sub_one_eq_one_of_pow_eq_one h2 h0.ne' (by rw [div_pow, ← map_pow, ← map_pow, h _ hn, div_self'])

example : (∀ (p : ℕ) [Fact p.Prime] (r : ℕ) (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (L : IntermediateField K Ω) (C : Set (ValuationSubring L)), Cv L C → p ≠ 2 →
    ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] (φ : (Ω ≃ₐ[L] Ω) →* E), Continuous φ →
    IsOpen (Set.range φ) → (∀ s : Ge L, s ∈ MaxProPUnramifiedKernel L C p → s.1 ∈ φ.ker) →
    ∀ (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] (a : Fin r → Q),
    IsFreeProPOn₃ p a → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → ∀ j : Q →* E, Function.Injective j → Continuous j →
    j.range.Normal → j.range ⊔ φ.range = ⊤ → j.range.comap φ = Ge L → (∀ N : OpenSubgroup Q, ∃ (O : Subgroup Q) (w : ℕ),
      O ≤ N.toSubgroup ∧ IsOpen (O : Set Q) ∧ (O.map j).Normal ∧ rk O r < 2 * w ∧ ActsOnTopPowerByCyclotomicPower p r j φ (fun _ => True) O w) →
    ∀ (F : Type) [Field F] [Algebra ℚ_[p] F], (⊤ : IntermediateField ℚ_[p] F).FG → (K →+* F) → Ce p j φ) ↔ SubPadicFreeCriterion :=
  ⟨fun H p _ K Ω Q E _ _ _ _ _ L C _ _ _ _ _ _ _ _ _ r a j φ h2 hc hF hP j1 j2 j3 f1 e1 e2 f2 f3 ⟨F, _, _, h, ⟨i⟩⟩ hd =>
    H p r K Ω L C hc h2 E φ f1 f2 f3 Q a hF hP j j2 j1 j3 e1 e2 ((iff_exists_open_actsOnTopPowerByCyclotomicPower ..).1 hd) F h i,
   fun H p _ r K Ω _ _ _ _ _ L C hc h2 E _ _ _ _ φ f1 f2 f3 Q _ _ _ _ _ a hF hP j j2 j1 j3 e1 e2 hd F _ _ h i =>
    H p K Ω Q E L C r a j φ h2 hc hF hP j1 j2 j3 f1 e1 e2 f2 f3 ⟨F, _, _, h, ⟨i⟩⟩ ((iff_exists_open_actsOnTopPowerByCyclotomicPower ..).2 hd)⟩

theorem subPadicFreeCriterion_of_towers (hs : allFreeProPSchreier) (ht : aTS) (hq : ExtensionTowerCorrespondence) (he : CharacterOnTopExteriorPower) (ho : FreeExtensionSubPadicProperty) : SubPadicFreeCriterion := by
  intro p _ K Ω Q E _ _ _ _ _ L C _ _ _ _ _ _ _ _ _ r a j φ h2 hc hF hP j1 j2 j3 f1 e1 e2 f2 f3 hK H
  have : T2Space Q := .of_injective_continuous j2 j1
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have := (restrictionToConstantsOpenSurjective_holds K Ω L C hc).1
  obtain ⟨q1, hD, -, q3, q4⟩ := hq p K Ω Q E L C r a j φ h2 hc hF hP j1 j2 j3 f1 e1 e2 f2 f3
  obtain ⟨⟨h, T, e, hh, hR⟩, q4⟩ := @q4 _ _
  have : CompactSpace (φ.range.comap j) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ hD).isCompact
  obtain ⟨κ0, k1, -⟩ := exists_continuous_conj_mulAut_normal j φ j1 j2 j3 f1
  refine (ho p K Ω Q E L C r a j φ h2 hc hF hP j1 j2 j3 f1 e1 e2 f2 f3 hK h T e hh hR).2
    (ht p _ _ _ K ((hs p Q r q1).2.2 _ hD) hK T (fun V w => ∃ O ≤ φ.range.comap j, IsOpen (O : Set Q) ∧ (O.map j).Normal ∧
      O.subgroupOf _ = V ∧ ActsOnTopPowerByCyclotomicPower p r j φ (fun _ => True) O w) (cf_of_open_subgroup j2 hD fun N => ?_) ((q4 h T e hh hR).1 _ ?_))
  · obtain ⟨O, w, o1, o2, o3, w1, w2⟩ := (iff_exists_open_actsOnTopPowerByCyclotomicPower ..).1 H N
    exact ⟨O, o1, o2, o3, fun o4 => ⟨w, (q3 _ O o4).1 ▸ w1, O, o4, o2, o3, rfl, w2⟩⟩
  rintro s κ hκ _ w ⟨O, o4, o2, o3, rfl, U, hU⟩
  obtain ⟨η, -, -, hη⟩ := he p K Ω Q E L C r a j φ h2 hc hF hP j1 j2 j3 f1 e1 e2 f2 f3 O o2 o3
  refine ⟨η s, ?_, ?_⟩
  · rw [(q3 _ O o4).1, (q3 _ O o4).2 _ κ (κ0 s) _ fun x => j2 ((hκ x).trans (k1 s x).symm)]
    exact (hη s _ _ (k1 s)).2 rfl
  · have := pow_sub_one_eq_of_eq_on_openSubgroup h2 η ((powMonoidHom w).comp ((cyclotomicCharacter Ω p).comp (MulSemiringAction.toRingAut _ Ω))) U
      (fun t ht => Units.ext (((hη t _ _ (k1 t)).1 (hU t ht trivial _ (k1 t))).symm.trans (Units.val_pow_eq_pow_val _ _).symm)) s
    rw [← Units.val_pow_eq_pow_val, this, Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val _ w]
    rfl
end ProPGrothendieck.FreeGroupTowers
