import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.SplitStep
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.LocalComponents
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
variable (I : In) (F : Fl)
include I in
theorem cuspidal_isobaricSupport {k : Fld} [NumberField k] (A : Isob k) (v : Pl k) : AllCuspidal (isobaricSupport A v) := fun a ha => by
  obtain ⟨π, -, ha⟩ := Multiset.mem_bind.1 ha
  have e := (I.glob k π.rk π.f v π.2).2.2.2.1
  exact allCuspidal_support (by rw [e]; exact π.2) a ha
include I in
theorem isWeakBaseChange_trans {k k' k'' : Fld} [NumberField k] [NumberField k'] [NumberField k''] (h : k ≤ k') (h' : k' ≤ k'')
    {A : Isob k} {A' : Isob k'} {A'' : Isob k''} (w1 : WBC h A A') (w2 : WBC h' A' A'') : WBC (h.trans h') A A'' :=
  ((I.wops k k' h A A A' A').2 w1).2.2.2.2.2 k'' h' A'' w2
include F in
theorem cyc_card {k k' : Fld} [NumberField k] [NumberField k'] {d s σ η} (C : CycExt k k' d s σ η) (hd : d.Prime)
    (w : Pl k) : (BaseChangeAndInduction.ov C.le w).card ≤ k.relfinrank k' := by
  rw [relfinrank_cyc C hd]
  by_cases hs : SplitIn C.le w
  · unfold SplitIn at hs; rw [ncard_places_above_eq_card_ov, relfinrank_cyc C hd] at hs; exact hs.le
  · obtain ⟨w', e⟩ := (not_splitIn_iff_placesOver_eq_singleton F.places C hd w).1 hs; rw [e, Finset.card_singleton]; exact hd.one_lt.le
theorem fd_refl {k : Fld} [NumberField k] (h : k ≤ k) (w : Pl k) : fd h w = 1 := by
  have e : und h w = w := AutomorphicTensorProduct.placeUnder_refl₃ w
  unfold fd; rw [e]; simpa using Nat.log_pow (one_lt_absNorm w) 1
def BCm (k k' : Fld) : Prop := ∀ [NumberField k] [IsCMField k] [NumberField k'], IsUnramifiedCMField k →
  (∀ [IsCMField k'], IsUnramifiedCMField k') ∧ ∀ h : k ≤ k', (∀ v, (BaseChangeAndInduction.ov h v).card ≤ k.relfinrank k') ∧
    (∀ A : Isob k, Unit A → ∃ A', Unit A' ∧ WBC h A A') ∧
    ∀ (A : Isob k) (A' : Isob k'), Unit A → Unit A' → WBC h A A' → ∀ w,
      (SphI A (und h w) → SphI A' w) ∧ Gd (SplitIn h (und h w)) (isobaricSupport A (und h w)) (isobaricSupport A' w)
include I F in
theorem baseChange_of_tower {B : Set (Ideal Zb)} {k k' : Fld} (t : Tower B k k') : BCm k k' := by
  induction t with
  | refl =>
    intro _ _ _ hk
    refine ⟨hk, fun h => ⟨fun v => ?_, fun A hA => ⟨A, hA, ?_⟩, fun A A' hA hA' w0 w => ?_⟩⟩
    · rw [IntermediateField.relfinrank_self]
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      rw [AutomorphicTensorProduct.mem_placesOver₅] at ha hb
      have e1 : und h a = a := AutomorphicTensorProduct.placeUnder_refl₃ a
      have e2 : und h b = b := AutomorphicTensorProduct.placeUnder_refl₃ b
      rw [← e1, ← e2, ha, hb]
    · refine Eventually.of_forall fun w => ?_
      have e : und h w = w := AutomorphicTensorProduct.placeUnder_refl₃ w
      rw [e, fd_refl h w]; simp
    · have e0 : A = A' := I.smo k A A' hA hA' (w0.mono fun w e => by
        have e' : und h w = w := AutomorphicTensorProduct.placeUnder_refl₃ w
        rw [e, e', fd_refl h w]; simp)
      subst e0
      have e : und h w = w := AutomorphicTensorProduct.placeUnder_refl₃ w
      rw [e]; exact ⟨id, Gd.refl _ _⟩
  | @step k₁ k₂ i1 i2 i3 i4 d s σ η C t hd hu hv ih =>
    intro _ _ _ hk
    obtain ⟨hu1, H⟩ := ih hk
    have hk1 : IsUnramifiedCMField k₁ := hu1
    have h1 : k ≤ k₁ := (F.tower _ _ _ t).1
    refine ⟨hu, fun h => ?_⟩
    obtain ⟨hc1, hex1, hloc1⟩ := H h1
    have hpos : 0 < k₁.relfinrank k₂ := by rw [relfinrank_cyc C hd]; exact hd.pos
    have SD := split_down h1 C.le hc1 (cyc_card F C hd) hpos
    have hex : ∀ A : Isob k, Unit A → ∃ A2, Unit A2 ∧ WBC h A A2 ∧
        ∃ A1, Unit A1 ∧ WBC h1 A A1 ∧ WBC C.le A1 A2 ∧ IsExactAtSplitPlaces C.le A1 A2 := by
      intro A hA
      obtain ⟨A1, hA1, w1⟩ := hex1 A hA
      obtain ⟨A2, hA2, w2, x2⟩ := I.bc k₁ k₂ d s σ η C hd hk1 hu A1 hA1
      exact ⟨A2, hA2, isWeakBaseChange_trans I h1 C.le w1 w2, A1, hA1, w1, w2, x2⟩
    refine ⟨fun v => (SD v).1, fun A hA => (hex A hA).imp fun A2 x => ⟨x.1, x.2.1⟩, fun A A2 hA hA2 w0 w => ?_⟩
    obtain ⟨A3, hA3, w3, A1, hA1, w1, w13, x13⟩ := hex A hA
    have e : A3 = A2 := I.smo k₂ A3 A2 hA3 hA2 ((w3.and w0).mono fun w ⟨a, b⟩ => a.trans b.symm)
    subst e
    obtain ⟨v1, hv1⟩ : ∃ v1, und C.le w = v1 := ⟨_, rfl⟩
    have hund : und h w = und h1 v1 := by rw [← hv1]; exact AutomorphicTensorProduct.placeUnder_trans h1 C.le w
    rw [hund]
    obtain ⟨sph1, g1⟩ := hloc1 A A1 hA hA1 w1 v1
    have locs := (I.locS k₁ k₂ d s σ η C hd hk1 hu A1 A3 hA1 hA3).2 w13
    refine ⟨fun hs => ((locs.2 w).1 (hv1 ▸ sph1 hs)).1, ?_⟩
    have hsp : SplitIn h (und h1 v1) → SplitIn h1 (und h1 v1) ∧ SplitIn C.le v1 := fun hs =>
      let x := (SD (und h1 v1)).2 hs; ⟨x.1, x.2 v1 rfl⟩
    by_cases hs : SplitIn C.le v1
    · obtain ⟨e, he⟩ := exists_isSplitCompletionIso_of_splitIn F.places C hd hv1 hs
      rw [x13 v1 w e he]
      exact g1.trans (oneStepRelation_map_pull (TP_of_split_place F.places C hd hv1 hs he).symm True _) fun x => ⟨(hsp x).1, trivial⟩
    · obtain ⟨w', hw'⟩ := (not_splitIn_iff_placesOver_eq_singleton F.places C hd v1).1 hs
      have hw1 : BaseChangeAndInduction.ov C.le v1 = {w} := by
        have : w ∈ BaseChangeAndInduction.ov C.le v1 := AutomorphicTensorProduct.mem_placesOver₅.2 hv1
        rw [hw', Finset.mem_singleton] at this; rw [hw', this]
      obtain ⟨Bf, hB1, hB2, hB3, hB4, hB5⟩ := I.locBC2 k₁ k₂ d s σ η C hd hk1 hu v1 w hw1
      rw [hB1 A1 A3 hA1 hA3 w13]
      exact g1.trans (oneStepRelation_bind hd (localCharacter_pow_degree_eq_one F.places C hd v1) Bf (cN C.le w) hB2 hB3 hB4
        (fun a ha => (hB5 a ha).2.2) (fun χ hχ => characterCompNorm_eq_one_iff F.places C hd hv1 hχ) (fun χ hχ => continuous_compNorm hv1 hχ) _
        (cuspidal_isobaricSupport I A1 v1)) fun x => absurd (hsp x).2 hs
include I F in
theorem bct : BaseChangeAlongTowers := by
  refine ⟨fun k _ _ hk B k' _ h A t hA => ((baseChange_of_tower I F t hk).2 h).2.1 A hA,
    fun k _ _ hk B k' _ h A A' w t hA hA' w0 => ?_⟩
  obtain ⟨sph, g⟩ := ((baseChange_of_tower I F t hk).2 h).2.2 A A' hA hA' w0 w
  exact ⟨g.le, g.ps, sph, g.one, g.st, fun a e hp hn hno => g.projectionDatum a e hp hn hno⟩
end AutomorphicTensorProduct
