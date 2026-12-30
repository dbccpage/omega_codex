import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.Specialization.Cocycles
import Gln.AnabelianGeometry.Foundations.Valuations.Specialization.Reduction
import Gln.AnabelianGeometry.Foundations.Valuations.Specialization.ResidueSurjectivity
noncomputable section
open Classical Filter PadicSections.B IsLocalRing Matrix
namespace PadicSections.G.FunctionFieldLanglands.SpecializationCocycleGluing
open GenericValuationFilter SpecializationOpenStabilizer SpecializationCoordinateChart SpecializationResidueSurjectivity SpecializationMatrixCocycle LocalSystemEquidistribution HE
theorem t2 {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ) (S : Set (HPlace k L)) (σ : A ≃ₐ[L] A)
    (h : ∀ U : Subgroup (A ≃ₐ[L] A), U.Normal → IsOpen (U : Set (A ≃ₐ[L] A)) → (∀ g : A ≃ₐ[L] A, ∃ a, g ^ l ^ a ∈ U) →
      (∀ g : A ≃ₐ[L] A, (∀ t ∈ twT k L A l S, g t = t) → g ∈ U) → σ ∈ U) : ∀ t ∈ twT k L A l S, σ t = t := by
  have : twT k L A l S ≤ IntermediateField.fixedField (Subgroup.zpowers σ) := by
    refine iSup_le fun E => ?_
    have := E.2.1
    have := E.2.2.1
    obtain ⟨a, ha⟩ := E.2.2.2.1
    rw [IntermediateField.le_iff_le, Subgroup.zpowers_le]
    refine h _ (by rw [← IntermediateField.restrictNormalHom_ker]; infer_instance) (IntermediateField.fixingSubgroup_isOpen _) (fun g => ⟨a, ?_⟩) fun g hg =>
      (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun t ht => hg t (le_iSup (fun E : {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
        (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k L A S E} => E.1) E ht)
    rw [← IntermediateField.restrictNormalHom_ker, MonoidHom.mem_ker, map_pow, ← ha, ← IsGalois.card_aut_eq_finrank, pow_card_eq_one']
  exact fun x hx => (IntermediateField.mem_fixedField_iff _ _).1 (this hx) σ (Subgroup.mem_zpowers σ)
theorem not_over_iff_algebraMap_mem {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (x : L) (W : ValuationSubring A)
    (hk : ∀ c, algebraMap L A (algebraMap k L c) ∈ W) : ¬ twOverSet k L {V | x ∉ V.1} A W ↔ algebraMap L A x ∈ W := by
  refine ⟨fun h => ?_, ?_⟩
  · by_cases ht : W.comap (algebraMap L A) = ⊤
    · exact (show _ ∈ W.comap (algebraMap L A) from ht ▸ trivial)
    · exact by_contra fun h' => h ⟨⟨_, hk, ht⟩, h', rfl⟩
  · rintro h ⟨V, hV, e⟩
    exact hV (e ▸ h)
theorem small {l : ℕ} [Fact l.Prime] {G n : Type} [Fintype n] [DecidableEq n] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (ρ : G →* GL n (PadicAlgCl l)) (hc : ∀ i j, Continuous fun g => (ρ g).val i j) : ∃ U : Subgroup G, U.Normal ∧ IsOpen (U : Set G) ∧ ρ.ker ≤ U ∧
      ∀ g ∈ U, ∀ i j, ‖((ρ g).val - 1) i j‖ < 1 := by
  have hm : ∀ a b : G, HasEntryNormBound₄ (1 / 2) ((ρ a).val - 1) → HasEntryNormBound₄ (1 / 2) ((ρ b).val - 1) → HasEntryNormBound₄ (1 / 2) ((ρ (a * b)).val - 1) := fun a b ha hb => by
    have := entryNormBound_add (entryNormBound_add (fun i j => (entryNormBound_mul (by norm_num) (by norm_num) ha hb i j).trans (by norm_num)) ha) hb
    rwa [show ((ρ a).val - 1) * ((ρ b).val - 1) + ((ρ a).val - 1) + ((ρ b).val - 1) = (ρ (a * b)).val - 1 by rw [map_mul, Units.val_mul]; noncomm_ring] at this
  let U : Subgroup G :=
    { carrier := {g | HasEntryNormBound₄ (1 / 2) ((ρ g).val - 1) ∧ HasEntryNormBound₄ (1 / 2) ((ρ g⁻¹).val - 1)}
      one_mem' := ⟨fun i j => by simp, fun i j => by simp⟩
      mul_mem' := fun ha hb => ⟨hm _ _ ha.1 hb.1, by rw [_root_.mul_inv_rev]; exact hm _ _ hb.2 ha.2⟩
      inv_mem' := fun ha => ⟨ha.2, by rw [inv_inv]; exact ha.1⟩ }
  have h1 : IsOpen {g | HasEntryNormBound₄ (1 / 2) ((ρ g).val - 1)} := by
    have : {g | HasEntryNormBound₄ (1 / 2) ((ρ g).val - 1)} = ⋂ i, ⋂ j, (fun g => (ρ g).val i j) ⁻¹' Metric.closedBall ((1 : Matrix n n (PadicAlgCl l)) i j) (1 / 2) := by
      ext g; simp only [Set.mem_iInter, Set.mem_preimage, mem_closedBall_iff_norm]; rfl
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      (IsUltrametricDist.isOpen_closedBall _ (by norm_num)).preimage (hc i j)
  have ho : IsOpen (U : Set G) := h1.inter (h1.preimage continuous_inv)
  have := U.quotient_finite_of_isOpen ho
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine ⟨U.normalCore, inferInstance, Subgroup.isOpen_of_isClosed_of_finiteIndex _ (U.normalCore_isClosed (U.isClosed_of_isOpen ho)),
    Subgroup.normal_le_normalCore.2 fun g hg => ?_, fun g hg i j => ((U.normalCore_le hg).1 i j).trans_lt (by norm_num)⟩
  rw [MonoidHom.mem_ker] at hg
  exact ⟨fun i j => by simp [hg], fun i j => by simp [hg]⟩
theorem ev_closed {K M : Type} [Field K] [Field M] [Algebra K M] [Algebra.IsAlgebraic K M] (p : M → M → Prop) : IsClosed {g : M ≃ₐ[K] M | ∀ x, p x (g x)} := by
  rw [Set.setOf_forall]
  refine isClosed_iInter fun x => ?_
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  refine fun g hg => ⟨(fun s => g * s) '' {s | s x = x}, ?_, isOpenMap_mul_left g _ (stab_open x), 1, rfl, mul_one g⟩
  rintro _ ⟨s, hs, rfl⟩ h
  exact hg (by simpa [show s x = x from hs] using h)
def dn {F L M : Type} [Field F] [Field L] [Field M] [Algebra F M] [Algebra L M] (H : Subgroup (M ≃ₐ[F] M))
    (hH : ∀ g ∈ H, ∀ t, g (algebraMap L M t) = algebraMap L M t) : H →* (M ≃ₐ[L] M) where
  toFun g := AlgEquiv.ofRingEquiv (f := g.1.toRingEquiv) (hH g g.2)
  map_one' := rfl
  map_mul' _ _ := rfl
theorem dn_apply {F L M : Type} [Field F] [Field L] [Field M] [Algebra F M] [Algebra L M] (H : Subgroup (M ≃ₐ[F] M))
    (hH : ∀ g ∈ H, ∀ t, g (algebraMap L M t) = algebraMap L M t) (g : H) (y : M) : dn H hH g y = g.1 y := rfl
def fx {F M ι : Type} [Field F] [Field M] [Algebra F M] (v : ι → M) : Subgroup (M ≃ₐ[F] M) where
  carrier := {g | ∀ i, g (v i) = v i}
  one_mem' _ := rfl
  mul_mem' {a b} ha hb i := by rw [AlgEquiv.mul_apply, hb, ha]
  inv_mem' {a} ha i := a.injective (by rw [← AlgEquiv.mul_apply, mul_inv_cancel, ha]; rfl)
theorem isClosed_fixing_set {F M ι : Type} [Field F] [Field M] [Algebra F M] [Algebra.IsAlgebraic F M] (v : ι → M) : IsClosed (fx (F := F) v : Set (M ≃ₐ[F] M)) := by
  have := ev_closed (K := F) fun x y : M => x ∈ Set.range v → y = x
  simp only [Set.forall_mem_range] at this
  exact this
def st {F M : Type} [Field F] [Field M] [Algebra F M] (w : ValuationSubring M) : Subgroup (M ≃ₐ[F] M) where
  carrier := {g | ∀ a, g a ∈ w ↔ a ∈ w}
  one_mem' _ := Iff.rfl
  mul_mem' {a b} ha hb i := (ha _).trans (hb _)
  inv_mem' {a} ha i := by rw [← ha, ← AlgEquiv.mul_apply, mul_inv_cancel]; rfl
theorem glue {l : ℕ} [Fact l.Prime] {B : Type} [CommRing B] [IsDomain B] (R : LadicGaloisSystem l B) (N Z W : Subgroup (FractionFieldGaloisGroup B)) (J J' : Set (FractionFieldGaloisGroup B))
    (hN : IsClosed (N : Set (FractionFieldGaloisGroup B))) (hZ : IsClosed (Z : Set (FractionFieldGaloisGroup B))) (hW : IsClosed (W : Set (FractionFieldGaloisGroup B))) (hZN : Z ≤ N) (hn : ∀ h ∈ N, ∀ n ∈ Z, h * n * h⁻¹ ∈ Z)
    (hd : ∀ g ∈ N, ∃ n ∈ Z, n * g ∈ W) (hρ : ∀ n ∈ Z, R.ρ n = 1) (h1 : ∀ c ∈ ContinuousRowCocycles R N J, ∀ n ∈ Z, c n = 0)
    (h2 : ∀ c ∈ ContinuousRowCocycles R {g | g ∈ N ∧ g ∈ W} J', ∀ n ∈ Z, c n = 0) (hJ : ∀ g ∈ J, g ∈ N → g ∈ Z) (hJ' : ∀ g ∈ J', g ∈ N → g ∈ W → g ∈ Z) :
    (∀ g ∈ N, ∃ h ∈ N, h ∈ W ∧ R.ρ h = R.ρ g ∧ ∀ c ∈ ContinuousRowCocycles R N J, c h = c g) ∧
    Set.BijOn (fun c => Set.indicator (W : Set (FractionFieldGaloisGroup B)) c) (ContinuousRowCocycles R N J) (ContinuousRowCocycles R {g | g ∈ N ∧ g ∈ W} J') := by
  have : CompactSpace (FractionFieldGaloisGroup B) := absoluteGaloisCompact_holds _
  have a1 : ∀ g ∈ N, ∃ h ∈ N, h ∈ W ∧ R.ρ h = R.ρ g ∧ ∀ c ∈ ContinuousRowCocycles R N J, c h = c g := fun g hg => by
    obtain ⟨n, hn, h⟩ := hd g hg
    exact ⟨_, N.mul_mem (hZN hn) hg, h, by rw [map_mul, hρ n hn, one_mul], fun c hc => by
      rw [hc.2.1 n (hZN hn) g hg, h1 c hc n hn, hρ _ (Z.inv_mem hn)]; simp⟩
  refine ⟨a1, fun c hc => ⟨(hc.1.mono fun g hg => hg.1).congr fun g hg => Set.indicator_of_mem hg.2 _, fun g hg h hh => ?_, fun g hg => ?_⟩,
    fun c hc c' hc' e => funext fun g => ?_, fun c hc => ?_⟩
  · simp only [Set.indicator_of_mem (show g ∈ (W : Set (FractionFieldGaloisGroup B)) from hg.2), Set.indicator_of_mem (show h ∈ (W : Set (FractionFieldGaloisGroup B)) from hh.2),
      Set.indicator_of_mem (show g * h ∈ (W : Set (FractionFieldGaloisGroup B)) from W.mul_mem hg.2 hh.2)]
    exact hc.2.1 g hg.1 h hh.1
  · refine Set.indicator_apply_eq_zero.2 fun hw => ?_
    by_cases hg' : g ∈ N
    · exact h1 c hc g (hJ' g (hg.resolve_right fun h => h ⟨hg', hw⟩) hg' hw)
    · exact hc.2.2 g (Or.inr hg')
  · by_cases hg : g ∈ N
    · obtain ⟨h, -, hw, -, e'⟩ := a1 g hg
      have := congrFun e h
      simp only [Set.indicator_of_mem (show h ∈ (W : Set (FractionFieldGaloisGroup B)) from hw)] at this
      rw [← e' c hc, ← e' c' hc', this]
    · rw [hc.2.2 g (Or.inr hg), hc'.2.2 g (Or.inr hg)]
  choose! ν hν hνW using hd
  let c' : FractionFieldGaloisGroup B → Fin R.d → PadicAlgCl l := fun g => if g ∈ N then c (ν g * g) else 0
  have key : ∀ n ∈ Z, ∀ h ∈ N, h ∈ W → c' (n * h) = c h := fun n hn h hh hw => by
    have hg := N.mul_mem (hZN hn) hh
    have hz := Z.mul_mem (hν _ hg) hn
    have hw' : ν (n * h) * n ∈ W := by simpa [mul_assoc] using W.mul_mem (hνW _ hg) (W.inv_mem hw)
    simp only [c', if_pos hg]
    rw [← mul_assoc, hc.2.1 _ ⟨hZN hz, hw'⟩ h ⟨hh, hw⟩, h2 c hc _ hz, hρ _ (Z.inv_mem hz)]; simp
  have dec : ∀ g ∈ N, ∃ n ∈ Z, ∃ h ∈ N, h ∈ W ∧ g = n * h := fun g hg =>
    ⟨_, Z.inv_mem (hν g hg), _, N.mul_mem (hZN (hν g hg)) hg, hνW g hg, by simp⟩
  refine ⟨c', ⟨?_, fun g hg g' hg' => ?_, fun g hg => ?_⟩, funext fun g => ?_⟩
  · have : T2Space (FractionFieldGaloisGroup B) := krullTopology_t2
    rw [continuousOn_iff_isClosed]
    intro t ht
    obtain ⟨t', ht', e⟩ := continuousOn_iff_isClosed.1 hc.1 t ht
    refine ⟨(fun p : FractionFieldGaloisGroup B × FractionFieldGaloisGroup B => p.1 * p.2) '' ((Z : Set (FractionFieldGaloisGroup B)) ×ˢ (t' ∩ (N ∩ W))),
      ((hZ.isCompact.prod (ht'.inter (hN.inter hW)).isCompact).image (continuous_fst.mul continuous_snd)).isClosed, Set.ext fun g => ⟨fun hg => ⟨?_, hg.2⟩, ?_⟩⟩
    · obtain ⟨n, hn, h, hh, hw, rfl⟩ := dec g hg.2
      exact ⟨(n, h), ⟨hn, e.subset ⟨show c h ∈ t from key n hn h hh hw ▸ hg.1, hh, hw⟩⟩, rfl⟩
    · rintro ⟨⟨⟨n, h⟩, ⟨hn, hh⟩, rfl⟩, hg⟩
      exact ⟨show c' (n * h) ∈ t from (key n hn h hh.2.1 hh.2.2).symm ▸ (e.symm.subset hh).1, hg⟩
  · obtain ⟨n, hn1, h, hh, hw, rfl⟩ := dec g hg
    obtain ⟨n', hn', h', hh', hw', rfl⟩ := dec g' hg'
    rw [show n * h * (n' * h') = n * (h * n' * h⁻¹) * (h * h') by group, key _ (Z.mul_mem hn1 (hn h hh n' hn')) _ (N.mul_mem hh hh') (W.mul_mem hw hw'),
      key n hn1 h hh hw, key n' hn' h' hh' hw', hc.2.1 h ⟨hh, hw⟩ h' ⟨hh', hw'⟩, _root_.mul_inv_rev, map_mul, hρ _ (Z.inv_mem hn1), mul_one]
  · by_cases hg' : g ∈ N
    · rw [← mul_one g, key g (hJ g (hg.resolve_right fun h => h hg') hg') 1 N.one_mem W.one_mem]
      exact h2 c hc 1 Z.one_mem
    · exact if_neg hg'
  · by_cases hw : g ∈ W
    · simp only [Set.indicator_of_mem (show g ∈ (W : Set (FractionFieldGaloisGroup B)) from hw)]
      by_cases hg : g ∈ N
      · simpa using key 1 Z.one_mem g hg hw
      · exact (if_neg hg).trans (hc.2.2 g (Or.inr fun h => hg h.1)).symm
    · exact (Set.indicator_of_notMem hw _).trans (hc.2.2 g (Or.inr fun h => hw h.2)).symm
end PadicSections.G.FunctionFieldLanglands.SpecializationCocycleGluing
