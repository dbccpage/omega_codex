import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.Towers
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.Composition
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
import Gln.Functoriality.SmallRank.AutomorphicForms.ArthurClozel.StrongLifting
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.CharacterLPolynomials
import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.TwistsAndDuals
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.SeparatingCharacters
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
variable (I : In) (F : Fl)
theorem exists_cusp_cf_eq_of_rk_eq {k : Fld} [NumberField k] (σ : CF k) {n : ℕ} (hn : 0 < n) (e : σ.rk = n) :
    ∃ f : Cusp k (Fin n), cf f hn = σ := by
  obtain ⟨⟨m, f⟩, hm⟩ := σ
  change m = n at e; subst e; exact ⟨f, rfl⟩
include I in
theorem glob_sph {k : Fld} [NumberField k] (π : CF k) : ∀ᶠ u in cofinite, (π.f.loc u).Sph := by
  by_cases hne : Nonempty (Pl k)
  · obtain ⟨v⟩ := hne; exact (I.glob k π.rk π.f v π.2).2.2.2.2.2.2.2.2.2.2.2.2
  · exact Eventually.of_forall fun u => (hne ⟨u⟩).elim
include I in
theorem supp_ne {k : Fld} [NumberField k] (π : CF k) (w : Pl k) : supp (localComponentClass π.f w) ≠ 0 := by
  intro e
  have h0 : 0 < dm (localComponentClass π.f w) := by rw [(I.glob k π.rk π.f w π.2).2.2.2.1]; exact π.2
  have := rk_supp h0; rw [e] at this; simp [rk] at this; omega
include I in
theorem eq_singleton_of_isobaricSupport {k : Fld} [NumberField k] (L : Isob k) (hL : L ≠ 0) (w : Pl k) {a : Cl (ptV k w)}
    (e : isobaricSupport L w = {a}) : ∃ σ, L = {σ} := by
  obtain ⟨σ, hσ⟩ := Multiset.exists_mem_of_ne_zero hL
  obtain ⟨L', rfl⟩ := Multiset.exists_cons_of_mem hσ
  refine ⟨σ, ?_⟩
  by_contra hne
  have hL' : L' ≠ 0 := by rintro rfl; exact hne rfl
  obtain ⟨τ, hτ⟩ := Multiset.exists_mem_of_ne_zero hL'
  have c := congrArg Multiset.card e
  simp only [isobaricSupport, Multiset.cons_bind, Multiset.card_add, Multiset.card_singleton] at c
  have c1 := Multiset.card_pos.2 (supp_ne I σ w)
  have c2 : 0 < (L'.bind fun π => supp (localComponentClass π.f w)).card :=
    Multiset.card_pos.2 fun h0 => supp_ne I τ w (Multiset.le_zero.1 (h0 ▸ Multiset.le_bind _ hτ))
  omega
end AutomorphicTensorProduct
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
variable (I : In) (F : Fl)
theorem placesOverSet_mono {k : Fld} [NumberField k] {S T : Set (Pl k)} (h : S ⊆ T) : ovr S ⊆ ovr T :=
  fun _ ⟨m, v, hv, e⟩ => ⟨m, v, h hv, e⟩
theorem disjoint_ovr_singleton_of_notMem {k : Fld} [NumberField k] {v : Pl k} {T : Set (Pl k)} (h : v ∉ T) : Disjoint (ovr {v}) (ovr T) := by
  refine Set.disjoint_left.2 fun P ⟨_, v', hv', e⟩ ⟨_, u, hu, e'⟩ => h ?_
  rw [Set.mem_singleton_iff] at hv'; rw [hv'] at e
  have : v = u := HeightOneSpectrum.ext (e.symm.trans e')
  exact this ▸ hu
include I F in
theorem lift_single {k k' : Fld} [NumberField k] [IsCMField k] [NumberField k'] (hk : IsUnramifiedCMField k) {Bs} (t : Tower Bs k k')
    (h : k ≤ k') (π : CF k) (hπ : π.f.Unitary) (L : Isob k') (uL : Unit L) (wL : WBC h {π} L) (u : Pl k)
    (hu : SplitIn h u) (hc : Cu (localComponentClass π.f u)) : ∃ σ : CF k', L = {σ} ∧ σ.rk = π.rk := by
  have u1 : Unit {π} := fun _ m => by rw [Multiset.mem_singleton.1 m]; exact hπ
  obtain ⟨w, hw⟩ := AutomorphicTensorProduct.exists_placeUnder_eq h u
  have BM := ((baseChange_of_tower I F t hk).2 h).2.2 {π} L u1 uL wL w
  rw [hw] at BM
  have e0 : isobaricSupport {π} u = {localComponentClass π.f u} := by simp [isobaricSupport, hc.supp]
  obtain ⟨a', ha'⟩ := BM.2.one hu _ e0
  have hr : rank L = rank {π} := ((I.wops k k' h {π} {π} L L).2 wL).2.1
  have hL : L ≠ 0 := by
    rintro rfl; simp [rank] at hr; exact (π.2.ne' hr.symm).elim
  obtain ⟨σ, rfl⟩ := eq_singleton_of_isobaricSupport I L hL w ha'
  refine ⟨σ, rfl, ?_⟩
  simpa [rank] using hr
end AutomorphicTensorProduct
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
variable (I : In) (F : Fl)
include I F in
theorem hilbertNinetyPrincipalSeries_of_kill (kill : Kill) : HilbertNinetyPrincipalSeries := by
  intro k _ _ hk S B A hS hA hsc hyp X fX gX
  have hfin : {v : Pl k | ¬ SphI A v}.Finite := by
    refine Set.Finite.subset (Set.Finite.biUnion A.toFinset.finite_toSet fun π _ =>
      Filter.eventually_cofinite.1 (glob_sph I π)) ?_
    intro v hv
    simp only [SphI, Set.mem_ofPred_eq, not_forall] at hv
    obtain ⟨π, hπ, h⟩ := hv
    exact Set.mem_biUnion (Finset.mem_coe.2 (Multiset.mem_toFinset.2 hπ)) h
  have mem_bad : ∀ v, v ∈ hfin.toFinset ↔ ¬ SphI A v := fun v => by simp
  obtain ⟨k₁, _, _, s, σ, ξ, C, hok, hdj, hB, hSs⟩ := F.quad k X (B ∪ hfin.toFinset) S hk fX gX
  have hu₁ : IsUnramifiedCMField k₁ := hok.1
  have T1 : Tower (ovr {v | ¬ SphI A v}) k k₁ := Tower.step k k k₁ 2 s σ ξ C (Tower.refl k) Nat.prime_two hu₁ fun v => by
    by_cases hv : v ∈ hfin.toFinset
    · exact Or.inr (Or.inl (hB v (Finset.mem_union_right _ hv)).1)
    · exact (hok.2 v).elim Or.inl fun u => Or.inr (Or.inr ⟨u, disjoint_ovr_singleton_of_notMem (by simpa [mem_bad] using hv)⟩)
  have T0 : Tower ∅ k k₁ := Tower.step k k k₁ 2 s σ ξ C (Tower.refl k) Nat.prime_two hu₁ fun v =>
    (hok.2 v).elim Or.inl fun u => Or.inr (Or.inr ⟨u, Set.disjoint_empty _⟩)
  obtain ⟨A₁, hA₁, wA₁, -⟩ := I.bc k k₁ 2 s σ ξ C Nat.prime_two hk hu₁ A hA
  have hR₁ : ∀ w ∈ ovF C.le (hfin.toFinset \ S), Split w ∧ und C.le w ∉ S ∧ SplitIn C.le (und C.le w) := fun w hw => by
    have m := Finset.mem_sdiff.1 (mem_placesOver_finset_iff.1 hw)
    have hb := hB _ (Finset.mem_union_right _ m.1)
    exact ⟨hb.2 w rfl, m.2, hb.1⟩
  have disj₁ : Disjoint (ovF C.le (hfin.toFinset \ S)) (ovF C.le S) := Finset.disjoint_left.2 fun w h1 h2 =>
    (Finset.mem_sdiff.1 (mem_placesOver_finset_iff.1 h1)).2 (mem_placesOver_finset_iff.1 h2)
  have cst₁ : CSt (ovF C.le S) := conj_stable_placesOver hS
  have fX₁ : FiniteDimensional ℚ (X ⊔ k₁ : Fld) := IntermediateField.finiteDimensional_sup X k₁
  have gX₁ : GalOver k₁ (X ⊔ k₁) := galOver_sup C.le gX
  obtain ⟨k₂, _, _, h₂, A₂, hu₂, T2, hdj₂, hS₂, hA₂, wA₂, hPS⟩ :=
    hyp k₁ C.le A₁ _ _ (X ⊔ k₁) T0 hu₁ (fun w hw => (hB _ (Finset.mem_union_left _ hw)).2 w rfl) hA₁ wA₁ hR₁ disj₁
      cst₁ fX₁ gX₁
  have fX₂ : FiniteDimensional ℚ ((X ⊔ k₁) ⊔ k₂ : Fld) := IntermediateField.finiteDimensional_sup _ _
  obtain ⟨k₃, _, _, h₃, A₃, hu₃, T3, hdj₃, hS₃, hA₃, wA₃, hUnr⟩ := kill k₂ hu₂ (ovF h₂ (ovF C.le (hfin.toFinset \ S)))
    (ovF h₂ (ovF C.le S)) ((X ⊔ k₁) ⊔ k₂) A₂ hA₂
    (fun w hw => split_of_split_placeBelow h₂ w (hR₁ _ (mem_placesOver_finset_iff.1 hw)).1)
    (Finset.disjoint_left.2 fun w h1 h2 => Finset.disjoint_left.1 disj₁ (mem_placesOver_finset_iff.1 h1) (mem_placesOver_finset_iff.1 h2))
    (conj_stable_placesOver cst₁) fX₂ (galOver_sup h₂ gX₁) (fun w hw => hPS w (mem_placesOver_finset_iff.1 hw))
  have hsub1 : ovr {v | ¬ SphI A v} ⊆ ovr (↑(ovF C.le (hfin.toFinset \ S) ∪ ovF C.le S) : Set (Pl k₁)) := by
    rw [ovr_ovF_union_eq]
    refine placesOverSet_mono fun v hv => ?_
    by_cases hvS : v ∈ S
    · simp [hvS]
    · simp only [Set.mem_ofPred_eq] at hv; simp [hvS, hv]
  have T2' : Tower (ovr {v | ¬ SphI A v}) k₁ k₂ := (F.tower _ _ _ T2).2.2.1 _ hsub1
  have hsub2 : ovr {v | ¬ SphI A v} ⊆
      ovr (↑(ovF h₂ (ovF C.le (hfin.toFinset \ S)) ∪ ovF h₂ (ovF C.le S)) : Set (Pl k₂)) := by
    rw [ovr_ovF_union_eq]; exact hsub1
  have T3' : Tower (ovr {v | ¬ SphI A v}) k₂ k₃ := (F.tower _ _ _ T3).2.2.1 _ hsub2
  have T13 : Tower (ovr {v | ¬ SphI A v}) k k₃ := (F.tower _ _ _ T1).2.1 k₃ ((F.tower _ _ _ T2').2.1 k₃ T3')
  have h : k ≤ k₃ := (C.le.trans h₂).trans h₃
  have wA : WBC h A A₃ := isWeakBaseChange_trans I (C.le.trans h₂) h₃ (isWeakBaseChange_trans I C.le h₂ wA₁ wA₂) wA₃
  have hSp : ∀ v ∈ S, SplitIn h v := fun v hv =>
    splitIn_trans (C.le.trans h₂) h₃ v (splitIn_trans C.le h₂ v (hSs v hv) fun w e =>
      hS₂ w (mem_placesOver_finset_iff.2 (by rw [e]; exact hv))) fun w e => hS₃ w (mem_placesOver_finset_iff.2 (mem_placesOver_finset_iff.2 (by
        rw [AutomorphicTensorProduct.placeUnder_trans C.le h₂] at e; rw [e]; exact hv)))
  refine ⟨k₃, inferInstance, inferInstance, h, T13, disj_trans hdj (disj_trans hdj₂ hdj₃), hSp, fun π hπ => ?_⟩
  obtain ⟨u, huS, hcu⟩ := hsc π hπ
  obtain ⟨L, hLA, uL, wL⟩ := exists_isWeakBaseChange_le I (bct I F) hk T13 (Multiset.singleton_le.2 hπ) hA hA₃ wA
  obtain ⟨π', rfl, hrk⟩ := lift_single I F hk T13 h π (hA π hπ) L uL wL u (hSp u huS) hcu
  obtain ⟨f, hf⟩ := exists_cusp_cf_eq_of_rk_eq π' π.2 hrk
  subst hf
  refine ⟨f, uL _ (Multiset.mem_singleton_self _), wL, fun w hw => ?_⟩
  have gl := I.glob k₃ π.rk f w π.2
  have hU : UnrS (supp (localComponentClass f w)) → Fixes (f.loc w) (Iw w π.rk) := fun u => gl.2.2.2.2.2.2.2.2.2.2.2.1.1 u
  by_cases hb : und h w ∈ hfin.toFinset
  · have hw₂ : und h₃ w ∈ ovF h₂ (ovF C.le (hfin.toFinset \ S)) := by
      rw [mem_placesOver_finset_iff, mem_placesOver_finset_iff, ← AutomorphicTensorProduct.placeUnder_trans C.le h₂, ← AutomorphicTensorProduct.placeUnder_trans (C.le.trans h₂) h₃]; exact Finset.mem_sdiff.2 ⟨hb, hw⟩
    have hU3 := hUnr w hw₂
    have hle : supp (localComponentClass f w) ≤ isobaricSupport A₃ w := by
      have := isobaric_support_mono hLA w; simpa [isobaricSupport] using this
    refine ⟨hU fun a ha => hU3 a (Multiset.mem_of_le hle ha), Or.inl ?_⟩
    have hw1 : Split (und (h₂.trans h₃) w) := (hB _ (Finset.mem_union_right _ hb)).2 _ (AutomorphicTensorProduct.placeUnder_trans _ _ w).symm
    exact split_of_split_placeBelow (h₂.trans h₃) w hw1
  · have hsA : SphI A (und h w) := by simpa [mem_bad] using hb
    have u1 : Unit {π} := fun x m => by rw [Multiset.mem_singleton.1 m]; exact hA π hπ
    have hsph : SphI {cf f π.2} w := (((baseChange_of_tower I F T13 hk).2 h).2.2 {π} _ u1 uL wL w).1 fun x m => by
      rw [Multiset.mem_singleton.1 m]; exact hsA π hπ
    have hs : (f.loc w).Sph := hsph _ (Multiset.mem_singleton_self _)
    refine ⟨hU ?_, Or.inr hs⟩
    obtain ⟨-, Z, -, hZ⟩ := gl.2.2.2.2.2.2.2.2.2.1 hs
    rw [hZ]; intro a ha; obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 ha; exact ⟨z, rfl⟩
end AutomorphicTensorProduct
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
section half
variable {α : Type*} (c : α → α) (Tf : Finset α)
def hlf : Finset α := Tf.filter fun w => ¬ (c w ∈ Tf ∧ WellOrderingRel (c w) w)
theorem halfSet_subset : hlf c Tf ⊆ Tf := Finset.filter_subset _ _
theorem involution_mem_halfSet_of_not_mem {w} (hc : ∀ a, c (c a) = a) (hw : w ∈ Tf) (hn : w ∉ hlf c Tf) : c w ∈ hlf c Tf := by
  unfold hlf at hn ⊢; rw [Finset.mem_filter] at hn ⊢
  have h12 : c w ∈ Tf ∧ WellOrderingRel (c w) w := by by_contra h; exact hn ⟨hw, h⟩
  refine ⟨h12.1, fun h3 => ?_⟩
  rw [hc] at h3
  exact _root_.asymm h12.2 h3.2
theorem involution_not_mem_halfSet {w} (hc : ∀ a, c (c a) = a) (hne : c w ≠ w) (hw : w ∈ hlf c Tf) : c w ∉ hlf c Tf := by
  intro hcw
  simp only [hlf, Finset.mem_filter, hc] at hw hcw
  rcases trichotomous_of WellOrderingRel w (c w) with h | h | h
  · exact hcw.2 ⟨hw.1, h⟩
  · exact hne h.symm
  · exact hw.2 ⟨hcw.1, h⟩
theorem halfSet_nonempty (hc : ∀ a, c (c a) = a) (h : Tf.Nonempty) : (hlf c Tf).Nonempty := by
  obtain ⟨w, hw⟩ := h
  by_cases hn : w ∈ hlf c Tf
  · exact ⟨w, hn⟩
  · exact ⟨c w, involution_mem_halfSet_of_not_mem c Tf hc hw hn⟩
end half
def supportMeasure (W0 : ℕ) (ω ℓ : ∀ x : Pt, Multiset (Cl x) → ℕ) (x : Pt) (D : Multiset (Cl x)) : ℕ :=
  if ω x D = 0 then 0 else ω x D * (W0 + 2) + ℓ x D
theorem supportMeasure_lt_of_weight_lt {W0 : ℕ} {ω ℓ : ∀ x : Pt, Multiset (Cl x) → ℕ} {x y : Pt} {D : Multiset (Cl x)} {D' : Multiset (Cl y)}
    (h : ω y D' < ω x D) (hb : 0 < ω y D' → ℓ y D' ≤ W0 + 1) (hp : 0 < ω x D) : supportMeasure W0 ω ℓ y D' < supportMeasure W0 ω ℓ x D := by
  unfold supportMeasure
  rw [if_neg hp.ne']
  by_cases h0 : ω y D' = 0
  · rw [if_pos h0]; positivity
  · rw [if_neg h0]
    have := hb (Nat.pos_of_ne_zero h0)
    have : (ω y D' + 1) * (W0 + 2) ≤ ω x D * (W0 + 2) := Nat.mul_le_mul_right _ h
    nlinarith
theorem weight_pos_of_supportMeasure_pos {W0 : ℕ} {ω ℓ : ∀ x : Pt, Multiset (Cl x) → ℕ} {x : Pt} {D : Multiset (Cl x)}
    (h : 0 < supportMeasure W0 ω ℓ x D) : 0 < ω x D := by
  unfold supportMeasure at h; by_contra h0; push Not at h0; rw [if_pos (Nat.le_zero.1 h0)] at h; exact lt_irrefl _ h
theorem supportMeasure_mod_eq {W0 : ℕ} {ω ℓ : ∀ x : Pt, Multiset (Cl x) → ℕ} {x : Pt} {D : Multiset (Cl x)}
    (hp : 0 < ω x D) (hb : ℓ x D ≤ W0 + 1) : supportMeasure W0 ω ℓ x D % (W0 + 2) = ℓ x D := by
  unfold supportMeasure; rw [if_neg hp.ne', Nat.mul_add_mod_of_lt (by omega)]
theorem supportMeasure_div_eq {W0 : ℕ} {ω ℓ : ∀ x : Pt, Multiset (Cl x) → ℕ} {x : Pt} {D : Multiset (Cl x)}
    (hp : 0 < ω x D) (hb : ℓ x D ≤ W0 + 1) : supportMeasure W0 ω ℓ x D / (W0 + 2) = ω x D := by
  unfold supportMeasure; rw [if_neg hp.ne', Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
theorem weight_le_of_supportMeasure_le {W0 : ℕ} {ω ℓ : ∀ x : Pt, Multiset (Cl x) → ℕ} {x y : Pt} {D : Multiset (Cl x)} {D' : Multiset (Cl y)}
    (h : supportMeasure W0 ω ℓ y D' ≤ supportMeasure W0 ω ℓ x D) (hw : ω x D ≤ W0) (hb : 0 < ω x D → ℓ x D ≤ W0 + 1) : ω y D' ≤ W0 := by
  unfold supportMeasure at h
  by_contra hc; push Not at hc
  rw [if_neg (by omega : ω y D' ≠ 0)] at h
  by_cases h0 : ω x D = 0
  · rw [if_pos h0] at h; nlinarith
  · rw [if_neg h0] at h
    have := hb (Nat.pos_of_ne_zero h0)
    nlinarith
end AutomorphicTensorProduct
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
structure TowerInductionWeight where
  ω : ∀ x : Pt, Multiset (Cl x) → ℕ
  ℓ : ∀ x : Pt, Multiset (Cl x) → ℕ
  Inv : ∀ (k : Fld) [NumberField k] [IsCMField k], Finset (Pl k) → Isob k → Prop
  P : ∀ (k : Fld) [NumberField k] (w : Pl k), Multiset (Cl (ptV k w)) → Prop
abbrev TowerInductionWeight.om (g : TowerInductionWeight) {k : Fld} [NumberField k] (A : Isob k) (v : Pl k) : ℕ := g.ω (ptV k v) (isobaricSupport A v)
abbrev TowerInductionWeight.lp (g : TowerInductionWeight) {k : Fld} [NumberField k] (A : Isob k) (v : Pl k) : ℕ := g.ℓ (ptV k v) (isobaricSupport A v)
def UnramifiedCMCyclicStep (P : ∀ (k k' : Fld) [NumberField k] [NumberField k'] [IsCMField k] [IsCMField k'] (d : ℕ) (s : G) (σ : k' ≃+* k')
    (ξ : Hecke k), CycExt k k' d s σ ξ → Isob k → Isob k' → Prop) : Prop :=
  ∀ (k k' : Fld) [NumberField k] [NumberField k'] [IsCMField k] [IsCMField k'] (d : ℕ) (s : G) (σ : k' ≃+* k') (ξ : Hecke k)
    (C : CycExt k k' d s σ ξ) (A : Isob k) (A' : Isob k'), d.Prime → IsUnramifiedCMField k → IsUnramifiedCMField k' → Unit A → Unit A' →
    WBC C.le A A' → P k k' d s σ ξ C A A'
structure TowerInductionHypotheses (g : TowerInductionWeight) : Prop where
  pull : ∀ {x y : Pt} (c : y.K ≃+* x.K), AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso (c := c) → ∀ D : Multiset (Cl x),
    g.ω y (D.map (pull c.toRingHom)) = g.ω x D ∧ g.ℓ y (D.map (pull c.toRingHom)) = g.ℓ x D
  P0 : ∀ (k : Fld) [NumberField k] [IsCMField k] R (A : Isob k), g.Inv k R A → ∀ v ∈ R, g.om A v = 0 → g.P k v (isobaricSupport A v)
  adm : ∀ (k : Fld) [NumberField k] [IsCMField k] R (A : Isob k), IsUnramifiedCMField k → Unit A → g.Inv k R A → ∀ v ∈ R, 0 < g.om A v →
    (g.lp A v).Prime ∧ g.lp A v ≤ g.om A v + 1 ∧ ∃ η : Chr (ptV k v), Continuous η ∧ η ^ g.lp A v = 1 ∧ η ≠ 1 ∧
      ∀ (k' : Fld) [NumberField k'] [IsCMField k'] (s : G) (σ : k' ≃+* k') (ξ : Hecke k)
        (C : CycExt k k' (g.lp A v) s σ ξ) (A' : Isob k'), IsUnramifiedCMField k' → Unit A' → WBC C.le A A' → lch ξ v = η →
        ∀ w, BaseChangeAndInduction.ov C.le v = {w} → g.om A' w < g.om A v
  inv : UnramifiedCMCyclicStep fun k k' _ _ _ _ _ _ _ _ C A A' => ∀ R, g.Inv k R A → g.Inv k' (ovF C.le R) A'
  cv : UnramifiedCMCyclicStep fun k k' _ _ _ _ _ _ _ _ C A A' => ∀ R, g.Inv k R A → ∀ v ∈ R, ∀ w, BaseChangeAndInduction.ov C.le v = {w} →
    (g.om A' w < g.om A v ∨ (g.om A' w = g.om A v ∧ g.lp A' w = g.lp A v)) ∨
      (g.om A' w = g.om A' (cv w) ∧ g.lp A' w = g.lp A' (cv w))
section
variable {k k' : Fld} [NumberField k] [NumberField k'] [IsCMField k] [IsCMField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'}
  {ξ : Hecke k}
theorem ov_conjPlace_eq_singleton (C : CycExt k k' d s σ ξ) {u : Pl k} {w : Pl k'} (hu : BaseChangeAndInduction.ov C.le u = {w}) : BaseChangeAndInduction.ov C.le (cv u) = {cv w} := by
  ext w'
  rw [Finset.mem_singleton, AutomorphicTensorProduct.mem_placesOver₅]
  constructor
  · intro e
    have : cv w' ∈ BaseChangeAndInduction.ov C.le u := by rw [AutomorphicTensorProduct.mem_placesOver₅, placeBelow_conjPlace, e, conjPlace_conjPlace₂]
    rw [hu, Finset.mem_singleton] at this
    rw [← this, conjPlace_conjPlace₂]
  · rintro rfl
    have : w ∈ BaseChangeAndInduction.ov C.le u := by rw [hu]; exact Finset.mem_singleton_self w
    rw [placeBelow_conjPlace, AutomorphicTensorProduct.mem_placesOver₅.1 this]
end
theorem supportMeasure_congr {W0 : ℕ} {ω ℓ : ∀ x : Pt, Multiset (Cl x) → ℕ} {x y : Pt} {D : Multiset (Cl x)} {D' : Multiset (Cl y)}
    (h1 : ω y D' = ω x D) (h2 : ℓ y D' = ℓ x D) : supportMeasure W0 ω ℓ y D' = supportMeasure W0 ω ℓ x D := by
  unfold supportMeasure; rw [h1, h2]
end AutomorphicTensorProduct
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
abbrev TowerInductionWeight.mu (g : TowerInductionWeight) (W0 : ℕ) {k : Fld} [NumberField k] (A : Isob k) (w : Pl k) : ℕ :=
  supportMeasure W0 g.ω g.ℓ (ptV k w) (isobaricSupport A w)
def TowerInductionWeight.M (g : TowerInductionWeight) (W0 : ℕ) {k : Fld} [NumberField k] (R : Finset (Pl k)) (A : Isob k) : ℕ := R.sup (g.mu W0 A)
def TowerInductionWeight.MaximalWeightPlaceCard (g : TowerInductionWeight) (W0 : ℕ) {k : Fld} [NumberField k] (R : Finset (Pl k)) (A : Isob k) : ℕ :=
  (R.filter fun w => g.mu W0 A w = g.M W0 R A).card
variable (I : In) (F : Fl) {g : TowerInductionWeight} (H : TowerInductionHypotheses g)
include I F H in
theorem grind_step (W0 : ℕ) {k : Fld} [NumberField k] [IsCMField k] (hk : IsUnramifiedCMField k) (R S : Finset (Pl k)) (X : Fld)
    (A : Isob k) (hA : Unit A) (hR : ∀ v ∈ R, Split v) (hRS : Disjoint R S) (hS : CSt S) (fX : FiniteDimensional ℚ X)
    (gX : GalOver k X) (hI : g.Inv k R A) (hW : ∀ v ∈ R, g.om A v ≤ W0) (hm : 0 < g.M W0 R A) :
    ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k') (h : k ≤ k') (A' : Isob k'), IsUnramifiedCMField k' ∧
      Tower (ovr (↑(R ∪ S) : Set (Pl k))) k k' ∧ LinearlyDisjointFromGalois k k' X ∧ (∀ v ∈ S, SplitIn h v) ∧ Unit A' ∧ WBC h A A' ∧
      g.Inv k' (ovF h R) A' ∧ (∀ w ∈ ovF h R, g.om A' w ≤ W0) ∧
      (g.M W0 (ovF h R) A' < g.M W0 R A ∨
        (g.M W0 (ovF h R) A' = g.M W0 R A ∧ g.MaximalWeightPlaceCard W0 (ovF h R) A' < g.MaximalWeightPlaceCard W0 R A)) := by
  have hcc : ∀ a : Pl k, cv (cv a) = a := conjPlace_conjPlace₂
  have hmem_Tf : ∀ w ∈ R.filter (fun w => g.mu W0 A w = g.M W0 R A), w ∈ R ∧ g.mu W0 A w = g.M W0 R A :=
    fun w hw => Finset.mem_filter.1 hw
  have hpos : ∀ w ∈ R.filter (fun w => g.mu W0 A w = g.M W0 R A), 0 < g.om A w := fun w hw =>
    weight_pos_of_supportMeasure_pos (W0 := W0) (ℓ := g.ℓ) (lt_of_lt_of_eq hm (hmem_Tf w hw).2.symm)
  have hadm := fun w (hw : w ∈ R.filter (fun w => g.mu W0 A w = g.M W0 R A)) =>
    H.adm k R A hk hA hI w (hmem_Tf w hw).1 (hpos w hw)
  have hlw : ∀ w ∈ R.filter (fun w => g.mu W0 A w = g.M W0 R A), g.lp A w = g.M W0 R A % (W0 + 2) := fun w hw => by
    rw [← (hmem_Tf w hw).2]
    exact (supportMeasure_mod_eq (hpos w hw) ((hadm w hw).2.1.trans (by have := hW w (hmem_Tf w hw).1; omega))).symm
  have hRne : R.Nonempty := by
    by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0
    simp [TowerInductionWeight.M, h0] at hm
  obtain ⟨w0, hw0R, hw0⟩ := Finset.exists_mem_eq_sup R hRne (g.mu W0 A)
  generalize hTf : R.filter (fun w => g.mu W0 A w = g.M W0 R A) = Tf at hmem_Tf hpos hadm hlw
  have hTfR : Tf ⊆ R := hTf ▸ Finset.filter_subset _ _
  have hTfne : Tf.Nonempty := ⟨w0, hTf ▸ Finset.mem_filter.2 ⟨hw0R, by rw [TowerInductionWeight.M] at *; exact hw0.symm⟩⟩
  obtain ⟨m, hm0⟩ : ∃ m, g.M W0 R A = m := ⟨_, rfl⟩
  rw [hm0] at hm hmem_Tf hlw hTf
  rw [hm0]
  obtain ⟨t0, ht0⟩ := halfSet_nonempty cv Tf hcc hTfne
  have hTTf : hlf cv Tf ⊆ Tf := halfSet_subset cv Tf
  have hℓ0 : (m % (W0 + 2)).Prime := hlw t0 (hTTf ht0) ▸ (hadm t0 (hTTf ht0)).1
  have hη : ∀ v ∈ hlf cv Tf, ∃ η : Chr (ptV k v), Continuous η ∧ η ^ (m % (W0 + 2)) = 1 ∧ η ≠ 1 ∧
      ∀ (k' : Fld) [NumberField k'] [IsCMField k'] (s : G) (σ : k' ≃+* k') (ξ : Hecke k)
        (C : CycExt k k' (m % (W0 + 2)) s σ ξ) (A' : Isob k'), IsUnramifiedCMField k' → Unit A' → WBC C.le A A' → lch ξ v = η →
        ∀ w, BaseChangeAndInduction.ov C.le v = {w} → g.om A' w < g.om A v := fun v hv => by
    have := (hadm v (hTTf hv)).2.2
    rw [hlw v (hTTf hv)] at this
    exact this
  let ηf : ∀ v : Pl k, Chr (ptV k v) := fun v => if h : v ∈ hlf cv Tf then (hη v h).choose else 1
  have hηT : ∀ v (h : v ∈ hlf cv Tf), ηf v = (hη v h).choose := fun v h => dif_pos h
  have hηN : ∀ v, v ∉ hlf cv Tf → ηf v = 1 := fun v h => dif_neg h
  have hcvS : ∀ v ∈ R, cv v ∉ S := fun v hv hc =>
    Finset.disjoint_left.1 hRS hv (by rw [← hcc v]; exact hS _ hc)
  have hTR : ∀ v ∈ hlf cv Tf, v ∈ R := fun v hv => hTfR (hTTf hv)
  have hTRs : ∀ v ∈ hlf cv Tf, v ∈ (R \ (hlf cv Tf).image cv) ∪ S := fun v hv =>
    Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hTR v hv, fun hc => by
      obtain ⟨u, hu, e⟩ := Finset.mem_image.1 hc
      exact involution_not_mem_halfSet cv Tf hcc (hR u (hTR u hu)) hu (e ▸ hv)⟩)
  obtain ⟨k', _, _, s, σ, ξ, C, hok, hdj, hloc⟩ := F.a21 k (m % (W0 + 2)) X ((R \ (hlf cv Tf).image cv) ∪ S) ηf hk hℓ0 fX gX
    fun v hv => by
      by_cases hvT : v ∈ hlf cv Tf
      · obtain ⟨c1, c2, c3, -⟩ := (hη v hvT).choose_spec
        rw [hηT v hvT]
        refine ⟨c1, c2, fun _ => ⟨hR v (hTR v hvT), fun hc => ?_⟩⟩
        rcases Finset.mem_union.1 hc with hc | hc
        · exact (Finset.mem_sdiff.1 hc).2 (Finset.mem_image_of_mem cv hvT)
        · exact hcvS v (hTR v hvT) hc
      · rw [hηN v hvT]
        refine ⟨?_, by ext u; simp, fun h => (h rfl).elim⟩
        exact continuous_const.congr fun u => (MonoidHom.one_apply u).symm
  have hu' : IsUnramifiedCMField k' := hok.1
  have hsp : ∀ v ∈ (R \ (hlf cv Tf).image cv) ∪ S, v ∉ hlf cv Tf → SplitIn C.le v := fun v hv hvT =>
    (splitIn_iff F.places C hℓ0 v).2 (by show ξ.loc v = 1; rw [hloc v hv, hηN v hvT]; rfl)
  have hns : ∀ v ∈ hlf cv Tf, ∃ w, BaseChangeAndInduction.ov C.le v = {w} := fun v hv =>
    (not_splitIn_iff_placesOver_eq_singleton F.places C hℓ0 v).1 fun hs => (hη v hv).choose_spec.2.2.1 (by
      rw [← hηT v hv, ← hloc v (hTRs v hv)]; exact (splitIn_iff F.places C hℓ0 v).1 hs)
  obtain ⟨A', hA', wA', xA'⟩ := I.bc k k' (m % (W0 + 2)) s σ ξ C hℓ0 hk hu' A hA
  have hI' := H.inv k k' (m % (W0 + 2)) s σ ξ C A A' hℓ0 hk hu' hA hA' wA' R hI
  have T1 : Tower (ovr (↑(R ∪ S) : Set (Pl k))) k k' :=
    Tower.step k k k' (m % (W0 + 2)) s σ ξ C (Tower.refl k) hℓ0 hu' fun v => by
      by_cases hvR : v ∈ R
      · exact Or.inl (hR v hvR)
      by_cases hvS : v ∈ S
      · exact Or.inr (Or.inl (hsp v (Finset.mem_union_right _ hvS) fun h => hvR (hTR v h)))
      exact (hok.2 v).elim Or.inl fun u => Or.inr (Or.inr ⟨u, disjoint_ovr_singleton_of_notMem (by simp [hvR, hvS])⟩)
  have caseT : ∀ w, und C.le w ∈ hlf cv Tf → g.om A' w < g.om A (und C.le w) ∧ g.mu W0 A' w < m := fun w hw => by
    obtain ⟨w₀, hw₀⟩ := hns _ hw
    have hww : BaseChangeAndInduction.ov C.le (und C.le w) = {w} := by
      have : w ∈ BaseChangeAndInduction.ov C.le (und C.le w) := AutomorphicTensorProduct.mem_placesOver₅.2 rfl
      rw [hw₀, Finset.mem_singleton] at this; rw [hw₀, this]
    have hlt := (hη _ hw).choose_spec.2.2.2 k' s σ ξ C A' hu' hA' wA'
      (by rw [← hηT _ hw]; exact hloc _ (hTRs _ hw)) w hww
    refine ⟨hlt, ?_⟩
    have hmu : g.mu W0 A (und C.le w) = m := (hmem_Tf _ (hTTf hw)).2
    rw [← hmu]
    refine supportMeasure_lt_of_weight_lt hlt (fun hp => ?_) (hpos _ (hTTf hw))
    show g.lp A' w ≤ W0 + 1
    have := (H.adm k' _ A' hu' hA' hI' w (mem_placesOver_finset_iff.2 (hTR _ hw)) hp).2.1
    have := hW _ (hTR _ hw); omega
  have hbnd : ∀ w ∈ ovF C.le R, 0 < g.om A' w → g.om A' w ≤ W0 → g.lp A' w ≤ W0 + 1 := fun w hw hp h0 => by
    have := (H.adm k' _ A' hu' hA' hI' w hw hp).2.1; omega
  have key : ∀ w ∈ ovF C.le R, g.om A' w ≤ W0 ∧ g.mu W0 A' w ≤ m ∧
      (g.mu W0 A' w = m → und C.le w ∈ Tf ∧ und C.le w ∉ hlf cv Tf) := by
    intro w hw
    have hvR : und C.le w ∈ R := mem_placesOver_finset_iff.1 hw
    have hle : g.mu W0 A (und C.le w) ≤ m := le_of_le_of_eq (Finset.le_sup (f := g.mu W0 A) hvR) hm0
    have hWv := hW _ hvR
    by_cases hvT : und C.le w ∈ hlf cv Tf
    · obtain ⟨h1, h2⟩ := caseT w hvT
      exact ⟨by omega, h2.le, fun e => absurd e h2.ne⟩
    by_cases hvc : und C.le w ∈ (hlf cv Tf).image cv
    · obtain ⟨u, hu, hcu⟩ := Finset.mem_image.1 hvc
      obtain ⟨w₀, hw₀⟩ := hns u hu
      have hov : BaseChangeAndInduction.ov C.le (und C.le w) = {w} := by
        have h1 := ov_conjPlace_eq_singleton C hw₀; rw [hcu] at h1
        have : w ∈ BaseChangeAndInduction.ov C.le (und C.le w) := AutomorphicTensorProduct.mem_placesOver₅.2 rfl
        rw [h1, Finset.mem_singleton] at this; rw [h1, this]
      have hcw : und C.le (cv w) = u := by rw [placeBelow_conjPlace, ← hcu, conjPlace_conjPlace₂]
      rcases H.cv k k' (m % (W0 + 2)) s σ ξ C A A' hℓ0 hk hu' hA hA' wA' R hI _ hvR w hov with
        (hlt | ⟨e1, e2⟩) | ⟨e1, e2⟩
      · have hp : 0 < g.om A (und C.le w) := by omega
        have hl : g.mu W0 A' w < g.mu W0 A (und C.le w) := supportMeasure_lt_of_weight_lt (W0 := W0) hlt (fun hp' => hbnd w hw hp' (by omega)) hp
        exact ⟨by omega, by omega, fun e => by omega⟩
      · have hmu : g.mu W0 A' w = g.mu W0 A (und C.le w) := supportMeasure_congr e1 e2
        refine ⟨by omega, hmu ▸ hle, fun e => ⟨?_, hvT⟩⟩
        rw [← hTf]; exact Finset.mem_filter.2 ⟨hvR, by rw [← hmu, e]⟩
      · obtain ⟨c1, c2⟩ := caseT (cv w) (hcw ▸ hu)
        have hmu : g.mu W0 A' w = g.mu W0 A' (cv w) := supportMeasure_congr e1 e2
        have hWu := hW _ (hTR u hu)
        rw [hcw] at c1
        exact ⟨by omega, by omega, fun e => by omega⟩
    · have hRs : und C.le w ∈ (R \ (hlf cv Tf).image cv) ∪ S := Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hvR, hvc⟩)
      have hs := hsp _ hRs hvT
      obtain ⟨e, he⟩ := exists_isSplitCompletionIso_of_splitIn F.places C hℓ0 rfl hs
      have hx := xA' _ w e he
      obtain ⟨p1, p2⟩ := H.pull e.symm (TP_of_split_place F.places C hℓ0 rfl hs he).symm (isobaricSupport A (und C.le w))
      have e1 : g.om A' w = g.om A (und C.le w) := by show g.ω _ (isobaricSupport A' w) = _; rw [hx]; exact p1
      have e2 : g.lp A' w = g.lp A (und C.le w) := by show g.ℓ _ (isobaricSupport A' w) = _; rw [hx]; exact p2
      have hmu : g.mu W0 A' w = g.mu W0 A (und C.le w) := supportMeasure_congr e1 e2
      refine ⟨by omega, hmu ▸ hle, fun hm' => ?_⟩
      have hvTf : und C.le w ∈ Tf := by rw [← hTf]; exact Finset.mem_filter.2 ⟨hvR, by rw [← hmu, hm']⟩
      exact absurd (Finset.mem_image.2 ⟨cv (und C.le w), involution_mem_halfSet_of_not_mem cv Tf hcc hvTf hvT, conjPlace_conjPlace₂ _⟩) hvc
  refine ⟨k', inferInstance, inferInstance, C.le, A', hu', T1, hdj,
    fun v hv => hsp v (Finset.mem_union_right _ hv) fun h => Finset.disjoint_left.1 hRS (hTR v h) hv,
    hA', wA', hI', fun w hw => (key w hw).1, ?_⟩
  have hM' : g.M W0 (ovF C.le R) A' ≤ m := Finset.sup_le fun w hw => (key w hw).2.1
  rcases lt_or_eq_of_le hM' with hlt | heq
  · exact Or.inl hlt
  refine Or.inr ⟨heq, ?_⟩
  unfold TowerInductionWeight.MaximalWeightPlaceCard; rw [heq, hm0, hTf]
  calc ((ovF C.le R).filter fun w => g.mu W0 A' w = m).card ≤ (Tf \ hlf cv Tf).card := by
        refine Finset.card_le_card_of_injOn (und C.le) (fun w hw => ?_) (fun w₁ hw₁ w₂ hw₂ e => ?_)
        · obtain ⟨hw, he⟩ := Finset.mem_filter.1 hw
          obtain ⟨a, b⟩ := (key w hw).2.2 he
          exact Finset.mem_sdiff.2 ⟨a, b⟩
        · obtain ⟨hw₁, he₁⟩ := Finset.mem_filter.1 hw₁
          obtain ⟨a, b⟩ := (key w₁ hw₁).2.2 he₁
          have hcT := involution_mem_halfSet_of_not_mem cv Tf hcc a b
          obtain ⟨w₀, hw₀⟩ := hns _ hcT
          have h1 := ov_conjPlace_eq_singleton C hw₀; rw [conjPlace_conjPlace₂] at h1
          have m1 : w₁ ∈ BaseChangeAndInduction.ov C.le (und C.le w₁) := AutomorphicTensorProduct.mem_placesOver₅.2 rfl
          have m2 : w₂ ∈ BaseChangeAndInduction.ov C.le (und C.le w₁) := AutomorphicTensorProduct.mem_placesOver₅.2 e.symm
          rw [h1, Finset.mem_singleton] at m1 m2; rw [m1, m2]
    _ < Tf.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.sdiff_subset, fun e =>
        (Finset.mem_sdiff.1 (e.symm ▸ hTTf ht0 : t0 ∈ Tf \ hlf cv Tf)).2 ht0⟩)
end AutomorphicTensorProduct
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
theorem isWeakBaseChange_le_rfl {k : Fld} [NumberField k] (A : Isob k) : WBC le_rfl A A := Eventually.of_forall fun w => by
  have e : und (le_refl k) w = w := AutomorphicTensorProduct.placeUnder_refl₃ w
  rw [e, fd_refl]; simp
theorem weight_eq_zero_of_supportMeasure_eq_zero {W0 : ℕ} {ω ℓ : ∀ x : Pt, Multiset (Cl x) → ℕ} {x : Pt} {D : Multiset (Cl x)}
    (h : supportMeasure W0 ω ℓ x D = 0) : ω x D = 0 := by
  unfold supportMeasure at h; by_contra h0; rw [if_neg h0] at h; have : 0 < ω x D := Nat.pos_of_ne_zero h0; nlinarith
variable (I : In) (F : Fl) {g : TowerInductionWeight} (H : TowerInductionHypotheses g)
include I F H in
theorem grind_aux (W0 M : ℕ) : ∀ Cn : ℕ, ∀ (k : Fld) [NumberField k] [IsCMField k] (R S : Finset (Pl k)) (X : Fld)
    (A : Isob k), IsUnramifiedCMField k → Unit A → (∀ v ∈ R, Split v) → Disjoint R S → CSt S → FiniteDimensional ℚ X →
    GalOver k X → g.Inv k R A → (∀ v ∈ R, g.om A v ≤ W0) → g.M W0 R A = M → g.MaximalWeightPlaceCard W0 R A = Cn →
    Up R S X A g.P := by
  induction M using Nat.strong_induction_on with
  | _ M IHM =>
  intro Cn
  induction Cn using Nat.strong_induction_on with
  | _ Cn IHC =>
  intro k _ _ R S X A hk hA hR hRS hS fX gX hI hW hM hC
  by_cases hm : M = 0
  · refine up_refl hk hA (isWeakBaseChange_le_rfl A) fun v hv => H.P0 k R A hI v hv (weight_eq_zero_of_supportMeasure_eq_zero (W0 := W0) (ℓ := g.ℓ) ?_)
    have : g.mu W0 A v ≤ g.M W0 R A := Finset.le_sup (f := g.mu W0 A) hv
    rw [hM, hm] at this; exact Nat.le_zero.1 this
  obtain ⟨k', _, _, h, A', hu', T1, hdj, hSs, hA', wA', hI', hW', hdec⟩ :=
    grind_step I F H W0 hk R S X A hA hR hRS hS fX gX hI hW (by omega)
  have fX' : FiniteDimensional ℚ (X ⊔ k' : Fld) := IntermediateField.finiteDimensional_sup X k'
  have hR' : ∀ v ∈ ovF h R, Split v := fun w hw => split_of_split_placeBelow h w (hR _ (mem_placesOver_finset_iff.1 hw))
  have hRS' : Disjoint (ovF h R) (ovF h S) := Finset.disjoint_left.2 fun w h1 h2 =>
    Finset.disjoint_left.1 hRS (mem_placesOver_finset_iff.1 h1) (mem_placesOver_finset_iff.1 h2)
  have U : Up (ovF h R) (ovF h S) (X ⊔ k') A' g.P := by
    rcases hdec with hlt | ⟨heq, hlt⟩
    · exact IHM _ (hM ▸ hlt) _ k' (ovF h R) (ovF h S) (X ⊔ k') A' hu' hA' hR' hRS' (conj_stable_placesOver hS) fX'
        (galOver_sup h gX) hI' hW' rfl rfl
    · exact IHC _ (hC ▸ hlt) k' (ovF h R) (ovF h S) (X ⊔ k') A' hu' hA' hR' hRS' (conj_stable_placesOver hS) fX'
        (galOver_sup h gX) hI' hW' (heq.trans hM) rfl
  exact up_trans I T1 fX gX hdj hSs wA' U
include I F H in
theorem grind (W0 : ℕ) {k : Fld} [NumberField k] [IsCMField k] (hk : IsUnramifiedCMField k) (R S : Finset (Pl k)) (X : Fld)
    (A : Isob k) (hA : Unit A) (hR : ∀ v ∈ R, Split v) (hRS : Disjoint R S) (hS : CSt S) (fX : FiniteDimensional ℚ X)
    (gX : GalOver k X) (hI : g.Inv k R A) (hW : ∀ v ∈ R, g.om A v ≤ W0) : Up R S X A g.P :=
  grind_aux I F H W0 _ _ k R S X A hk hA hR hRS hS fX gX hI hW rfl rfl
include I F H in
theorem grind' {k : Fld} [NumberField k] [IsCMField k] (hk : IsUnramifiedCMField k) (R S : Finset (Pl k)) (X : Fld)
    (A : Isob k) (hA : Unit A) (hR : ∀ v ∈ R, Split v) (hRS : Disjoint R S) (hS : CSt S) (fX : FiniteDimensional ℚ X)
    (gX : GalOver k X) (hI : g.Inv k R A) : Up R S X A g.P :=
  grind I F H (R.sup (g.om A)) hk R S X A hA hR hRS hS fX gX hI fun v hv => Finset.le_sup (f := g.om A) hv
end AutomorphicTensorProduct
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction
variable {k : Fld} [NumberField k]
theorem galoisConj_galoisConj₂ (σ τ : k ≃+* k) (A : Isob k) : cjI σ (cjI τ A) = cjI (τ * σ) A := by
  simp only [BaseChangeAndInduction.cjI, Multiset.map_map, Function.comp_def]
  exact Multiset.map_congr rfl fun π _ => by rw [BaseChangeAndInduction.TwistActionPoleCount.cusp_conj_conj]
theorem galoisConj_one (A : Isob k) : cjI 1 A = A := by
  simp only [BaseChangeAndInduction.cjI]
  refine (Multiset.map_congr rfl fun π _ => ?_).trans (Multiset.map_id' A)
  rw [BaseChangeAndInduction.TwistActionPoleCount.cusp_conj_one]; rfl
theorem unitary_galoisConj_of_unitary (σ : k ≃+* k) {A : Isob k} (hA : Unit A) : Unit (cjI σ A) := fun π hπ => by
  obtain ⟨π0, h0, rfl⟩ := Multiset.mem_map.1 hπ; exact AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary (hA π0 h0) σ
variable [IsCMField k]
theorem conj_sq : (IsCMField.complexConj k).toRingEquiv * (IsCMField.complexConj k).toRingEquiv = 1 :=
  RingEquiv.ext fun x => IsCMField.complexConj_apply_apply _ x
theorem complexConj_add_complexConj (A : Isob k) : cjI (IsCMField.complexConj k).toRingEquiv (A + cjI (IsCMField.complexConj k).toRingEquiv A) =
    A + cjI (IsCMField.complexConj k).toRingEquiv A := by
  rw [BaseChangeAndInduction.cjI, Multiset.map_add, ← BaseChangeAndInduction.cjI, ← BaseChangeAndInduction.cjI, galoisConj_galoisConj₂, conj_sq, galoisConj_one, add_comm]
end AutomorphicTensorProduct
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
def stp (x : Pt) (D : Multiset (Cl x)) : Set ℕ :=
  {p | p.Prime ∧ ∃ a ∈ D, ∃ η : Chr x, Continuous η ∧ tw η a = a ∧ η ≠ 1 ∧ η ^ p = 1}
def noSelfTwistData (C : ℕ) : TowerInductionWeight where
  ω x D := if NoSelfTwist D then 0 else mu D
  ℓ x D := sInf (stp x D)
  Inv k _ _ R A := (∀ v ∈ R, ResidueCardCongruentOne₂ C v) ∧ cjI (IsCMField.complexConj k).toRingEquiv A = A
  P k _ w D := ResidueCardCongruentOne₂ C w ∧ NoSelfTwist D
end AutomorphicTensorProduct
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction BaseChangeAndInduction.QuadraticCharacterInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
section
variable {x y : Pt}
def UnramifiedCharacters₅ (x : Pt) : Subgroup (Chr x) where
  carrier := {χ | Unr χ}
  mul_mem' := unr_mul
  one_mem' := ⟨0, (nu_zero x).symm⟩
  inv_mem' := unr_inv
instance : (UnramifiedCharacters₅ x).Normal := ⟨fun n hn g => by
  have e : g * n * g⁻¹ = n := by ext u; simp
  rwa [e]⟩
def uo (χ : Chr x) : ℕ := orderOf (QuotientGroup.mk χ : Chr x ⧸ UnramifiedCharacters₅ x)
theorem uo_dvd_iff_unr_pow {χ : Chr x} {n : ℕ} : uo χ ∣ n ↔ Unr (χ ^ n) := by
  unfold uo
  rw [orderOf_dvd_iff_pow_eq_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  rfl
theorem cont_pow {χ : Chr x} (hc : Continuous χ) (n : ℕ) : Continuous (χ ^ n : Chr x) :=
  (hc.pow n).congr fun u => (MonoidHom.pow_apply χ n u).symm
theorem cont_mul {χ χ' : Chr x} (hc : Continuous χ) (hc' : Continuous χ') : Continuous (χ * χ' : Chr x) :=
  (hc.mul hc').congr fun u => (MonoidHom.mul_apply χ χ' u).symm
theorem unr_pow_ex {χ : Chr x} (hc : Continuous χ) : ∃ n, 0 < n ∧ Unr (χ ^ n) := by
  obtain ⟨z, hz⟩ := exists_q x (χ (SymplecticTransfer.unif x.v)).ne_zero
  set φ : Chr x := χ * (nu x z)⁻¹ with hφ
  have hν : ((nu x z (SymplecticTransfer.unif x.v) : ℂˣ) : ℂ) = χ (SymplecticTransfer.unif x.v) := by rw [nu_unif]; exact hz
  have hνu : nu x z (SymplecticTransfer.unif x.v) = χ (SymplecticTransfer.unif x.v) := Units.ext hν
  have hφc : Continuous φ := by
    rw [hφ, nu_inv]; exact cont_mul hc (E.continuous_normQuasicharacter _)
  have hp : SymplecticTransfer.unif x.v ∈ φ.ker := by
    rw [MonoidHom.mem_ker, hφ, MonoidHom.mul_apply, MonoidHom.inv_apply, hνu, mul_inv_cancel]
  obtain ⟨m, hm⟩ := WeilDeligneTheory.F.exists_principalUnits_le_ker φ hφc
  have hop : IsOpen (φ.ker : Set (x.Kˣ)) :=
    Subgroup.isOpen_mono (H₁ := WeilDeligneTheory.F.PrincipalUnits₅ x.v m) (fun a ha => MonoidHom.mem_ker.2 (hm a ha)) (WeilDeligneTheory.F.isOpen_principalUnits₃ x.v m)
  have hfi : φ.ker.FiniteIndex := WeilDeligneTheory.F.finiteIndex_of_isOpen_of_uniformizer_mem₂ hop (LocalCoefficients.Loc.od_uniformizer x) hp
  refine ⟨φ.ker.index, Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero, unr_iff.2 fun u hu => ?_⟩
  have e : χ u = φ u := by
    rw [hφ, MonoidHom.mul_apply, MonoidHom.inv_apply, BaseChangeAndInduction.QuadraticCharacterInduction.nu_unit z hu, inv_one, mul_one]
  rw [MonoidHom.pow_apply, e, ← map_pow]
  exact MonoidHom.mem_ker.1 (Subgroup.pow_index_mem _ u)
theorem uo_pos_of_continuous {χ : Chr x} (hc : Continuous χ) : 0 < uo χ := by
  obtain ⟨n, hn, hu⟩ := unr_pow_ex hc
  exact Nat.pos_of_dvd_of_pos (uo_dvd_iff_unr_pow.2 hu) hn
theorem exists_eq_nu_of_unitOrder_eq_one {χ : Chr x} (h : uo χ = 1) : ∃ z, χ = nu x z := by
  have : Unr (χ ^ 1) := uo_dvd_iff_unr_pow.1 (h ▸ dvd_rfl)
  rwa [pow_one] at this
theorem uo_cU_of_TP {c : y.K ≃+* x.K} (h : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso (c := c)) (χ : Chr x) : uo (cU c χ) = uo χ := by
  have key : ∀ (x y : Pt) (c : y.K ≃+* x.K), AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso (c := c) → ∀ (φ : Chr x), Unr φ → Unr (cU c φ) := by
    rintro x y c h φ ⟨z, rfl⟩
    exact ⟨z, nu_pull h z⟩
  have hu : ∀ u, Units.map c.toRingHom.toMonoidHom (Units.map c.symm.toRingHom.toMonoidHom u) = u := fun u => by
    ext; simp
  refine Nat.dvd_antisymm (uo_dvd_iff_unr_pow.2 ?_) (uo_dvd_iff_unr_pow.2 ?_)
  · have := key x y c h _ (uo_dvd_iff_unr_pow.1 (dvd_refl (uo χ)))
    exact this
  · have := key y x c.symm h.symm _ (uo_dvd_iff_unr_pow.1 (dvd_refl (uo (cU c χ))))
    have e : cU c.symm ((cU c χ) ^ uo (cU c χ)) = χ ^ uo (cU c χ) := by
      ext u
      simp only [cU, MonoidHom.comp_apply, MonoidHom.pow_apply, hu]
    rwa [e] at this
def ou (a : Cl x) : ℕ := if h : ∃ χ : Chr x, Continuous χ ∧ a = ch χ then uo h.choose else 1
theorem ou_ch_eq_uo {χ : Chr x} (hc : Continuous χ) : ou (ch χ) = uo χ := by
  have h : ∃ χ' : Chr x, Continuous χ' ∧ ch χ = ch χ' := ⟨χ, hc, rfl⟩
  unfold ou
  rw [dif_pos h, ← charClass_injective h.choose_spec.2]
theorem ou_pull_of_TP {c : y.K ≃+* x.K} (h : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso (c := c)) (a : Cl x) : ou (pull c.toRingHom a) = ou a := by
  by_cases ha : ∃ χ : Chr x, Continuous χ ∧ a = ch χ
  · obtain ⟨χ, hc, rfl⟩ := ha
    have hc' : Continuous (cU c χ) := hc.comp (units_map_cont h)
    rw [pull_character_class, ou_ch_eq_uo hc, ou_ch_eq_uo hc', uo_cU_of_TP h]
  · have hb : ¬ ∃ ψ : Chr y, Continuous ψ ∧ pull c.toRingHom a = ch ψ := by
      rintro ⟨ψ, hψ, e⟩
      have hc' : Continuous (cU c.symm ψ) := hψ.comp (units_map_cont h.symm)
      refine ha ⟨cU c.symm ψ, hc', pull_inj c ?_⟩
      have hu : ∀ u, Units.map c.symm.toRingHom.toMonoidHom (Units.map c.toRingHom.toMonoidHom u) = u := fun u => by
        ext; simp
      rw [e, pull_character_class]
      congr 1
      ext u
      simp only [cU, MonoidHom.comp_apply, hu]
    unfold ou
    rw [dif_neg ha, dif_neg hb]
def unitOrderWeight (x : Pt) (D : Multiset (Cl x)) : ℕ := (D.map fun a => ou a - 1).sum
def leastPrimeDvdOrder (x : Pt) (D : Multiset (Cl x)) : ℕ := sInf {p | p.Prime ∧ ∃ a ∈ D, p ∣ ou a}
theorem quadraticStep_pull {c : y.K ≃+* x.K} (h : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso (c := c)) (D : Multiset (Cl x)) :
    unitOrderWeight y (D.map (pull c.toRingHom)) = unitOrderWeight x D ∧ leastPrimeDvdOrder y (D.map (pull c.toRingHom)) = leastPrimeDvdOrder x D := by
  refine ⟨?_, ?_⟩
  · simp only [unitOrderWeight, Multiset.map_map, Function.comp_def, ou_pull_of_TP h]
  · unfold leastPrimeDvdOrder
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq, Multiset.mem_map, exists_exists_and_eq_and, ou_pull_of_TP h]
end
end AutomorphicTensorProduct
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction BaseChangeAndInduction.QuadraticCharacterInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
theorem mul_inv_pow_eq_one_of_pow_eq {G : Type*} [CommGroup G] {a b : G} {n : ℕ} (h : a ^ n = b ^ n) : (a * b⁻¹) ^ n = 1 := by
  rw [mul_pow, inv_pow, h, mul_inv_cancel]
theorem pow_eq_mul_inv_pow_mul_pow {G : Type*} [CommGroup G] (a b : G) (n : ℕ) : a ^ n = (a * b⁻¹) ^ n * b ^ n := by
  rw [mul_pow, inv_pow, inv_mul_cancel_right]
section
variable {x y : Pt}
theorem nu_npow (x : Pt) (t : ℂ) (n : ℕ) : (nu x t ^ n : Chr x) = nu x (n * t) := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, nu_zero]; exact pow_zero (nu x t)
  | succ n ih =>
    calc (nu x t ^ (n + 1) : Chr x) = nu x t ^ n * nu x t := pow_succ (nu x t) n
      _ = nu x (n * t) * nu x t := by rw [ih]
      _ = nu x ((n + 1 : ℕ) * t) := by rw [← nu_add]; congr 1; push_cast; ring
theorem exists_pow_eq_prime_order_mul_nu {χ : Chr x} (hc : Continuous χ) {l : ℕ} (hl : l.Prime) (hd : l ∣ uo χ) :
    ∃ (η : Chr x) (s : ℂ), Continuous η ∧ η ^ l = 1 ∧ η ≠ 1 ∧ χ ^ (uo χ / l) = η * nu x s := by
  have ho := uo_pos_of_continuous hc
  obtain ⟨m, hm⟩ := hd
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hm; omega
  obtain ⟨z, hz⟩ : Unr (χ ^ uo χ) := uo_dvd_iff_unr_pow.1 dvd_rfl
  have ho' : ((uo χ : ℕ) : ℂ) ≠ 0 := by exact_mod_cast ho.ne'
  obtain ⟨t, ht⟩ : ∃ t : ℂ, ((uo χ : ℕ) : ℂ) * t = z := ⟨z / (uo χ : ℂ), mul_div_cancel₀ _ ho'⟩
  have hφc : Continuous (χ * (nu x t)⁻¹ : Chr x) := by
    rw [AutomorphicTensorProduct.nu_inv]; exact cont_mul hc (E.continuous_normQuasicharacter _)
  have hφ : (χ * (nu x t)⁻¹ : Chr x) ^ uo χ = 1 := mul_inv_pow_eq_one_of_pow_eq (a := χ) (b := nu x t) (n := uo χ) (by rw [hz, nu_npow, ht])
  have hk : χ ^ m = (χ * (nu x t)⁻¹ : Chr x) ^ m * nu x (m * t) := by
    rw [← nu_npow]; exact pow_eq_mul_inv_pow_mul_pow χ (nu x t) m
  refine ⟨(χ * (nu x t)⁻¹ : Chr x) ^ m, m * t, cont_pow hφc m, ?_, fun e => ?_, ?_⟩
  · refine (pow_mul (χ * (nu x t)⁻¹ : Chr x) m l).symm.trans ?_
    rw [mul_comm, ← hm]; exact hφ
  · have h1 : uo χ ∣ m := uo_dvd_iff_unr_pow.2 ⟨m * t, by rw [hk, e]; exact one_mul (nu x (m * t))⟩
    have := Nat.le_of_dvd hm0 h1
    have := hl.two_le
    nlinarith
  · rw [hm, Nat.mul_div_cancel_left _ hl.pos]; exact hk
theorem adm_loc {D : Multiset (Cl x)} (hD : PS D) (h0 : 0 < unitOrderWeight x D) : (leastPrimeDvdOrder x D).Prime ∧ leastPrimeDvdOrder x D ≤ unitOrderWeight x D + 1 ∧
    ∃ χ : Chr x, Continuous χ ∧ ch χ ∈ D ∧ leastPrimeDvdOrder x D ∣ uo χ := by
  have hex : ∃ a ∈ D, 1 < ou a := by
    by_contra hn
    push Not at hn
    have : unitOrderWeight x D = 0 := Multiset.sum_eq_zero fun n hn' => by
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hn'
      have := hn a ha
      omega
    omega
  obtain ⟨a, ha, h1⟩ := hex
  have hle : ou a - 1 ≤ unitOrderWeight x D := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (fun a => ou a - 1) ha)
  have hp := Nat.minFac_prime (show ou a ≠ 1 by omega)
  have hm : (ou a).minFac ∈ {p | p.Prime ∧ ∃ a ∈ D, p ∣ ou a} := ⟨hp, a, ha, Nat.minFac_dvd _⟩
  obtain ⟨q, b, hb, hdv⟩ := Nat.sInf_mem (⟨_, hm⟩ : Set.Nonempty {p | p.Prime ∧ ∃ a ∈ D, p ∣ ou a})
  have hl : leastPrimeDvdOrder x D ≤ (ou a).minFac := Nat.sInf_le hm
  have := Nat.minFac_le (show 0 < ou a by omega)
  obtain ⟨χ, hc, rfl⟩ := exists_charClass_of_dim_eq_one (hD b hb)
  refine ⟨q, by omega, χ, hc, hb, ?_⟩
  rw [ou_ch_eq_uo hc] at hdv
  exact hdv
section
variable {X : Multiset (Chr x)} {N : Chr x → Chr y}
theorem unitOrderWeight_map_char (hX : ∀ χ ∈ X, Continuous χ) : unitOrderWeight x (X.map ch) = (X.map fun χ => uo χ - 1).sum := by
  simp only [unitOrderWeight, Multiset.map_map, Function.comp_def]
  exact congrArg _ (Multiset.map_congr rfl fun χ h => by rw [ou_ch_eq_uo (hX χ h)])
theorem unitOrderWeight_map_char_comp (hc : ∀ χ ∈ X, Continuous (N χ)) : unitOrderWeight y (X.map fun χ => ch (N χ)) = (X.map fun χ => uo (N χ) - 1).sum := by
  simp only [unitOrderWeight, Multiset.map_map, Function.comp_def]
  exact congrArg _ (Multiset.map_congr rfl fun χ h => by rw [ou_ch_eq_uo (hc χ h)])
theorem unitOrderWeight_lt (hX : ∀ χ ∈ X, Continuous χ) (hc : ∀ χ ∈ X, Continuous (N χ)) (hd : ∀ χ ∈ X, uo (N χ) ∣ uo χ)
    {χ : Chr x} (hχ : χ ∈ X) (hlt : uo (N χ) < uo χ) : unitOrderWeight y (X.map fun χ => ch (N χ)) < unitOrderWeight x (X.map ch) := by
  rw [unitOrderWeight_map_char hX, unitOrderWeight_map_char_comp hc]
  refine Multiset.sum_lt_sum (fun ψ h => ?_) ⟨χ, hχ, ?_⟩
  · have := Nat.le_of_dvd (uo_pos_of_continuous (hX ψ h)) (hd ψ h); omega
  · have := uo_pos_of_continuous (hc χ hχ); omega
theorem unitOrderWeight_lt_or_eq_and_leastPrime_eq (hX : ∀ χ ∈ X, Continuous χ) (hc : ∀ χ ∈ X, Continuous (N χ)) (hd : ∀ χ ∈ X, uo (N χ) ∣ uo χ) :
    unitOrderWeight y (X.map fun χ => ch (N χ)) < unitOrderWeight x (X.map ch) ∨
      (unitOrderWeight y (X.map fun χ => ch (N χ)) = unitOrderWeight x (X.map ch) ∧ leastPrimeDvdOrder y (X.map fun χ => ch (N χ)) = leastPrimeDvdOrder x (X.map ch)) := by
  by_cases hlt : ∃ χ ∈ X, uo (N χ) < uo χ
  · obtain ⟨χ, hχ, h⟩ := hlt
    exact Or.inl (unitOrderWeight_lt hX hc hd hχ h)
  push Not at hlt
  have he : ∀ χ ∈ X, uo (N χ) = uo χ := fun χ h =>
    le_antisymm (Nat.le_of_dvd (uo_pos_of_continuous (hX χ h)) (hd χ h)) (hlt χ h)
  refine Or.inr ⟨?_, ?_⟩
  · rw [unitOrderWeight_map_char hX, unitOrderWeight_map_char_comp hc]
    exact congrArg _ (Multiset.map_congr rfl fun χ h => by rw [he χ h])
  · unfold leastPrimeDvdOrder
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq, Multiset.mem_map, exists_exists_and_eq_and]
    refine and_congr_right fun _ => ⟨fun ⟨χ, h, e⟩ => ⟨χ, h, ?_⟩, fun ⟨χ, h, e⟩ => ⟨χ, h, ?_⟩⟩
    · rwa [ou_ch_eq_uo (hc χ h), he χ h, ← ou_ch_eq_uo (hX χ h)] at e
    · rwa [ou_ch_eq_uo (hX χ h), ← he χ h, ← ou_ch_eq_uo (hc χ h)] at e
end
end
section
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem uo_cN_dvd_uo {h : k ≤ k'} {v : Pl k} {w : Pl k'} (hw : und h w = v) (χ : Chr (ptV k v)) : uo (cN h w χ) ∣ uo χ := by
  obtain ⟨z, hz⟩ : Unr (χ ^ uo χ) := uo_dvd_iff_unr_pow.1 dvd_rfl
  exact uo_dvd_iff_unr_pow.2 ⟨z, by rw [← characterCompNorm_pow, hz, characterCompNorm_nu hw]⟩
theorem supI_eq_map_ch_cN_and_uo_dvd (I : In) {d : ℕ} {s : G} {σ : k' ≃+* k'} {ξ : Hecke k} (C : CycExt k k' d s σ ξ) (hd : d.Prime)
    {A : Isob k} {A' : Isob k'} (hA : Unit A) (hA' : Unit A') (wA : WBC C.le A A') {v : Pl k} {w : Pl k'}
    (hw : BaseChangeAndInduction.ov C.le v = {w}) (hps : PS (isobaricSupport A v)) : ∃ X : Multiset (Chr (ptV k v)), (∀ χ ∈ X, Continuous χ) ∧
      (∀ χ ∈ X, Continuous (cN C.le w χ)) ∧ (∀ χ ∈ X, uo (cN C.le w χ) ∣ uo χ) ∧ isobaricSupport A v = X.map ch ∧
      isobaricSupport A' w = X.map fun χ => ch (cN C.le w χ) := by
  have hwv : und C.le w = v := AutomorphicTensorProduct.mem_placesOver₅.1 (hw ▸ Finset.mem_singleton_self w)
  obtain ⟨X, hX, e1, e2⟩ := ((I.locN k k' d s σ ξ C hd v w hw).1 A A' hA hA' wA).1 hps
  exact ⟨X, hX, fun χ h => continuous_compNorm hwv (hX χ h), fun χ _ => uo_cN_dvd_uo hwv χ, e1, e2⟩
end
def unitOrderReductionData : TowerInductionWeight where
  ω := unitOrderWeight
  ℓ := leastPrimeDvdOrder
  Inv := fun _ _ _ R A => ∀ v ∈ R, PS (isobaricSupport A v)
  P := fun _ _ _ D => UnrS D
theorem towerInductionHypotheses_unitOrderReductionData (I : In) (F : Fl) : TowerInductionHypotheses unitOrderReductionData where
  pull := fun c h D => quadraticStep_pull h D
  P0 := by
    intro k _ _ R A hI v hv h0 a ha
    obtain ⟨χ, hc, rfl⟩ := exists_charClass_of_dim_eq_one (hI v hv a ha)
    have h1 : ou (ch χ) - 1 ≤ unitOrderWeight _ (isobaricSupport A v) := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (fun a => ou a - 1) ha)
    have h2 : unitOrderWeight _ (isobaricSupport A v) = 0 := h0
    rw [ou_ch_eq_uo hc] at h1
    have := uo_pos_of_continuous hc
    obtain ⟨z, rfl⟩ := exists_eq_nu_of_unitOrder_eq_one (show uo χ = 1 by omega)
    exact ⟨z, rfl⟩
  adm := by
    intro k _ _ R A hk hA hI v hv h0
    obtain ⟨p1, p2, χ, hc, hm, hdv⟩ := adm_loc (hI v hv) h0
    obtain ⟨η, t, c1, c2, c3, c4⟩ := exists_pow_eq_prime_order_mul_nu hc p1 hdv
    refine ⟨p1, p2, η, c1, c2, c3, fun k' _ _ s σ ξ C A' hk' hA' wA hl w hw => ?_⟩
    have hwv : und C.le w = v := AutomorphicTensorProduct.mem_placesOver₅.1 (hw ▸ Finset.mem_singleton_self w)
    obtain ⟨X, hX, x1, x2, e1, e2⟩ := supI_eq_map_ch_cN_and_uo_dvd I C p1 hA hA' wA hw (hI v hv)
    have hχX : χ ∈ X := by
      rw [e1] at hm
      obtain ⟨χ', h, e⟩ := Multiset.mem_map.1 hm
      exact charClass_injective e ▸ h
    have h1 : cN C.le w η = 1 := (characterCompNorm_eq_one_iff F.places C p1 hwv c1).2 ⟨1, hl.symm.trans (pow_one (lch ξ v)).symm⟩
    have h2 : uo (cN C.le w χ) ∣ uo χ / leastPrimeDvdOrder _ (isobaricSupport A v) := uo_dvd_iff_unr_pow.2 ⟨t, by
      rw [← characterCompNorm_pow, c4, compNorm_mul₂, h1, characterCompNorm_nu hwv]; exact one_mul (nu _ t)⟩
    have ho := uo_pos_of_continuous hc
    have h3 : 0 < uo χ / leastPrimeDvdOrder _ (isobaricSupport A v) := Nat.div_pos (Nat.le_of_dvd ho hdv) p1.pos
    have h4 : uo χ / leastPrimeDvdOrder _ (isobaricSupport A v) < uo χ := Nat.div_lt_self ho p1.one_lt
    show unitOrderWeight _ (isobaricSupport A' w) < unitOrderWeight _ (isobaricSupport A v)
    rw [e1, e2]
    exact unitOrderWeight_lt hX x1 x2 hχX ((Nat.le_of_dvd h3 h2).trans_lt h4)
  inv := by
    intro k k' _ _ _ _ d s σ ξ C A A' hd hk hk' hA hA' wA R hI w hw
    have hv : und C.le w ∈ R := mem_placesOver_finset_iff.1 hw
    by_cases hs : SplitIn C.le (und C.le w)
    · obtain ⟨e, he⟩ := exists_isSplitCompletionIso_of_splitIn F.places C hd rfl hs
      have hx := ((I.locS k k' d s σ ξ C hd hk hk' A A' hA hA').2 wA).1 _ w e he
      intro a ha
      rw [hx] at ha
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
      rw [rank_pull_class (TP_of_split_place F.places C hd rfl hs he).symm]
      exact hI _ hv b hb
    · obtain ⟨w₀, hw₀⟩ := (not_splitIn_iff_placesOver_eq_singleton F.places C hd _).1 hs
      have hww : BaseChangeAndInduction.ov C.le (und C.le w) = {w} := by
        have : w ∈ BaseChangeAndInduction.ov C.le (und C.le w) := AutomorphicTensorProduct.mem_placesOver₅.2 rfl
        rw [hw₀, Finset.mem_singleton] at this; rw [hw₀, this]
      obtain ⟨X, hX, x1, x2, e1, e2⟩ := supI_eq_map_ch_cN_and_uo_dvd I C hd hA hA' wA hww (hI _ hv)
      intro a ha
      rw [e2] at ha
      obtain ⟨χ, hχ, rfl⟩ := Multiset.mem_map.1 ha
      exact dim_charClass (x1 χ hχ)
  cv := by
    intro k k' _ _ _ _ d s σ ξ C A A' hd hk hk' hA hA' wA R hI v hv w hw
    obtain ⟨X, hX, x1, x2, e1, e2⟩ := supI_eq_map_ch_cN_and_uo_dvd I C hd hA hA' wA hw (hI v hv)
    refine Or.inl ?_
    show unitOrderWeight _ (isobaricSupport A' w) < unitOrderWeight _ (isobaricSupport A v) ∨ (unitOrderWeight _ (isobaricSupport A' w) = unitOrderWeight _ (isobaricSupport A v) ∧ leastPrimeDvdOrder _ (isobaricSupport A' w) = leastPrimeDvdOrder _ (isobaricSupport A v))
    rw [e1, e2]
    exact unitOrderWeight_lt_or_eq_and_leastPrime_eq hX x1 x2
end AutomorphicTensorProduct
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct
variable (I : In) (F : Fl)
include I F in
theorem kill : Kill := fun k _ _ hk R S X A hA hR hRS hS fX gX hPS =>
  grind' I F (towerInductionHypotheses_unitOrderReductionData I F) hk R S X A hA hR hRS hS fX gX hPS
include I F in
theorem hilbertNinetyPrincipalSeries_holds : HilbertNinetyPrincipalSeries := hilbertNinetyPrincipalSeries_of_kill I F (kill I F)
end AutomorphicTensorProduct
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
def mC (C q : ℕ) : ℕ := ∏ c ∈ (Finset.Icc 1 C).filter (fun c => c.Coprime q), c
def orderModProduct (C q : ℕ) : ℕ := orderOf ((q : ZMod (mC C q)))
section arith
variable {C q : ℕ}
theorem mC_pos : 0 < mC C q := Finset.prod_pos fun c hc => by
  have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hc).1).1; omega
theorem mC_coprime : (mC C q).Coprime q := Nat.Coprime.prod_left fun c hc => (Finset.mem_filter.1 hc).2
theorem zero_lt_oC : 0 < orderModProduct C q := by
  haveI : NeZero (mC C q) := ⟨mC_pos.ne'⟩
  have e : ((ZMod.unitOfCoprime q (mC_coprime.symm) : (ZMod (mC C q))ˣ) : ZMod (mC C q)) = q := ZMod.coe_unitOfCoprime _ _
  unfold orderModProduct; rw [← e, orderOf_units]; exact orderOf_pos _
theorem mC_pow {f : ℕ} (hf : f ≠ 0) : mC C (q ^ f) = mC C q := by
  unfold mC; congr 1; ext c
  simp only [Finset.mem_filter, Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero hf)]
theorem oC_pow_lt_of_prime_dvd {l f : ℕ} (hl : l.Prime) (h1 : l ∣ orderModProduct C q) (h2 : l ∣ f) (hf : f ≠ 0) : orderModProduct C (q ^ f) < orderModProduct C q := by
  have e : orderModProduct C (q ^ f) = orderModProduct C q / Nat.gcd (orderModProduct C q) f := by
    unfold orderModProduct; rw [mC_pow hf, Nat.cast_pow]; exact orderOf_pow' _ hf
  rw [e]
  exact Nat.div_lt_self zero_lt_oC (hl.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ zero_lt_oC) (Nat.dvd_gcd h1 h2)))
theorem dvd_sub_one_of_coprime_of_le (h : orderModProduct C q = 1) (hq : 0 < q) {c : ℕ} (h0 : 0 < c) (hc : c ≤ C) (hco : c.Coprime q) : c ∣ q - 1 := by
  have e : ((q : ℕ) : ZMod (mC C q)) = 1 := orderOf_eq_one_iff.1 h
  have e' : ((q : ℕ) : ZMod (mC C q)) = ((1 : ℕ) : ZMod (mC C q)) := by rw [e, Nat.cast_one]
  have m := (ZMod.natCast_eq_natCast_iff _ _ _).1 e'
  have d : mC C q ∣ q - 1 := (Nat.modEq_iff_dvd' hq).1 m.symm
  exact (Finset.dvd_prod_of_mem (fun c => c) (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨h0, hc⟩, hco⟩)).trans d
end arith
theorem nu_zeta (x : Pt) (z : ℂ) (a : x.Kˣ) : ((nu x z a : ℂˣ) : ℂ) = ((x.q : ℂ) ^ (-z)) ^ (E.F.od a) := by
  have e : (nu x z a : ℂ) = (x.q : ℂ) ^ (-(E.F.od a : ℂ) * z) := rfl
  rw [e, ← Complex.cpow_int_mul]; congr 1; ring
theorem fd_dvd {x y : Pt} {f l : ℕ} (hq : y.q = x.q ^ f) (hl : l.Prime) {z : ℂ} (h1 : nu x z ≠ 1) (h2 : nu x z ^ l = 1)
    (h3 : nu y z = 1) : l ∣ f := by
  obtain ⟨π, hπ⟩ := E.F.ex_pi x.v
  obtain ⟨π', hπ'⟩ := E.F.ex_pi y.v
  have a : (x.q : ℂ) ^ (-z) ≠ 1 := fun e => h1 (MonoidHom.ext fun b => Units.ext (by
    rw [nu_zeta, e, one_zpow]; rfl))
  have b : ((x.q : ℂ) ^ (-z)) ^ l = 1 := by
    have := congrArg Units.val (DFunLike.congr_fun h2 π)
    rw [MonoidHom.pow_apply, Units.val_pow_eq_pow_val, nu_zeta, hπ, zpow_one] at this
    exact this
  have c : ((x.q : ℂ) ^ (-z)) ^ f = 1 := by
    have := congrArg Units.val (DFunLike.congr_fun h3 π')
    rw [nu_zeta, hπ', zpow_one, hq, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul] at this
    exact this
  haveI : Fact l.Prime := ⟨hl⟩
  rw [← orderOf_eq_prime b a]
  exact orderOf_dvd_of_pow_eq_one c
def gq (C : ℕ) : TowerInductionWeight where
  ω x _ := orderModProduct C x.q - 1
  ℓ x _ := (orderModProduct C x.q).minFac
  Inv _ _ _ _ _ := True
  P _ _ w _ := ResidueCardCongruentOne₂ C w
theorem residueCard_conjPlace (F : Fl) {k : Fld} [NumberField k] [IsCMField k] (w : Pl k) : (ptV k (cv w)).q = (ptV k w).q := by
  have e := ((F.split k k k le_rfl le_rfl).2.2.2.2.1 w).2
  simp only [SymplecticTransfer.qv] at e
  rw [residueCard_eq_absNorm₇, residueCard_eq_absNorm₇]; exact_mod_cast e
theorem towerInductionHypotheses_gq (F : Fl) (C : ℕ) : TowerInductionHypotheses (gq C) where
  pull := fun {x y} c h D => by
    have e := residueCard_eq_of_isometry h
    exact ⟨by show orderModProduct C y.q - 1 = orderModProduct C x.q - 1; rw [e], by show (orderModProduct C y.q).minFac = (orderModProduct C x.q).minFac; rw [e]⟩
  P0 := fun k _ _ R A _ v _ h0 => by
    have h0' : orderModProduct C (ptV k v).q - 1 = 0 := h0
    have hp := zero_lt_oC (C := C) (q := (ptV k v).q)
    have e : orderModProduct C (ptV k v).q = 1 := by omega
    rw [residueCard_eq_absNorm₇] at e
    intro c c0 cC co
    exact dvd_sub_one_of_coprime_of_le e (one_pos.trans (one_lt_absNorm v)) c0 cC co
  adm := fun k _ _ R A hk hA _ v _ hp => by
    have hp' : 0 < orderModProduct C (ptV k v).q - 1 := hp
    have ho : orderModProduct C (ptV k v).q ≠ 1 := by omega
    have hl : ((orderModProduct C (ptV k v).q).minFac).Prime := Nat.minFac_prime ho
    refine ⟨hl, ?_, ?_⟩
    · show (orderModProduct C (ptV k v).q).minFac ≤ orderModProduct C (ptV k v).q - 1 + 1
      have := Nat.minFac_le (zero_lt_oC (C := C) (q := (ptV k v).q)); omega
    obtain ⟨z, n1, n2, -⟩ := InducedTypeExistence.ex_nu (ptV k v) hl.one_lt
    refine ⟨nu _ z, nu_cont z, n2, n1, ?_⟩
    intro k' _ _ s σ ξ C' A' hu' hA' wA' hη w hw
    have hwv : und C'.le w = v := AutomorphicTensorProduct.mem_placesOver₅.1 (hw ▸ Finset.mem_singleton_self w)
    obtain ⟨-, e2, e3, -⟩ := (F.places k k' _ s σ ξ C' hl v).2.2.2.2.2.1 w hwv
    have t : cN C'.le w (nu _ z) = 1 := (e2 _ (nu_cont z)).2 ⟨1, hη.symm.trans (pow_one (lch ξ v)).symm⟩
    rw [e3] at t
    have fq : (ptV k' w).q = (ptV k v).q ^ fd C'.le w := by
      have := BaseChangeAndInduction.absNorm_eq_absNorm_placeUnder_pow₂ C'.le w
      rw [hwv] at this; rw [residueCard_eq_absNorm₇, residueCard_eq_absNorm₇]; exact this
    have lt := oC_pow_lt_of_prime_dvd (C := C) hl (Nat.minFac_dvd _) (fd_dvd fq hl n1 n2 t) (fd_pos C'.le w).ne'
    show orderModProduct C (ptV k' w).q - 1 < orderModProduct C (ptV k v).q - 1
    rw [fq]
    have := zero_lt_oC (C := C) (q := (ptV k v).q ^ fd C'.le w); omega
  inv := by intro k k' _ _ _ _ d s σ ξ C' A A' _ _ _ _ _ _ R _; trivial
  cv := by
    intro k k' _ _ _ _ d s σ ξ C' A A' _ _ _ _ _ _ R _ v _ w _
    refine Or.inr ⟨?_, ?_⟩
    · show orderModProduct C (ptV k' w).q - 1 = orderModProduct C (ptV k' (cv w)).q - 1; rw [residueCard_conjPlace F]
    · show (orderModProduct C (ptV k' w).q).minFac = (orderModProduct C (ptV k' (cv w)).q).minFac; rw [residueCard_conjPlace F]
end AutomorphicTensorProduct
end
end
