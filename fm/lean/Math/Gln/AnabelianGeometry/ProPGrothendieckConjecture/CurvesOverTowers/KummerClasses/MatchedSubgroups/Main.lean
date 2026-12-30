import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.MatchedSubgroups.TameQuotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Weights.LogDeterminant

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Topology Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {X X' : ClosedCurveField p} {A A₁ : CurveWithCusps X} {A' A₁' : CurveWithCusps X'} {n : ℕ} {R : Subgroup (X.Au × X'.Au)}
abbrev swapProdSubgroup (R : Subgroup (X.Au × X'.Au)) : Subgroup (X'.Au × X.Au) := R.map MulEquiv.prodComm.toMonoidHom
theorem mem_swapProdSubgroup {s s'} : (s', s) ∈ swapProdSubgroup R ↔ (s, s') ∈ R := ⟨by rintro ⟨⟨a, b⟩, m, e⟩; cases e; exact m, fun m => ⟨_, m, rfl⟩⟩
theorem sb_sw_involutive : swapProdSubgroup (swapProdSubgroup R) = R := Subgroup.ext fun ⟨_, _⟩ => mem_swapProdSubgroup.trans mem_swapProdSubgroup
theorem group_le_fixing_constants (A : CurveWithCusps X) : A.J ≤ X.PointwiseFixingSubgroup X.ConstantField₃ := let ⟨_, _, e, _⟩ := A.lv; e ▸ Fx_le_Fx_of_subset Set.subset_union_right
theorem curveWithCusps_le_rfl (A : CurveWithCusps X) : A.IsCoveringWithSameCusps A := ⟨⟨le_rfl, let ⟨S, f, e, _⟩ := A.lv; ⟨S, f, fun _ m => e ▸ m⟩, fun _ _ _ _ m _ => m⟩, rfl⟩
theorem matchedSubgroup_k {H} (h : A.IsCoveringGroup H) : A.K ≤ H := sInf_le h
theorem mem_fixing_union_constants_iff₂ {S : Set X.Ω} {s} : s ∈ X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃) ↔ s ∈ X.PointwiseFixingSubgroup S ∧ s ∈ X.PointwiseFixingSubgroup X.ConstantField₃ := by simp only [mem_Fx_iff_forall_apply_eq, Set.mem_union, or_imp, forall_and]
def IsTwoSidedCorrespondence (A : CurveWithCusps X) (A' : CurveWithCusps X') (n : ℕ) (R : Subgroup (X.Au × X'.Au)) : Prop := A.IsHalfIsomorphismGraph A' n R ∧ A'.IsHalfIsomorphismGraph A n (swapProdSubgroup R)
def IsMatchedSubgroupPair (R : Subgroup (X.Au × X'.Au)) (H : Subgroup X.Au) (H' : Subgroup X'.Au) : Prop := ∀ s s', (s, s') ∈ R → (s ∈ H ↔ s' ∈ H')
theorem isMatchedSubgroupPair_swap {H H'} (c : IsMatchedSubgroupPair R H H') : IsMatchedSubgroupPair (swapProdSubgroup R) H' H := fun _ _ m => (c _ _ (mem_swapProdSubgroup.1 m)).symm
variable (b : IsTwoSidedCorrespondence A A' n R)
include b
theorem sb_B_swap : IsTwoSidedCorrespondence A' A n (swapProdSubgroup R) := ⟨b.2, (sb_sw_involutive (R := R)).symm ▸ b.1⟩
theorem isMatchedSubgroupPair_group : IsMatchedSubgroupPair R A.J A'.J := fun s s' m =>
  ⟨fun j => ((b.1.nm _ m).2 (res_eq_one_iff_fixes_Cs.2 (group_le_fixing_constants A j))).2, fun j => ((b.2.nm _ (mem_swapProdSubgroup.2 m)).2 (res_eq_one_iff_fixes_Cs.2 (group_le_fixing_constants A' j))).2⟩
theorem inv_mul_mem_of_mem_relation {s t s'} (m : (s, s') ∈ R) (m' : (t, s') ∈ R) : s⁻¹ * t ∈ A.K := (b.1.k _).1 (by simpa using mul_mem (inv_mem m) m')
theorem eventually_matched_mem_Fx {S : Set X'.Ω} (f : S.Finite) (k : A'.K ≤ X'.PointwiseFixingSubgroup S) : ∀ᶠ s in HyperbolicCurves.nearOneFilter₂ X, ∀ s', (s, s') ∈ R → s' ∈ X'.PointwiseFixingSubgroup S :=
  ((eventually_all_finite f).2 fun y o => show ∀ᶠ s in HyperbolicCurves.nearOneFilter₂ X, ∀ s', (s, s') ∈ R → s' y = y from b.1.ct y fun g m => mem_Fx_iff_forall_apply_eq.1 (k m) y o).mono fun _ h s' m => mem_Fx_iff_forall_apply_eq.2 fun y o => h y o s' m
theorem isMatchedSubgroupPair_map_fst_inf_comap_snd (l : A'.IsCoveringWithSameCusps A₁') : A.IsCoveringGroup ((R ⊓ A₁'.J.comap (MonoidHom.snd X.Au X'.Au)).map (MonoidHom.fst _ _)) ∧ IsMatchedSubgroupPair R ((R ⊓ A₁'.J.comap (MonoidHom.snd X.Au X'.Au)).map (MonoidHom.fst _ _)) A₁'.J := by
  refine ⟨⟨?_, ?_, fun V v c s j e => ⟨(s, 1), ⟨(b.1.k s).2 (Subgroup.mem_sInf.2 fun H h => h.2.2 V v c s j e), one_mem A₁'.J⟩, rfl⟩⟩, fun s s' m => ⟨?_, fun j => ⟨_, ⟨m, j⟩, rfl⟩⟩⟩
  · rintro _ ⟨⟨s, s'⟩, m, rfl⟩
    exact (isMatchedSubgroupPair_group b _ _ m.1).2 (l.1.1 m.2)
  · obtain ⟨S', f', e', -⟩ := A₁'.lv
    obtain ⟨S, f, e, -⟩ := A.lv
    obtain ⟨T, g, h⟩ := eventually_matched_mem_Fx b f' ((matchedSubgroup_k l.1).trans (e' ▸ Fx_le_Fx_of_subset Set.subset_union_left))
    refine ⟨S ∪ T, f.union g, fun s m => ?_⟩
    have j : s ∈ A.J := e ▸ Fx_le_Fx_of_subset (Set.union_subset_union_left _ Set.subset_union_left) m
    obtain ⟨s', r⟩ := b.1.su s j
    exact ⟨_, ⟨r, e'.ge (mem_fixing_union_constants_iff₂.2 ⟨h s (Fx_le_Fx_of_subset (Set.subset_union_right.trans Set.subset_union_left) m) s' r, group_le_fixing_constants A' ((isMatchedSubgroupPair_group b _ _ r).1 j)⟩)⟩, rfl⟩
  · rintro ⟨⟨t, t'⟩, m', rfl⟩
    simpa using mul_mem (show t' ∈ A₁'.J from m'.2) (matchedSubgroup_k l.1 (inv_mul_mem_of_mem_relation (sb_B_swap b) (mem_swapProdSubgroup.2 m'.1) (mem_swapProdSubgroup.2 m)))
variable (lv : LevelsRanksParameters) (p2 : p ≠ 2)
include lv p2
theorem exists_level_isMatchedSubgroupPair {H} (h : A.IsCoveringGroup H) : ∃ A₂, A'.IsCoveringWithSameCusps A₂ ∧ IsMatchedSubgroupPair R H A₂.J := by
  obtain ⟨A₁, l, rfl⟩ := (lv p X p2 A).1 H h
  obtain ⟨o, c⟩ := isMatchedSubgroupPair_map_fst_inf_comap_snd (sb_B_swap b) l
  obtain ⟨A₂, l', e⟩ := (lv p X' p2 A').1 _ o
  exact ⟨A₂, l', fun s s' m => e ▸ (c _ _ (mem_swapProdSubgroup.2 m)).symm⟩
variable (l : A.IsCoveringWithSameCusps A₁) (l' : A'.IsCoveringWithSameCusps A₁') (c : IsMatchedSubgroupPair R A₁.J A₁'.J)
include l l' c
theorem existsUnique_matched_Hm {M : Type} [AddCommGroup M] {𝓕 e} (h : A₁.IsHomExtendedByZero 𝓕 e) (k : ∀ k ∈ A.K, e k = 0) : ∃! e', A₁'.IsHomExtendedByZero 𝓕 e' ∧ MatchAlongGraph A₁ R (M := M) e e' := by
  classical
  have su : ∀ s' ∈ A₁'.J, ∃ s ∈ A₁.J, (s, s') ∈ R := fun s' j => (b.2.su s' (l'.1.1 j)).imp fun s m => ⟨(c _ _ (mem_swapProdSubgroup.1 m)).2 j, mem_swapProdSubgroup.1 m⟩
  choose! f f1 f2 using su
  have mt : MatchAlongGraph A₁ R e (Set.indicator A₁'.J (e ∘ f)) := fun g m j => by
    have j' := (c _ _ m).1 j
    have d := inv_mul_mem_of_mem_relation b m (f2 _ j')
    rw [Set.indicator_of_mem j', Function.comp_apply, ← mul_inv_cancel_left g.1 (f g.2), h.1 _ j _ (matchedSubgroup_k l.1 d), k _ d, add_zero]
  refine ⟨_, ⟨⟨fun s j t i => ?_, fun s j => Set.indicator_of_notMem j _, fun W w => ?_⟩, mt⟩, fun e' h' => funext fun s => ?_⟩
  · rw [← mt _ (f2 s j) (f1 s j), ← mt _ (f2 t i) (f1 t i), ← h.1 _ (f1 s j) _ (f1 t i)]
    exact (mt _ (mul_mem (f2 s j) (f2 t i)) (mul_mem (f1 s j) (f1 t i))).symm
  · obtain ⟨H, o, hH⟩ := h.2.2 W w
    obtain ⟨o, le⟩ := (((lv p X p2 A).2.1 A₁ l).2.2.2.2 H).1 o
    obtain ⟨A₂, l₂, c₂⟩ := exists_level_isMatchedSubgroupPair b lv p2 o
    have le' : A₂.J ≤ A₁'.J := fun s j => (b.2.su s (l₂.1.1 j)).elim fun t m => (c _ _ (mem_swapProdSubgroup.1 m)).1 (le ((c₂ _ _ (mem_swapProdSubgroup.1 m)).2 j))
    refine ⟨_, (((lv p X' p2 A').2.1 A₁' l').2.2.2.2 _).2 ⟨l₂.1, le'⟩, fun s j => ?_⟩
    rw [Set.indicator_of_mem (le' j)]
    exact hH _ ((c₂ _ _ (f2 s (le' j))).2 j)
  · by_cases j : s ∈ A₁'.J
    · exact (h'.2 _ (f2 s j) (f1 s j)).symm.trans (mt _ (f2 s j) (f1 s j))
    · exact (h'.1.2.1 s j).trans (Set.indicator_of_notMem j _).symm
omit b lv p2 l l' in
theorem Mt_swap_iff {M : Type} {e : X.Au → M} {e'} : MatchAlongGraph A₁' (swapProdSubgroup R) e' e ↔ MatchAlongGraph A₁ R e e' :=
  ⟨fun h g m j => (h (g.2, g.1) (mem_swapProdSubgroup.2 m) ((c _ _ m).1 j)).symm, fun h g m j => (h (g.2, g.1) (mem_swapProdSubgroup.1 m) ((c _ _ (mem_swapProdSubgroup.1 m)).2 j)).symm⟩
omit b l' c in
theorem matchedSubgroup_k0 {M : Type} [AddCommGroup M] {𝓕} {e : X.Au → M} (h : A₁.IsHomExtendedByZero 𝓕 e) {k} (m : k ∈ A.K) (W) (w : W ∈ 𝓕) : e k ∈ W :=
  (h.2.2 W w).elim fun _ o => o.2 k (matchedSubgroup_k o.1 (((lv p X p2 A).2.1 A₁ l).1.ge m))
theorem ncard_Hm_eq_of_matched (M : Type) [AddCommGroup M] : {e : X.Au → M | A₁.IsHomExtendedByZero (pure 0) e}.ncard = {e : X'.Au → M | A₁'.IsHomExtendedByZero (pure 0) e}.ncard := by
  have u := fun (e : X.Au → M) (h : A₁.IsHomExtendedByZero (pure 0) e) => existsUnique_matched_Hm b lv p2 l l' c h fun k m => matchedSubgroup_k0 lv p2 l h m {0} rfl
  have u' := fun (e : X'.Au → M) (h : A₁'.IsHomExtendedByZero (pure 0) e) => existsUnique_matched_Hm (sb_B_swap b) lv p2 l' l (isMatchedSubgroupPair_swap c) h fun k m => matchedSubgroup_k0 lv p2 l' h m {0} rfl
  choose f f1 f2 using u
  refine Set.ncard_congr f (fun e h => (f1 e h).1) (fun e e₂ h h₂ q => (u' _ (f1 e h).1).unique ⟨h, (Mt_swap_iff c).2 (f1 e h).2⟩ ⟨h₂, (Mt_swap_iff c).2 (q ▸ (f1 e₂ h₂).2)⟩) fun e' h => ?_
  obtain ⟨e, ⟨h1, h2⟩, -⟩ := u' e' h
  exact ⟨e, h1, (f2 e h1 e' ⟨h, (Mt_swap_iff c).1 h2⟩).symm⟩
omit lv p2 l l' in
theorem relIndex_J_eq_of_matched : A₁.J.relIndex A.J = A₁'.J.relIndex A'.J := by
  let Q := R ⊓ A.J.comap (MonoidHom.fst _ _)
  have e : Q.map (MonoidHom.fst _ _) = A.J := le_antisymm (by rintro _ ⟨g, m, rfl⟩; exact m.2) fun s j => (b.1.su s j).elim fun s' m => ⟨(s, s'), ⟨m, j⟩, rfl⟩
  have e' : Q.map (MonoidHom.snd _ _) = A'.J := le_antisymm (by rintro _ ⟨g, m, rfl⟩; exact (isMatchedSubgroupPair_group b _ _ m.1).1 m.2) fun s j => (b.2.su s j).elim fun t m => ⟨(t, s), ⟨mem_swapProdSubgroup.1 m, (isMatchedSubgroupPair_group b _ _ (mem_swapProdSubgroup.1 m)).2 j⟩, rfl⟩
  rw [← e', ← Subgroup.relIndex_comap, ← Subgroup.inf_relIndex_right _ Q]
  conv_lhs => rw [← e, ← Subgroup.relIndex_comap, ← Subgroup.inf_relIndex_right _ Q]
  congr 1
  exact Subgroup.ext fun g => and_congr_left fun m => c _ _ m.1
omit l l' c in
theorem Eu_of_matched {r} (h : A'.HasEulerRank r) : A.HasEulerRank r := fun q hq k A₁ l => by
  obtain ⟨A₂, l', c⟩ := exists_level_isMatchedSubgroupPair b lv p2 l.1
  rw [ncard_Hm_eq_of_matched b lv p2 l l' c, relIndex_J_eq_of_matched b c, h q hq k A₂ l']
theorem exists_openSubgroup_res_eq_subrelation {S : Set X.Ω} {S' : Set X'.Ω} (f : S.Finite) (f' : S'.Finite) (e : A₁.J = X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃)) (e' : A₁'.J = X'.PointwiseFixingSubgroup (S' ∪ X'.ConstantField₃)) {R₁ : Subgroup (X.Au × X'.Au)}
    (r : ∀ s s', (s, s') ∈ R₁ ↔ (s, s') ∈ R ∧ s ∈ X.PointwiseFixingSubgroup S ∧ s' ∈ X'.PointwiseFixingSubgroup S') : A₁.IsHalfIsomorphismGraph A₁' (n + 1) R₁ ∧ (HyperbolicCurves.HoldsNearIdentity₃ X fun s => ∀ s', (s, s') ∈ R → (s, s') ∈ R₁) ∧
      ∃ U : OpenSubgroup (padicAbsGaloisGroup p), ∀ g ∈ R, X.res g.1 ∈ U → ∃ g' ∈ R₁, X.res g'.1 = X.res g.1 ∧ X'.res g'.2 = X'.res g.2 := by
  have le : R₁ ≤ R := fun g m => ((r _ _).1 m).1
  have js : A₁.J ≤ X.PointwiseFixingSubgroup S := e ▸ Fx_le_Fx_of_subset Set.subset_union_left
  have js' : A₁'.J ≤ X'.PointwiseFixingSubgroup S' := e' ▸ Fx_le_Fx_of_subset Set.subset_union_left
  have N : ∀ᶠ s in HyperbolicCurves.nearOneFilter₂ X, ∀ s', (s, s') ∈ R → (s, s') ∈ R₁ := ((eventually_matched_mem_Fx b f' ((matchedSubgroup_k l'.1).trans js')).and (show ∀ᶠ s in HyperbolicCurves.nearOneFilter₂ X, s ∈ X.PointwiseFixingSubgroup S from ⟨S, f, fun _ m => m⟩)).mono
    fun s h s' m => (r _ _).2 ⟨m, h.2, h.1 s' m⟩
  have N' : ∀ᶠ s in HyperbolicCurves.nearOneFilter₂ X, (∃ g ∈ R, X.res g.1 = X.res s) → ∃ s', (s, s') ∈ R₁ := (N.and b.1.nr).mono fun s h m => (h.2 m).imp h.1
  obtain ⟨_, -, -, t, -, ht⟩ := A.lv
  obtain ⟨U, hU⟩ := HyperbolicCurves.e1_U p2 ht N'
  have hU' : ∀ g ∈ R, X.res g.1 ∈ U → ∃ g' ∈ R₁, X.res g'.1 = X.res g.1 ∧ X'.res g'.2 = X'.res g.2 := fun g m u => by
    obtain ⟨s, h, q⟩ := hU _ u
    obtain ⟨s', m'⟩ := h ⟨g, m, q.symm⟩
    have := res_eq_one_iff_fixes_Cs.2 (group_le_fixing_constants A' ((b.1.nm _ (mul_mem (inv_mem m) (le m'))).2 (by simp [q])).2)
    exact ⟨_, m', q, (inv_mul_eq_one.1 (by simpa using this)).symm⟩
  have L := (lv p X p2 A).2.1 A₁ l
  have cn : ∀ g ∈ X.PointwiseFixingSubgroup S, ∀ s ∈ A₁.J, g * s * g⁻¹ ∈ A₁.J := fun g m s j => e.ge (mem_fixing_union_constants_iff₂.2 ⟨mul_mem (mul_mem m (js j)) (inv_mem m), res_eq_one_iff_fixes_Cs.1 (by simp [res_eq_one_iff_fixes_Cs.2 (group_le_fixing_constants A₁ j)])⟩)
  have cl : IsClosed (R.map (X.res.comp (MonoidHom.fst _ _)) : Set (padicAbsGaloisGroup p)) := by
    have := b.1.sn
    cases n with
    | zero => rw [show R.map _ = ⊤ from this]; exact isClosed_univ
    | succ n => exact this.1
  have fi := isClosed_and_relIndex_ne_zero_of_openSubgroup U cl (Subgroup.map_mono le) (by rintro _ ⟨g, m, rfl⟩ u; exact (hU' g m u).imp fun g' h => ⟨h.1, h.2.1⟩)
  refine ⟨⟨L.2.1 b.1.hy, fun g m => ?_, fun s => ?_, fun s j => ?_, ⟨fi.1, _, Subgroup.map_mono le, .inl fi.2, b.1.sn⟩, N'.mono fun s h ⟨g, m, q⟩ => h ⟨g, le m, q⟩, fun y k => ?_⟩, N, U, hU'⟩
  · obtain ⟨m0, m1, -⟩ := (r _ _).1 m
    refine ⟨⟨fun s => ⟨fun j => by simpa [mul_assoc] using cn _ (inv_mem m1) _ j, cn _ m1 s⟩, fun V => by rw [l.2]; exact (b.1.nm _ m0).1.2 V⟩, fun z => ?_⟩
    have j : g.1 ∈ A₁.J := e.ge (mem_fixing_union_constants_iff₂.2 ⟨m1, res_eq_one_iff_fixes_Cs.1 z⟩)
    exact ⟨j, (c _ _ m0).1 j⟩
  · rw [r, L.1, b.1.k]
    exact ⟨And.left, fun k => ⟨k, js (matchedSubgroup_k l.1 k), one_mem _⟩⟩
  · exact (b.1.su s (l.1.1 j)).imp fun s' m => (r _ _).2 ⟨m, js j, js' ((c _ _ m).1 j)⟩
  · rw [((lv p X' p2 A').2.1 A₁' l').1] at k
    exact (b.1.ct y k).imp fun T h => ⟨h.1, fun s m s' o => h.2 s m s' (le o)⟩
omit b lv p2 l l' c hp in
theorem matchedSubgroup_of (H : LevelsRanksParameters ∧ EulerRankExistsUnique ∧ SheetFunctionsSeriesZerosUnits ∧ SheetWeierstrassFactorization ∧ KummerExponentsExist ∧ KummerClosedFieldProperty ∧ WildInertiaAndTameGroup ∧ HenselSimpleZeros) : TransportAlongGraphCoverings := by
  obtain ⟨lv, -, -, -, -, -, wi, -⟩ := H
  intro p _ X p2 A X' A' n R ⟨h, h', cl, g, gR, m, y, pm, ym, mv⟩
  have b : IsTwoSidedCorrespondence A A' n R := ⟨h, h'⟩
  refine ⟨fun r => ⟨Eu_of_matched (sb_B_swap b) lv p2, Eu_of_matched b lv p2⟩, fun M _ 𝓕 e _ => existsUnique_matched_Hm b lv p2 (curveWithCusps_le_rfl A) (curveWithCusps_le_rfl A') (isMatchedSubgroupPair_group b), fun e' z => ?_, fun A₁ l => ?_, fun A₁' l => (isMatchedSubgroupPair_map_fst_inf_comap_snd b l).1⟩
  · obtain ⟨e, u, -⟩ := existsUnique_matched_Hm (sb_B_swap b) lv p2 (curveWithCusps_le_rfl A') (curveWithCusps_le_rfl A) (isMatchedSubgroupPair_group (sb_B_swap b)) z fun k o =>
      by_contra fun n => matchedSubgroup_k0 lv p2 (curveWithCusps_le_rfl A') z o _ (isOpen_ne.mem_nhds (Ne.symm n)) rfl
    exact ⟨e, u.1, (Mt_swap_iff (isMatchedSubgroupPair_group b)).1 u.2⟩
  obtain ⟨A₂, l', c⟩ := exists_level_isMatchedSubgroupPair b lv p2 l.1
  obtain ⟨S, f, e, -⟩ := A₁.lv
  obtain ⟨S', f', e', -⟩ := A₂.lv
  obtain ⟨q, N, U, hU⟩ := exists_openSubgroup_res_eq_subrelation b lv p2 l l' c f f' e e' (R₁ := R ⊓ (X.PointwiseFixingSubgroup S).prod (X'.PointwiseFixingSubgroup S')) fun _ _ => Iff.rfl
  refine ⟨A₂, _, l', ⟨q, (exists_openSubgroup_res_eq_subrelation (sb_B_swap b) lv p2 l' l (isMatchedSubgroupPair_swap c) f' f e' e fun s s' => mem_swapProdSubgroup.trans (and_congr mem_swapProdSubgroup.symm and_comm)).1, ?_, ?_⟩, inf_le_left, N⟩
  · refine (isClosed_and_relIndex_ne_zero_of_openSubgroup (U.comap (MonoidHom.fst _ _) continuous_fst) cl (Subgroup.map_mono inf_le_left) ?_).1
    rintro _ ⟨g, m, rfl⟩ u
    exact (hU g m u).imp fun g' h => ⟨h.1, Prod.ext h.2.1 h.2.2⟩
  · have := Subgroup.quotient_finite_of_isOpen _ U.isOpen
    obtain ⟨k, k0, -, u⟩ := U.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite (X.res g.1)
    obtain ⟨g', m', q, -⟩ := hU (g ^ k) (pow_mem gR k) (by simpa using u)
    refine ⟨g', m', ?_⟩
    by_contra! w
    exact mv (fixes_tame_root_of_pow_fixes_tame_roots wi p2 k0.ne' (by simpa [q] using w) m y pm ym)
end ProPGrothendieck.CurvesOverTowers
