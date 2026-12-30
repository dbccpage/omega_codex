import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.Graphs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.LargeGroupOfPairs.Part03

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Topology Pointwise
section
variable {p : ℕ} [hp : Fact p.Prime] {X X' : ClosedCurveField p} {A A₁ : CurveWithCusps X} {A' A₁' : CurveWithCusps X'} {n : ℕ} {R : Subgroup (X.Au × X'.Au)}
theorem sh_cl {B : Subgroup (padicAbsGaloisGroup p)} (h : Birational₂.IsSubnormalUpToFiniteIndex n B) : IsClosed (B : Set (padicAbsGaloisGroup p)) := by
  cases n with
  | zero => rw [show B = ⊤ from h]; exact isClosed_univ
  | succ n => exact h.1
variable (h : A.Hh A' n R)
include h
theorem sh_j {s s'} (m : (s, s') ∈ R) (j : s ∈ A.J) : s' ∈ A'.J := ((h.nm _ m).2.2.1 (res_eq_one_iff_fixes_Cs.2 (group_le_fixing_constants A j))).2
theorem sh_d {s s' t'} (m : (s, s') ∈ R) (m' : (s, t') ∈ R) : s'⁻¹ * t' ∈ A'.K := (h.k.2 _).1 (by simpa using mul_mem (inv_mem m) m')
theorem eventually_graph_mem_fixing {S : Set X'.Ω} (f : S.Finite) (k : A'.K ≤ X'.PointwiseFixingSubgroup S) : ∀ᶠ s in HyperbolicCurves.nearOneFilter₂ X, ∀ s', (s, s') ∈ R → s' ∈ X'.PointwiseFixingSubgroup S :=
  ((eventually_all_finite f).2 fun y o => show ∀ᶠ s in HyperbolicCurves.nearOneFilter₂ X, ∀ s', (s, s') ∈ R → s' y = y from h.ct y fun g m => mem_Fx_iff_forall_apply_eq.1 (k m) y o).mono fun _ h s' m => mem_Fx_iff_forall_apply_eq.2 fun y o => h y o s' m
variable (p2 : p ≠ 2)
include p2
theorem sh_pull (l : A'.IsCoveringWithSameCusps A₁') : ∃ A₁, IsPulledBackLevel A A' R A₁ A₁' := by
  have o : A.IsCoveringGroup ((R ⊓ A.J.prod A₁'.J).map (MonoidHom.fst _ _)) := by
    refine ⟨?_, ?_, fun V v c s j e => ⟨(s, 1), ⟨h.k.1 s (Subgroup.mem_sInf.2 fun H h => h.2.2 V v c s j e), j, one_mem A₁'.J⟩, rfl⟩⟩
    · rintro _ ⟨⟨s, s'⟩, m, rfl⟩
      exact m.2.1
    · obtain ⟨S', f', e', -⟩ := A₁'.lv
      obtain ⟨S, f, e, -⟩ := A.lv
      obtain ⟨T, g, k⟩ := eventually_graph_mem_fixing h f' ((matchedSubgroup_k l.1).trans (e' ▸ Fx_le_Fx_of_subset Set.subset_union_left))
      refine ⟨S ∪ T, f.union g, fun s m => ?_⟩
      have j : s ∈ A.J := e ▸ Fx_le_Fx_of_subset (Set.union_subset_union_left _ Set.subset_union_left) m
      obtain ⟨s', r⟩ := h.su.1 s j
      exact ⟨_, ⟨r, j, e'.ge (mem_fixing_union_constants_iff₂.2 ⟨k s (Fx_le_Fx_of_subset (Set.subset_union_right.trans Set.subset_union_left) m) s' r, group_le_fixing_constants A' (sh_j h r j)⟩)⟩, rfl⟩
  obtain ⟨A₁, l₁, e⟩ := (levelsRanksParameters_holds p X p2 A).1 _ o
  refine ⟨A₁, l₁, l, fun ⟨s, s'⟩ m j => ?_⟩
  rw [e]
  refine ⟨?_, fun i => ⟨_, ⟨m, j, i⟩, rfl⟩⟩
  rintro ⟨⟨t, t'⟩, m', q⟩
  obtain rfl : t = s := q
  simpa using mul_mem (show t' ∈ A₁'.J from m'.2.2) (matchedSubgroup_k l.1 (sh_d h m'.1 m))
theorem existsUnique_class_matchAlongGraph {M : Type} [AddCommGroup M] {𝓕 e'} (z : A'.IsHomExtendedByZero 𝓕 e') (k : ∀ k ∈ A'.K, e' k = 0) : ∃! e, A.IsHomExtendedByZero 𝓕 e ∧ MatchAlongGraph A R (M := M) e e' := by
  classical
  choose! f f2 using h.su.1
  have mt : MatchAlongGraph A R (Set.indicator A.J (e' ∘ f)) e' := fun g m j => by
    have d := sh_d h (s := g.1) (s' := g.2) m (f2 _ j)
    rw [Set.indicator_of_mem j, Function.comp_apply, ← mul_inv_cancel_left g.2 (f g.1), z.1 _ (sh_j h (s := g.1) m j) _ (matchedSubgroup_k (curveWithCusps_le_rfl A').1 d), k _ d, add_zero]
  refine ⟨_, ⟨⟨fun s j t i => ?_, fun s j => Set.indicator_of_notMem j _, fun W w => ?_⟩, mt⟩, fun e h' => funext fun s => ?_⟩
  · exact (mt _ (mul_mem (f2 s j) (f2 t i)) (mul_mem j i)).trans ((z.1 _ (sh_j h (f2 s j) j) _ (sh_j h (f2 t i) i)).trans (congrArg₂ (· + ·) (mt _ (f2 s j) j).symm (mt _ (f2 t i) i).symm))
  · obtain ⟨H, o, hH⟩ := z.2.2 W w
    obtain ⟨A₂', l, rfl⟩ := (levelsRanksParameters_holds p X' p2 A').1 H o
    obtain ⟨A₂, l₂, -, c⟩ := sh_pull h p2 l
    refine ⟨_, l₂.1, fun s j => ?_⟩
    rw [Set.indicator_of_mem (l₂.1.1 j)]
    exact hH _ ((c _ (f2 s (l₂.1.1 j)) (l₂.1.1 j)).1 j)
  · by_cases j : s ∈ A.J
    · exact (h'.2 _ (f2 s j) j).trans (mt _ (f2 s j) j).symm
    · exact (h'.1.2.1 s j).trans (Set.indicator_of_notMem j _).symm
theorem graph_restrict_pullback_level (v : IsPulledBackLevel A A' R A₁ A₁') {S' : Set X'.Ω} (f' : S'.Finite) (e' : A₁'.J = X'.PointwiseFixingSubgroup (S' ∪ X'.ConstantField₃)) {R₁ : Subgroup (X.Au × X'.Au)} (r : ∀ g, g ∈ R₁ ↔ g ∈ R ∧ g.2 ∈ X'.PointwiseFixingSubgroup S') :
    A₁.Hh A₁' (n + 1) R₁ ∧ HyperbolicCurves.HoldsNearIdentity₃ X fun s => ∀ s', (s, s') ∈ R → (s, s') ∈ R₁ := by
  obtain ⟨l, l', c⟩ := v
  have le : R₁ ≤ R := fun g m => ((r _).1 m).1
  have js' : A₁'.J ≤ X'.PointwiseFixingSubgroup S' := e' ▸ Fx_le_Fx_of_subset Set.subset_union_left
  have N : ∀ᶠ s in HyperbolicCurves.nearOneFilter₂ X, ∀ s', (s, s') ∈ R → (s, s') ∈ R₁ := (eventually_graph_mem_fixing h f' ((matchedSubgroup_k l'.1).trans js')).mono fun s k s' m => (r _).2 ⟨m, k s' m⟩
  have N' : ∀ᶠ s in HyperbolicCurves.nearOneFilter₂ X, (∃ g ∈ R, X.res g.1 = X.res s) → ∃ s', (s, s') ∈ R₁ := (N.and h.nr.1).mono fun s k m => (k.2 m).imp k.1
  have M' : ∀ᶠ s' in HyperbolicCurves.nearOneFilter₂ X', (∃ g ∈ R, X'.res g.2 = X'.res s') → ∃ s, (s, s') ∈ R₁ :=
    ((show ∀ᶠ s' in HyperbolicCurves.nearOneFilter₂ X', s' ∈ X'.PointwiseFixingSubgroup S' from ⟨S', f', fun _ m => m⟩).and h.nr.2).mono fun s k m => (k.2 m).imp fun t o => (r _).2 ⟨o, k.1⟩
  obtain ⟨_, -, -, t, -, ht⟩ := A.lv
  obtain ⟨_, -, -, t', -, ht'⟩ := A'.lv
  obtain ⟨U, hU⟩ := HyperbolicCurves.e1_U p2 ht N'
  obtain ⟨W, hW⟩ := HyperbolicCurves.e1_U p2 ht' M'
  have hU' : ∀ g ∈ R, X.res g.1 ∈ U → ∃ g' ∈ R₁, X.res g'.1 = X.res g.1 ∧ X'.res g'.2 = X'.res g.2 := fun g m u => by
    obtain ⟨s, k, q⟩ := hU _ u
    obtain ⟨s', m'⟩ := k ⟨g, m, q.symm⟩
    have := res_eq_one_iff_fixes_Cs.2 (group_le_fixing_constants A' ((h.nm _ (mul_mem (inv_mem m) (le m'))).2.2.1 (by simp [q])).2)
    exact ⟨_, m', q, (inv_mul_eq_one.1 (by simpa using this)).symm⟩
  have hW' : ∀ g ∈ R, X'.res g.2 ∈ W → ∃ g' ∈ R₁, X'.res g'.2 = X'.res g.2 := fun g m u => by
    obtain ⟨s', k, q⟩ := hW _ u
    obtain ⟨s, m'⟩ := k ⟨g, m, q.symm⟩
    exact ⟨_, m', q⟩
  have L := (levelsRanksParameters_holds p X p2 A).2.1 A₁ l
  have L' := (levelsRanksParameters_holds p X' p2 A').2.1 A₁' l'
  have cn' : ∀ g ∈ X'.PointwiseFixingSubgroup S', ∀ s ∈ A₁'.J, g * s * g⁻¹ ∈ A₁'.J := fun g m s j => e'.ge (mem_fixing_union_constants_iff₂.2 ⟨mul_mem (mul_mem m (js' j)) (inv_mem m), res_eq_one_iff_fixes_Cs.1 (by simp [res_eq_one_iff_fixes_Cs.2 (group_le_fixing_constants A₁' j)])⟩)
  have cn : ∀ g ∈ R₁, ∀ s ∈ A₁.J, g.1 * s * g.1⁻¹ ∈ A₁.J := fun g m s j => by
    obtain ⟨s', o⟩ := h.su.1 s (l.1.1 j)
    exact (c _ (mul_mem (mul_mem (le m) o) (inv_mem (le m))) (((h.nm g (le m)).1.1 s).2 (l.1.1 j))).2 (cn' _ ((r _).1 m).2 _ ((c _ o (l.1.1 j)).1 j))
  have fi := isClosed_and_relIndex_ne_zero_of_openSubgroup U (sh_cl h.sn.1) (Subgroup.map_mono le) (by rintro _ ⟨g, m, rfl⟩ u; exact (hU' g m u).imp fun g' k => ⟨k.1, k.2.1⟩)
  have fi' := isClosed_and_relIndex_ne_zero_of_openSubgroup W (sh_cl h.sn.2.1) (Subgroup.map_mono le) (by rintro _ ⟨g, m, rfl⟩ u; exact hW' g m u)
  refine ⟨⟨⟨L.2.1 h.hy.1, L'.2.1 h.hy.2.1, l.2.trans h.hy.2.2⟩, fun g m => ?_, ⟨fun s k => (r _).2 ⟨h.k.1 s (L.1.le k), one_mem _⟩, fun s => ?_⟩, ⟨fun s j => ?_, fun s' j => ?_⟩,
    ⟨⟨fi.1, _, Subgroup.map_mono le, .inl fi.2, h.sn.1⟩, ⟨fi'.1, _, Subgroup.map_mono le, .inl fi'.2, h.sn.2.1⟩, ?_⟩,
    ⟨N'.mono fun s k ⟨g, m, q⟩ => k ⟨g, le m, q⟩, M'.mono fun s k ⟨g, m, q⟩ => k ⟨g, le m, q⟩⟩, fun y k => ?_, ?_⟩, N⟩
  · obtain ⟨m0, m1⟩ := (r _).1 m
    have a := h.nm _ m0
    have b : g.2 ∈ A'.J → g.2 ∈ A₁'.J := fun j => e'.ge (mem_fixing_union_constants_iff₂.2 ⟨m1, group_le_fixing_constants A' j⟩)
    exact ⟨⟨fun s => ⟨fun j => by simpa [mul_assoc] using cn _ (inv_mem m) _ j, cn _ m s⟩, fun V => by rw [l.2]; exact a.1.2 V⟩,
      ⟨fun s => ⟨fun j => by simpa [mul_assoc] using cn' _ (inv_mem m1) _ j, cn' _ m1 s⟩, fun V => by rw [l'.2]; exact a.2.1.2 V⟩,
      fun z => ⟨(c g m0 (a.2.2.1 z).1).2 (b (a.2.2.1 z).2), b (a.2.2.1 z).2⟩, fun z => b (a.2.2.2 z)⟩
  · rw [r, L'.1, h.k.2]
    exact ⟨And.left, fun k => ⟨k, js' (matchedSubgroup_k l'.1 k)⟩⟩
  · exact (h.su.1 s (l.1.1 j)).imp fun s' m => (r _).2 ⟨m, js' ((c _ m (l.1.1 j)).1 j)⟩
  · exact (h.su.2 s' (l'.1.1 j)).imp fun s m => ⟨(c _ m.2 m.1).2 j, (r _).2 ⟨m.2, js' j⟩⟩
  · obtain ⟨g0, m0, n0⟩ := h.sn.2.2
    obtain ⟨V, v⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one W.isOpen (one_mem W)
    obtain ⟨⟨_, ⟨g, m, rfl⟩, u⟩, ne⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 (subnormal_inf_normal_ne_bot V.2 V.1.isClosed (fun e => not_small_bot (e ▸ (smallGroupProperties_holds p p2).1 ⊤ _ (smallGroupProperties_holds p p2).2.2.1 (relIndex_ne_zero_of_isOpen_galois V.1.isOpen _))) n _ h.sn.2.1 fun e => n0 (e.le ⟨g0, m0, rfl⟩))
    exact (hW' g m (v u)).imp fun g' k => ⟨k.1, fun e => ne (Subtype.ext (k.2.symm.trans e))⟩
  · rw [L'.1] at k
    exact (h.ct y k).imp fun T k => ⟨k.1, fun s m s' o => k.2 s m s' (le o)⟩
  · refine (isClosed_and_relIndex_ne_zero_of_openSubgroup (U.comap (MonoidHom.fst _ _) continuous_fst) h.cl (Subgroup.map_mono le) ?_).1
    rintro _ ⟨g, m, rfl⟩ u
    exact (hU' g m u).imp fun g' k => ⟨k.1, Prod.ext k.2.1 k.2.2⟩
end
theorem sh_of : GraphClassPullbackUnique := by
  intro p _ X p2 A X' A' n R h
  refine ⟨fun M _ 𝓕 e' => existsUnique_class_matchAlongGraph h p2, fun A₁' l => ?_⟩
  obtain ⟨A₁, v⟩ := sh_pull h p2 l
  obtain ⟨S', f', e', -⟩ := A₁'.lv
  obtain ⟨q, N⟩ := graph_restrict_pullback_level h p2 v f' e' (R₁ := R ⊓ (X'.PointwiseFixingSubgroup S').comap (MonoidHom.snd _ _)) fun _ => Iff.rfl
  exact ⟨A₁, _, v, q, inf_le_left, fun g m j => ⟨m, (mem_fixing_union_constants_iff₂.1 (e'.le ((v.2.2 g m (v.1.1.1 j)).1 j))).1⟩, N⟩
end ProPGrothendieck.CurvesOverTowers
