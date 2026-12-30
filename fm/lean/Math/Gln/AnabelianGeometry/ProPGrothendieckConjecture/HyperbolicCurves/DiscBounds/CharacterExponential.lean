import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.DiscretelyValuedSubfield
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Automorphisms.ActionOnPlaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.CharacterFamilies.FunctionRing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AnalyticCharacters.ExponentialLogarithm

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
theorem dense_closure_presentation_generators [TotallyDisconnectedSpace Q] (hP : ProP p Q) {g n : ℕ} {a b : Fin g → Q} {x : Fin n → Q} (h : CurveSurfaceGroup.Pre p a b x) :
    Dense (Subgroup.closure (Set.range a ∪ Set.range b ∪ Set.range x) : Set Q) := by
  rw [dense_iff_inter_open]
  rintro W hW ⟨u, hu⟩
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (U := (fun y => u * y) ⁻¹' W) (hW.preimage (by fun_prop)) (by simpa using hu)
  set N : Subgroup Q := U.toOpenSubgroup.toSubgroup
  have : N.Normal := U.isNormal'
  obtain ⟨e, he⟩ := hP N U.isOpen' this
  have : Finite (Q ⧸ N) := Nat.finite_of_card_ne_zero (he ▸ pow_ne_zero _ (Fact.out : p.Prime).ne_zero : N.index ≠ 0)
  have i : IsPGroup p (Q ⧸ N) := IsPGroup.of_card he
  let q := QuotientGroup.mk' N
  let K : Subgroup (Q ⧸ N) := (Subgroup.closure (Set.range a ∪ Set.range b ∪ Set.range x)).map q
  have m : ∀ y ∈ Set.range a ∪ Set.range b ∪ Set.range x, q y ∈ K := fun y hy => Subgroup.mem_map_of_mem _ (Subgroup.subset_closure hy)
  have r : CuspedSurfaceGroupWeights.rel (q ∘ a) (q ∘ b) (q ∘ x) = 1 := by
    simpa only [CuspedSurfaceGroupWeights.rel, map_list_prod, List.map_ofFn, Function.comp_def, map_mul, map_inv, map_one] using congrArg q h.1
  obtain ⟨t, ⟨t1, t2⟩, -⟩ := h.2 K (i.to_subgroup K) (fun j => ⟨_, m _ (.inl (.inl ⟨j, rfl⟩))⟩) (fun j => ⟨_, m _ (.inl (.inr ⟨j, rfl⟩))⟩) (fun j => ⟨_, m _ (.inr ⟨j, rfl⟩)⟩)
    (K.subtype_injective (by simpa only [CuspedSurfaceGroupWeights.rel, map_list_prod, List.map_ofFn, Function.comp_def, map_mul, map_inv, map_one, Subgroup.subtype_apply] using r))
  have : DiscreteTopology (Q ⧸ N) := QuotientGroup.discreteTopology U.isOpen'
  have k : K.subtype.comp t = q := (h.2 _ i _ _ _ r).unique
    ⟨t1.comp K.subtype, fun j => congrArg Subtype.val (t2.1 j), fun j => congrArg Subtype.val (t2.2.1 j), fun j => congrArg Subtype.val (t2.2.2 j)⟩
    ⟨(IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨v, hv, uv⟩ : q u ∈ K := by rw [← k]; exact (t u).2
  exact ⟨v, by simpa using hU (QuotientGroup.eq.1 uv.symm : u⁻¹ * v ∈ N), hv⟩
theorem openSubgroup_topologically_finitely_generated {S : Set Q} (f : S.Finite) (d : Dense (Subgroup.closure S : Set Q)) (O : OpenSubgroup Q) :
    ∃ (n : ℕ) (x : Fin n → Q), Subgroup.closure (Set.range x) ≤ O.toSubgroup ∧ (O : Set Q) ⊆ closure (Subgroup.closure (Set.range x) : Set Q) := by
  have := f.to_subtype
  have := Subgroup.finiteIndex_of_finite_quotient (H := O.toSubgroup)
  obtain ⟨T, hT⟩ := (Group.fg_iff_subgroup_fg _).1 (Subgroup.fg_of_index_ne_zero (O.toSubgroup.subgroupOf (Subgroup.closure S)))
  have e : Subgroup.closure (Set.range fun i => ((T.equivFin.symm i).1 : Q)) = O.toSubgroup ⊓ Subgroup.closure S := by
    rw [← Subgroup.subgroupOf_map_subtype, ← hT, MonoidHom.map_closure]
    congr 1
    ext y
    exact ⟨fun ⟨i, e⟩ => ⟨_, (T.equivFin.symm i).2, e⟩, fun ⟨z, m, e⟩ => ⟨T.equivFin ⟨z, m⟩, by simpa using e⟩⟩
  exact ⟨_, _, e ▸ inf_le_left, e ▸ d.open_subset_closure_inter O.isOpen⟩
theorem exists_hom_eq_sum_padicInt_generators (O : OpenSubgroup Q) {n : ℕ} {x : Fin n → Q} (h : Subgroup.closure (Set.range x) ≤ O.toSubgroup) (d : (O : Set Q) ⊆ closure (Subgroup.closure (Set.range x) : Set Q)) :
    (∀ a : Fin n → ℤ_[p], ∃ u ∈ O.toSubgroup, ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l → l u = ∑ i, zC p (a i) * l (x i)) ∧
    ∀ u ∈ O.toSubgroup, ∃ a : Fin n → ℤ_[p], ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l → l u = ∑ i, zC p (a i) * l (x i) := by
  classical
  let e : Q → {l : Q → ℂ_[p] // NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l} → ℂ_[p] := fun u l => l.1 u
  have em : ∀ a ∈ O.toSubgroup, ∀ b ∈ O.toSubgroup, e (a * b) = e a + e b := fun a ha b hb => funext fun l => by simpa using (l.2.2.2.2 a ha b hb).2
  have e0 : e 1 = 0 := funext fun l => dp_one l.2
  have ce : ContinuousOn e O := continuousOn_pi.2 fun l => l.2.2.1
  let Z : (Fin n → ℤ_[p]) →+ _ := AddMonoidHom.mk' (fun a => ∑ i, zC p (a i) • e (x i)) fun a b => by simp [add_smul, Finset.sum_add_distrib]
  have cZ : Continuous Z := show Continuous fun a : Fin n → ℤ_[p] => ∑ i, zC p (a i) • e (x i) from continuous_finsetSum _ fun i _ => continuous_pi fun l =>
    ((ProPGrothendieck.SurfaceActionWeightCriterion.continuous_zC (p := p)).comp (continuous_apply i)).mul (continuous_const (y := e (x i) l))
  have z : ∀ a, Z a = ∑ i, zC p (a i) • e (x i) := fun _ => rfl
  have k : ∀ u a, e u = Z a → ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l → l u = ∑ i, zC p (a i) * l (x i) := fun u a q l hl =>
    (congrFun (q.trans (z a)) ⟨l, hl⟩).trans (Finset.sum_apply _ _ _)
  refine ⟨fun a => ?_, fun u hu => ?_⟩
  · let T : AddSubmonoid _ := ⟨⟨e '' O, by
      rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨_, mul_mem ha hb, em a ha b hb⟩⟩, 1, one_mem O, e0⟩
    obtain ⟨u, hu, q⟩ : Z a ∈ e '' O := by
      refine (DenseRange.piMap fun _ : Fin n => PadicInt.denseRange_natCast (p := p)).induction_on a
        ((O.isClosed.isCompact.image_of_continuousOn ce).isClosed.preimage cZ) fun m => ?_
      have : Z (Pi.map (fun _ => Nat.cast) m) = ∑ j, m j • e (x j) := (z _).trans (Finset.sum_congr rfl fun i _ => by
        rw [Pi.map_apply, map_natCast, Nat.cast_smul_eq_nsmul])
      rw [this]
      exact T.sum_mem fun j _ => T.nsmul_mem ⟨_, h (Subgroup.subset_closure ⟨j, rfl⟩), rfl⟩ _
    exact ⟨u, hu, k u a q⟩
  · suffices s : ∀ v ∈ Subgroup.closure (Set.range x), e v ∈ Z.range by
      obtain ⟨-, a, q⟩ := closure_minimal (t := (O : Set Q) ∩ e ⁻¹' Set.range Z) (fun v hv => ⟨h hv, s v hv⟩)
        (ce.preimage_isClosed_of_isClosed O.isClosed (isCompact_range cZ).isClosed) (d hu)
      exact ⟨a, k u a q.symm⟩
    intro v hv
    induction hv using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact ⟨Pi.single j 1, by
        rw [z, Finset.sum_eq_single j (fun i _ o => by rw [Pi.single_eq_of_ne o, map_zero, zero_smul]) (by simp), Pi.single_eq_same, map_one, one_smul]⟩
    | one => exact e0 ▸ zero_mem _
    | mul y z hy hz a b => exact em y (h hy) z (h hz) ▸ add_mem a b
    | inv y hy a =>
      have := em y (h hy) _ (inv_mem (h hy))
      rw [mul_inv_cancel, e0] at this
      rw [← neg_eq_of_add_eq_zero_right this.symm]
      exact neg_mem a
theorem exists_openSubgroup_eq_exp_of_isExponentialOnLine [TotallyDisconnectedSpace Q] (hp : p ≠ 2) (O : OpenSubgroup Q) {l n z} {ψ : CharacterSpace₂ p O.toSubgroup} (hl : NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l) (o : IsExponentialOnLine l n z ψ) :
    ∃ N : OpenSubgroup Q, ∀ u ∈ N, ψ.1 u = exp (z * l u) := by
  have p0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)
  have o1 := ψ.2.1.1.isOpen_inter_preimage O.isOpen (Metric.isOpen_ball (x := 1) (ε := (p : ℝ)⁻¹))
  have o2 := ((continuousOn_const (c := z)).mul hl.2.1).isOpen_inter_preimage O.isOpen (Metric.isOpen_ball (x := 0) (ε := (p : ℝ)⁻¹))
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (o1.inter o2)
    ⟨⟨O.one_mem, by simpa [ψ.2.1.2.2.1] using p0⟩, O.one_mem, by simpa [dp_one hl] using p0⟩
  refine ⟨N.toOpenSubgroup, fun u hu => ?_⟩
  obtain ⟨⟨m, a⟩, -, b⟩ := hN hu
  obtain ⟨E, E'⟩ := ex_holds₂ p ℂ_[p] hp (by simp)
  obtain ⟨L, L1, L2⟩ := E' _ (mem_ball_iff_norm.1 a).le
  have b : ‖z * l u‖ ≤ (p : ℝ)⁻¹ := (mem_ball_zero_iff.1 b).le
  have w : ‖(((p ^ (n + 2) : ℕ) : ℤ) : ℂ_[p])‖ ≤ 1 := IsUltrametricDist.norm_intCast_le_one _ _
  have := (E _ _ ((norm_mul_le_mul_of_le₂ L1 w).trans_eq (mul_one _)) ((norm_mul_le_mul_of_le₂ b w).trans_eq (mul_one _))).2.1
  rw [exp_mul_intCast_eq_zpow ex_holds₂ hp L1, L2, zpow_natCast, o.2 u m, show (p : ℂ_[p]) ^ (n + 2) * z * l u = z * l u * ((p ^ (n + 2) : ℕ) : ℤ) by push_cast; ring,
    sub_self, norm_zero, ← sub_mul, eq_comm, norm_eq_zero, mul_eq_zero, sub_eq_zero] at this
  rw [← L2, this.resolve_right (by exact_mod_cast pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
theorem generatorsAndCharacterOnLine_of_galoisActionAndLayers (co : ProPGrothendieck.HyperbolicCurves.RestrictionCompositionFormRules) (ga : ProPGrothendieck.HyperbolicCurves.GaloisActionAndLayers) : ProPGrothendieck.HyperbolicCurves.GeneratorsAndCharacterOnLine := by
  intro p _ X hp Q _ _ _ _ _ _ A O ⟨M, C, k, G, _⟩
  have := G.1.2.2.2.1
  obtain ⟨g, n, a, b, x, h, -⟩ := exists_pre_ne_zero_of_cusp G
  obtain ⟨m, y, y1, y2⟩ := openSubgroup_topologically_finitely_generated (((Set.finite_range a).union (Set.finite_range b)).union (Set.finite_range x)) (dense_closure_presentation_generators (compact_totallyDisconnected_proP_of_qt M (qt_of_gh G)).2.2 h) O.toOpenSubgroup
  refine ⟨⟨m, y, fun i => y1 (Subgroup.subset_closure ⟨i, rfl⟩), exists_hom_eq_sum_padicInt_generators O.toOpenSubgroup y1 y2⟩, fun l n z ψ hl ov => funext fun W => ?_⟩
  have r2 := fun ψ c (H : NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ψ c) => affine_matrix_cocycle_comp_openSubgroup A.mp O.toOpenSubgroup H
  obtain ⟨N, hN⟩ := exists_openSubgroup_eq_exp_of_isExponentialOnLine hp O.toOpenSubgroup hl.1 ov
  have q := twistedCocycle_character_rep ψ.2.1
  have := (fieldNaturality_holds p X hp _ _ _ _ _ (co_rc A.mp O.toOpenSubgroup q.1 q.2.1 q.2.2) W W.2).2.2 _ !![z] (r2 _ _ hl.1) (gm_mono_germ (A.mp.con N) fun s hs => by
    rw [Function.comp_apply, hN _ hs, rw_exp1]; rfl)
  exact (((corner_entry_of_base_of_fieldNaturality padicSimpson_w0 fieldNaturality_holds p X hp _ _ _ _ W.2).2 _ _ _).1 (r2 _ _ ψ.2.1) (r2 _ _ ψ.2.1)).1.trans ((congrFun (congrFun this 0) 0).trans (mul_comm _ _))
end ProPGrothendieck.HyperbolicCurves
