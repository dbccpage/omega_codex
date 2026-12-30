import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart05.Part01
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.AffineCocycle
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart05.Statement


noncomputable section

namespace ProPGrothendieck.MonodromyTensorLemmas.M
open Filter Topology ProPGrothendieck.MonodromyTensorLemmas.D ProPGrothendieck.MonodromyTensorLemmas.H Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
variable {p : ℕ} [hp : Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] {α : E →* MulAut Q}
variable [IsTopologicalGroup E]

omit [IsTopologicalGroup E] in
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SurfaceGroupOuterActions ProPGrothendieck.SurfaceGroupOuterActions.A in
theorem lemmasPart05_lemma1 {g : ℕ} [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {a b : Fin g → Q} (hP : ProP p Q) (sf : IsProPSurfaceGroup p a b) {κ : MulAut Q} (cκ : Continuous κ)
    (s : ∀ l : Q →* Multiplicative ℤ_[p], Continuous l → ∀ q, (p : ℤ_[p]) ∣ (l (κ q / q)).toAdd) (y : Q) : Tendsto (fun n : ℕ => (κ ^ p ^ n) y) atTop (𝓝 y) := by
  classical
  obtain ⟨l, l1, -, -, -, l2⟩ := SurfaceGroupOuterActions.A.padicCharacterCoordinates_holds p Q g a b hP sf
  have he : HyperbolicCurves.isTrivialOnFrattiniQuotient p κ.toMonoidHom := ⟨cκ, fun D d1 d2 d3 q => l2 D d1 d2 _ (.inr ⟨d3, fun i => s _ (l1 i).1 q⟩)⟩
  refine tendsto_nhds.2 fun U o m => ?_
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (o.preimage (continuous_mul_const y)) (by simpa using m)
  have nn := N.isNormal'
  obtain ⟨n, e⟩ := hP N.toSubgroup N.isOpen nn
  obtain ⟨c, k⟩ := exists_length_iteratedDifference_mem_addSubgroup N.toSubgroup e
  let f : Q → ℂ_[p] := ((· * y⁻¹) ⁻¹' N.toSubgroup).indicator 1
  have ⟨p0, p1⟩ := padicComplex_p_ne_zero_and_norm_lt_one (p := p)
  set r := ‖(p : ℂ_[p])‖ with hr
  have r0 : 0 < r := norm_pos_iff.2 p0
  have iv : ∀ l : List Q, (∀ x, ‖IteratedDifference₂ l f x‖ ≤ 1) ∧ ∀ u ∈ N.toSubgroup, ∀ x, IteratedDifference₂ l f (u * x) = IteratedDifference₂ l f x := fun l => by
    induction l with
    | nil => exact ⟨fun x => (norm_indicator_le_norm_self _ x).trans norm_one.le, fun u m x => if_congr (by rw [Set.mem_preimage, mul_assoc]; exact N.toSubgroup.mul_mem_cancel_left m) rfl rfl⟩
    | cons z l i => exact ⟨fun x => padicComplex_norm_sub_le_of_le₂ (i.1 _) (i.1 _), fun u m x => by simp only [IteratedDifference₂]; rw [i.2 u m, ← i.2 _ (nn.conj_mem u m z) (z * x)]; simp [mul_assoc]⟩
  have t : ∀ j (l : List Q), j * (c + 1) ≤ l.length → ∀ x, ‖IteratedDifference₂ l f x‖ ≤ r ^ j := fun j => by
    induction j with
    | zero => exact fun l _ => by simpa using (iv l).1
    | succ j i =>
      intro l u
      rw [add_mul] at u
      rw [← l.take_append_drop c, iteratedDifference_append]
      refine k ℂ_[p] ⟨⟨⟨{z | ‖z‖ ≤ r ^ (j + 1)}, fun a b => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)⟩, norm_zero.trans_le (by positivity)⟩, fun a => (norm_neg _).trans_le a⟩ _ (fun x => ?_)
        (fun u m x => by rw [(iv _).2 u m, sub_self]; exact zero_mem _) _ (by simp; omega)
      show ‖_‖ ≤ _
      rw [nsmul_eq_mul, norm_mul, pow_succ']
      exact mul_le_mul_of_nonneg_left (i _ (by simp; omega) x) r0.le
  have d := Real.rpow_inv_natCast_pow r0.le c.succ_ne_zero
  set δ := r ^ ((c.succ : ℕ) : ℝ)⁻¹
  have d0 : 0 ≤ δ := by positivity
  have d1 : δ < 1 := lt_of_pow_lt_pow_left₀ c.succ zero_le_one (by rwa [d, one_pow])
  have d2 : r ≤ δ := d ▸ pow_le_of_le_one d0 d1.le c.succ_ne_zero
  have A : HyperbolicCurves.hasAugmentationPowerBound r⁻¹ δ f := ⟨IsClopen.continuous_indicator (N.isClopen.preimage (continuous_mul_const _)) continuous_one, fun l x => (t _ l (Nat.div_mul_le_self _ _) x).trans (by
    rw [le_inv_mul_iff₀ r0, ← pow_succ', ← d, ← pow_mul]
    exact pow_le_pow_of_le_one d0 d1.le (Nat.lt_mul_div_succ _ (Nat.succ_pos _)).le)⟩
  have C : ∀ n x, (HyperbolicCurves.precomposeEnd κ.toMonoidHom ^ n) f x = f ((κ ^ n) x) := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n i => exact fun u => by rw [pow_succ', pow_succ]; exact i (κ u)
  filter_upwards [((tendsto_pow_atTop_nhds_zero_of_lt_one d0 d1).mul_const (δ * r⁻¹ * δ ^ 0)).eventually_lt_const (by simp : _ < (1 : ℝ))] with n h
  have := ((((HyperbolicCurves.p1_k d1.le d2 he).pw d1.le d2 d0 n) _ f A).2 [] y).trans_lt (lt_of_eq_of_lt (by simp [pow_succ, mul_assoc]) h)
  refine by_contra fun o => ?_
  have o : (κ ^ p ^ n) y * y⁻¹ ∉ N.toSubgroup := fun m => o (by simpa using hN m)
  rw [show IteratedDifference₂ [] _ y = f _ - f y from congrArg (· - f y) (C _ y), show f ((κ ^ p ^ n) y) = 0 from if_neg o] at this
  simp [f] at this
omit hp

theorem layerFrames_of_atEveryPrime (fe : FramesExist₂AtEveryPrime) : LayerFramesAtEveryPrime := by
  intro p hp Y E _ _ _ α ck _ kw
  have pp : AbsoluteGrothendieck.SecondMomentDistributions.ProP p Y.Q := fun N o _ => Y.pro ⟨N, o⟩
  refine ⟨?_, fun G U h τ ⟨t1, t2, t3, t4⟩ h2 => ?_⟩
  · have o := SurfaceGroupOuterActions.C.isOpen_trivialModPSubgroup pp Y.sf ck
    have : CompactSpace (SurfaceGroupOuterActions.C.trivialModPSubgroup p α) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ o).isCompact
    exact ⟨⟨_, o⟩, actsThroughProP_of_tendsto (fun y => ck.comp (continuous_subtype_val.prodMk continuous_const)) fun e => lemmasPart05_lemma1 pp Y.sf (ck.comp (.prodMk_right _)) e.2, fun e ⟨q, i⟩ l _ y => by simp [← i]⟩
  obtain ⟨g, x, sy⟩ := (SurfaceActionWeightCriterion.systemsCocyclesSecondHomology_holds_atEveryPrime p Y U).1 U.isOpen
  have hg := ((SurfaceActionWeightCriterion.systemsCocyclesSecondHomology_holds_atEveryPrime p Y U).2 g x sy).1
  obtain ⟨-, z, -, s⟩ := sy
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.1 U.isClosed.isCompact
  let Z : SurfaceActionWeightCriterion.ClosedProPSurfaceGroupAtEveryPrime p := ⟨U.toSubgroup, g, _, _, Y.odd, fun W => let ⟨_, a⟩ := Y.pro ⟨W.toSubgroup.map U.toSubgroup.subtype, U.isOpen.isOpenMap_subtype_val _ W.isOpen⟩
    ((Nat.dvd_prime_pow hp.out).1 (Dvd.intro _ (Subgroup.index_map_subtype _).symm |>.trans a.dvd)).imp fun _ => (·.2), s⟩
  choose k k1 k2 using fun e : G.toSubgroup => t4 e e.2
  obtain ⟨β, b⟩ : ∃ β : G.toSubgroup →* MulAut U.toSubgroup, ∀ e y, β e y = k e y := ⟨.mk' (fun e => ⟨⟨k e, k e⁻¹, fun y => Subtype.ext (by simp [k1]), fun y => Subtype.ext (by simp [k1])⟩, fun y z => Subtype.ext (by simp [k1])⟩)
    fun e e' => MulEquiv.ext fun y => Subtype.ext (by simp [k1]), fun _ _ => rfl⟩
  simp only [← b] at k1 k2
  have cb : Continuous fun z : G.toSubgroup × U.toSubgroup => β z.1 z.2 := continuous_induced_rng.2 ((ck.comp (continuous_subtype_val.prodMap continuous_subtype_val)).congr fun z => (k1 ..).symm)
  obtain ⟨W, e⟩ := exists_weight_grading_eq_germs cb (weight_condition_restrict_open k1 kw)
  obtain ⟨χ, g', σ, x, ρ, d, J, u, ok, -⟩ := fe p h _ W Z β τ h2 cb t1 t2 k2 fun O l y i => e ▸ ⟨mem_weight_germs_of_additiveOn O i y 1 (by simp), mem_weight_germs_of_additiveOn O i y (-1) (by simp)⟩
  refine ⟨W, ⟨Z, h, β, τ, χ, g', σ, x, ρ, d, J, u, ok⟩, .refl _, rfl, weight_condition_restrict_open k1 kw, fun O i => t3 O fun e j => i (MulEquiv.ext fun y => Subtype.ext ((k1 e y).trans (DFunLike.congr_fun j _))), Nat.sub_eq_of_eq_add hg, fun y => ⟨rfl, (k1 · y)⟩, fun ψ =>
    ⟨fun i O F a c j => i ⟨O.toSubgroup.map G.toSubgroup.subtype, G.isOpen.isOpenMap_subtype_val _ O.isOpen⟩ F a c ?_, fun i O F a c j => i (O.comap G.toSubgroup.subtype continuous_subtype_val) F a c fun e m q => j e m _ fun y => ⟨k1 e y, congrFun q y⟩⟩⟩
  rintro _ ⟨e, m, rfl⟩ κ q
  obtain rfl : κ = β e := funext fun y => Subtype.ext ((q y).1.trans (k1 e y).symm)
  exact j e m (funext fun y => (q y).2)

end ProPGrothendieck.MonodromyTensorLemmas.M
