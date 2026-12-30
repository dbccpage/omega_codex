import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.PolynomialLayers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.Digits
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Analytic.Stability

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Topology Matrix
open ProPGrothendieck.SurfaceGroupOuterActions (IteratedDifference₂)
open ProPGrothendieck.SurfaceGroupOuterActions.A (a2_map a2_add a2_pre a2_app iteratedDifference_append padicComplex_norm_sub_le_of_le₂ padicComplex_p_ne_zero_and_norm_lt_one exists_length_iteratedDifference_mem_addSubgroup)
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
theorem tendsto_aut_pow_apply {p g : ℕ} [Fact p.Prime] [T2Space Q] [TotallyDisconnectedSpace Q] {a b : Fin g → Q} (hP : ProP p Q) (sf : IsProPSurfaceGroup p a b) {κ : MulAut Q} (s : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ κ) (y : Q) :
    Tendsto (fun n : ℕ => (κ ^ p ^ n) y) atTop (𝓝 y) := by
  classical
  obtain ⟨l, l1, -, -, -, l2⟩ := SurfaceGroupOuterActions.A.padicCharacterCoordinates_holds p Q g a b hP sf
  have iso : Isometry (zC p) := AddMonoidHomClass.isometry_of_norm _ SenTheoryCharts.norm_zC₂
  have he : HyperbolicCurves.isTrivialOnFrattiniQuotient p κ.toMonoidHom := ⟨s.1, fun D d1 d2 d3 q => l2 D d1 d2 _ (.inr ⟨d3, fun i => by
    obtain ⟨v, -, k⟩ := s.2.2 q trivial
    refine ⟨(l i v).toAdd, iso.injective ?_⟩
    rw [map_div, toAdd_div, map_sub, map_mul, map_natCast]
    exact sub_eq_of_eq_add' (k (fun u => zC p (l i u).toAdd) ⟨continuousOn_const, (iso.continuous.comp (continuous_toAdd.comp (l1 i).1)).continuousOn, rfl, fun u _ v _ => ⟨(mul_one _).symm, by simp⟩⟩)⟩)⟩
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
def lgP {A : Type} [AddCommGroup A] [TopologicalSpace A] (O : Subgroup Q) (c : ℕ) (f : Q → A) : Prop := Continuous f ∧ ∀ l : List Q, l.length = c → (∀ x ∈ l, x ∈ O) → IteratedDifference₂ l f = 0
variable {I : Type} [Finite I] {z : I → Q} (dn : ∀ D : Subgroup Q, IsClosed (D : Set Q) → (∀ i, z i ∈ D) → ∀ y, y ∈ D) {O : Subgroup Q} (hO : IsOpen (O : Set Q))
include dn hO
theorem exists_finite_topological_generators : ∃ G : Set Q, G.Finite ∧ G ⊆ O ∧ ∀ D : Subgroup Q, IsClosed (D : Set Q) → G ⊆ D → O ≤ D := by
  let Γ := Subgroup.closure (Set.range z)
  have dn : Dense (Γ : Set Q) := dn Γ.topologicalClosure Γ.isClosed_topologicalClosure fun i => Γ.le_topologicalClosure (Subgroup.subset_closure ⟨i, rfl⟩)
  have : Finite (Q ⧸ O) := O.quotient_finite_of_isOpen hO
  have : O.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : Group.FG Γ := Group.closure_finite_fg _
  obtain ⟨T, hT, fT⟩ := (Subgroup.fg_iff _).1 ((Group.fg_iff_subgroup_fg _).1 (Subgroup.fg_of_index_ne_zero (O.subgroupOf Γ)))
  refine ⟨Γ.subtype '' T, fT.image _, ?_, fun D cD h y hy => ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact (hT.le (Subgroup.subset_closure ht) :)
  · have : O.subgroupOf Γ ≤ D.subgroupOf Γ := hT ▸ (Subgroup.closure_le _).2 fun t ht => h ⟨t, ht, rfl⟩
    exact closure_minimal (fun x hx => this (x := ⟨x, hx.2⟩) hx.1) cD (dn.open_subset_closure_inter hO hy)
theorem exists_finite_set_forall_mem_closed_addSubgroup (c : ℕ) : ∃ S : Set Q, S.Finite ∧ ∀ (A : Type) [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] (W : AddSubgroup A) (f : Q → A),
    IsClosed (W : Set A) → lgP O c f → (∀ s ∈ S, f s ∈ W) → ∀ y, f y ∈ W := by
  induction c with
  | zero => exact ⟨∅, Set.finite_empty, fun A _ _ _ W f _ h _ y => by rw [show f = 0 from h.2 [] rfl (by simp)]; exact W.zero_mem⟩
  | succ c ih =>
    obtain ⟨S, fS, h⟩ := ih
    obtain ⟨G, fG, sG, hG⟩ := exists_finite_topological_generators dn hO
    have : Finite (Q ⧸ O) := O.quotient_finite_of_isOpen hO
    refine ⟨S ∪ Set.image2 (· * ·) G S ∪ Set.range fun q : Q ⧸ O => q.out⁻¹, (fS.union (fG.image2 _ fS)).union (Set.finite_range _), fun A _ _ _ W f cW ⟨cf, k⟩ m y => ?_⟩
    let D : Subgroup Q := ⟨⟨⟨{x | ∀ y, f (x * y) - f y ∈ W}, fun {a b} u v y => by simpa [mul_assoc] using W.add_mem (u (b * y)) (v y)⟩, fun y => by simp⟩,
      fun {a} u y => by simpa using W.neg_mem (u (a⁻¹ * y))⟩
    have cD : IsClosed (D : Set Q) := by
      have : (D : Set Q) = ⋂ y, (fun x => f (x * y) - f y) ⁻¹' W := Set.ext fun x => by rw [Set.mem_iInter]; rfl
      rw [this]
      exact isClosed_iInter fun y => cW.preimage (by fun_prop)
    have o := hG D cD fun g hg => h A W _ cW ⟨by fun_prop, fun l a b => by
        rw [a2_app]; exact k _ (by simp [a]) fun x hx => (List.mem_append.1 hx).elim (b x) fun e => List.mem_singleton.1 e ▸ sG hg⟩
      fun s hs => W.sub_mem (m _ (.inl (.inr ⟨g, hg, s, hs, rfl⟩))) (m _ (.inl (.inl hs)))
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul O y⁻¹
    have := W.add_mem (o u.2 (QuotientGroup.mk y⁻¹ : Q ⧸ O).out⁻¹) (m _ (.inr ⟨QuotientGroup.mk y⁻¹, rfl⟩))
    simpa [hu] using this
theorem exists_basis_over_subfield (F C : Type) [NontriviallyNormedField F] [CompleteSpace F] [NormedField C] [NormedAlgebra F C] {E : Type} [Group E] (κ : E →* MulAut Q) (ck : ∀ e, Continuous (κ e)) (c : ℕ) (st : ∀ e, ∀ q ∈ O, κ e q ∈ O) :
    ∃ (d : ℕ) (ρ : E →* Matrix (Fin d) (Fin d) F) (R : (Q → Q) → _) (φ : Fin d → Q → F), Continuous R ∧ (∀ e, ρ e = R (κ e⁻¹) ∧ ∀ i q, φ i (κ e⁻¹ q) = ∑ k, ρ e k i * φ k q) ∧ LinearIndependent F φ ∧
      ∀ f : Q → C, lgP O c f ↔ ∃ x : _ → C, (fun q => ∑ i, x i * algebraMap F C (φ i q)) = f := by
  obtain ⟨S, fS, h⟩ := exists_finite_set_forall_mem_closed_addSubgroup dn hO c
  have := fS.to_subtype
  let P : Submodule F (Q → F) :=
    { carrier := {f | lgP O c f}
      add_mem' := fun u v => ⟨u.1.add v.1, fun l a b => by rw [a2_add, u.2 l a b, v.2 l a b, add_zero]⟩
      zero_mem' := ⟨continuous_const, fun l _ _ => a2_map (0 : F →+ F) l 0⟩
      smul_mem' := fun r f u => ⟨u.1.const_smul r, fun l a b => by
        have := a2_map (AddMonoidHom.mulLeft r) l f
        rw [u.2 l a b] at this
        exact this.trans (funext fun _ => mul_zero r)⟩ }
  let r : P →ₗ[F] (S → F) := LinearMap.funLeft _ _ Subtype.val ∘ₗ P.subtype
  have hr : LinearMap.ker r = ⊥ := LinearMap.ker_eq_bot'.2 fun f e => Subtype.ext (funext fun y => h F ⊥ f isClosed_singleton f.2 (fun s hs => congrFun e ⟨s, hs⟩) y)
  have : FiniteDimensional F P := Module.Finite.of_injective r (LinearMap.ker_eq_bot.1 hr)
  obtain ⟨s, hs⟩ := r.exists_leftInverse_of_injective hr
  let a : E → P →ₗ[F] P := fun e => (LinearMap.funLeft _ _ (κ e⁻¹)).restrict fun f u => ⟨u.1.comp (ck _), fun l a b => by
    have := a2_pre (κ e⁻¹).toMonoidHom l f
    rw [u.2 _ (by simp [a]) fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact st _ _ (b y hy)] at this
    exact this⟩
  have ha : ∀ e f q, (a e f).1 q = f.1 (κ e⁻¹ q) := fun _ _ _ => rfl
  let b := Module.finBasis F P
  let ρ : E →* Matrix (Fin _) (Fin _) F := ⟨⟨fun e => LinearMap.toMatrix b b (a e), by
    rw [show a 1 = .id by ext f q; simp [ha], LinearMap.toMatrix_id]⟩, fun e e' => by
    rw [← LinearMap.toMatrix_comp b b b, ← show a (e * e') = a e ∘ₗ a e' by ext f q; simp [ha]]⟩
  have hρ : ∀ e k i, ρ e k i = b.repr (a e (b i)) k := fun e k i => LinearMap.toMatrix_apply _ _ _ _ _
  have ex : ∀ (f : P) q, f.1 q = ∑ k, b.repr f k * (b k).1 q := fun f q => by
    conv_lhs => rw [← b.sum_repr f]
    simp [-Module.Basis.sum_repr]
  simp only [mul_comm _ (algebraMap F C _), ← Algebra.smul_def]
  refine ⟨_, ρ, fun w k i => (b.coord k ∘ₗ s) fun t : S => (b i).1 (w t), fun i => (b i).1, continuous_pi fun k => continuous_pi fun i => (LinearMap.continuous_on_pi _).comp (continuous_pi fun t => (b i).2.1.comp (continuous_apply _)),
    fun e => ⟨Matrix.ext fun k i => (hρ e k i).trans (congrArg (b.repr · k) (LinearMap.congr_fun hs _).symm), fun i q => by simp only [hρ, ← ha, ← ex]⟩,
    b.linearIndependent.map' P.subtype P.ker_subtype, fun f => ⟨fun hf => ?_, fun ⟨x, e⟩ => e ▸ ⟨continuous_finsetSum _ fun i _ => (b i).2.1.smul continuous_const, fun l u v => ?_⟩⟩⟩
  · let W := Submodule.span F (f '' S)
    have : FiniteDimensional F W := .span_of_finite _ (fS.image f)
    have m := h C W.toAddSubgroup f W.closed_of_finiteDimensional hf fun s hs => Submodule.subset_span ⟨s, hs, rfl⟩
    let f' : Q → W := fun q => ⟨f q, m q⟩
    let w := Module.finBasis F W
    let u : Fin _ → P := fun j => ⟨w.coord j ∘ f', (w.coord j).continuous_of_finiteDimensional.comp (hf.1.subtype_mk _), fun l a b => by
      have z : IteratedDifference₂ l f' = 0 := funext fun y => Subtype.ext (congrFun ((a2_map W.subtype.toAddMonoidHom l f').symm.trans (hf.2 l a b)) y)
      have := a2_map (w.coord j).toAddMonoidHom l f'
      rw [z] at this
      exact this.trans (funext fun _ => map_zero _)⟩
    refine ⟨fun i => ∑ j, b.repr (u j) i • (w j).1, funext fun q => ?_⟩
    have e : f q = ∑ j, (u j).1 q • (w j).1 := by simpa [u, f', -Module.Basis.sum_repr] using congrArg Subtype.val (w.sum_repr (f' q)).symm
    simp only [e, ex (u _), Finset.smul_sum, Finset.sum_smul, smul_smul, mul_comm]
    exact Finset.sum_comm
  · have z : IteratedDifference₂ l (fun q i => (b i).1 q) = 0 := funext fun y => funext fun i =>
      congrFun ((a2_map (Pi.evalAddMonoidHom _ i) l fun q i => (b i).1 q).symm.trans ((b i).2.2 l u v)) y
    have := a2_map (Fintype.linearCombination F x).toAddMonoidHom l fun q i => (b i).1 q
    rw [z] at this
    exact this.trans (funext fun _ => map_zero _)
end ProPGrothendieck.VirtuallySolubleAction
