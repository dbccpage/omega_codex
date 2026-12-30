import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.CompleteCurves
noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy nl)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Pointwise Matrix
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z Z' : Ac Y} {A : Subgroup Z.E} {A' : Subgroup Z'.E}
def germActsThrough (Z : Ac Y) (A : Subgroup Z.E) (Z' : Ac Y) (A' : Subgroup Z'.E) : Prop :=
  ∀ U : OpenSubgroup Z'.E, Z.HoldsNearOne A fun e => ∃ e' ∈ A', e' ∈ U ∧ Z'.pr e' = Z.pr e ∧ Z'.κ e' = Z.κ e
theorem germActsThrough_of_le (h : Z.IsDominatedByAction A Z' A') : germActsThrough Z A Z' A' := h.2
theorem near_relation_of_germActsThrough (h : germActsThrough Z A Z' A') (R : padicAbsGaloisGroup p → MulAut Y.Q → Prop) (hR : Z'.HoldsNearOne A' fun e => R (Z'.pr e) (Z'.κ e)) :
    Z.HoldsNearOne A fun e => R (Z.pr e) (Z.κ e) := by
  obtain ⟨U', hU'⟩ := hR
  obtain ⟨U, hU⟩ := h U'
  refine ⟨U, fun e he heU => ?_⟩
  obtain ⟨e', h1, h2, h3, h4⟩ := hU e he heU
  rw [← h3, ← h4]
  exact hU' e' h1 h2
theorem germActsThrough_trans {Z'' : Ac Y} {A'' : Subgroup Z''.E} (h : germActsThrough Z A Z' A') (h' : germActsThrough Z' A' Z'' A'') : germActsThrough Z A Z'' A'' :=
  fun U => near_relation_of_germActsThrough h (fun s k => ∃ e' ∈ A'', e' ∈ U ∧ Z''.pr e' = s ∧ Z''.κ e' = k) (h' U)
theorem wk_le_of_germActsThrough (h : germActsThrough Z A Z' A') (O : Subgroup Y.Q) (k : ℕ) : Z'.WeightHomSpan₂ A' O k ≤ Z.WeightHomSpan₂ A O k :=
  Submodule.span_mono fun l hl => ⟨hl.1, near_relation_of_germActsThrough h (fun s κ => ∀ u ∈ O, κ u ∈ O ∧ l (κ u) = zC p (padicCyclotomicChar s : ℤ_[p]ˣ) ^ k * s • l u) hl.2⟩
theorem we_of_germActsThrough (h : germActsThrough Z A Z' A') (hw : Z'.HasWeightsZeroOne₂ A') : Z.HasWeightsZeroOne₂ A :=
  fun O l hl => sup_le_sup (wk_le_of_germActsThrough h _ 0) (wk_le_of_germActsThrough h _ 1) (hw O l hl)
theorem ns_of_germActsThrough (h : germActsThrough Z A Z' A') (hn : Z.HasNoStableCyclicClass A) : Z'.HasNoStableCyclicClass A' :=
  fun x hx hc => hn x hx (near_relation_of_germActsThrough h (fun _ κ => ∃ q, κ x ∈ Cyc (q * x * q⁻¹)) hc)
theorem near_second_homology_of_germActsThrough (h : germActsThrough Z A Z' A') (hn : Z'.HoldsNearOne A' Z'.H2) : Z.HoldsNearOne A Z.H2 :=
  near_relation_of_germActsThrough h (fun s κ => ActsOnSecondHomologyBy p (tp Y.a) (tp Y.b) κ (padicCyclotomicChar s : ℤ_[p]ˣ)) hn
theorem on_of_germActsThrough (h : germActsThrough Z A Z' A') {T : BranchedGaloisCover (Qb p) Y.Q} (hn : Z'.ActsOnTowerNearOne A' T) : Z.ActsOnTowerNearOne A T :=
  ⟨hn.1, fun B => near_relation_of_germActsThrough h (fun s κ => ∃ τ, T.LiesOverWithActionFixing s τ κ B) (hn.2 B)⟩
theorem ar_of_germActsThrough (h : germActsThrough Z A Z' A') {S : NodalCurveWithGroup p Y.Q Y.g} (hn : Z.IsVertexArithmeticGroupNearOne A S) : Z'.IsVertexArithmeticGroupNearOne A' S := by
  intro v U'
  obtain ⟨U, hU⟩ := h U'
  obtain ⟨T, hT, hs⟩ := hn v U
  refine ⟨T, hT, fun s hsT => ?_⟩
  obtain ⟨e, he, heU, h1, h2⟩ := hs s hsT
  obtain ⟨e', k1, k2, k3, k4⟩ := hU e he heU
  exact ⟨e', k1, k2, k3.trans h1, by rw [k4]; exact h2⟩
theorem fi_of_germActsThrough (h : germActsThrough Z A Z' A') {X : ClosedCurveField p} {t : X.Ω} {S : NodalCurveWithGroup p Y.Q Y.g} (hn : Z.IsBoundedFibreOverLine A X t S) : Z'.IsBoundedFibreOverLine A' X t S :=
  ⟨hn.1, ar_of_germActsThrough h hn.2.1, hn.2.2⟩
theorem forall_mem_rel_of_action_le (h : Z.IsDominatedByAction A Z' A') (R : padicAbsGaloisGroup p → MulAut Y.Q → Prop) (hR : ∀ e ∈ A', R (Z'.pr e) (Z'.κ e)) :
    ∀ e ∈ A, R (Z.pr e) (Z.κ e) := by
  intro e he
  obtain ⟨e', h1, h3, h4⟩ := h.1 e he
  rw [← h3, ← h4]
  exact hR e' h1
theorem forall_h2_of_le (h : Z.IsDominatedByAction A Z' A') (hR : ∀ e ∈ A', Z'.H2 e) : ∀ e ∈ A, Z.H2 e :=
  forall_mem_rel_of_action_le h (fun s κ => ActsOnSecondHomologyBy p (tp Y.a) (tp Y.b) κ (padicCyclotomicChar s : ℤ_[p]ˣ)) hR
theorem kappa_j_eq_conj (Z : Ac Y) (q : Y.Q) : Z.κ (Z.j q) = MulAut.conj q := by
  ext x
  apply Z.con.2.1
  rw [(Z.inn _ _).1, MulAut.conj_apply, map_mul, map_mul, map_inv]
theorem normal_range_j (Z : Ac Y) : Z.j.range.Normal :=
  ⟨by rintro _ ⟨q, rfl⟩ e; exact ⟨Z.κ e q, (Z.inn e q).1⟩⟩
theorem lo_top_of_ex (h : Z.IsExactOpenImage) : Z.Lo ⊤ := by
  refine ⟨by simp, le_top, by rw [← MonoidHom.range_eq_map]; exact h.2, fun e _ he => ?_⟩
  obtain ⟨q, rfl⟩ : e ∈ Z.j.range := h.1 ▸ he
  exact ⟨q, kappa_j_eq_conj Z q⟩
theorem lo_inf_of_isOpen_of_range_j_le (h : Z.Lo A) (V : Subgroup Z.E) (hV : IsOpen (V : Set Z.E)) (hj : Z.j.range ≤ V) : Z.Lo (A ⊓ V) := by
  have hc : IsClosed ((A ⊓ V : Subgroup Z.E) : Set Z.E) := h.1.inter (V.isClosed_of_isOpen hV)
  refine ⟨hc, le_inf h.2.1 hj, ?_, fun e he => h.2.2.2 e he.1⟩
  have e1 : (A ⊓ V).map Z.pr = (V.subgroupOf A).map (Z.pr.comp A.subtype) := by
    rw [← Subgroup.map_map, Subgroup.subgroupOf_map_subtype, inf_comm]
  have e2 : (Z.pr.comp A.subtype).range = A.map Z.pr := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  haveI : Finite (Z.E ⧸ V) := V.quotient_finite_of_isOpen hV
  haveI : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  haveI : Finite (padicAbsGaloisGroup p ⧸ A.map Z.pr) := (A.map Z.pr).quotient_finite_of_isOpen h.2.2.1
  haveI : (A.map Z.pr).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  haveI : ((A ⊓ V).map Z.pr).FiniteIndex := by
    constructor
    rw [e1, Subgroup.index_map, e2]
    haveI : (V.subgroupOf A ⊔ (Z.pr.comp A.subtype).ker).FiniteIndex := Subgroup.finiteIndex_of_le le_sup_left
    exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero
  apply Subgroup.isOpen_of_isClosed_of_finiteIndex
  exact (hc.isCompact.image Z.con.2.2).isClosed
theorem exists_le_forall_germActsThrough (h : Z.Lo A) (R : Z.E → Prop) (hR : Z.HoldsNearOne A R) (hq : ∀ q e, R e → R (Z.j q * e)) :
    ∃ A₁ ≤ A, Z.Lo A₁ ∧ (∀ e ∈ A₁, R e) ∧ germActsThrough Z A Z A₁ ∧ germActsThrough Z A₁ Z A := by
  obtain ⟨U, hU⟩ := hR
  haveI := normal_range_j Z
  have ho : IsOpen ((Z.j.range ⊔ U.toSubgroup : Subgroup Z.E) : Set Z.E) := Subgroup.isOpen_mono le_sup_right U.isOpen
  refine ⟨A ⊓ (Z.j.range ⊔ U.toSubgroup), inf_le_left, lo_inf_of_isOpen_of_range_j_le h _ ho le_sup_left, ?_, fun U' => ⟨U ⊓ U', fun e he hu => ?_⟩,
    fun U' => ⟨U', fun e he hu => ⟨e, he.1, hu, rfl, rfl⟩⟩⟩
  · rintro e ⟨he, hv⟩
    have hv' : e ∈ ((Z.j.range ⊔ U.toSubgroup : Subgroup Z.E) : Set Z.E) := hv
    rw [Subgroup.normal_mul] at hv'
    obtain ⟨_, ⟨q, rfl⟩, u, hu, rfl⟩ := hv'
    exact hq q u (hU u ((A.mul_mem_cancel_left (h.2.1 ⟨q, rfl⟩)).1 he) hu)
  · exact ⟨e, ⟨he, Subgroup.mem_sup_right hu.1⟩, hu.2, rfl, rfl⟩
theorem h2_j_mul (q : Y.Q) (e : Z.E) (h : Z.H2 e) : Z.H2 (Z.j q * e) := by
  have hc : ∀ l : Y.Q → ℤ_[p], IsHom p ⊤ l → ∀ z, l (q * z * q⁻¹) = l z := by
    intro l hl z
    have h1 := hl.2 (q * z * q⁻¹) trivial q trivial
    rw [inv_mul_cancel_right, hl.2 q trivial z trivial, add_comm] at h1
    exact (add_right_cancel h1).symm
  intro l l' hl hl'
  have := h l l' hl hl'
  simp only [map_mul, (Z.inn e q).2, one_mul, map_one, kappa_j_eq_conj, MulAut.mul_apply, MulAut.conj_apply, hc l hl, hc l' hl']
  exact this
theorem exists_smaller_germActsThrough (h : Z.Lo A) (hR : Z.HoldsNearOne A Z.H2) : ∃ A₁ ≤ A, Z.Lo A₁ ∧ (∀ e ∈ A₁, Z.H2 e) ∧ germActsThrough Z A Z A₁ ∧ germActsThrough Z A₁ Z A :=
  exists_le_forall_germActsThrough h _ hR h2_j_mul
theorem exists_mulEquiv_ker_pr_rangeRestrict (h : Z.IsExactOpenImage) : ∃ φ : Y.Q ≃* Z.pr.rangeRestrict.ker, ∀ q, (φ q : Z.E) = Z.j q := by
  have hk : Z.pr.rangeRestrict.ker = Z.j.range := by rw [MonoidHom.ker_rangeRestrict, h.1]
  exact ⟨(MonoidHom.ofInjective Z.con.2.1).trans (MulEquiv.subgroupCongr hk.symm), fun _ => rfl⟩
theorem continuous_pr_rangeRestrict (Z : Ac Y) : Continuous Z.pr.rangeRestrict := Z.con.2.2.subtype_mk _
theorem exists_weight_one_form_of_weights_zero_one (di : ExtensionDictionary) (h : Z.IsExactOpenImage) (φ : Y.Q ≃* Z.pr.rangeRestrict.ker) (hφ : ∀ q, (φ q : Z.E) = Z.j q) (hw : Z.HasWeightsZeroOne₂ ⊤) (hh : Z.HoldsNearOne ⊤ Z.H2) :
    CharacterOnH2FromWeights.HypW p Z.pr.rangeRestrict (tp (φ ∘ Y.a)) (tp (φ ∘ Y.b)) ∧ CharacterOnH2FromWeights.W1E p Z.pr.rangeRestrict := by
  obtain ⟨-, -, d1, d2, d3, d4⟩ := di p Y Z φ h hφ
  have hy : CharacterOnH2FromWeights.HypW p Z.pr.rangeRestrict (tp (φ ∘ Y.a)) (tp (φ ∘ Y.b)) :=
    ⟨h.2, continuous_pr_rangeRestrict Z, Z.pr.rangeRestrict_surjective, d1, d2, d3.1 hw⟩
  refine ⟨hy, (CharacterOnH2FromWeights.inertiaChiOnH2Iff_holds p Y.odd _ _ _ _ _ _ hy).1.2 ?_⟩
  obtain ⟨A₁, -, l1, l2, -⟩ := exists_smaller_germActsThrough (lo_top_of_ex h) hh
  refine ⟨A₁.map Z.pr, l1.2.2.1, fun e he _ => (d4 e).1 (l2 e ?_)⟩
  obtain ⟨a, ha, hae⟩ := he
  have : e * a⁻¹ ∈ Z.pr.ker := by
    have h2 : Z.pr a = Z.pr e := hae
    rw [MonoidHom.mem_ker, map_mul, map_inv, h2, mul_inv_cancel]
  rw [h.1] at this
  exact (A₁.mul_mem_cancel_right (inv_mem ha)).1 (l1.2.1 this)
theorem complete_curve_criterion_top (di : ExtensionDictionary) (dn : NoStableClassDictionary) (h : Z.IsExactOpenImage) :
    (Z.HasWeightsZeroOne₂ ⊤ ∧ Z.HoldsNearOne ⊤ Z.H2 ∧ Z.HasNoStableCyclicClass ⊤ → CrossedProductExtension.IsCurveE p Z.pr.rangeRestrict.ker.subtype Z.pr.rangeRestrict (nl _) Y.g) ∧
    (CrossedProductExtension.IsCurveE p Z.pr.rangeRestrict.ker.subtype Z.pr.rangeRestrict (nl _) Y.g → Z.HasWeightsZeroOne₂ ⊤ ∧ Z.HasNoStableCyclicClass ⊤ ∧ ∀ e, Z.H2 e) := by
  obtain ⟨φ, hφ⟩ := exists_mulEquiv_ker_pr_rangeRestrict h
  obtain ⟨-, -, d1, d2, d3, d4⟩ := di p Y Z φ h hφ
  have d5 := dn p Y Z φ h hφ
  have ht := CharacterOnH2FromWeights.completeCurveLocalTheorem_holds p Y.odd _ _ Z.pr.rangeRestrict _ _ _ h.2 (continuous_pr_rangeRestrict Z) Z.pr.rangeRestrict_surjective d1 d2
  refine ⟨fun ⟨a, b, c⟩ => ht.1 ⟨d3.1 a, (exists_weight_one_form_of_weights_zero_one di h φ hφ a b).2, d5.1 c⟩, fun hc => ?_⟩
  obtain ⟨a, b, c⟩ := ht.2 hc
  exact ⟨d3.2 a, d5.2 c, fun e => (d4 e).2 (CharacterOnH2FromWeights.globalChiOnH2FromWeights_holds p Y.odd _ _ _ _ _ _
    ⟨h.2, continuous_pr_rangeRestrict Z, Z.pr.rangeRestrict_surjective, d1, d2, a⟩ b c e)⟩
end ProPGrothendieck.SurfaceActionWeightCriterion
