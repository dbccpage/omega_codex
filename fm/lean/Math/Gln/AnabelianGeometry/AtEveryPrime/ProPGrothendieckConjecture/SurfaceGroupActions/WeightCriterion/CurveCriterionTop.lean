import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.CurveCriterionTop
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup


noncomputable section

namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy nl)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Pointwise Matrix
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroupAtEveryPrime p} {Z Z' : AcAtEveryPrime Y} {A : Subgroup Z.E} {A' : Subgroup Z'.E}

def germActsThroughAtEveryPrime (Z : AcAtEveryPrime Y) (A : Subgroup Z.E) (Z' : AcAtEveryPrime Y) (A' : Subgroup Z'.E) : Prop :=
  ∀ U : OpenSubgroup Z'.E, Z.HoldsNearOne A fun e => ∃ e' ∈ A', e' ∈ U ∧ Z'.pr e' = Z.pr e ∧ Z'.κ e' = Z.κ e

theorem near_relation_of_germActsThrough_atEveryPrime (h : germActsThroughAtEveryPrime Z A Z' A') (R : padicAbsGaloisGroup p → MulAut Y.Q → Prop) (hR : Z'.HoldsNearOne A' fun e => R (Z'.pr e) (Z'.κ e)) :
    Z.HoldsNearOne A fun e => R (Z.pr e) (Z.κ e) := by
  obtain ⟨U', hU'⟩ := hR
  obtain ⟨U, hU⟩ := h U'
  refine ⟨U, fun e he heU => ?_⟩
  obtain ⟨e', h1, h2, h3, h4⟩ := hU e he heU
  rw [← h3, ← h4]
  exact hU' e' h1 h2

theorem wk_le_of_germActsThrough_atEveryPrime (h : germActsThroughAtEveryPrime Z A Z' A') (O : Subgroup Y.Q) (k : ℕ) : Z'.WeightHomSpan₂ A' O k ≤ Z.WeightHomSpan₂ A O k :=
  Submodule.span_mono fun l hl => ⟨hl.1, near_relation_of_germActsThrough_atEveryPrime h (fun s κ => ∀ u ∈ O, κ u ∈ O ∧ l (κ u) = zC p (padicCyclotomicChar s : ℤ_[p]ˣ) ^ k * s • l u) hl.2⟩

theorem we_of_germActsThrough_atEveryPrime (h : germActsThroughAtEveryPrime Z A Z' A') (hw : Z'.HasWeightsZeroOne₂ A') : Z.HasWeightsZeroOne₂ A :=
  fun O l hl => sup_le_sup (wk_le_of_germActsThrough_atEveryPrime h _ 0) (wk_le_of_germActsThrough_atEveryPrime h _ 1) (hw O l hl)

theorem near_second_homology_of_germActsThrough_atEveryPrime (h : germActsThroughAtEveryPrime Z A Z' A') (hn : Z'.HoldsNearOne A' Z'.H2) : Z.HoldsNearOne A Z.H2 :=
  near_relation_of_germActsThrough_atEveryPrime h (fun s κ => ActsOnSecondHomologyBy p (tp Y.a) (tp Y.b) κ (padicCyclotomicChar s : ℤ_[p]ˣ)) hn

theorem kappa_j_eq_conj_atEveryPrime (Z : AcAtEveryPrime Y) (q : Y.Q) : Z.κ (Z.j q) = MulAut.conj q := by
  ext x
  apply Z.con.2.1
  rw [(Z.inn _ _).1, MulAut.conj_apply, map_mul, map_mul, map_inv]

theorem normal_range_j_atEveryPrime (Z : AcAtEveryPrime Y) : Z.j.range.Normal :=
  ⟨by rintro _ ⟨q, rfl⟩ e; exact ⟨Z.κ e q, (Z.inn e q).1⟩⟩

theorem lo_top_of_ex_atEveryPrime (h : Z.IsExactOpenImage) : Z.Lo ⊤ := by
  refine ⟨by simp, le_top, by rw [← MonoidHom.range_eq_map]; exact h.2, fun e _ he => ?_⟩
  obtain ⟨q, rfl⟩ : e ∈ Z.j.range := h.1 ▸ he
  exact ⟨q, kappa_j_eq_conj_atEveryPrime Z q⟩

theorem lo_inf_of_isOpen_of_range_j_le_atEveryPrime (h : Z.Lo A) (V : Subgroup Z.E) (hV : IsOpen (V : Set Z.E)) (hj : Z.j.range ≤ V) : Z.Lo (A ⊓ V) := by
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

theorem exists_le_forall_germActsThrough_atEveryPrime (h : Z.Lo A) (R : Z.E → Prop) (hR : Z.HoldsNearOne A R) (hq : ∀ q e, R e → R (Z.j q * e)) :
    ∃ A₁ ≤ A, Z.Lo A₁ ∧ (∀ e ∈ A₁, R e) ∧ germActsThroughAtEveryPrime Z A Z A₁ ∧ germActsThroughAtEveryPrime Z A₁ Z A := by
  obtain ⟨U, hU⟩ := hR
  haveI := normal_range_j_atEveryPrime Z
  have ho : IsOpen ((Z.j.range ⊔ U.toSubgroup : Subgroup Z.E) : Set Z.E) := Subgroup.isOpen_mono le_sup_right U.isOpen
  refine ⟨A ⊓ (Z.j.range ⊔ U.toSubgroup), inf_le_left, lo_inf_of_isOpen_of_range_j_le_atEveryPrime h _ ho le_sup_left, ?_, fun U' => ⟨U ⊓ U', fun e he hu => ?_⟩,
    fun U' => ⟨U', fun e he hu => ⟨e, he.1, hu, rfl, rfl⟩⟩⟩
  · rintro e ⟨he, hv⟩
    have hv' : e ∈ ((Z.j.range ⊔ U.toSubgroup : Subgroup Z.E) : Set Z.E) := hv
    rw [Subgroup.normal_mul] at hv'
    obtain ⟨_, ⟨q, rfl⟩, u, hu, rfl⟩ := hv'
    exact hq q u (hU u ((A.mul_mem_cancel_left (h.2.1 ⟨q, rfl⟩)).1 he) hu)
  · exact ⟨e, ⟨he, Subgroup.mem_sup_right hu.1⟩, hu.2, rfl, rfl⟩

theorem h2_j_mul_atEveryPrime (q : Y.Q) (e : Z.E) (h : Z.H2 e) : Z.H2 (Z.j q * e) := by
  have hc : ∀ l : Y.Q → ℤ_[p], IsHom p ⊤ l → ∀ z, l (q * z * q⁻¹) = l z := by
    intro l hl z
    have h1 := hl.2 (q * z * q⁻¹) trivial q trivial
    rw [inv_mul_cancel_right, hl.2 q trivial z trivial, add_comm] at h1
    exact (add_right_cancel h1).symm
  intro l l' hl hl'
  have := h l l' hl hl'
  simp only [map_mul, (Z.inn e q).2, one_mul, map_one, kappa_j_eq_conj_atEveryPrime, MulAut.mul_apply, MulAut.conj_apply, hc l hl, hc l' hl']
  exact this

theorem exists_mulEquiv_ker_pr_rangeRestrict_atEveryPrime (h : Z.IsExactOpenImage) : ∃ φ : Y.Q ≃* Z.pr.rangeRestrict.ker, ∀ q, (φ q : Z.E) = Z.j q := by
  have hk : Z.pr.rangeRestrict.ker = Z.j.range := by rw [MonoidHom.ker_rangeRestrict, h.1]
  exact ⟨(MonoidHom.ofInjective Z.con.2.1).trans (MulEquiv.subgroupCongr hk.symm), fun _ => rfl⟩

theorem continuous_pr_rangeRestrict_atEveryPrime (Z : AcAtEveryPrime Y) : Continuous Z.pr.rangeRestrict := Z.con.2.2.subtype_mk _

end ProPGrothendieck.SurfaceActionWeightCriterion
