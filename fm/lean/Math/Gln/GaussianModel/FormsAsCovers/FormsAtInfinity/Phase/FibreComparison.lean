import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Phase.VerticalDivisors
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.PairFibres
import Gln.GaussianModel.FormsAsCovers.SheafTests.FlatCoordinates.EntryTimes

namespace FormsAsCovers.Infinity.Phase
open Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Tube Filter Topology NumberField

theorem dot_le_of_deep {d : ℕ} {P : Type} [Meets d P] {x : Graph.Cycle P} (n : Nef x) {u v D : P → ℝ} {C : ℝ} (pC : 0 < C) (hu : IsConvex u) (hv : IsConvex v)
    (hD : IsDivisor D) (u₀ : ∀ p, 0 ≤ u p) (v₀ : ∀ p, 0 ≤ v p) (D₀ : ∀ p, 0 ≤ D p) (deep : ∀ p, C * v p < D p → u p ≤ C * v p)
    (vertical : ∀ t > 0, dot x u (fun p => min (D p) (t * v p)) = 0) : dot x u D ≤ C * dot x D v := by
  obtain ⟨H, dom⟩ := id hD
  refine ge_of_tendsto (f := fun t : ℝ => C * dot x D v + 2 * C * dot x D H / t) (x := atTop)
    (by simpa using (tendsto_id.const_div_atTop (2 * C * dot x D H)).const_add (C * dot x D v)) ((eventually_ge_atTop C).mono fun t l => ?_)
  have pt := pC.trans_le l
  have hT := hD.cut hv t
  have T₀ (p) : 0 ≤ cut v t D p := le_max_right ..
  have K : IsConvex (cut v t D + H + t • v) := convex_cut hv dom pt.le
  let f (p) := min (u p) (C / t * D p)
  have hf : IsDivisor f := hu.isDivisor.min (hD.const_mul _)
  have f₀ (p) : 0 ≤ f p := le_min (u₀ p) (mul_nonneg (by positivity) (D₀ p))
  have e₁ : dot x u D = dot x u (cut v t D) := by
    rw [← sub_eq_zero, ← map_sub, ← vertical t pt]; congr 1; ext p; simp only [Pi.sub_apply, cut]; grind
  have e₂ : dot x (u - f) (cut v t D) = 0 := by
    rw [dot_apply, ← mul_assoc, cl_mul_cl (u := u - f) (hu.isDivisor.sub hf) hT fun p => ?_]; · simp
    refine (lt_or_ge (t * v p) (D p)).imp (fun k => sub_eq_zero.2 (min_eq_left ?_).symm) fun k => max_eq_right (sub_nonpos.2 k)
    grw [deep p (by nlinarith [v₀ p]), ← k, ← mul_assoc, div_mul_cancel₀ _ pt.ne']
  have a : 0 ≤ dot x f (H + t • v) := (n.cons (dom.convex.add (hv.const_mul pt.le))).nonneg hf f₀
  have b : dot x f _ ≤ dot x ((C / t) • D) _ := (n.cons K).mono hf (hD.const_mul _) fun _ => min_le_right ..
  have c : 0 ≤ dot x (cut v t D) (H - D) := (n.cons dom.2).nonneg hT T₀
  have e : dot x (cut v t D) H ≤ dot x D H := (n.cons dom.convex).mono hT hD fun p => max_le (sub_le_self _ (mul_nonneg pt.le (v₀ p))) (D₀ p)
  simp only [map_add, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, dot_comm D (cut v t D)] at a b c e₂
  grw [(sub_nonneg.1 c).trans e] at b
  exact le_trans (by linarith) (b.trans_eq (by field_simp; ring))

variable {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {P : Type} [PairPlaces n P]

theorem fibre_two {c : P → Chain n} (U : Tests.Flat.IsUnits c) :
    IsConvex (fun p => (c p).zp 2) ∧ cl (fun p => (c p).zp 2) = Real.log 2 • cl fun p => (c p).z := by
  have u : (fun p => (c p).anomaly (2 : ℕ)) ∈ units P := by
    convert sub_mem (U.unit (Chain.shrink 2 (Chain.origin n))) (U.unit (Chain.origin n)) using 1
    ext p; simp [(c p).G_shrink two_ne_zero, Chain.integral_origin (c p).dim_ne_zero]
  refine ⟨(IsConvex.of_unit u).max (.of_unit (zero_mem _)), ?_⟩
  simp only [Chain.anomaly_nat _ two_ne_zero] at u
  simpa [cl_sub, mul_comm _ (Real.log 2), cl_mul, sub_eq_zero] using cl_unit u

theorem pole_le_mirror {x : Graph.Cycle P} (nef : Nef x) {D : P → ℝ} {C : ℝ} (pC : 0 < C) (hD : IsDivisor D) (D₀ : ∀ p, 0 ≤ D p)
    (tube : ∀ p, pole p = 0 → 0 < D p → ∃ h, Stays (seen p h) ∧ D p ≤ duration (seen p h) ∧ 𝔸.absDet h.1 ∈ Set.Icc C⁻¹ C) :
    dot x pole D ≤ C * dot x D fun p => (pair p).chain.mirror.z := by
  have U : Tests.Flat.IsUnits fun p : P => (pair p).chain := ⟨(PairPlaces.chains P).unit, (PairPlaces.chains P).bound⟩
  obtain ⟨⟨a, e⟩, b, e'⟩ := And.intro (fibre_two U) (fibre_two U.mirror)
  have period (p : P) (z : pole p = 0) (l : min ((pair p).chain.zp 2) (C * (pair p).chain.mirror.zp 2) < D p) :
      (pair p).chain.zp 2 ≤ C * (pair p).chain.mirror.zp 2 ∧ (pair p).chain.mirror.zp 2 ≤ C * (pair p).chain.zp 2 := by
    have o := (pair p).chain.mirror.fibreWeight_nonneg 2
    obtain ⟨h, s, le, lo, hi⟩ := tube p z ((le_min (Chain.fibreWeight_nonneg ..) (by positivity)).trans_lt l)
    have := s.mirror_zp_eq_of_min_lt_duration two_ne_zero (by rw [view_zParameter, view_mirror_zParameter]; exact lt_of_le_of_lt (by gcongr) (l.trans_le le))
    rw [view_zParameter, view_mirror_zParameter] at this
    rw [← this, ← inv_mul_le_iff₀ pC (b := (pair p).chain.mirror.zp 2)]
    constructor <;> gcongr
  have := dot_le_of_deep nef pC a b hD (fun _ => Chain.fibreWeight_nonneg ..) (fun _ => Chain.fibreWeight_nonneg ..) D₀ (fun p l => ?_) fun t pt => ?_
  · simp only [dot_apply, e, e', smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul] at this
    exact le_of_mul_le_mul_left (this.trans_eq (mul_left_comm ..)) (Real.log_pos one_lt_two)
  · obtain z | z := (pair p).chain.z_nonneg.eq_or_lt'
    exacts [(period p z (min_lt_of_right_lt l)).1, (Chain.zp_eq_zero_of_z_pos _ z 2).trans_le (mul_nonneg pC.le (Chain.fibreWeight_nonneg ..))]
  have v := isVertical_of_two (C := 1 + t * C) (hD.min (b.isDivisor.const_mul t)) (fun p => le_min (D₀ p) (mul_nonneg pt.le (Chain.fibreWeight_nonneg ..))) <|
    .of_forall fun p z pos => by
      obtain l | l := le_or_gt (D p) ((pair p).chain.zp 2)
      · exact min_le_of_left_le (l.trans (le_mul_of_one_le_left pos.le (by simp; positivity)))
      · exact min_le_of_right_le (by grw [(period p z (min_lt_of_left_lt l)).2]; linarith)
  rw [dot_comm, dot_apply, e, smul_mul_assoc, mul_smul_comm, map_smul, ← mul_assoc]
  exact smul_eq_zero_of_right _ (v.eq x)

end FormsAsCovers.Infinity.Phase
