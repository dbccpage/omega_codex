import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Genericity.LeastOrder
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Sections.ResidueDimension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Sections.LeastOrder
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannRoch

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
theorem resF_mul_of_mem_of_neg_one_le_ordw {M : CoordinatisedFunctionField k} (P : M.FunctionFieldPlace) {u g : M.F} (hu : u ∈ P.1) (hg : -1 ≤ formOrder₂ P g) : placeResidue P (u * g) = CoordinatisedFunctionField.ev P u * placeResidue P g := by
  have e1 : u * g = (u - M.κ (CoordinatisedFunctionField.ev P u)) * g + CoordinatisedFunctionField.ev P u • g := by rw [Algebra.smul_def]; ring
  rw [e1, resF_add_eq, resF_smul_eq, res_regular, zero_add]
  rcases (val_lt_one_iff P _).mp (valuation_sub_ev_lt_one P hu) with h | h
  · rw [h, zero_mul, ordw_zero_eq_zero]
  by_cases hd : g = 0
  · rw [hd, mul_zero, ordw_zero_eq_zero]
  have h0 : u - M.κ (CoordinatisedFunctionField.ev P u) ≠ 0 := by intro h0; rw [h0, ord_zero] at h; omega
  rw [ordw_mul_eq_ord_add_ordw P h0 hd]; omega
theorem div_mem_place_of_ordw_le {M : CoordinatisedFunctionField k} (P : M.FunctionFieldPlace) {a f : M.F} (hf : f ≠ 0) (h : a ≠ 0 → formOrder₂ P f ≤ formOrder₂ P a) : a / f ∈ P.1 := by
  by_cases ha : a = 0
  · rw [ha, zero_div]; exact zero_mem _
  · rw [mem_iff_ord, ord_div_eq_ordw_sub_ordw P ha hf]; have := h ha; omega
def distinguishedVertices (X : NodalCurve k) : Finset X.V := Finset.univ.filter fun v => X.G.GraphVertexCondition v
def nonBridgeHalfEdges (X : NodalCurve k) : Finset X.H := Finset.univ.filter fun η => ¬ X.G.Br η
omit [CharZero k] [IsAlgClosed k] in
theorem sum_finsum_eq_sum_points_add_sum_nonBridge {X : NodalCurve k} {f : X.Fn} {n : ℕ} {z : Fin n → X.Pt} (hz : NodalCurve.HasSimpleOrdinaryZeros f z) {A : Type} [AddCommMonoid A] (φ : X.Pt → A)
    (h : ∀ w : X.Pt, X.G.GraphVertexCondition w.1 → w ∉ Set.range z → (¬ ∃ η, X.nd η = w ∧ ¬ X.G.Br η) → φ w = 0) :
    ∑ v ∈ distinguishedVertices X, ∑ᶠ P, φ ⟨v, P⟩ = ∑ j, φ (z j) + ∑ η ∈ nonBridgeHalfEdges X, φ (X.nd η) := by
  let T : Finset X.Pt := Finset.univ.image z ∪ (nonBridgeHalfEdges X).image X.nd
  have hT : ∀ w, w ∈ T ↔ w ∈ Set.range z ∨ ∃ η, X.nd η = w ∧ ¬ X.G.Br η := fun w => by simp [T, nonBridgeHalfEdges, and_comm]
  have e1 : ∑ w ∈ T, φ w = ∑ j, φ (z j) + ∑ η ∈ nonBridgeHalfEdges X, φ (X.nd η) := by
    rw [Finset.sum_union, Finset.sum_image hz.1.injOn, Finset.sum_image X.inj.injOn]
    · rw [Finset.disjoint_left]
      intro w h1 h2
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨η, -, e⟩ := Finset.mem_image.1 h2
      exact (hz.2.1 j).2.1 ⟨η, e⟩
  rw [← e1, ← Finset.sum_fiberwise_of_maps_to (s := T) (t := distinguishedVertices X) (g := fun w : X.Pt => w.1)]
  · refine Finset.sum_congr rfl fun v hv => ?_
    rw [← finsum_mem_range (f := φ) (g := Sigma.mk v) sigma_mk_injective]
    refine finsum_mem_eq_sum_of_inter_support_eq _ (Set.ext fun w => and_congr_left fun hw => ?_)
    rw [Finset.mem_coe, Finset.mem_filter]
    constructor
    · rintro ⟨P, rfl⟩
      refine ⟨(hT _).2 (by_contra fun c => hw (h _ (Finset.mem_filter.1 hv).2 (fun a => c (.inl a)) fun a => c (.inr a))), rfl⟩
    · rintro ⟨-, rfl⟩
      exact ⟨w.2, rfl⟩
  · intro w hw
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rcases (hT w).1 hw with ⟨j, rfl⟩ | ⟨η, rfl, b⟩
    · exact (hz.2.1 j).1
    · exact .inr ⟨η, rfl, b⟩
theorem section_eq_zero_of_not_lv (hF : FlowExistence) (hG : DualisingSheafSections) {X : NodalCurve k} {g : X.Fn} (hg : g ∈ X.W) {v : X.V} (hv : ¬ X.G.GraphVertexCondition v) : g v = 0 := by
  by_contra h0
  have h1 := ((rr (k := k) (F := (X.C v).F) 0).2.2.2 _ h0).2
  have h2 : gen k (X.C v).F = 0 := by_contra fun c => hv (.inl (Nat.pos_of_ne_zero c))
  have h3 : 0 ≤ ∑ᶠ P : (X.C v).FunctionFieldPlace, formOrder₂ P (g v) := finsum_nonneg fun P => by
    have := sectionLeastOrder_le_ordw hF hG hg ⟨v, P⟩
    rwa [sectionLeastOrder, if_neg fun ⟨η, e, b⟩ => hv (.inr ⟨η, congrArg Sigma.fst e, b⟩)] at this
  rw [h1, h2] at h3
  omega
theorem lagrangianStatement_of_noBasePoint : FunctionAndNormValues₂ → FlowExistence → GraphSumStatement → DualisingSheafSections → NoBasePoint → LagrangianStatement := by
  intro _ hF hS hG hB k _ _ _ X h ω hC hq h2 hω f hf n z hz
  have eu : X.G.eu = 2 * h - 2 := ((hG k X).2.2.2.2 hC h).2 ⟨ω, hω⟩
  have bi : ∀ η : X.H, ¬ X.G.Br η → ¬ X.G.Br (X.ι η) := fun η b c => b (((hF X.G ℚ).1 η).2 fun a ha => by
    have := ((hF X.G ℚ).1 _).1 c a ha
    exact neg_eq_zero.1 ((ha.1 η).symm.trans this))
  have nz : ∀ η, X.nd η ∉ Set.range z := fun η ⟨j, e⟩ => (hz.2.1 j).2.1 ⟨η, e.symm⟩
  have lv : ∀ η : X.H, ¬ X.G.Br η → X.G.GraphVertexCondition (X.nd η).1 := fun η b => .inr ⟨η, rfl, b⟩
  have on : ∀ η : X.H, ¬ X.G.Br η → formOrder₂ (X.nd η).2 (f (X.nd η).1) = -1 := fun η b => by rw [(hz.2.2 _ (lv η b)).2, if_neg (nz η), if_pos ⟨η, rfl, b⟩]
  have rn : ∀ η : X.H, ¬ X.G.Br η → NodalCurve.re f η ≠ 0 := fun η b e => by
    have := (gen_res_zero _ (on η b).ge).1 e
    rw [on η b] at this; omega
  have oz : ∀ j, formOrder₂ (z j).2 (f (z j).1) = 1 := fun j => by rw [(hz.2.2 _ (hz.2.1 j).1).2, if_pos ⟨j, rfl⟩]
  have o1 : ∀ j, formOrder₂ (z j).2 (1 : (X.C (z j).1).F) = 0 := fun j => by
    have := (hz.2.1 j).2.2
    rwa [NodalCurve.lo, if_neg (hz.2.1 j).2.1, add_zero] at this
  have mz : ∀ j, sectionLeastOrder (z j) = 0 := fun j => if_neg fun ⟨η, e, _⟩ => nz η ⟨j, e.symm⟩
  have rg : ∀ g ∈ X.W, ∀ j, g (z j).1 ∈ (z j).2.1 := fun g hg j => by
    rw [mem_iff_ord, ← ordw_eq_ord_of_ordw_one_eq_zero (o1 j), ← mz j]; exact sectionLeastOrder_le_ordw hF hG hg _
  have m1 : ∀ g ∈ X.W, ∀ w : X.Pt, -1 ≤ formOrder₂ w.2 (g w.1) := fun g hg w => by
    have := sectionLeastOrder_le_ordw hF hG hg w
    unfold sectionLeastOrder at this; split_ifs at this <;> omega
  have dv : ∀ g ∈ X.W, ∀ w : X.Pt, X.G.GraphVertexCondition w.1 → w ∉ Set.range z → g w.1 / f w.1 ∈ w.2.1 := fun g hg w l c =>
    div_mem_place_of_ordw_le _ (hz.2.2 w l).1 fun _ => by rw [(hz.2.2 w l).2, if_neg c]; exact sectionLeastOrder_le_ordw hF hG hg w
  have ev : ∀ (a : Fin h → k) j, CoordinatisedFunctionField.ev (z j).2 ((∑ i, a i • ω i) (z j).1) = ∑ i, a i * NodalCurve.ev (ω i) (z j) := fun a j => by
    rw [Finset.sum_apply]; exact eval_place_sum_smul _ a fun i => rg _ (mem_W_of_bs hω i) j
  have hn : n = 2 * h - 2 := by
    have e1 := sum_finsum_eq_sum_points_add_sum_nonBridge hz (fun w => formOrder₂ w.2 (f w.1)) fun w l a b => by rw [(hz.2.2 w l).2, if_neg a, if_neg b]
    have e2 : ∑ v ∈ distinguishedVertices X, (2 * (gen k (X.C v).F : ℤ) - 2 + ({η : X.H | (X.nd η).1 = v ∧ ¬ X.G.Br η}.ncard : ℤ)) = X.G.eu := ((hS X.G).2 hC hq (by omega)).1
    have e5 : ∀ v ∈ distinguishedVertices X, ∑ᶠ P : (X.C v).FunctionFieldPlace, formOrder₂ P (f v) = 2 * (gen k (X.C v).F : ℤ) - 2 := fun v l =>
      ((rr (k := k) (F := (X.C v).F) 0).2.2.2 _ (hz.2.2 ⟨v, infinite_places₂.nonempty.some⟩ (Finset.mem_filter.1 l).2).1).2
    have e3 : ∑ v ∈ distinguishedVertices X, ({η : X.H | (X.nd η).1 = v ∧ ¬ X.G.Br η}.ncard : ℤ) = ∑ η ∈ nonBridgeHalfEdges X, (1 : ℤ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := nonBridgeHalfEdges X) (t := distinguishedVertices X) (g := fun η => (X.nd η).1)
        fun η b => Finset.mem_filter.2 ⟨Finset.mem_univ _, lv η (Finset.mem_filter.1 b).2⟩]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_const, nsmul_one, ← Set.ncard_coe_finset]
      congr 2
      ext η; simp [nonBridgeHalfEdges, and_comm]
    rw [Finset.sum_congr rfl fun η (b : η ∈ nonBridgeHalfEdges X) => on η (Finset.mem_filter.1 b).2, Finset.sum_congr rfl fun j _ => oz j, Finset.sum_neg_distrib, ← e3, Finset.sum_congr rfl e5] at e1
    rw [Finset.sum_add_distrib] at e2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one] at e1
    have e4 : (n : ℤ) = X.G.eu := by rw [← e2]; exact (eq_add_neg_iff_add_eq.1 e1).symm
    omega
  refine ⟨hn, fun j e => ?_, ?_, fun j => placeResidue (z j).2 (f (z j).1)⁻¹, fun j e => ?_, fun i l => ?_⟩
  · obtain ⟨g, hg, g0, g1⟩ := exists_ordw_eq_sectionLeastOrder hF hG hB (z j) (hz.2.1 j).1
    obtain ⟨a, rfl⟩ := (mem_sections_iff_exists_basis_sum hω g).1 hg
    refine (eval_eq_zero_iff_ordw_ne_zero (o1 j) g0).1 ?_ (g1.trans (mz j))
    rw [ev]
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (congrFun e i)
  · obtain ⟨a0, ha0⟩ := (mem_sections_iff_exists_basis_sum hω f).1 hf
    have j0 : Fin n := ⟨0, by omega⟩
    have a00 : a0 ≠ 0 := fun e => (hz.2.2 _ (hz.2.1 j0).1).1 (by rw [← ha0, e]; simp)
    let Y : Matrix (Fin n) (Fin h) k := Matrix.of fun j i => NodalCurve.ev (ω i) (z j)
    have mv : ∀ a j, Y.mulVecLin a j = CoordinatisedFunctionField.ev (z j).2 ((∑ i, a i • ω i) (z j).1) := fun a j => by
      rw [ev]; simp [Y, Matrix.mulVec, dotProduct, mul_comm]
    have ker : LinearMap.ker Y.mulVecLin = Submodule.span k {a0} := by
      refine le_antisymm (fun a ha => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 (funext fun j => ?_))
      · have hg := (mem_sections_iff_exists_basis_sum hω _).2 ⟨a, rfl⟩
        have hv := fun j => (mv a j).symm.trans (congrFun (LinearMap.mem_ker.1 ha) j)
        generalize eg : ∑ i, a i • ω i = g at hg hv
        have cs : ∀ v : X.V, X.G.GraphVertexCondition v → ∃ c : k, g v = c • f v := fun v l => by
          have f0 : f v ≠ 0 := (hz.2.2 ⟨v, infinite_places₂.nonempty.some⟩ l).1
          obtain ⟨c, hc⟩ := exists_const_of_ord_nonneg (k := k) (f := g v / f v) fun P => (mem_iff_ord P _).1 (by
            have : ∀ w : X.Pt, X.G.GraphVertexCondition w.1 → g w.1 / f w.1 ∈ w.2.1 := fun w l => by
              by_cases c : w ∈ Set.range z
              · obtain ⟨j, rfl⟩ := c
                refine div_mem_place_of_ordw_le _ (hz.2.2 _ l).1 fun g0 => ?_
                have a1 := (eval_eq_zero_iff_ordw_ne_zero (o1 j) g0).1 (hv j)
                have a2 := sectionLeastOrder_le_ordw hF hG hg (z j)
                rw [mz] at a2; rw [oz]; omega
              · exact dv g hg w l c
            exact this ⟨v, P⟩ l)
          exact ⟨c, by rw [Algebra.smul_def, ← hc, div_mul_cancel₀ _ f0]⟩
        obtain ⟨c, hc⟩ := cs _ (hz.2.1 j0).1
        have all : g = c • f := funext fun v => by
          by_cases l : X.G.GraphVertexCondition v
          · refine hq (fun v => g v = c • f v) (fun (η : X.H) b e => ?_) _ v (hz.2.1 j0).1 l hc
            obtain ⟨d, hd⟩ := cs _ (lv _ (bi η b))
            have r1 : NodalCurve.re g η = c * NodalCurve.re f η := (congrArg _ e).trans (resF_smul_eq _ _ _)
            have r2 : NodalCurve.re g (X.ι η) = d * NodalCurve.re f (X.ι η) := (congrArg _ hd).trans (resF_smul_eq _ _ _)
            rw [hg.2, hf.2, r1, mul_neg, neg_inj] at r2
            rw [mul_right_cancel₀ (rn η b) r2]; exact hd
          · rw [Pi.smul_apply, section_eq_zero_of_not_lv hF hG hg l, section_eq_zero_of_not_lv hF hG hf l, smul_zero]
        refine Submodule.mem_span_singleton.2 ⟨c, funext fun i => sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hω.1 (c • a0 - a) ?_ i)⟩
        simp only [Pi.sub_apply, Pi.smul_apply, sub_smul, Finset.sum_sub_distrib, smul_assoc, ← Finset.smul_sum]
        rw [eg, ha0, all, sub_self]
      · rw [mv, ha0]
        exact (eval_eq_zero_iff_ordw_ne_zero (o1 j) (hz.2.2 _ (hz.2.1 j).1).1).2 (by rw [oz]; omega)
    have r1 := Y.mulVecLin.finrank_range_add_finrank_ker
    rw [ker, finrank_span_singleton a00, Module.finrank_fin_fun] at r1
    have r2 : Module.finrank k (LinearMap.range Y.mulVecLin) = Module.finrank k (Submodule.span k (Set.range fun j i => NodalCurve.ev (ω i) (z j))) := Y.rank_eq_finrank_span_row
    omega
  · have : formOrder₂ (z j).2 (f (z j).1)⁻¹ = -1 := by rw [ordw_eq_ord_of_ordw_one_eq_zero (o1 j), ord_inv, ← ordw_eq_ord_of_ordw_one_eq_zero (o1 j), oz]
    have a := (gen_res_zero _ this.ge).1 e
    omega
  · have wi := mem_W_of_bs hω i
    have wl := mem_W_of_bs hω l
    have e1 := sum_finsum_eq_sum_points_add_sum_nonBridge hz (fun w => placeResidue w.2 (ω i w.1 / f w.1 * ω l w.1)) fun w L a b => by
      have := sectionLeastOrder_le_ordw hF hG wl w
      rw [sectionLeastOrder, if_neg b] at this
      rw [resF_mul_of_mem_of_neg_one_le_ordw _ (dv _ wi w L a) (m1 _ wl w), res_regular _ this, mul_zero]
    have e2 : ∀ η : X.H, ¬ X.G.Br η → placeResidue (X.nd η).2 (ω i (X.nd η).1 / f (X.nd η).1 * ω l (X.nd η).1) = NodalCurve.re (ω i) η / NodalCurve.re f η * NodalCurve.re (ω l) η := fun η b => by
      have m := dv _ wi _ (lv η b) (nz η)
      have := resF_mul_of_mem_of_neg_one_le_ordw _ m (on η b).ge
      rw [div_mul_cancel₀ _ (hz.2.2 _ (lv η b)).1] at this
      rw [resF_mul_of_mem_of_neg_one_le_ordw _ m (m1 _ wl _), ← div_eq_of_eq_mul (rn η b) this]; rfl
    have e3 : ∑ η ∈ nonBridgeHalfEdges X, placeResidue (X.nd η).2 (ω i (X.nd η).1 / f (X.nd η).1 * ω l (X.nd η).1) = 0 :=
      Finset.sum_involution (fun η _ => X.ι η) (fun η b => by
        have b' := (Finset.mem_filter.1 b).2
        rw [e2 η b', e2 _ (bi η b'), wi.2, wl.2, hf.2, neg_div_neg_eq]; ring) (fun η _ _ => (X.inv η).2)
        (fun η b => Finset.mem_filter.2 ⟨Finset.mem_univ _, bi η (Finset.mem_filter.1 b).2⟩) fun η _ => (X.inv η).1
    rw [e3, add_zero] at e1
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (e1.symm.trans (Finset.sum_eq_zero fun v _ => finsum_placeResidue_eq_zero (k := k) (ω i v / f v * ω l v)))
    have : formOrder₂ (z j).2 (f (z j).1)⁻¹ = -1 := by rw [ordw_eq_ord_of_ordw_one_eq_zero (o1 j), ord_inv, ← ordw_eq_ord_of_ordw_one_eq_zero (o1 j), oz]
    rw [div_mul_eq_mul_div, div_eq_mul_inv, resF_mul_of_mem_of_neg_one_le_ordw _ (mul_mem (rg _ wi j) (rg _ wl j)) this.ge, place_ev_mul₂ _ (rg _ wi j) (rg _ wl j)]
    unfold NodalCurve.ev; ring
end ProPGrothendieck.NodalCurveReduction
