import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.ResidueMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.LogarithmicResidue

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

theorem exists_det_ne_zero_of_separating {k Z : Type} [Field k] {h : ℕ} (v : Z → Fin h → k)
    (hv : ∀ a : Fin h → k, (∀ z, ∑ j, a j * v z j = 0) → a = 0) :
    ∃ z : Fin h → Z, (Matrix.of fun l j => v (z l) j).det ≠ 0 := by
  have ht : Submodule.span k (Set.range v) = ⊤ := by
    by_contra hn
    obtain ⟨φ, h0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hn)
    have ha := hv (fun j => φ fun i => if j = i then 1 else 0) fun z => by
      have h1 : φ (v z) = 0 := hφ (Submodule.subset_span ⟨z, rfl⟩)
      rw [LinearMap.pi_apply_eq_sum_univ] at h1
      simpa only [smul_eq_mul, mul_comm] using h1
    refine h0 (LinearMap.ext fun x => ?_)
    rw [LinearMap.pi_apply_eq_sum_univ]
    exact Finset.sum_eq_zero fun j _ => by rw [show φ _ = 0 from congrFun ha j, smul_zero]
  obtain ⟨κ, a, -, hs, hl⟩ := exists_linearIndependent' k v
  let b : Module.Basis κ k (Fin h → k) := Module.Basis.mk hl (by rw [hs, ht])
  let e : Fin h ≃ κ := (Pi.basisFun k (Fin h)).indexEquiv b
  refine ⟨a ∘ e, ?_⟩
  have h2 : LinearIndependent k (Matrix.of fun l j => v ((a ∘ e) l) j).row := hl.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 h2)).ne_zero

theorem sy_cb_eq_sum_sy_mul {D : Type} [Field D] {h n : ℕ} (γ : Fin n → Ix h → D) (b : Fin n → D) (α : Ix h → D) :
    sy (cb γ b) α = ∑ j, sy (γ j) α * b j := by
  simp only [sy, cb, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]

theorem place_ev_sum_smul {M : CoordinatisedFunctionField k} {h : ℕ} (P : M.FunctionFieldPlace) (a : Fin h → k) {w : Fin h → M.F} (hw : ∀ j, w j ∈ P.1) :
    CoordinatisedFunctionField.ev P (∑ j, a j • w j) = ∑ j, a j * CoordinatisedFunctionField.ev P (w j) := by
  rw [place_ev_sum₂ P _ fun j _ => smul_mem_place P _ (hw j)]
  exact Finset.sum_congr rfl fun j _ => place_ev_smul P _ (hw j)

theorem eq_zero_of_sum_mul_ev_eq_zero_off_finite {Y : NodalCurve k} {h : ℕ} {ω : Fin h → Y.Fn} (hω : LinearIndependent k ω) {S : Set Y.Pt} (hS : S.Finite)
    (a : Fin h → k) (ha : ∀ z ∉ S, ∑ j, a j * NodalCurve.ev (ω j) z = 0) : a = 0 := by
  refine funext (Fintype.linearIndependent_iff.1 hω a (funext fun v => ?_))
  rw [Finset.sum_apply]
  by_contra h0
  have := infinite_places₂ (M := Y.C v)
  have hf := ((hS.preimage (sigma_mk_injective (β := fun v => (Y.C v).FunctionFieldPlace) (i := v)).injOn).union
    (ord_finite (k := k) (∑ j, a j • ω j v))).union (Set.finite_iUnion fun j => ord_finite (k := k) (ω j v))
  obtain ⟨P, hP⟩ := hf.exists_notMem
  simp only [Set.mem_union, not_or, Function.mem_support, not_not, Set.mem_preimage, Set.mem_iUnion, not_exists] at hP
  refine (place_ev_ne_zero_iff P _).2 ⟨h0, hP.1.2⟩ ?_
  exact (place_ev_sum_smul P a fun j => (mem_iff_ord P _).2 (hP.2 j).ge).trans (ha ⟨v, P⟩ hP.1.1)

theorem ordw_eq_ord_of_et {M : CoordinatisedFunctionField k} {B : Finset k} (hE : M.IsEtaleOutside B) {P : M.FunctionFieldPlace} (hP : CoordinatisedFunctionField.LiesOutside P B) (f : M.F) : formOrder₂ P f = ord P f := by
  by_cases h0 : f = 0
  · rw [h0, ordw_zero_eq_zero, ord_zero]
  have h1 := ordw_one_of_xp_eq_some ((xp_eq_some_iff_mem_and_ev_eq P _).2 ⟨hP.1, rfl⟩)
  have h2 := ordw_mul_eq_ord_add_ordw P h0 (one_ne_zero (α := M.F))
  rw [mul_one, h1, hE P hP] at h2
  omega

omit [CharZero k] [IsAlgClosed k] in
theorem notMem_range_nd {X : NodalCurve k} {B : Finset k} {h : ℕ} (hA : X.IsAdmissibleNodalCurve B h) {z : X.Pt} (hz : CoordinatisedFunctionField.LiesOutside z.2 B) : z ∉ Set.range X.nd := by
  rintro ⟨η, rfl⟩
  obtain ⟨b, hb, e⟩ := hA.2.2.2.2.2 η
  exact hz.2 (((xp_eq_some_iff_mem_and_ev_eq _ _).1 e).2 ▸ hb)

theorem lo_eq_ord {X : NodalCurve k} {B : Finset k} {h : ℕ} (hA : X.IsAdmissibleNodalCurve B h) {z : X.Pt} (hz : CoordinatisedFunctionField.LiesOutside z.2 B) (f : X.Fn) :
    NodalCurve.lo f z = ord z.2 (f z.1) := by
  unfold NodalCurve.lo
  rw [if_neg (notMem_range_nd hA hz), add_zero, ordw_eq_ord_of_et (hA.2.2.2.2.1 _) hz]

theorem mem_place_and_dx_mem_of_mem_W {X : NodalCurve k} {B : Finset k} {h : ℕ} (hA : X.IsAdmissibleNodalCurve B h) {z : X.Pt} (hz : CoordinatisedFunctionField.LiesOutside z.2 B) {f : X.Fn} (hf : f ∈ X.W) :
    f z.1 ∈ z.2.1 ∧ dx k _ (f z.1) ∈ z.2.1 := by
  have h1 : f z.1 ∈ z.2.1 := (mem_place_iff_ord_nonneg₂ _ _).2 (lo_eq_ord hA hz f ▸ hf.1 z)
  exact ⟨h1, (mem_iff_ord _ _).2 (ordw_eq_ord_of_et (hA.2.2.2.2.1 _) hz _ ▸ ordw_dx_nonneg_of_mem _ h1)⟩

omit [CharZero k] [IsAlgClosed k] in
theorem point_mem_chart_and_off {X : NodalCurve k} {B : Finset k} {O : ValuationSubring k} (U : X.Sk (sm O) (sm O) B) : U.P ∈ U.U ∧ CoordinatisedFunctionField.LiesOutside U.P.2 B :=
  ⟨⟨_, U.ok.2.1, rfl⟩, U.ok.2.1.1, (U.ok.2.2 _ U.ok.2.1.2.1).1⟩
end

theorem residueCurvesAndSheets_of_genericityStatement : FunctionAndNormValues₂ → DualisingSheafSections → ReductionCombinedStatement → SemistableReduction → DeepLayerStatement → ReductionAuxiliaryStatement → ResidueCurvesAndSheets := by
  intro _ _ hAll hR hD hG K _ _ _ k _ _ _ O π hπ p B h X Γ _ hA A hp
  obtain ⟨Y, ω, ω', S, 𝒮, hC, he, hAc, hω, hω', hN, hS, hz⟩ := hR K k O π hπ B h X hA
  obtain ⟨A'⟩ := hAc Γ A
  have h2 : 2 ≤ h := by have := hp.2.2.2.2.1; omega
  obtain ⟨hq, hb⟩ := hD k p Y Γ A' hC (by rw [he, hA.2.2.1]; exact hp)
  refine ⟨ω, hω, hN, ?_, fun γ hγ => ?_⟩
  · obtain ⟨z, hd⟩ := exists_det_ne_zero_of_separating (fun (z : {z // z ∉ S}) j => NodalCurve.ev (ω' j) z.1) fun a ha =>
      eq_zero_of_sum_mul_ev_eq_zero_off_finite hω'.1 hS a fun z hz => ha ⟨z, hz⟩
    choose U hU using fun l => (hz _ (z l).2).1
    have h3 := fun l j => ((hz _ (z l).2).2.1 _ (hU l)).1 j 0 zero_le_one
    refine ⟨U, fun l j => (h3 l j).1, ?_⟩
    simp only [fun l j => (h3 l j).2]
    exact hd
  obtain ⟨s, c, N, q, hc, hq, hg⟩ := hG k Y h ω' hC hq h2 hω' hb γ S hγ hS
  refine ⟨s, c, N, fun z U => (c z.1).LiesOnAffineCurve z.2 ∧ U ∈ 𝒮 (q z), hc, fun z => ⟨fun ho => ?_, fun ⟨_, hu⟩ => hu.1⟩,
    fun z U hU e h1 => ?_, fun α a hα ha => ?_⟩
  · obtain ⟨U, hU⟩ := (hz _ (hq z ho).1).1
    exact ⟨U, ho, hU⟩
  · have h3 := fun j => ((hz _ (hq z hU.1).1).2.1 _ hU.2).1 j e h1
    refine ⟨fun j => (h3 j).1, ?_⟩
    simp only [fun j => (h3 j).2]
    exact (hq z hU.1).2 e
  obtain ⟨z, hi, ho, hL⟩ := hg α hα
  have hs := fun l => (hq _ (ho l).1).1
  have hj : ∀ l e, sy ((c (z l).1).jt (z l).2 e) α = ∑ j, π (a j) * NodalCurve.ev (NodalCurve.d^[e] (ω' j)) (q (z l)) := fun l e => by
    rw [(hq _ (ho l).1).2 e, sy_cb_eq_sum_sy_mul]
    simp only [fun j => (ha j).2]
  have h1 : ∀ l, ∑ j, π (a j) * NodalCurve.ev (NodalCurve.d (ω' j)) (q (z l)) ≠ 0 := fun l e =>
    hα.2 _ _ ⟨(ho l).1, (ho l).2, (hj l 1).trans e⟩
  choose U hU hv using fun l => (hz _ (hs l)).2.2 a (fun j => (ha j).1) ((hj l 0).symm.trans (ho l).2) (h1 l)
  have hd : Pairwise fun j l => Disjoint (U j).U (U l).U := fun j l hn =>
    ((hz _ (hs j)).2.1 _ (hU j)).2 _ (hs l) _ (hU l) fun e => hn (hi e)
  have hW : ∀ j, ω j ∈ X.W := fun j => hω.2 ▸ Submodule.subset_span ⟨j, rfl⟩
  have hf : ∑ j, a j • ω j ∈ X.W := by
    rw [← hω.2]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hZ : ∀ l, NodalCurve.NodalVanishesAt (∑ j, a j • ω j) (U l).P := fun l => by
    have h3 := hv l _ (point_mem_chart_and_off (U l)).1
    rw [sub_self, map_zero, map_eq_zero, mul_eq_zero] at h3
    have h4 := h3.resolve_left (pow_ne_zero _ (U l).ok.1)
    unfold NodalCurve.NodalVanishesAt
    rw [lo_eq_ord hA (point_mem_chart_and_off (U l)).2, ← valuation_lt_one_iff_ord_pos₂]
    exact (place_ev_eq_zero_iff _ (mem_place_and_dx_mem_of_mem_W hA (point_mem_chart_and_off (U l)).2 hf).1).1 h4
  have h0 : ∀ l, (∑ j, a j • ω j) (U l).P.1 ≠ 0 := fun l e => by
    have h3 := fun j => ((hz _ (hs l)).2.1 _ (hU l)).1 j 1 le_rfl
    have h4 : ∑ j, a j • dx K _ (ω j (U l).P.1) = 0 := by
      have := congrArg (dx K _) e
      rw [Finset.sum_apply, map_sum, map_zero] at this
      simpa only [Pi.smul_apply, Derivation.map_smul] using this
    have h5 := place_ev_sum_smul (U l).P.2 a fun j => (mem_place_and_dx_mem_of_mem_W hA (point_mem_chart_and_off (U l)).2 (hW j)).2
    rw [h4, place_ev_zero₂] at h5
    have h6 : ∑ j, a j * (U l).jt 1 (ω j) = 0 := by
      rw [← mul_zero ((U l).ρ ^ (1 + 1)), h5, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
    apply h1 l
    rw [← hπ.zero, ← h6, hπ.sum _ _ fun j _ => mul_mem (ha j).1 (h3 j).1]
    exact Finset.sum_congr rfl fun j _ => by rw [hπ.mul _ (ha j).1 _ (h3 j).1, (h3 j).2]; rfl
  refine ⟨z, U, fun l => ⟨(ho l).1, hU l⟩, hL, fun w => ⟨fun hw => ?_, ?_⟩, hv, hd⟩
  · obtain ⟨l, e⟩ := hAll K X (2 * h - 2) (fun l => (U l).P) _ hf hA.1 hA.2.1 (by rw [hA.2.2.1]; omega) (by omega)
      (fun j l e => by
        by_contra hn
        exact Set.disjoint_left.1 (hd hn) (point_mem_chart_and_off (U j)).1 ((show (U l).P = (U j).P from e.symm) ▸ (point_mem_chart_and_off (U l)).1))
      (fun l => ⟨h0 l, hZ l, notMem_range_nd hA (point_mem_chart_and_off (U l)).2⟩) w hw
    exact ⟨l, e.symm⟩
  · rintro ⟨l, rfl⟩
    exact hZ l
end ProPGrothendieck.NodalCurveReduction
