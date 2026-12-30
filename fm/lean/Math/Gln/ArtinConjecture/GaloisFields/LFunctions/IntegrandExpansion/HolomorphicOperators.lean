import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.GroupExpansionBounds
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)

def Nar (cf : List (Ptc B)) : Prop :=
  (∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ W.ι i / 2 < ξ.2.re ∧ ξ.2.re < 5 / 4 * W.ι i) ∧ rkL cf ≤ c.R

def Wide (cf : List (Ptc B)) : Prop := Strip W c i cf ∧ rkL cf ≤ c.R

def ev {Y : Type} (y : Y) (L : List (B.Form × (Y → ℂ))) : List (Ptc B) := L.map fun a => (a.1, a.2 y)

def IsContinuousStripList {Y : Type} [TopologicalSpace Y] (V : Set Y) (L : List (B.Form × (Y → ℂ))) : Prop :=
  (∀ a ∈ L, W.Pool c i a.1 ∧ ContinuousOn a.2 V ∧ ∀ y ∈ V, W.ι i / 2 < (a.2 y).re ∧ (a.2 y).re < 5 / 4 * W.ι i) ∧
    (L.map fun a => B.rank a.1).sum ≤ c.R

def IsNarrowContinuousBoundedFamily {Z : Type} [TopologicalSpace Z] (U : Set Z) (F : Z → List (Ptc B) → ℂ) (b : ℝ) : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [FirstCountableTopology Y] (V : Set Y) (p : Y → Z) (L : List (B.Form × (Y → ℂ))),
    ContinuousOn p V → Set.MapsTo p V U → IsContinuousStripList W c i V L →
      ContinuousOn (fun y => F (p y) (ev y L)) V ∧ ∀ y ∈ V, ‖F (p y) (ev y L)‖ ≤ b

def IsOp (O : (List (Ptc B) → ℂ) → ℂ) (M : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (m : J → ℕ) (box : ∀ j, Set (Fin (m j) → ℝ)) (P : ∀ j, (Fin (m j) → ℝ) → ℂ)
    (L : ∀ j, List (B.Form × ((Fin (m j) → ℝ) → ℂ))),
    (∀ j, IntegrableOn (P j) (box j) ∧ IsContinuousStripList W c i Set.univ (L j)) ∧
    (∀ Φ, O Φ = ∑ j, ∫ t in box j, P j t * Φ (ev t (L j))) ∧
    ∀ (Φ : List (Ptc B) → ℂ) (b : ℝ), 0 ≤ b → (∀ cf, Nar W c i cf → ‖Φ cf‖ ≤ b) → ‖O Φ‖ ≤ M * b

variable {W c i}

theorem nar_ev_of_isContinuousStripList {Y : Type} [TopologicalSpace Y] {V : Set Y} {L : List (B.Form × (Y → ℂ))}
    (h : IsContinuousStripList W c i V L) {y : Y} (hy : y ∈ V) : Nar W c i (ev y L) := by
  refine ⟨fun ξ hξ => ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hξ
    exact ⟨(h.1 a ha).1, (h.1 a ha).2.2 y hy⟩
  · simpa [rkL, ev, Function.comp_def] using h.2

theorem isContinuousStripList_const {Y : Type} [TopologicalSpace Y] {V : Set Y} {cf : List (Ptc B)} (h : Nar W c i cf) :
    IsContinuousStripList W c i V (cf.map fun a => (a.1, fun _ : Y => a.2)) := by
  refine ⟨fun a ha => ?_, ?_⟩
  · obtain ⟨ξ, hξ, rfl⟩ := List.mem_map.1 ha
    exact ⟨(h.1 ξ hξ).1, continuousOn_const, fun _ _ => (h.1 ξ hξ).2⟩
  · simpa [rkL, Function.comp_def] using h.2

theorem ev_const {Y : Type} (y : Y) (cf : List (Ptc B)) : ev y (cf.map fun a => (a.1, fun _ : Y => a.2)) = cf := by
  simp [ev, Function.comp_def]

theorem isContinuousStripList_comp {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y'] {V : Set Y} {V' : Set Y'}
    {L : List (B.Form × (Y → ℂ))} (h : IsContinuousStripList W c i V L) {q : Y' → Y} (hq : ContinuousOn q V')
    (hm : Set.MapsTo q V' V) : IsContinuousStripList W c i V' (L.map fun a => (a.1, a.2 ∘ q)) := by
  refine ⟨fun a ha => ?_, ?_⟩
  · obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
    exact ⟨(h.1 a' ha').1, (h.1 a' ha').2.1.comp hq hm, fun y hy => (h.1 a' ha').2.2 _ (hm hy)⟩
  · simpa [Function.comp_def] using h.2

theorem ev_comp {Y Y' : Type} (q : Y' → Y) (y : Y') (L : List (B.Form × (Y → ℂ))) :
    ev y (L.map fun a => (a.1, a.2 ∘ q)) = ev (q y) L := by
  simp [ev, Function.comp_def]

theorem IsNarrowContinuousBoundedFamily.nar {Z : Type} [TopologicalSpace Z] {U : Set Z} {F : Z → List (Ptc B) → ℂ} {b : ℝ}
    (h : IsNarrowContinuousBoundedFamily W c i U F b) {z : Z} (hz : z ∈ U) {cf : List (Ptc B)} (hc : Nar W c i cf) : ‖F z cf‖ ≤ b := by
  have := (h Unit Set.univ (fun _ => z) _ continuousOn_const (fun _ _ => hz) (isContinuousStripList_const hc)).2 () trivial
  simpa [ev_const] using this

theorem IsNarrowContinuousBoundedFamily.fix {Z : Type} [TopologicalSpace Z] {U : Set Z} {F : Z → List (Ptc B) → ℂ} {b : ℝ}
    (h : IsNarrowContinuousBoundedFamily W c i U F b) {z : Z} (hz : z ∈ U) : IsNarrowContinuousBoundedFamily W c i (Set.univ : Set Unit) (fun _ => F z) b :=
  fun Y _ _ V _ L _ _ hL => h Y V (fun _ => z) L continuousOn_const (fun _ _ => hz) hL

theorem IsNarrowContinuousBoundedFamily.sub {Z : Type} [TopologicalSpace Z] {U : Set Z} {F G : Z → List (Ptc B) → ℂ} {a b : ℝ}
    (h : IsNarrowContinuousBoundedFamily W c i U F a) (h' : IsNarrowContinuousBoundedFamily W c i U G b) : IsNarrowContinuousBoundedFamily W c i U (fun z cf => F z cf - G z cf) (a + b) := by
  intro Y _ _ V p L hp hm hL
  exact ⟨(h Y V p L hp hm hL).1.sub (h' Y V p L hp hm hL).1, fun y hy => (norm_sub_le _ _).trans
    (add_le_add ((h Y V p L hp hm hL).2 y hy) ((h' Y V p L hp hm hL).2 y hy))⟩

variable {O : (List (Ptc B) → ℂ) → ℂ} {M : ℝ}

theorem continuousOn_operator_and_norm_le (hO : IsOp W c i O M) {Z : Type} [TopologicalSpace Z] [FirstCountableTopology Z] {U : Set Z}
    {F : Z → List (Ptc B) → ℂ} {b : ℝ} (hb : 0 ≤ b) (hF : IsNarrowContinuousBoundedFamily W c i U F b) :
    ContinuousOn (fun z => O (F z)) U ∧ ∀ z ∈ U, ‖O (F z)‖ ≤ M * b := by
  obtain ⟨J, _, m, box, P, L, hj, hO, hB⟩ := hO
  refine ⟨?_, fun z hz => hB _ b hb fun cf hc => hF.nar hz hc⟩
  simp only [hO]
  refine continuousOn_finsetSum _ fun j _ => ?_
  obtain ⟨hP, hL⟩ := hj j
  have H := hF (Z × (Fin (m j) → ℝ)) (U ×ˢ Set.univ) Prod.fst _ continuousOn_fst (fun x hx => hx.1)
    (isContinuousStripList_comp hL continuousOn_snd fun x _ => trivial)
  simp only [ev_comp] at H
  refine continuousOn_of_dominated (bound := fun t => ‖P j t‖ * b) (fun z hz => ?_) (fun z hz => ?_)
    (hP.norm.mul_const b) ?_
  · exact hP.aestronglyMeasurable.mul (H.1.comp_continuous (by fun_prop : Continuous fun t : Fin (m j) → ℝ => (z, t))
      fun t => ⟨hz, trivial⟩).aestronglyMeasurable
  · exact Eventually.of_forall fun t => (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (H.2 (z, t) ⟨hz, trivial⟩) (norm_nonneg _))
  · exact Eventually.of_forall fun t => continuousOn_const.mul
      (H.1.comp (continuousOn_id.prodMk continuousOn_const) fun z hz => ⟨hz, trivial⟩)

theorem op_sub (hO : IsOp W c i O M) {F G : List (Ptc B) → ℂ} {a b : ℝ}
    (hF : IsNarrowContinuousBoundedFamily W c i (Set.univ : Set Unit) (fun _ => F) a) (hG : IsNarrowContinuousBoundedFamily W c i (Set.univ : Set Unit) (fun _ => G) b) :
    O (fun cf => F cf - G cf) = O F - O G := by
  obtain ⟨J, _, m, box, P, L, hj, hO, -⟩ := hO
  simp only [hO, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨hP, hL⟩ := hj j
  have key : ∀ {F : List (Ptc B) → ℂ} {a : ℝ}, IsNarrowContinuousBoundedFamily W c i (Set.univ : Set Unit) (fun _ => F) a →
      IntegrableOn (fun t => P j t * F (ev t (L j))) (box j) := by
    intro F a h
    have H := h _ Set.univ (fun _ => ()) _ continuousOn_const (fun _ _ => trivial) hL
    exact (Integrable.bdd_mul hP (continuousOn_univ.1 H.1).aestronglyMeasurable
      (Eventually.of_forall fun t => H.2 t trivial)).congr (Eventually.of_forall fun t => mul_comm _ _)
  simp only [mul_sub]
  exact integral_sub (key hF) (key hG)

theorem hol_int {α : Type*} [MeasurableSpace α] (μ : Measure α) {U : Set ℂ} (hU : IsOpen U) (f : ℂ → α → ℂ) (g : α → ℝ)
    (hm : ∀ z ∈ U, AEStronglyMeasurable (f z) μ) (hd : ∀ a, DifferentiableOn ℂ (fun z => f z a) U)
    (hb : ∀ z ∈ U, ∀ a, ‖f z a‖ ≤ g a) (hg : Integrable g μ) : DifferentiableOn ℂ (fun z => ∫ a, f z a ∂μ) U := by
  intro z₀ hz₀
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz₀)
  have hr2 : 0 < r / 2 := by linarith
  have hin : ∀ z ∈ Metric.ball z₀ (r / 2), Metric.closedBall z (r / 2) ⊆ U := fun z hz =>
    (Metric.closedBall_subset_closedBall' (by have := Metric.mem_ball.1 hz; linarith)).trans hsub
  have hz' : ∀ z ∈ Metric.ball z₀ (r / 2), z ∈ U := fun z hz => hin z hz (Metric.mem_closedBall_self hr2.le)
  have hder : ∀ a, ∀ z ∈ Metric.ball z₀ (r / 2), HasDerivAt (fun z => f z a) (deriv (fun z => f z a) z) z :=
    fun a z hz => ((hd a).differentiableAt (hU.mem_nhds (hz' z hz))).hasDerivAt
  have hq : Tendsto (fun n : ℕ => z₀ + ((1 / (n + 1 : ℝ) : ℝ) : ℂ)) atTop (𝓝[≠] z₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · simpa using tendsto_const_nhds.add (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    · have : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, add_eq_left, Complex.ofReal_eq_zero]
      exact this.ne'
  have hF' : AEStronglyMeasurable (fun a => deriv (fun z => f z a) z₀) μ := by
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((tendsto_nhdsWithin_iff.1 hq).1.eventually (hU.mem_nhds hz₀))
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun (n : ℕ) a =>
      slope (fun z => f z a) z₀ (z₀ + ((1 / ((n + n₀ : ℕ) + 1 : ℝ) : ℝ) : ℂ))) (fun n => ?_)
      (Eventually.of_forall fun a => ?_)
    · simp only [slope, vsub_eq_sub, smul_eq_mul]
      exact ((hm _ (hn₀ (n + n₀) (by omega))).sub (hm z₀ hz₀)).const_mul _
    · exact (hder a z₀ (Metric.mem_ball_self hr2)).tendsto_slope.comp (hq.comp (tendsto_add_atTop_nat n₀))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := fun z a => deriv (fun z => f z a) z)
    (bound := fun a => g a / (r / 2)) (Metric.ball_mem_nhds z₀ hr2)
    (eventually_of_mem (hU.mem_nhds hz₀) hm)
    (hg.mono' (hm z₀ hz₀) (Eventually.of_forall (hb z₀ hz₀))) hF'
    (Eventually.of_forall fun a z hz => Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr2
      ((hd a).mono ((closure_ball z hr2.ne').subset.trans (hin z hz))).diffContOnCl fun w hw => hb w (hin z hz (Metric.sphere_subset_closedBall hw)) a)
    (hg.div_const _) (Eventually.of_forall hder)).2.differentiableAt.differentiableWithinAt

theorem op_hol (hO : IsOp W c i O M) {U : Set ℂ} (hU : IsOpen U) {F : ℂ → List (Ptc B) → ℂ} {b : ℝ}
    (hF : ∀ z ∈ U, IsNarrowContinuousBoundedFamily W c i (Set.univ : Set Unit) (fun _ => F z) b)
    (hd : ∀ cf, Nar W c i cf → DifferentiableOn ℂ (fun z => F z cf) U) : DifferentiableOn ℂ (fun z => O (F z)) U := by
  obtain ⟨J, _, m, box, P, L, hj, hO, -⟩ := hO
  simp only [hO]
  refine DifferentiableOn.fun_sum fun j _ => ?_
  obtain ⟨hP, hL⟩ := hj j
  have H := fun z hz => hF z hz _ Set.univ (fun _ => ()) _ continuousOn_const (fun _ _ => trivial) hL
  exact hol_int _ hU _ (fun t => ‖P j t‖ * b)
    (fun z hz => hP.aestronglyMeasurable.mul (continuousOn_univ.1 (H z hz).1).aestronglyMeasurable)
    (fun t => (hd _ (nar_ev_of_isContinuousStripList hL trivial)).const_mul _)
    (fun z hz t => (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ((H z hz).2 t trivial) (norm_nonneg _)))
    (hP.norm.mul_const b)

end ArtinGaloisProofs.GroupExpansionBounds
