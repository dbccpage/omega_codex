import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverseBounds.TotalProducts
import Gln.GaussianModel.AllRanks.CuspForms.CentralCharacter

noncomputable section
namespace GeneralLinearForms.Steinberg.Total
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (power)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise InnerProductSpace
open GeneralLinearForms.Arcs Spectral EigenvectorTotality
variable {E : Type} [Field E] [NumberField E] {r m : ℕ}

def ac (μ : GA r E →₀ ℂ) (φ : GA r E → ℂ) (g : GA r E) : ℂ := μ.sum fun y c => c * φ (g * y)

structure Setup (m : ℕ) (K : Set (GA r E)) (o : GA r E →* GA r E) (R : Set (GA r E →₀ ℂ)) : Prop where
  ne : m ≠ 0
  cont : Continuous o
  sub : ∀ y ∈ Spectrum.principal r m E, y ∈ K
  sup : ∀ y ∈ K, y ∈ Spectrum.principal r 1 E
  part : ∀ y ∈ K, y * (o y)⁻¹ ∈ K ∧ ∀ x, Commute (y * (o y)⁻¹) (o x)
  one : ∀ x ∈ Spectrum.principal r 1 E, o x ∈ K
  fix : ∀ g, (∀ v : Place E, ‖(m : Loc v)‖ ≠ 1 → comp v g = 1) → o g = g
  rel : ∀ μ ∈ R, ∀ y ∈ μ.support, detPos y = 0 ∧ ∀ x, Commute y (o x)

def sp (K : Set (GA r E)) (R : Set (GA r E →₀ ℂ)) : Submodule ℂ (L2 r E) where
  carrier := {w | w ∈ cusp r E ∧ (∀ y ∈ K, right y w = w) ∧ ∀ μ ∈ R, (μ.sum fun y c => c • right y w) = 0}
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, fun y hy => by rw [map_add, ha.2.1 y hy, hb.2.1 y hy], fun μ hμ => by
    simp only [map_add, smul_add, Finsupp.sum_add, ha.2.2 μ hμ, hb.2.2 μ hμ, add_zero]⟩
  zero_mem' := ⟨zero_mem _, by simp, by simp⟩
  smul_mem' a w hw := ⟨Submodule.smul_mem _ _ hw.1, fun y hy => by rw [map_smul, hw.2.1 y hy], fun μ hμ => by
    simp only [map_smul, smul_comm _ a, ← Finsupp.smul_sum, hw.2.2 μ hμ, smul_zero]⟩

def LevelRelationCondition (K : Set (GA r E)) (R : Set (GA r E →₀ ℂ)) (α : Place E → Fin r → ℂ) (φ : GA r E → ℂ) : Prop :=
  InClass α φ ∧ (∀ y ∈ K, ∀ g, φ (g * y) = φ g) ∧ ∀ μ ∈ R, ac μ φ = 0

def prodsQ (P : (ℝ → ℂ) → Prop) (Q : (Place E → Fin r → ℂ) → (GA r E → ℂ) → Prop) : Set (L2 r E) :=
  {w | ∃ (η : ℝ → ℂ) (α : Place E → Fin r → ℂ) (f : _), P η ∧ HasCompactSupport η ∧ Q α f ∧ Rep w fun g => η (detPos g) * f g}

def core (K : Set (GA r E)) (o : GA r E →* GA r E) : Set (GA r E) := {y | y ∈ K ∧ ∀ x, Commute y (o x)}

variable {K : Set (GA r E)} {o : GA r E →* GA r E} {R : Set (GA r E →₀ ℂ)} {α : Place E → Fin r → ℂ} {φ : GA r E → ℂ}

theorem isClosed_levelSubspace : IsClosed (sp K R : Set (L2 r E)) := by
  refine isClosed_cusp.inter (IsClosed.inter ?_ ?_)
  · change IsClosed {w | ∀ k ∈ K, right k w = w}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_eq (right k).continuous continuous_id
  · change IsClosed {w | ∀ μ ∈ R, (μ.sum fun y c => c • right y w) = 0}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun μ => isClosed_iInter fun _ => isClosed_eq
      (continuous_finsetSum _ fun y _ => (right y).continuous.const_smul (μ y)) continuous_const

theorem map_mem_levelSubspace_of_commute {A : Op r E} (h0 : ∀ w ∈ cusp r E, A w ∈ cusp r E) (h1 : ∀ y ∈ K, Commute A (right y))
    (h2 : ∀ μ ∈ R, ∀ y ∈ μ.support, Commute A (right y)) {w : L2 r E} (hw : w ∈ sp K R) : A w ∈ sp K R := by
  have e : ∀ y, Commute A (right y) → right y (A w) = A (right y w) := fun y h => (congrArg (fun B : Op r E => B w) h.eq).symm
  refine ⟨h0 w hw.1, fun y hy => by rw [e y (h1 y hy), hw.2.1 y hy], fun μ hμ => ?_⟩
  rw [← map_zero A, ← hw.2.2 μ hμ, map_finsuppSum]
  exact Finset.sum_congr rfl fun y hy => by simp only [e y (h2 μ hμ y hy), map_smul]

theorem rep_ac {w : L2 r E} (hw : Rep w φ) (μ : GA r E →₀ ℂ) : Rep (μ.sum fun y c => c • right y w) (ac μ φ) := by
  unfold ac Finsupp.sum
  induction μ.support using Finset.induction_on with
  | empty => simpa using EigenvectorTotality.rep_zero
  | insert y s hy ih => simpa only [Finset.sum_insert hy] using ((hw.right y).smul _).add ih

theorem cancel [NeZero r] {η : ℝ → ℂ} {t : ℝ} (ht : η t ≠ 0) (hφ : InClass α φ) (L : (GA r E → ℂ) → ℂ) (hL : ∀ c f, L (fun x => c * f x) = c * L f)
    (h : ∀ g, η (detPos g) * L (fun x => φ (g * x)) = 0) (g : GA r E) : L (fun x => φ (g * x)) = 0 := by
  obtain ⟨S, hS⟩ := hφ.1
  obtain ⟨χ, hχ⟩ := exists_character S α
  have h1 := h (ray (t - detPos g) * g)
  have h2 : ∀ x, φ (ray (t - detPos g) * x) = χ (realIdele E ((t - detPos g) / r)) * φ x := fun x => by
    rw [← hχ φ hS, ray, Spectrum.centre]
  have h3 : (fun x => φ (ray (t - detPos g) * g * x)) = fun x => χ (realIdele E ((t - detPos g) / r)) * φ (g * x) :=
    funext fun x => by rw [mul_assoc, h2]
  rw [h3, hL, detPos_mul, detPos_ray, sub_add_cancel] at h1
  exact (mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left ht)).resolve_left (Circle.coe_ne_zero _)

theorem products_inter_levelSubspace_subset [NeZero r] (h1 : ∀ y ∈ K, detPos y = 0) (h2 : ∀ μ ∈ R, ∀ y ∈ μ.support, detPos y = 0) :
    prods r E ∩ sp K R ⊆ prodsQ Continuous (LevelRelationCondition K R) := by
  rintro w ⟨⟨η, α, f, hη, hs, hf, hw⟩, hm⟩
  by_cases h0 : ∀ t, η t = 0
  · exact ⟨η, α, 0, hη, hs, ⟨(s_class.zero r α ∅).1, fun _ _ _ => rfl, fun μ _ => by ext; simp [ac]⟩, hw.congr fun g => by simp [h0]⟩
  obtain ⟨t, ht⟩ := not_forall.1 h0
  have hc : Continuous fun g => η (detPos g) * f g := (hη.comp continuous_detPos).mul (InClass.cusp hf).continuous
  refine ⟨η, α, f, hη, hs, ⟨hf, fun y hy g => ?_, fun μ hμ => funext fun g => ?_⟩, hw⟩
  · have h3 := hw.right y
    rw [hm.2.1 y hy] at h3
    have h4 := h3.unique hw (hc.comp (continuous_id.mul continuous_const)) hc
    have := cancel ht hf (fun F => F y - F 1) (fun c f => by ring) (fun g => by
      have := congrFun h4 g
      simp only [detPos_mul, h1 y hy, add_zero] at this
      simp only [mul_one, mul_sub, this, sub_self]) g
    simpa [sub_eq_zero] using this
  · have h3 := rep_ac hw μ
    rw [hm.2.2 μ hμ] at h3
    have h4 := h3.unique EigenvectorTotality.rep_zero
      (continuous_finsetSum _ fun y _ => continuous_const.mul (hc.comp (continuous_id.mul continuous_const))) continuous_const
    refine cancel ht hf (fun F => μ.sum fun y c => c * F y) (fun c f => ?_) (fun g => ?_) g
    · rw [Finsupp.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    · rw [← congrFun h4 g, Finsupp.mul_sum]
      exact Finset.sum_congr rfl fun y hy => by simp only [detPos_mul, h2 μ hμ y hy, add_zero]; ring

theorem levelRelationCondition_convolution (H : Setup m K o R) {X : Type} [MeasurableSpace X] {ν : Measure X} [SFinite ν] {k : X → ℂ} {i j : X → GA r E} (hk : Integrable k ν)
    (hj : Measurable j) (hij : ∀ x, j x = o (i x)) {C : Set (GA r E)} (hC : IsCompact C) (hs : ∀ x, k x ≠ 0 → j x ∈ C)
    (hi : ∀ y ∈ K, ∀ F : GA r E → ℂ, ∫ x, k x * F (y * i x) ∂ν = ∫ x, k x * F (i x) ∂ν) (h : LevelRelationCondition (core K o) R α φ) : LevelRelationCondition K R α (cvF ν k j φ) := by
  have hl : ∀ y ∈ K, ∀ g, cvF ν k j φ (g * y) = cvF ν k j φ g := fun y hy g => by
    simp only [cvF, hij]
    rw [← hi y hy fun z => φ (g * o z)]
    congr 1; ext x
    rw [← h.2.1 _ (H.part y hy) (g * o _), mul_assoc g (o _), ← ((H.part y hy).2 _).eq, map_mul]
    congr 2; group
  obtain ⟨S, hS⟩ := h.1.1
  obtain ⟨T, hT, hT'⟩ := ((eventually_subset_unitsOff hC).and (eventually_ge_atTop S)).exists
  refine ⟨⟨⟨T, (hS.mono hT').integral hk hj (.of_forall fun x hx => hT (hs x hx))⟩, m, H.ne, fun y hy => hl y (H.sub y hy)⟩, hl,
    fun μ hμ => funext fun g => ?_⟩
  simp only [ac, cvF, Finsupp.sum, ← integral_const_mul]
  rw [← integral_finsetSum _ fun y _ => (int_mul hk hj (InClass.bc h.1) _).const_mul _]
  refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
  have := congrArg (k x * ·) (congrFun (h.2.2 μ hμ) (g * j x))
  simp only [ac, Finsupp.sum, Finset.mul_sum, Pi.zero_apply, mul_zero] at this
  refine Eq.trans (Finset.sum_congr rfl fun y hy => ?_) this
  rw [hij, mul_assoc g, mul_assoc g, ((H.rel μ hμ y hy).2 _).eq]; ring

theorem boundedContinuous_comp_detPos_mul {η : ℝ → ℂ} (hη : Continuous η) (hs : HasCompactSupport η) (hf : Bc φ) : Bc fun g => η (detPos g) * φ g := by
  obtain ⟨hfc, A, hA⟩ := hf
  obtain ⟨D, hD⟩ := hη.bounded_above_of_compact_support hs
  refine ⟨(hη.comp continuous_detPos).mul hfc, D * A, fun g => ?_⟩
  rw [norm_mul]; exact mul_le_mul (hD _) (hA _) (norm_nonneg _) ((norm_nonneg _).trans (hD 0))

theorem total_core [NeZero r] (H : Setup m K o R) : sp K R ≤ (Submodule.span ℂ (prodsQ Continuous (LevelRelationCondition (core K o) R))).topologicalClosure := by
  let N := sp (core K o) R
  have hK : ∀ y ∈ core K o, detPos y = 0 := fun y hy => detPos_principal (H.sup y hy.1)
  have ho : ∀ x, ∀ w ∈ N, right (o x) w ∈ N := fun x w hw => map_mem_levelSubspace_of_commute ((stable_cusp (U := .univ)).1 _ (.inl trivial))
    (fun y hy => (hy.2 x).symm.map right) (fun μ hμ y hy => ((H.rel μ hμ y hy).2 x).symm.map right) hw
  have hp : ∀ y ∈ Spectrum.principal r m E, ∀ w ∈ N, right y w ∈ N := fun y hy w hw => by
    have h1 := H.part y (H.sub y hy)
    have := ho y w hw
    rwa [← hw.2.1 _ h1, ← mul_apply_eq_comp, ← map_mul, ← (h1.2 y).eq, inv_mul_cancel_right] at this
  let U : Subgroup (GA r E) :=
    { carrier := {g | ∀ w ∈ N, right g w ∈ N ∧ right g⁻¹ w ∈ N}
      mul_mem' := fun {a b} ha hb w hw => by
        rw [_root_.mul_inv_rev, map_mul, map_mul]
        exact ⟨(ha _ (hb w hw).1).1, (hb _ (ha w hw).2).2⟩
      one_mem' := fun w hw => by simpa using hw
      inv_mem' := fun {a} ha w hw => by rw [inv_inv]; exact (ha w hw).symm }
  have hU : ∀ g, (∀ v : Place E, ‖(m : Loc v)‖ ≠ 1 → comp v g = 1) → g ∈ U := fun g hg w hw => by
    rw [← H.fix g hg, ← map_inv]; exact ⟨ho _ w hw, ho _ w hw⟩
  have hS : Stable U N := ⟨fun g hg w hw => ((hg.elim id U.inv_mem_iff.1 : g ∈ U) w hw).1, fun χ w hw => map_mem_levelSubspace_of_commute ((stable_cusp (U := .univ)).2 χ)
    (fun y hy => commute_weight (hK y hy)) (fun μ hμ y hy => commute_weight (H.rel μ hμ y hy).1) hw⟩
  have h := totalU isClosed_levelSubspace hS (fun w hw => hw.1) H.ne
    (fun g hg => (U.mul_mem_cancel_left (inv_mem (hU _ fun v _ => Spectrum.comp_archGL ..))).1
      fun w hw => ⟨hp _ hg w hw, hp _ (inv_mem hg) w hw⟩)
    (fun v hv z => hU _ fun u hu => by
      rw [flatAt_apply, map_mul, comp_matrixAt_ne (fun e : u = v => hu (e ▸ hv)), comp_ray, one_mul])
    fun s => hU _ fun _ _ => comp_ray
  intro w hw
  exact Submodule.topologicalClosure_mono (Submodule.span_mono (products_inter_levelSubspace_subset hK fun μ hμ y hy => (H.rel μ hμ y hy).1))
    (h ⟨⟨hw.1, fun y hy => hw.2.1 y hy.1, hw.2.2⟩, fun y hy => hw.2.1 y (H.sub y hy)⟩)

theorem total_cont [NeZero r] (H : Setup m K o R) : sp K R ≤ (Submodule.span ℂ (prodsQ Continuous (LevelRelationCondition K R))).topologicalClosure := by
  let P := Spectrum.principal r 1 E
  have hP : IsCompact (P : Set (GA r E)) := Spectrum.isCompact_principal
  have : CompactSpace P := isCompact_iff_compactSpace.1 hP
  let μ : Measure P := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨by simpa using Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts P))⟩
  have hk : Integrable (fun _ : P => (1 : ℂ)) μ := integrable_const _
  have hj : Measurable fun x : P => o x.1 := (H.cont.comp continuous_subtype_val).measurable
  intro w hw
  have e : cvL hk hj w = w := by
    simp [convolutionL2_apply, fun x : P => hw.2.1 _ (H.one x.1 x.2)]
  rw [← e]
  refine Submodule.topologicalClosure_minimal (t := (Submodule.topologicalClosure _).comap (cvL hk hj : L2 r E →ₗ[ℂ] L2 r E)) _
    (Submodule.span_le.2 ?_) ((Submodule.isClosed_topologicalClosure _).preimage (cvL hk hj).continuous) (total_core H hw)
  rintro y ⟨η, α, f, hη, hs, hf, hy⟩
  refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨η, α, _, hη, hs, levelRelationCondition_convolution H hk hj (fun _ => rfl) (hP.image H.cont)
    (fun x _ => ⟨x, x.2, rfl⟩) (fun z hz F => ?_) hf, (represents_convolutionL2_convolution hk hj (boundedContinuous_comp_detPos_mul hη hs (InClass.bc hf.1)) hy).congr fun g => ?_⟩)
  · exact integral_mul_left_eq_self (fun x : P => 1 * F x.1) ⟨z, H.sup z hz⟩
  · simp only [cvF, detPos_mul, fun x : P => detPos_principal (H.sup _ (H.one x.1 x.2)), add_zero, one_mul, integral_const_mul]

end GeneralLinearForms.Steinberg.Total
