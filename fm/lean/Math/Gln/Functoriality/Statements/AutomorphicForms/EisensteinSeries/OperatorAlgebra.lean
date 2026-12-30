import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.Defs
import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.Statement
section
open MeasureTheory Filter Topology
open scoped Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace IsobaricSumTheory
namespace OpAlg
section
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] [LocallyCompactSpace H]

theorem isBorelLocallyBounded_of_continuous {φ : H → ℂ} (h : Continuous φ) : IsBorelLocallyBounded φ :=
  ⟨h.measurable, fun C hC => by
    obtain ⟨b, hb⟩ := hC.exists_bound_of_continuousOn h.continuousOn
    exact ⟨b, hb⟩⟩

theorem isBorelLocallyBounded_add {φ ψ : H → ℂ} (h : IsBorelLocallyBounded φ) (h' : IsBorelLocallyBounded ψ) : IsBorelLocallyBounded (φ + ψ) :=
  ⟨h.1.add h'.1, fun C hC => by
    obtain ⟨b, hb⟩ := h.2 C hC
    obtain ⟨b', hb'⟩ := h'.2 C hC
    exact ⟨b + b', fun g hg => (norm_add_le _ _).trans (add_le_add (hb g hg) (hb' g hg))⟩⟩

theorem isBorelLocallyBounded_smul {φ : H → ℂ} (c : ℂ) (h : IsBorelLocallyBounded φ) : IsBorelLocallyBounded (c • φ) :=
  ⟨h.1.const_smul c, fun C hC => by
    obtain ⟨b, hb⟩ := h.2 C hC
    exact ⟨‖c‖ * b, fun g hg => by
      rw [Pi.smul_apply, norm_smul]
      exact mul_le_mul_of_nonneg_left (hb g hg) (norm_nonneg _)⟩⟩

theorem isBorelLocallyBounded_mul_right {φ : H → ℂ} (x : H) (h : IsBorelLocallyBounded φ) : IsBorelLocallyBounded fun g => φ (g * x) :=
  ⟨h.1.comp (measurable_mul_const x), fun C hC => by
    obtain ⟨b, hb⟩ := h.2 _ (hC.mul (isCompact_singleton (x := x)))
    exact ⟨b, fun g hg => hb _ (Set.mul_mem_mul hg rfl)⟩⟩

theorem isBorelLocallyBounded_mul_left {φ : H → ℂ} (x : H) (h : IsBorelLocallyBounded φ) : IsBorelLocallyBounded fun g => φ (x * g) :=
  ⟨h.1.comp (measurable_const_mul x), fun C hC => by
    obtain ⟨b, hb⟩ := h.2 _ ((isCompact_singleton (x := x)).mul hC)
    exact ⟨b, fun g hg => hb _ (Set.mul_mem_mul rfl hg)⟩⟩

theorem opPoint (o : Oper H) {φ : H → ℂ} {g : H} {b : ℝ} (hb : ∀ x ∈ o.C, ‖φ (g * x)‖ ≤ b) (z : o.Z) :
    ‖o.a z * φ (g * o.j z)‖ ≤ ‖o.a z‖ * b := by
  by_cases ha : o.a z = 0
  · simp [ha]
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _ (o.supp z ha)) (norm_nonneg _)

theorem opInt (o : Oper H) {φ : H → ℂ} (h : IsBorelLocallyBounded φ) (g : H) :
    letI := o.ms; Integrable (fun z => o.a z * φ (g * o.j z)) o.ν := by
  letI := o.ms
  obtain ⟨b, hb⟩ := h.2 _ ((isCompact_singleton (x := g)).mul o.cpt)
  refine Integrable.mono' (o.int.norm.mul_const b)
    (o.ma.mul (h.1.comp (o.mj.const_mul g))).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  exact opPoint o (fun x hx => hb _ (Set.mul_mem_mul rfl hx)) z

def opMass (o : Oper H) : ℝ := letI := o.ms; ∫ z, ‖o.a z‖ ∂o.ν

theorem opMass_nonneg (o : Oper H) : 0 ≤ opMass o := by
  letI := o.ms
  exact integral_nonneg fun z => norm_nonneg _

theorem opNorm (o : Oper H) {φ : H → ℂ} {g : H} {s : ℝ} (h : ∀ x ∈ o.C, ‖φ (g * x)‖ ≤ s) :
    ‖o.act φ g‖ ≤ opMass o * s := by
  letI := o.ms
  unfold Oper.act opMass
  rw [← integral_mul_const]
  exact norm_integral_le_of_norm_le (o.int.norm.mul_const s) (ae_of_all _ (opPoint o h))

theorem opMeas (o : Oper H) {φ : H → ℂ} (h : IsBorelLocallyBounded φ) : Measurable (o.act φ) := by
  letI := o.ms
  haveI := o.sf
  have hf : Measurable (fun p : H × o.Z => o.a p.2 * φ (p.1 * o.j p.2)) :=
    (o.ma.comp measurable_snd).mul (h.1.comp (measurable_fst.mul (o.mj.comp measurable_snd)))
  exact (hf.stronglyMeasurable.integral_prod_right (ν := o.ν)).measurable

theorem opLocB (o : Oper H) {φ : H → ℂ} (h : IsBorelLocallyBounded φ) : IsBorelLocallyBounded (o.act φ) :=
  ⟨opMeas o h, fun D hD => by
    obtain ⟨b, hb⟩ := h.2 _ (hD.mul o.cpt)
    exact ⟨opMass o * b, fun g hg => opNorm o fun x hx => hb _ (Set.mul_mem_mul hg hx)⟩⟩

theorem opCont (o : Oper H) {φ : H → ℂ} (h : Continuous φ) : Continuous (o.act φ) := by
  letI := o.ms
  rw [continuous_iff_continuousAt]
  intro g₀
  obtain ⟨D, hDc, hD⟩ := exists_compact_mem_nhds g₀
  obtain ⟨b, hb⟩ := (hDc.mul o.cpt).exists_bound_of_continuousOn h.continuousOn
  refine continuousAt_of_dominated (bound := fun z => ‖o.a z‖ * b) ?_ ?_ (o.int.norm.mul_const b) ?_
  · exact Eventually.of_forall fun g =>
      (o.ma.mul (h.measurable.comp (o.mj.const_mul g))).aestronglyMeasurable
  · filter_upwards [hD] with g hg
    exact ae_of_all _ (opPoint o fun x hx => hb _ (Set.mul_mem_mul hg hx))
  · refine ae_of_all _ fun z => ?_
    exact (continuous_const.mul (h.comp (continuous_id.mul continuous_const))).continuousAt

theorem opSmulAct (o : Oper H) (c : ℂ) (φ : H → ℂ) : o.act (c • φ) = c • o.act φ := by
  letI := o.ms
  funext g
  simp only [Oper.act, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun z => by ring)

theorem opAddAct (o : Oper H) {φ ψ : H → ℂ} (h : IsBorelLocallyBounded φ) (h' : IsBorelLocallyBounded ψ) :
    o.act (φ + ψ) = o.act φ + o.act ψ := by
  letI := o.ms
  funext g
  simp only [Oper.act, Pi.add_apply]
  rw [← integral_add (opInt o h g) (opInt o h' g)]
  exact integral_congr_ae (ae_of_all _ fun z => by ring)

def opDirac (x : H) : Oper H where
  Z := Unit
  ms := inferInstance
  ν := Measure.dirac ()
  sf := inferInstance
  a := fun _ => 1
  ma := measurable_const
  int := integrable_const _
  j := fun _ => x
  mj := measurable_const
  C := {x}
  cpt := isCompact_singleton
  supp := fun _ _ => rfl

theorem opDiracAct (x : H) (φ : H → ℂ) (g : H) : (opDirac x).act φ g = φ (g * x) := by
  show ∫ z, (1 : ℂ) * φ (g * x) ∂(Measure.dirac ()) = _
  simp

def opComp (o o' : Oper H) : Oper H :=
  letI := o.ms
  letI := o'.ms
  haveI := o.sf
  haveI := o'.sf
  { Z := o.Z × o'.Z
    ms := inferInstance
    ν := o.ν.prod o'.ν
    sf := inferInstance
    a := fun z => o.a z.1 * o'.a z.2
    ma := (o.ma.comp measurable_fst).mul (o'.ma.comp measurable_snd)
    int := o.int.mul_prod o'.int
    j := fun z => o.j z.1 * o'.j z.2
    mj := (o.mj.comp measurable_fst).mul (o'.mj.comp measurable_snd)
    C := o.C * o'.C
    cpt := o.cpt.mul o'.cpt
    supp := fun z h => Set.mul_mem_mul (o.supp _ (left_ne_zero_of_mul h)) (o'.supp _ (right_ne_zero_of_mul h)) }

theorem opCompAct (o o' : Oper H) {φ : H → ℂ} (h : IsBorelLocallyBounded φ) : (opComp o o').act φ = o.act (o'.act φ) := by
  letI := o.ms
  letI := o'.ms
  haveI := o.sf
  haveI := o'.sf
  funext g
  have hi : Integrable (fun z : o.Z × o'.Z => (o.a z.1 * o'.a z.2) * φ (g * (o.j z.1 * o'.j z.2)))
      (o.ν.prod o'.ν) := opInt (opComp o o') h g
  show ∫ z : o.Z × o'.Z, (o.a z.1 * o'.a z.2) * φ (g * (o.j z.1 * o'.j z.2)) ∂(o.ν.prod o'.ν) =
    ∫ z, o.a z * ∫ z', o'.a z' * φ (g * o.j z * o'.j z') ∂o'.ν ∂o.ν
  rw [integral_prod _ hi]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show ∫ z', (o.a z * o'.a z') * φ (g * (o.j z * o'.j z')) ∂o'.ν =
    o.a z * ∫ z', o'.a z' * φ (g * o.j z * o'.j z') ∂o'.ν
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun z' => by simp only [mul_assoc])

theorem embInl {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] :
    MeasurableEmbedding (Sum.inl : X → X ⊕ Y) :=
  ⟨Sum.inl_injective, measurable_inl, fun s hs => hs.inl_image⟩

theorem embInr {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] :
    MeasurableEmbedding (Sum.inr : Y → X ⊕ Y) :=
  ⟨Sum.inr_injective, measurable_inr, fun s hs => hs.inr_image⟩

def opAdd (o o' : Oper H) : Oper H :=
  letI := o.ms
  letI := o'.ms
  haveI := o.sf
  haveI := o'.sf
  { Z := o.Z ⊕ o'.Z
    ms := inferInstance
    ν := o.ν.map Sum.inl + o'.ν.map Sum.inr
    sf := inferInstance
    a := Sum.elim o.a o'.a
    ma := o.ma.sumElim o'.ma
    int := Integrable.add_measure (embInl.integrable_map_iff.2 o.int)
      (embInr.integrable_map_iff.2 o'.int)
    j := Sum.elim o.j o'.j
    mj := o.mj.sumElim o'.mj
    C := o.C ∪ o'.C
    cpt := o.cpt.union o'.cpt
    supp := by
      rintro (z | z) h
      · exact Or.inl (o.supp z h)
      · exact Or.inr (o'.supp z h) }

theorem opAddSum (o o' : Oper H) {φ : H → ℂ} (h : IsBorelLocallyBounded φ) : (opAdd o o').act φ = o.act φ + o'.act φ := by
  letI := o.ms
  letI := o'.ms
  haveI := o.sf
  haveI := o'.sf
  funext g
  let f : o.Z ⊕ o'.Z → ℂ := fun z => Sum.elim o.a o'.a z * φ (g * Sum.elim o.j o'.j z)
  have h₁ : Integrable f (o.ν.map Sum.inl) := embInl.integrable_map_iff.2 (opInt o h g)
  have h₂ : Integrable f (o'.ν.map Sum.inr) := embInr.integrable_map_iff.2 (opInt o' h g)
  have key : ∫ z, f z ∂(o.ν.map Sum.inl + o'.ν.map Sum.inr) =
      (∫ z, o.a z * φ (g * o.j z) ∂o.ν) + ∫ z, o'.a z * φ (g * o'.j z) ∂o'.ν := by
    rw [integral_add_measure h₁ h₂, embInl.integral_map, embInr.integral_map]
    rfl
  exact key

def opScale (c : ℂ) (o : Oper H) : Oper H :=
  letI := o.ms
  { Z := o.Z
    ms := o.ms
    ν := o.ν
    sf := o.sf
    a := fun z => c * o.a z
    ma := o.ma.const_mul c
    int := o.int.const_mul c
    j := o.j
    mj := o.mj
    C := o.C
    cpt := o.cpt
    supp := fun z h => o.supp z (right_ne_zero_of_mul h) }

theorem opScaleAct (c : ℂ) (o : Oper H) (φ : H → ℂ) : (opScale c o).act φ = c • o.act φ := by
  letI := o.ms
  funext g
  show ∫ z, (c * o.a z) * φ (g * o.j z) ∂o.ν = c * ∫ z, o.a z * φ (g * o.j z) ∂o.ν
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun z => by simp only [mul_assoc])
end
end OpAlg
end IsobaricSumTheory
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
open OpAlg in
theorem operator_algebra_properties : OpAlg := by
  intro K _ _ n
  refine ⟨fun φ h => isBorelLocallyBounded_of_continuous h, fun φ ψ c x h h' => ⟨isBorelLocallyBounded_add h h', isBorelLocallyBounded_smul c h, isBorelLocallyBounded_mul_right x h, isBorelLocallyBounded_mul_left x h⟩,
    fun o φ => ⟨opLocB o, opCont o, fun c => opSmulAct o c φ, fun ψ h h' => opAddAct o h h', fun g h => opInt o h g⟩,
    fun o => ⟨opMass o, opMass_nonneg o, fun φ g s h _ => opNorm o h⟩,
    fun x => ⟨opDirac x, fun φ => funext fun g => opDiracAct x φ g⟩,
    fun o o' c => ⟨⟨opComp o o', fun φ h => opCompAct o o' h⟩, ⟨opAdd o o', fun φ h => opAddSum o o' h⟩,
      ⟨opScale c o, fun φ => opScaleAct c o φ⟩⟩⟩
end IsobaricSumTheory
end
end
