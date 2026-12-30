import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.Steps

noncomputable section
namespace GeneralLinearForms.Arcs
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open scoped Classical ENNReal NNReal ComplexConjugate ContDiff Pointwise
variable {E : Type} [Field E] [NumberField E] {r : ℕ}

open RamanujanBound.Change.Constant
namespace ParabolicIwasawaHaarMeasure
variable {r' : ℕ}

theorem meas_b {Γ X : Type} [Group Γ] [MeasurableSpace Γ] [MeasurableMul₂ Γ] [MeasurableInv Γ] [MeasurableSpace X]
    (l : Measure X) [SFinite l] {J : X → Γ} (hJ : Measurable J) {A : Set Γ} (hA : MeasurableSet A) :
    Measurable fun g => l {x | (J x)⁻¹ * g ∈ A} :=
  measurable_measure_prodMk_left (s := {p : Γ × X | (J p.2)⁻¹ * p.1 ∈ A}) (((hJ.comp measurable_snd).inv.mul measurable_fst) hA)

theorem key {Γ X : Type} [Group Γ] [MeasurableSpace Γ] [MeasurableMul₂ Γ] [MeasurableInv Γ] [MeasurableSpace X]
    (μ : Measure Γ) [SFinite μ] [μ.IsMulLeftInvariant] (l : Measure X) [SFinite l] {J : X → Γ} (hJ : Measurable J)
    {A : Set Γ} (hA : MeasurableSet A) (b : Γ → ℝ≥0∞) (hb : ∀ g, b g = l {x | (J x)⁻¹ * g ∈ A}) (h0 : ∀ g, b g ≠ 0) (h1 : ∀ g, b g ≠ ⊤)
    (h2 : ∀ x g, b (J x * g) = b g) :
    (l.prod ((μ.restrict A).withDensity fun g => (b g)⁻¹)).map (fun p => J p.1 * p.2) = μ := by
  have hm : Measurable (fun p : X × Γ => J p.1 * p.2) := (hJ.comp measurable_fst).mul measurable_snd
  have hbm : Measurable b := funext hb ▸ meas_b l hJ hA
  ext s hs
  have hT : MeasurableSet {p : X × Γ | p.2 ∈ s ∧ (J p.1)⁻¹ * p.2 ∈ A} :=
    (measurable_snd hs).inter (((hJ.comp measurable_fst).inv.mul measurable_snd) hA)
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs)]
  have e : ∀ x, ((μ.restrict A).withDensity fun g => (b g)⁻¹) (Prod.mk x ⁻¹' ((fun p : X × Γ => J p.1 * p.2) ⁻¹' s)) =
      ∫⁻ g, {p : X × Γ | p.2 ∈ s ∧ (J p.1)⁻¹ * p.2 ∈ A}.indicator (fun p => (b p.2)⁻¹) (x, g) ∂μ := by
    intro x
    have hx := measurable_prodMk_left (x := x) (hm hs)
    rw [withDensity_apply _ hx, Measure.restrict_restrict hx, ← lintegral_indicator (hx.inter hA),
      ← lintegral_mul_left_eq_self (fun g => {p : X × Γ | p.2 ∈ s ∧ (J p.1)⁻¹ * p.2 ∈ A}.indicator (fun p => (b p.2)⁻¹) (x, g)) (J x)]
    refine lintegral_congr fun g => ?_
    simp [Set.indicator, h2]
  simp_rw [e]
  rw [lintegral_lintegral_swap (by exact ((hbm.comp measurable_snd).inv.indicator hT).aemeasurable), ← lintegral_indicator_one hs]
  refine lintegral_congr fun g => ?_
  by_cases hg : g ∈ s
  · have : (fun x => {p : X × Γ | p.2 ∈ s ∧ (J p.1)⁻¹ * p.2 ∈ A}.indicator (fun p => (b p.2)⁻¹) (x, g)) =
        {x | (J x)⁻¹ * g ∈ A}.indicator fun _ => (b g)⁻¹ := by
      funext x; simp [Set.indicator, hg]
    rw [this, lintegral_indicator_const (s := {x | (J x)⁻¹ * g ∈ A}) ((hJ.inv.mul_const g) hA), ← hb, ENNReal.inv_mul_cancel (h0 g) (h1 g), Set.indicator_of_mem hg]
    rfl
  · simp [Set.indicator, hg]

theorem compact_entries {Z : Set (Adele E)} (hZ : IsCompact Z) : IsCompact {g : GA r E | ∀ i j, g.1 i j ∈ Z ∧ g⁻¹.1 i j ∈ Z} := by
  have h : IsCompact {x : Matrix (Fin r) (Fin r) (Adele E) | ∀ i j, x i j ∈ Z} := isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => hZ
  convert Units.isClosedEmbedding_embedProduct.isCompact_preimage (h.prod (h.image MulOpposite.continuous_op)) using 1
  ext g
  refine ⟨fun H => ⟨fun i j => (H i j).1, _, fun i j => (H i j).2, rfl⟩, fun ⟨H, x, hx, e⟩ i j => ⟨H i j, ?_⟩⟩
  rw [← (MulOpposite.op_injective e : x = g⁻¹.1)]
  exact hx i j

theorem exists_entries {K : Set (GA r E)} (hK : IsCompact K) : ∃ Z, IsCompact Z ∧ ∀ g ∈ K, ∀ i j, g.1 i j ∈ Z ∧ g⁻¹.1 i j ∈ Z :=
  ⟨⋃ i, ⋃ j, (fun g : GA r E => g.1 i j) '' (K ∪ K⁻¹), isCompact_iUnion fun i => isCompact_iUnion fun j =>
    (hK.union hK.inv).image (Units.continuous_val.matrix_elem i j), fun g hg i j =>
    ⟨Set.mem_iUnion₂.2 ⟨i, j, g, .inl hg, rfl⟩, Set.mem_iUnion₂.2 ⟨i, j, g⁻¹, .inr (by simpa using hg), rfl⟩⟩⟩

def par (x : Levi r r' E × Rad r r' E) : GA (r + r') E := levi x.1 * radical x.2

theorem cont_par : Continuous (par : Levi r r' E × Rad r r' E → _) :=
  (continuous_levi.comp continuous_fst).mul (continuous_radical.comp continuous_snd)

theorem proper_par {K : Set (GA (r + r') E)} (hK : IsCompact K) : ∃ L : Set (Levi r r' E × Rad r r' E), IsCompact L ∧ par ⁻¹' K ⊆ L := by
  obtain ⟨Z, hZ, h⟩ := exists_entries hK
  have h1 := (compact_entries (r := r) hZ).prod (compact_entries (r := r') hZ)
  have hc : Continuous fun p : Levi r r' E × GA (r + r') E =>
      (p.1, (fun q => ((levi p.1)⁻¹ * p.2).1 (Fin.castAdd r' q.1) (Fin.natAdd r q.2) : Rad r r' E)) :=
    continuous_fst.prodMk (continuous_pi fun q =>
      (Units.continuous_val.comp ((continuous_levi.comp continuous_fst).inv.mul continuous_snd)).matrix_elem _ _)
  refine ⟨_, (h1.prod hK).image hc, fun x hx => ⟨(x.1, par x), ⟨?_, hx⟩, ?_⟩⟩
  · have e1 : (par x).1 = blocks x.1.1.1 (x.1.1.1 * of x.2.curry) 0 x.1.2.1 := by
      simp [par, coe_levi, coe_radical, blocks_mul]
    have e2 : (par x)⁻¹.1 = blocks x.1.1⁻¹.1 (of (-x.2).curry * x.1.2⁻¹.1) 0 x.1.2⁻¹.1 := by
      rw [par, _root_.mul_inv_rev, ← radical_neg, ← map_inv, Units.val_mul, coe_levi, coe_radical, blocks_mul]
      simp
    have := h _ hx
    rw [e1, e2] at this
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · simpa only [(blocks_apply _ _ _ _).1] using this (Fin.castAdd r' i) (Fin.castAdd r' j)
    · simpa only [(blocks_apply _ _ _ _).2.2.2] using this (Fin.natAdd r i) (Fin.natAdd r j)
  · refine Prod.ext rfl (funext fun q => ?_)
    simp only [par, inv_mul_cancel_left, coe_radical, (blocks_apply _ _ _ _).2.1]
    rfl

abbrev lam (r r' : ℕ) (E : Type) [Field E] [NumberField E] : Measure (Levi r r' E × Rad r r' E) := (Measure.haar.prod .haar).prod volume

theorem par_mul (y x : Levi r r' E × Rad r r' E) : par (y.1 * x.1, x.1⁻¹ • y.2 + x.2) = par y * par x := by
  simp only [par, map_mul, radical_add, mul_assoc]
  rw [← mul_assoc (levi x.1), levi_radical, smul_inv_smul, mul_assoc]

theorem pres (y : Levi r r' E × Rad r r' E) :
    MeasurePreserving (fun x : Levi r r' E × Rad r r' E => (y.1 * x.1, x.1⁻¹ • y.2 + x.2)) (lam r r' E) (lam r r' E) := by
  have := isAddHaar_pi (F := E) (ι := Fin r × Fin r')
  exact (measurePreserving_mul_left (Measure.haar.prod .haar) y.1).skew_product (g := fun m t => m⁻¹ • y.2 + t)
    ((continuous_fst.inv.smul continuous_const).add continuous_snd).measurable (Eventually.of_forall fun _ => map_add_left_eq_self _ _)

theorem cover (g : GA (r + r') E) : ∃ x, ∃ κ ∈ {g : GA (r + r') E | ∀ i j, g.1 i j ∈ cube E 1 ∧ g⁻¹.1 i j ∈ cube E 1}, g = par x * κ := by
  obtain ⟨c, hc, h⟩ := Bessel.exists_triangular g
  obtain ⟨A, B, C, D, e⟩ := exists_blocks (g * c).1
  have : C = 0 := by
    ext i j
    rw [← (blocks_apply A B C D).2.2.1, ← e]
    exact h (by simp [Fin.lt_def]; omega)
  obtain ⟨m, t, e'⟩ := exists_parabolic (this ▸ e)
  exact ⟨(m, t), c⁻¹, fun i j => by simpa using (hc i j).symm, by rw [par, ← e', mul_inv_cancel_right]⟩

end ParabolicIwasawaHaarMeasure
open ParabolicIwasawaHaarMeasure

theorem s_iwasawa : St_iwasawa E := by
  intro r _ r' _
  have := isAddHaar_pi (F := E) (ι := Fin r × Fin r')
  have hC := compact_entries (r := r + r') (isCompact_cube (K := E) (r := 1))
  obtain ⟨Ω, h1, h2, h3⟩ := exists_compact_between hC (isOpen_unitsOff (S := ∅))
    fun g hg => mem_unitsOff_empty.2 fun i j => ⟨(hg i j).1.2, (hg i j).2.2⟩
  let b : GA (r + r') E → ℝ≥0∞ := fun g => lam r r' E {x | (par x)⁻¹ * g ∈ Ω}
  have hinv : ∀ y g, b (par y * g) = b g := fun y g => by
    refine ((pres y).measure_preimage ((cont_par.measurable.inv.mul_const _) h1.measurableSet).nullMeasurableSet).symm.trans
      (congrArg (lam r r' E) (Set.ext fun x => ?_))
    simp [par_mul, mul_assoc]
  have hN : ∀ᶠ x : Levi r r' E × Rad r r' E in 𝓝 (1, 0), ∀ κ ∈ {g : GA (r + r') E | ∀ i j, g.1 i j ∈ cube E 1 ∧ g⁻¹.1 i j ∈ cube E 1},
      (par x)⁻¹ * κ ∈ Ω := by
    refine hC.eventually_forall_of_forall_eventually fun κ hκ => ?_
    refine ((cont_par.comp continuous_fst).inv.mul continuous_snd).continuousAt.preimage_mem_nhds ?_
    simpa [par, radical_zero] using mem_interior_iff_mem_nhds.1 (h2 hκ)
  have hpos := Measure.measure_pos_of_mem_nhds (lam r r' E) hN
  have hlow : ∀ g, _ ≤ b g := fun g => by
    obtain ⟨x, κ, hκ, rfl⟩ := cover g
    rw [hinv]
    exact measure_mono (s := {x | ∀ κ ∈ {g : GA (r + r') E | ∀ i j, g.1 i j ∈ cube E 1 ∧ g⁻¹.1 i j ∈ cube E 1}, (par x)⁻¹ * κ ∈ Ω})
      fun y hy => hy κ hκ
  have hfin : ∀ g, b g ≠ ⊤ := fun g => by
    obtain ⟨L, hL, h⟩ := proper_par (h1.image (continuous_const.mul continuous_inv : Continuous fun κ => g * κ⁻¹))
    exact ((measure_mono fun x hx => h ⟨_, hx, by simp⟩).trans_lt hL.measure_lt_top).ne
  refine ⟨Ω, h1, h3, fun g => ?_, (Measure.haar.restrict Ω).withDensity fun g => (b g)⁻¹, ?_, ?_, ?_⟩
  · obtain ⟨x, κ, hκ, e⟩ := cover g
    exact ⟨x.1, x.2, κ, interior_subset (h2 hκ), e⟩
  · refine isFiniteMeasure_withDensity ((lintegral_mono fun g => ENNReal.inv_le_inv.2 (hlow g)).trans_lt ?_).ne
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 hpos) h1.measure_lt_top
  · refine withDensity_absolutelyContinuous _ _ ?_
    rw [Measure.restrict_apply h1.measurableSet.compl, Set.compl_inter_self, measure_empty]
  · exact key .haar (lam r r' E) cont_par.measurable h1.measurableSet b (fun _ => rfl) (fun g => (hpos.trans_le (hlow g)).ne') hfin hinv

end GeneralLinearForms.Arcs
