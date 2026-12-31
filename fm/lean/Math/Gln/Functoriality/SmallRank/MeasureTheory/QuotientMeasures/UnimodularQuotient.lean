import Gln.Functoriality.SmallRank.PadicGroups.SmoothRepresentations.SchurLemmaHeisenberg
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.L1
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {N : Subgroup H}
def Q (μ : Measure H) (l : Measure N) (ν : Measure H) : Prop :=
  ∀ f : H → ℝ≥0∞, Measurable f → ∫⁻ g, f g ∂μ = ∫⁻ x, ∫⁻ u, f (u.1 * x) ∂l ∂ν
def sat (N : Subgroup H) (C : Set H) : Set H := {g | ∃ u ∈ N, ∃ ρ ∈ C, g = u * ρ}
theorem sat_mul {C : Set H} {u x : H} (hu : u ∈ N) (hx : x ∈ sat N C) : u * x ∈ sat N C := by
  obtain ⟨a, ha, ρ, hρ, rfl⟩ := hx
  exact ⟨u * a, N.mul_mem hu ha, ρ, hρ, (mul_assoc _ _ _).symm⟩
theorem sat_eq {C : Set H} : sat N C = (N : Set H) * C := by
  ext g; constructor
  · rintro ⟨u, hu, ρ, hρ, rfl⟩; exact Set.mul_mem_mul hu hρ
  · rintro ⟨u, hu, ρ, hρ, rfl⟩; exact ⟨u, hu, ρ, hρ, rfl⟩
theorem sat_closed (hN : IsClosed (N : Set H)) {C : Set H} (hC : IsCompact C) : IsClosed (sat N C) := by
  rw [sat_eq]; exact hN.mul_right_of_isCompact hC
theorem sat_open {O : Set H} (hO : IsOpen O) : IsOpen (sat N O) := by
  rw [sat_eq]; exact hO.mul_left
theorem sec_ex (hN : IsClosed (N : Set H)) (μ : Measure H) [μ.IsHaarMeasure] (l : Measure N) [l.IsHaarMeasure]
    [l.IsMulRightInvariant] : ∃ ν : Measure H, SFinite ν ∧ Q μ l ν := by
  have := SymplecticTransfer.locallyCompactSpace_closed_subgroup hN
  obtain ⟨β, b1, b2⟩ := WhittakerFunctionals.inBruhat H N hN l inferInstance inferInstance
  have mb : Measurable fun h => (β h : ℝ≥0∞) := b1.measurable.coe_nnreal_ennreal
  have : l.IsInvInvariant := SymplecticTransfer.haar_inv_of_right l
  refine ⟨μ.withDensity fun h => β h, inferInstance, fun f hf => ?_⟩
  have mI : Measurable fun x => ∫⁻ u : N, f (u.1 * x) ∂l :=
    Measurable.lintegral_prod_right' (f := fun p : H × N => f (p.2.1 * p.1)) (by fun_prop)
  rw [lintegral_withDensity_eq_lintegral_mul _ mb mI]
  simp only [Pi.mul_apply]
  have e1 : ∀ x, (β x : ℝ≥0∞) * ∫⁻ u : N, f (u.1 * x) ∂l = ∫⁻ u : N, β x * f (u.1 * x) ∂l := fun x =>
    (lintegral_const_mul _ (by fun_prop)).symm
  simp_rw [e1]
  rw [lintegral_lintegral_swap (by fun_prop)]
  have s : ∀ u : N, ∫⁻ x, (β x : ℝ≥0∞) * f (u.1 * x) ∂μ = ∫⁻ x, (β (u.1⁻¹ * x) : ℝ≥0∞) * f x ∂μ := fun u => by
    rw [← lintegral_mul_left_eq_self (fun x => (β (u.1⁻¹ * x) : ℝ≥0∞) * f x) u.1]
    simp
  simp_rw [s]
  rw [lintegral_lintegral_swap (by fun_prop)]
  refine lintegral_congr fun x => ?_
  simp_rw [lintegral_mul_const _ (show Measurable fun u : N => (β (u.1⁻¹ * x) : ℝ≥0∞) from by fun_prop)]
  have := lintegral_inv_eq_self (μ := l) (fun u : N => (β (u.1 * x) : ℝ≥0∞))
  simp only [Subgroup.coe_inv] at this
  rw [this]
  have e := b2 x
  rw [show ∫⁻ u : N, (β (u.1 * x) : ℝ≥0∞) ∂l = 1 from b2 x, one_mul]
theorem sec_fin (hN : IsClosed (N : Set H)) {μ : Measure H} [μ.IsHaarMeasure] {l : Measure N} [l.IsHaarMeasure]
    [l.IsMulRightInvariant] {ν : Measure H} (h : Q μ l ν) {C : Set H} (hC : IsCompact C) : ν (sat N C) < ∞ := by
  have := SymplecticTransfer.locallyCompactSpace_closed_subgroup hN
  obtain ⟨W, Wc, W1⟩ := exists_compact_mem_nhds (1 : H)
  have mS := (sat_closed hN hC).measurableSet
  have cWC : IsCompact (W * C) := Wc.mul hC
  have mW := cWC.isClosed.measurableSet
  set V : Set N := Subtype.val ⁻¹' W with hV
  have V1 : V ∈ 𝓝 (1 : N) := continuous_subtype_val.continuousAt.preimage_mem_nhds (by simpa using W1)
  have w0 : l (interior V) ≠ 0 := (isOpen_interior.measure_pos l ⟨1, mem_interior_iff_mem_nhds.2 V1⟩).ne'
  set w := l (interior V)
  set f : H → ℝ≥0∞ := (W * C ∩ sat N C).indicator 1 with hf
  have mf : Measurable f := measurable_one.indicator (mW.inter mS)
  have k := h f mf
  have lo : ∀ x ∈ sat N C, w ≤ ∫⁻ u : N, f (u.1 * x) ∂l := fun x hx => by
    obtain ⟨u₀, hu₀, ρ, hρ, rfl⟩ := hx
    let A : Set N := (· * (⟨u₀, hu₀⟩ : N)) ⁻¹' interior V
    have mA : MeasurableSet A := (isOpen_interior.preimage (continuous_mul_const _)).measurableSet
    have e : l A = w := measure_preimage_mul_right l _ _
    rw [← e, ← lintegral_indicator_one mA]
    refine lintegral_mono fun u => ?_
    by_cases hu : u ∈ A
    · have hw : u.1 * u₀ ∈ W := (interior_subset (show u * ⟨u₀, hu₀⟩ ∈ interior V from hu) : _ ∈ V)
      have : f (u.1 * (u₀ * ρ)) = 1 := indicator_of_mem (show _ ∈ W * C ∩ sat N C from
        ⟨by rw [← mul_assoc]; exact Set.mul_mem_mul hw hρ, sat_mul u.2 ⟨u₀, hu₀, ρ, hρ, rfl⟩⟩) _
      rw [this, indicator_of_mem hu]; rfl
    · rw [indicator_of_notMem hu]; exact zero_le
  have top : ∫⁻ g, f g ∂μ < ∞ := by
    rw [hf, lintegral_indicator_one (mW.inter mS)]
    exact (measure_mono inter_subset_left).trans_lt cWC.measure_lt_top
  have : w * ν (sat N C) ≤ ∫⁻ g, f g ∂μ := by
    rw [k, ← setLIntegral_const]
    exact (setLIntegral_mono' mS lo).trans (setLIntegral_le_lintegral _ _)
  by_contra e
  rw [not_lt, top_le_iff] at e
  rw [e, ENNReal.mul_top w0] at this
  exact absurd (this.trans_lt top) (lt_irrefl _)
theorem sec_pos {μ : Measure H} [μ.IsHaarMeasure] {l : Measure N} {ν : Measure H} (h : Q μ l ν) {O : Set H}
    (hO : IsOpen O) (ne : O.Nonempty) : 0 < ν (sat N O) := by
  have hS := sat_open (N := N) hO
  obtain ⟨ρ, hρ⟩ := ne
  have p := hS.measure_pos μ ⟨ρ, 1, N.one_mem, ρ, hρ, (one_mul _).symm⟩
  by_contra z
  have z0 : ν (sat N O) = 0 := by simpa using z
  have k := h ((sat N O).indicator 1) (measurable_one.indicator hS.measurableSet)
  rw [lintegral_indicator_one hS.measurableSet] at k
  have e : (fun x => ∫⁻ u : N, (sat N O).indicator 1 (u.1 * x) ∂l) =ᵐ[ν] 0 := by
    filter_upwards [compl_mem_ae_iff.2 z0] with x hx
    have : ∀ u : N, (sat N O).indicator (1 : H → ℝ≥0∞) (u.1 * x) = 0 := fun u =>
      indicator_of_notMem (fun m => hx (by simpa using sat_mul (u := u.1⁻¹) (N.inv_mem u.2) m)) _
    simp only [this]; simp
  rw [lintegral_congr_ae e] at k
  simp at k
  exact p.ne' k
theorem sec_lint {μ : Measure H} {l : Measure N} {ν : Measure H} (h : Q μ l ν) {b F : H → ℝ≥0∞}
    (mb : Measurable b) (mF : Measurable F) (hb : ∀ x, ∫⁻ u : N, b (u.1 * x) ∂l = 1)
    (hi : ∀ u ∈ N, ∀ g, F (u * g) = F g) : ∫⁻ g, b g * F g ∂μ = ∫⁻ g, F g ∂ν := by
  rw [h (fun g => b g * F g) (mb.mul mF)]
  refine lintegral_congr fun x => ?_
  simp only [hi _ (Subtype.prop _)]
  rw [lintegral_mul_const _ (by fun_prop), hb, one_mul]
theorem lintegral_quotient_mul_right_eq (hN : IsClosed (N : Set H)) {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {l : Measure N}
    [l.IsHaarMeasure] [l.IsMulRightInvariant] {ν : Measure H} (h : Q μ l ν) {F : H → ℝ≥0∞}
    (mF : Measurable F) (hi : ∀ u ∈ N, ∀ g, F (u * g) = F g) (x : H) : ∫⁻ g, F (g * x) ∂ν = ∫⁻ g, F g ∂ν := by
  have := SymplecticTransfer.locallyCompactSpace_closed_subgroup hN
  obtain ⟨β, b1, b2⟩ := WhittakerFunctionals.inBruhat H N hN l inferInstance inferInstance
  have mb : Measurable fun h => (β h : ℝ≥0∞) := b1.measurable.coe_nnreal_ennreal
  calc ∫⁻ g, F (g * x) ∂ν = ∫⁻ g, (β g : ℝ≥0∞) * F (g * x) ∂μ :=
        (sec_lint h mb (by fun_prop) b2 fun u hu g => by rw [mul_assoc, hi u hu]).symm
    _ = ∫⁻ g, (β (g * x⁻¹) : ℝ≥0∞) * F g ∂μ := by
        rw [← lintegral_mul_right_eq_self (fun g => (β (g * x⁻¹) : ℝ≥0∞) * F g) x]; simp
    _ = ∫⁻ g, F g ∂ν := sec_lint h (by fun_prop) mF (fun g => by simpa [mul_assoc] using b2 (g * x⁻¹)) hi
variable (hN : IsClosed (N : Set H)) {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {l : Measure N}
    [l.IsHaarMeasure] [l.IsMulRightInvariant] {ν : Measure H} (h : Q μ l ν)
include hN h
theorem sec_int {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {F : H → E} (hc : Continuous F) (hi : ∀ u ∈ N, ∀ g, F (u * g) = F g) (x : H) (hF : Integrable F ν) :
    Integrable (fun g => F (g * x)) ν := by
  refine ⟨(hc.comp (continuous_mul_const x)).aestronglyMeasurable, ?_⟩
  have := lintegral_quotient_mul_right_eq hN h (F := fun g => ‖F g‖ₑ) hc.enorm.measurable (fun u hu g => by rw [hi u hu]) x
  rw [hasFiniteIntegral_iff_enorm, this]
  exact hF.2
theorem sec_real {f : H → ℝ} (hc : Continuous f) (hi : ∀ u ∈ N, ∀ g, f (u * g) = f g) (x : H) :
    ∫ g, f (g * x) ∂ν = ∫ g, f g ∂ν := by
  by_cases hf : Integrable f ν
  · have hf' := sec_int hN h hc hi x hf
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf,
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf',
      lintegral_quotient_mul_right_eq hN h (F := fun g => ENNReal.ofReal (f g)) (by fun_prop) (fun u hu g => by rw [hi u hu]) x,
      lintegral_quotient_mul_right_eq hN h (F := fun g => ENNReal.ofReal (-f g)) (by fun_prop) (fun u hu g => by rw [hi u hu]) x]
  · have hf' : ¬ Integrable (fun g => f (g * x)) ν := fun c => hf (by
      simpa using sec_int hN h (hc.comp (continuous_mul_const x))
        (fun u hu g => by simp only [Function.comp_apply]; rw [mul_assoc]; exact hi u hu _) x⁻¹ c)
    rw [integral_undef hf, integral_undef hf']
theorem sec_cplx {F : H → ℂ} (hc : Continuous F) (hi : ∀ u ∈ N, ∀ g, F (u * g) = F g) (x : H) :
    (Integrable F ν → Integrable (fun g => F (g * x)) ν) ∧ ∫ g, F (g * x) ∂ν = ∫ g, F g ∂ν := by
  refine ⟨sec_int hN h hc hi x, ?_⟩
  by_cases hf : Integrable F ν
  · have hf' := sec_int hN h hc hi x hf
    apply Complex.ext
    · have a := Complex.reCLM.integral_comp_comm hf
      have b := Complex.reCLM.integral_comp_comm hf'
      simp only [Complex.reCLM_apply] at a b
      rw [← a, ← b]
      exact sec_real hN h (Complex.continuous_re.comp hc) (fun u hu g => by simp [hi u hu]) x
    · have a := Complex.imCLM.integral_comp_comm hf
      have b := Complex.imCLM.integral_comp_comm hf'
      simp only [Complex.imCLM_apply] at a b
      rw [← a, ← b]
      exact sec_real hN h (Complex.continuous_im.comp hc) (fun u hu g => by simp [hi u hu]) x
  · have hf' : ¬ Integrable (fun g => F (g * x)) ν := fun c => hf (by
      simpa using sec_int hN h (hc.comp (continuous_mul_const x))
        (fun u hu g => by simp only [Function.comp_apply]; rw [mul_assoc]; exact hi u hu _) x⁻¹ c)
    rw [integral_undef hf, integral_undef hf']
omit hN h
theorem sec_gen {mN : MeasurableSpace N} [BorelSpace N] (hN : IsClosed (N : Set H)) (μ : Measure H) [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] (l : Measure N) [l.IsHaarMeasure] [l.IsMulRightInvariant] (ν : Measure H)
    (h : ∀ f : H → ℝ≥0∞, Measurable f → ∫⁻ g, f g ∂μ = ∫⁻ x, ∫⁻ u, f (u.1 * x) ∂l ∂ν) :
    (∀ C, IsCompact C → ν (sat N C) < ∞) ∧ (∀ O, IsOpen O → O.Nonempty → 0 < ν (sat N O)) ∧
    ∀ F : H → ℂ, (∀ u ∈ N, ∀ g, F (u * g) = F g) → Continuous F → ∀ x,
      (Integrable F ν → Integrable (fun g => F (g * x)) ν) ∧ ∫ g, F (g * x) ∂ν = ∫ g, F g ∂ν := by
  obtain rfl : mN = Subtype.instMeasurableSpace :=
    (BorelSpace.measurable_eq (α := N)).trans (Subtype.borelSpace (N : Set H)).measurable_eq.symm
  exact ⟨fun C hC => sec_fin hN h hC, fun O hO ne => sec_pos h hO ne, fun F hi hc x => sec_cplx hN h hc hi x⟩
theorem sec_gen_ex {mN : MeasurableSpace N} [BorelSpace N] (hN : IsClosed (N : Set H)) (μ : Measure H) [μ.IsHaarMeasure]
    (l : Measure N) [l.IsHaarMeasure] [l.IsMulRightInvariant] : ∃ ν : Measure H, SFinite ν ∧
    ∀ f : H → ℝ≥0∞, Measurable f → ∫⁻ g, f g ∂μ = ∫⁻ x, ∫⁻ u, f (u.1 * x) ∂l ∂ν := by
  obtain rfl : mN = Subtype.instMeasurableSpace :=
    (BorelSpace.measurable_eq (α := N)).trans (Subtype.borelSpace (N : Set H)).measurable_eq.symm
  exact sec_ex hN μ l
end RankinSelbergTheory.L1
end
end
section
open MeasureTheory Set
open scoped ENNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.Eu
variable {H S : Type} [Group H] [MeasurableSpace H] [MeasurableMul₂ H] [MeasurableSpace S] {Γ U : Subgroup H}
  {D : Set H}
def cnt (Γ : Subgroup H) (D : Set H) (x : H) : ℝ≥0∞ := ∑' γ : Γ, D.indicator 1 (γ.1 * x)
theorem cnt_meas [Countable Γ] (hD : MeasurableSet D) : Measurable (cnt Γ D) :=
  Measurable.ennreal_tsum (f := fun (γ : Γ) (x : H) => D.indicator (1 : H → ℝ≥0∞) (γ.1 * x))
    fun γ => (measurable_one.indicator hD).comp (measurable_const_mul _)
theorem cnt_eq_one {x : H} (h1 : ∃ γ : Γ, γ.1 * x ∈ D)
    (h2 : ∀ γ γ' : Γ, γ.1 * x ∈ D → γ'.1 * x ∈ D → γ = γ') : cnt Γ D x = 1 := by
  obtain ⟨γ, hγ⟩ := h1
  rw [cnt, tsum_eq_single γ fun γ' hne => indicator_of_notMem (fun h => hne (h2 _ _ h hγ)) _]
  simp [indicator_of_mem hγ]
theorem cnt_ae [Countable Γ] {μ : Measure H} (hD : IsFundamentalDomain Γ D μ) : ∀ᵐ x ∂μ, cnt Γ D x = 1 := by
  have hdis : ∀ᵐ x ∂μ, ∀ γ γ' : Γ, γ.1 * x ∈ D → γ'.1 * x ∈ D → γ = γ' := by
    rw [ae_all_iff]; intro γ; rw [ae_all_iff]; intro γ'
    by_cases e : γ = γ'
    · exact .of_forall fun _ _ _ => e
    · have h0 : μ ((γ⁻¹ • D) ∩ (γ'⁻¹ • D)) = 0 := hD.aedisjoint (fun h => e (inv_injective h))
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx a b
      exact absurd ⟨mem_smul_set_iff_inv_smul_mem.2 (by simpa [Subgroup.smul_def] using a),
        mem_smul_set_iff_inv_smul_mem.2 (by simpa [Subgroup.smul_def] using b)⟩ hx
  filter_upwards [hD.ae_covers, hdis] with x h1 h2
  exact cnt_eq_one (by simpa [Subgroup.smul_def] using h1) h2
theorem unfold [Countable Γ] (hΓ : Γ ≤ U) (μ : Measure H) (ρ : Measure U) [SFinite ρ]
    [MeasurableConstSMul (Γ.subgroupOf U) U] [SMulInvariantMeasure (Γ.subgroupOf U) U ρ] (l : Measure S)
    (s : S → H) (hs : Measurable s)
    (hsec : ∀ Φ : H → ℝ≥0∞, Measurable Φ → ∫⁻ g, Φ g ∂μ = ∫⁻ z, ∫⁻ u, Φ (u.1 * s z) ∂ρ ∂l)
    (hDm : MeasurableSet D) (hD : IsFundamentalDomain Γ D μ)
    {E : Set U} (hE : IsFundamentalDomain (Γ.subgroupOf U) E ρ)
    {F : H → ℝ≥0∞} (hF : Measurable F) (hFi : ∀ u ∈ U, ∀ g, F (u * g) = F g) :
    ∫⁻ g in D, F g ∂μ = ρ E * ∫⁻ z, F (s z) ∂l := by
  have mj : ∀ z, Measurable fun u : U => u.1 * s z := fun z => measurable_subtype_coe.mul_const _
  have key : ∀ᵐ z ∂l, ∀ᵐ u ∂ρ, cnt Γ D (u.1 * s z) = 1 := by
    set B := {x | cnt Γ D x ≠ 1} with hB
    have mB : MeasurableSet B := (cnt_meas hDm) (measurableSet_singleton 1).compl
    have h0 : μ B = 0 := measure_eq_zero_iff_ae_notMem.2 (by
      filter_upwards [cnt_ae hD] with x hx; simp [hB, hx])
    have := hsec (B.indicator 1) (measurable_one.indicator mB)
    rw [lintegral_indicator_one mB, h0] at this
    have m2 : Measurable fun z => ∫⁻ u, B.indicator 1 (u.1 * s z) ∂ρ :=
      Measurable.lintegral_prod_right' (f := fun p : S × U => B.indicator 1 (p.2.1 * s p.1))
        ((measurable_one.indicator mB).comp ((measurable_subtype_coe.comp measurable_snd).mul (hs.comp measurable_fst)))
    filter_upwards [(lintegral_eq_zero_iff m2).1 this.symm] with z hz
    have := (lintegral_eq_zero_iff ((measurable_one.indicator mB).comp (mj z))).1 hz
    filter_upwards [this] with u hu
    by_contra h
    have : B.indicator (1 : H → ℝ≥0∞) (u.1 * s z) = 1 := indicator_of_mem h _
    simp [this] at hu
  rw [← lintegral_indicator hDm, hsec _ (hF.indicator hDm), ← lintegral_const_mul (ρ E) (f := fun z => F (s z)) (hF.comp hs)]
  refine lintegral_congr_ae ?_
  filter_upwards [key] with z hz
  have e1 : ∀ u : U, D.indicator F (u.1 * s z) = F (s z) * D.indicator 1 (u.1 * s z) := fun u => by
    by_cases h : u.1 * s z ∈ D <;> simp [h, hFi u.1 u.2]
  simp_rw [e1]
  rw [lintegral_const_mul (F (s z)) (f := fun u : U => D.indicator 1 (u.1 * s z)) ((measurable_one.indicator hDm).comp (mj z)), mul_comm]
  congr 1
  rw [hE.lintegral_eq_tsum'', ← lintegral_tsum (f := fun (g : Γ.subgroupOf U) (x : U) =>
    D.indicator (1 : H → ℝ≥0∞) ((g • x).1 * s z)) fun g =>
    ((measurable_one.indicator hDm).comp ((mj z).comp (measurable_const_smul g))).aemeasurable]
  have : (fun x : U => ∑' g : Γ.subgroupOf U, D.indicator (1 : H → ℝ≥0∞) ((g • x).1 * s z)) =ᵐ[ρ.restrict E]
      fun _ => 1 := by
    filter_upwards [ae_restrict_of_ae hz] with x hx
    refine Eq.trans ?_ hx
    rw [cnt, ← (Subgroup.subgroupOfEquivOfLe hΓ).toEquiv.tsum_eq]
    refine tsum_congr fun g => ?_
    simp [Subgroup.smul_def, mul_assoc]
  rw [lintegral_congr_ae this]
  simp
end RankinSelbergTheory.Eu
end
end
section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.L1
variable {P X : Type} {Y : P → Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [∀ v, AddCommGroup (Y v)] [∀ v, TopologicalSpace (Y v)] [∀ v, IsTopologicalAddGroup (Y v)]
  [∀ v, LocallyCompactSpace (Y v)] [∀ v, SecondCountableTopology (Y v)] [∀ v, MeasurableSpace (Y v)]
  [∀ v, BorelSpace (Y v)]
structure IsRestrictedProduct (e : ∀ v, X →+ Y v) (B : ∀ v, AddSubgroup (Y v)) : Prop where
  ce : ∀ v, Continuous (e v)
  Bo : ∀ v, IsOpen (B v : Set (Y v))
  Bc : ∀ v, IsCompact (B v : Set (Y v))
  Ao : ∀ S : Finset P, IsOpen {x | ∀ v ∉ S, e v x ∈ B v}
  fin : ∀ x, ∀ᶠ v in cofinite, e v x ∈ B v
  ex : ∀ (S : Finset P) (y : ∀ v : S, Y v), ∃ x, (∀ v : S, e v.1 x = y v) ∧ ∀ v ∉ S, e v x ∈ B v
variable {e : ∀ v, X →+ Y v} {B : ∀ v, AddSubgroup (Y v)}
theorem IsRestrictedProduct.push (h : IsRestrictedProduct e B) (μ : Measure X) [μ.IsAddHaarMeasure] (hμ : μ {x | ∀ v, e v x ∈ B v} = 1)
    (ν : ∀ v, Measure (Y v)) [∀ v, (ν v).IsAddHaarMeasure] (hν : ∀ v, ν v (B v) = 1) (S : Finset P) :
    (μ.restrict {x | ∀ v ∉ S, e v x ∈ B v}).map (fun x (v : S) => e v.1 x) = Measure.pi fun v : S => ν v.1 := by
  set AS : Set X := {x | ∀ v ∉ S, e v x ∈ B v} with hAS
  have mA : MeasurableSet AS := (h.Ao S).measurableSet
  set p : X → ∀ v : S, Y v.1 := fun x v => e v.1 x with hp
  have cp : Continuous p := continuous_pi fun v => h.ce v.1
  have mp := cp.measurable
  set ρ := (μ.restrict AS).map p with hρ
  have ap : ∀ E, MeasurableSet E → ρ E = μ (p ⁻¹' E ∩ AS) := fun E hE => by
    rw [hρ, Measure.map_apply mp hE, Measure.restrict_apply (mp hE)]
  have : ρ.IsAddLeftInvariant := ⟨fun y => Measure.ext fun E hE => by
    obtain ⟨a, a1, a2⟩ := h.ex S y
    rw [Measure.map_apply (measurable_const_add y) hE, ap _ (measurable_const_add y hE), ap _ hE,
      ← measure_preimage_add μ a (p ⁻¹' E ∩ AS)]
    congr 1
    ext x
    have e1 : p (a + x) = y + p x := funext fun v => by simp [hp, a1]
    have e2 : a + x ∈ AS ↔ x ∈ AS := forall₂_congr fun v hv => by
      rw [map_add, (B v).add_mem_cancel_left (a2 v hv)]
    simp only [mem_inter_iff, mem_preimage, e1, e2]⟩
  set 𝔹 : Set (∀ v : S, Y v.1) := Set.pi univ fun v => (B v.1 : Set (Y v.1)) with hB
  have Bo : IsOpen 𝔹 := isOpen_set_pi finite_univ fun v _ => h.Bo v.1
  have Bc : IsCompact 𝔹 := isCompact_univ_pi fun v => h.Bc v.1
  have B0 : (0 : ∀ v : S, Y v.1) ∈ 𝔹 := fun v _ => (B v.1).zero_mem
  have r1 : ρ 𝔹 = 1 := by
    rw [ap _ Bo.measurableSet, ← hμ]
    congr 1
    ext x
    constructor
    · rintro ⟨a, b⟩ v
      by_cases hv : v ∈ S
      · exact a ⟨v, hv⟩ (mem_univ _)
      · exact b v hv
    · exact fun a => ⟨fun v _ => a v.1, fun v _ => a v⟩
  have p1 : (Measure.pi fun v : S => ν v.1) 𝔹 = 1 := by
    rw [hB, Measure.pi_pi]
    simp [hν]
  have : ρ.IsAddHaarMeasure := Measure.isAddHaarMeasure_of_isCompact_nonempty_interior ρ 𝔹 Bc
    (by rw [Bo.interior_eq]; exact ⟨0, B0⟩) (by simp [r1]) (by simp [r1])
  exact SymplecticTransfer.addHaar_unique ρ _ (B := 𝔹) (r1.trans p1.symm) (by simp [p1]) (by simp [p1])
theorem IsRestrictedProduct.int (h : IsRestrictedProduct e B) (μ : Measure X) [μ.IsAddHaarMeasure] (hμ : μ {x | ∀ v, e v x ∈ B v} = 1)
    (ν : ∀ v, Measure (Y v)) [∀ v, (ν v).IsAddHaarMeasure] (hν : ∀ v, ν v (B v) = 1) (S : Finset P)
    (G : ∀ v, Y v → ℂ) (hG : ∀ v, Continuous (G v)) (hS : ∀ v ∉ S, ∀ y, G v y = if y ∈ B v then 1 else 0) :
    ∫ x, ∏ᶠ v, G v (e v x) ∂μ = ∏ᶠ v, ∫ y, G v y ∂ν v := by
  set AS : Set X := {x | ∀ v ∉ S, e v x ∈ B v} with hAS
  have mA : MeasurableSet AS := (h.Ao S).measurableSet
  have cp : Continuous fun x (v : S) => e v.1 x := continuous_pi fun v => h.ce v.1
  have hin : ∀ x ∈ AS, ∏ᶠ v, G v (e v x) = ∏ v : S, G v.1 (e v.1 x) := fun x hx => by
    rw [finprod_eq_prod_of_mulSupport_subset (s := S) _ (fun v hv => by
      by_contra c
      exact hv (by show G v (e v x) = 1; rw [hS v c, if_pos (hx v c)])), Finset.prod_coe_sort S fun v => G v (e v x)]
  have hout : ∀ x, x ∉ AS → ∏ᶠ v, G v (e v x) = 0 := fun x hx => by
    obtain ⟨v, vS, hv⟩ : ∃ v ∉ S, e v x ∉ B v := by simpa [hAS] using hx
    have fin : {v | e v x ∉ B v}.Finite := h.fin x
    rw [finprod_eq_prod_of_mulSupport_subset (s := S ∪ fin.toFinset) _ (fun w hw => by
      by_contra c
      simp only [Finset.coe_union, Finite.coe_toFinset, mem_union, Finset.mem_coe, mem_ofPred_eq, not_or,
        not_not] at c
      exact hw (by show G w (e w x) = 1; rw [hS w c.1, if_pos c.2]))]
    exact Finset.prod_eq_zero (i := v) (by simp [hv]) (by rw [hS v vS, if_neg hv])
  have e1 : ∏ᶠ v, ∫ y, G v y ∂ν v = ∏ v : S, ∫ y, G v.1 y ∂ν v.1 := by
    rw [finprod_eq_prod_of_mulSupport_subset (s := S) _ (fun v hv => by
      by_contra c
      refine hv ?_
      show ∫ y, G v y ∂ν v = 1
      have : G v = (B v : Set (Y v)).indicator fun _ => 1 := funext fun y => by
        rw [hS v c]; simp [indicator]
      rw [this, integral_indicator_const _ (h.Bo v).measurableSet]
      simp [Measure.real, hν]), Finset.prod_coe_sort S fun v => ∫ y, G v y ∂ν v]
  rw [e1, ← setIntegral_eq_integral_of_forall_compl_eq_zero hout, setIntegral_congr_fun mA hin,
    ← integral_fintype_prod_eq_prod (fun v : S => G v.1), ← h.push μ hμ ν hν S,
    integral_map cp.measurable.aemeasurable
      (continuous_finsetProd _ fun v _ => (hG v.1).comp (continuous_apply v)).aestronglyMeasurable]
end RankinSelbergTheory.L1
end
end
section
open MeasureTheory Set
open scoped ENNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.MirabolicNormOneGroup
section bochner_integral_eq_of_lintegral_invariant_eq
variable {X Y : Type} [Group X] [MeasurableSpace X] [MeasurableSpace Y] {Γ : Subgroup X} {m1 : Measure X}
  {m2 : Measure Y} {T : Y → X}
theorem bochner_integral_eq_integral_comp_of_invariant (h : ∀ f : X → ℝ≥0∞, Measurable f → (∀ γ ∈ Γ, ∀ x, f (γ * x) = f x) → ∫⁻ x, f x ∂m1 = ∫⁻ y, f (T y) ∂m2)
    {F : X → ℝ} (hF : Measurable F) (hi : ∀ γ ∈ Γ, ∀ x, F (γ * x) = F x) (hI : Integrable F m1)
    (hI' : Integrable (fun y => F (T y)) m2) : ∫ x, F x ∂m1 = ∫ y, F (T y) ∂m2 := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hI, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hI',
    h (fun x => ENNReal.ofReal (F x)) hF.ennreal_ofReal (fun γ a x => by simp only [hi γ a]),
    h (fun x => ENNReal.ofReal (- F x)) hF.neg.ennreal_ofReal (fun γ a x => by simp only [hi γ a])]
theorem bochner_integral_eq_of_lintegral_invariant_eq (hT : Measurable T)
    (h : ∀ f : X → ℝ≥0∞, Measurable f → (∀ γ ∈ Γ, ∀ x, f (γ * x) = f x) → ∫⁻ x, f x ∂m1 = ∫⁻ y, f (T y) ∂m2)
    {F : X → ℂ} (hF : Measurable F) (hi : ∀ γ ∈ Γ, ∀ x, F (γ * x) = F x) (hI : Integrable F m1) :
    Integrable (fun y => F (T y)) m2 ∧ ∫ x, F x ∂m1 = ∫ y, F (T y) ∂m2 := by
  have i2 : Integrable (fun y => F (T y)) m2 := ⟨(hF.comp hT).aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_enorm, ← h (fun x => ‖F x‖ₑ) hF.enorm (fun γ a x => by simp only [hi γ a])]
    exact hI.2⟩
  refine ⟨i2, ?_⟩
  apply Complex.ext
  · have a := Complex.reCLM.integral_comp_comm hI
    have b := Complex.reCLM.integral_comp_comm i2
    simp only [Complex.reCLM_apply] at a b
    rw [← a, ← b]
    exact bochner_integral_eq_integral_comp_of_invariant h (Complex.measurable_re.comp hF) (fun γ a x => by simp only [hi γ a]) hI.re i2.re
  · have a := Complex.imCLM.integral_comp_comm hI
    have b := Complex.imCLM.integral_comp_comm i2
    simp only [Complex.imCLM_apply] at a b
    rw [← a, ← b]
    exact bochner_integral_eq_integral_comp_of_invariant h (Complex.measurable_im.comp hF) (fun γ a x => by simp only [hi γ a]) hI.im i2.im
end bochner_integral_eq_of_lintegral_invariant_eq
section unf
variable {H S : Type} [Group H] [MeasurableSpace H] [MeasurableMul₂ H] [MeasurableSpace S] {Γ : Subgroup H} [Countable Γ]
  {μ ν : Measure H} {ρ ρE : Measure S} {θ : S → H} {D : Set H}
theorem fd_meas [μ.IsMulLeftInvariant] (hD : IsFundamentalDomain Γ D μ) :
    ∃ D₀ ⊆ D, MeasurableSet D₀ ∧ D₀ =ᵐ[μ] D ∧ IsFundamentalDomain Γ D₀ μ := by
  obtain ⟨D₀, s, m, e⟩ := hD.nullMeasurableSet.exists_measurable_subset_ae_eq
  refine ⟨D₀, s, m, e, m.nullMeasurableSet, ?_, fun a b hab => (hD.aedisjoint hab).mono
    (smul_set_mono s) (smul_set_mono s)⟩
  have z : μ (D \ D₀) = 0 := (ae_eq_set.1 e).2
  have : ∀ γ : Γ, ∀ᵐ x ∂μ, γ • x ∉ D \ D₀ := fun γ => by
    have z' : μ ((fun x => γ.1 * x) ⁻¹' (D \ D₀)) = 0 := by rw [measure_preimage_mul]; exact z
    exact measure_eq_zero_iff_ae_notMem.1 z'
  filter_upwards [hD.ae_covers, ae_all_iff.2 this] with x ⟨γ, h⟩ h2
  exact ⟨γ, by_contra fun c => h2 γ ⟨h, c⟩⟩
theorem lintegral_fundamentalDomain_unfold_quotient [μ.IsMulLeftInvariant] [SFinite ρ] [SFinite ρE] (hθ : Measurable θ) (hρ : ρE ≪ ρ)
    (hsec : ∀ Φ : H → ℝ≥0∞, Measurable Φ → ∫⁻ g, Φ g ∂μ = ∫⁻ x, ∫⁻ p, Φ (θ p * x) ∂ρ ∂ν)
    (hfd : ∀ φ : H → ℝ≥0∞, Measurable φ → ∫⁻ p, φ (θ p) ∂ρ = ∫⁻ p, ∑' γ : Γ, φ (γ.1 * θ p) ∂ρE)
    (hD : IsFundamentalDomain Γ D μ) {F : H → ℝ≥0∞} (hF : Measurable F) (hFi : ∀ γ ∈ Γ, ∀ g, F (γ * g) = F g) :
    ∫⁻ g in D, F g ∂μ = ∫⁻ x, ∫⁻ p, F (θ p * x) ∂ρE ∂ν := by
  obtain ⟨D₀, -, m0, e0, h0⟩ := fd_meas hD
  have key : ∀ᵐ x ∂ν, ∀ᵐ p ∂ρE, Eu.cnt Γ D₀ (θ p * x) = 1 := by
    set B := {x | Eu.cnt Γ D₀ x ≠ 1} with hB
    have mB : MeasurableSet B := (Eu.cnt_meas m0) (measurableSet_singleton 1).compl
    have z : μ B = 0 := measure_eq_zero_iff_ae_notMem.2 (by
      filter_upwards [Eu.cnt_ae h0] with x hx; simp [hB, hx])
    have := hsec (B.indicator 1) (measurable_one.indicator mB)
    rw [lintegral_indicator_one mB, z] at this
    have m2 : Measurable fun x => ∫⁻ p, B.indicator 1 (θ p * x) ∂ρ :=
      Measurable.lintegral_prod_right' (f := fun q : H × S => B.indicator 1 (θ q.2 * q.1))
        ((measurable_one.indicator mB).comp ((hθ.comp measurable_snd).mul measurable_fst))
    filter_upwards [(lintegral_eq_zero_iff m2).1 this.symm] with x hx
    have := (lintegral_eq_zero_iff ((measurable_one.indicator mB).comp (hθ.mul_const x))).1 hx
    filter_upwards [hρ.ae_le this] with p hp
    by_contra h
    have : B.indicator (1 : H → ℝ≥0∞) (θ p * x) = 1 := indicator_of_mem h _
    simp [Function.comp, this] at hp
  calc ∫⁻ g in D, F g ∂μ = ∫⁻ g in D₀, F g ∂μ := setLIntegral_congr e0.symm
    _ = ∫⁻ g, D₀.indicator F g ∂μ := (lintegral_indicator m0 _).symm
    _ = ∫⁻ x, ∫⁻ p, D₀.indicator F (θ p * x) ∂ρ ∂ν := hsec _ (hF.indicator m0)
    _ = ∫⁻ x, ∫⁻ p, ∑' γ : Γ, D₀.indicator F (γ.1 * (θ p * x)) ∂ρE ∂ν := by
      refine lintegral_congr fun x => ?_
      simpa only [mul_assoc] using hfd (fun y => D₀.indicator F (y * x)) ((hF.indicator m0).comp (measurable_mul_const x))
    _ = ∫⁻ x, ∫⁻ p, F (θ p * x) ∂ρE ∂ν := by
      refine lintegral_congr_ae ?_
      filter_upwards [key] with x hx
      refine lintegral_congr_ae ?_
      filter_upwards [hx] with p hp
      have e : ∀ γ : Γ, D₀.indicator F (γ.1 * (θ p * x)) = F (θ p * x) * D₀.indicator 1 (γ.1 * (θ p * x)) := fun γ => by
        by_cases h : γ.1 * (θ p * x) ∈ D₀ <;> simp [h, hFi γ.1 γ.2]
      simp_rw [e]
      rw [ENNReal.tsum_mul_left, show ∑' γ : Γ, D₀.indicator (1 : H → ℝ≥0∞) (γ.1 * (θ p * x)) = 1 from hp, mul_one]
end unf
end RankinSelbergTheory.MirabolicNormOneGroup
end
end
