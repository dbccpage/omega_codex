import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Statements02
section
open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift
open SymplecticTransfer
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {N K : Subgroup G} {f g : G → ℂ}
theorem quotientNorm_mono (h : ∀ x, ‖f x‖ ≤ ‖g x‖) : doubleCosetNormIntegral N K f ≤ doubleCosetNormIntegral N K g :=
  ENNReal.tsum_le_tsum fun _ => mul_le_mul_right (lintegral_mono fun _ => enorm_le_iff_norm_le.2 (h _)) _
theorem quotientNorm_congr (h : ∀ x, ‖f x‖ = ‖g x‖) : doubleCosetNormIntegral N K f = doubleCosetNormIntegral N K g :=
  le_antisymm (quotientNorm_mono fun x => (h x).le) (quotientNorm_mono fun x => (h x).ge)
@[simp] theorem quotientNorm_zero : doubleCosetNormIntegral N K (fun _ => 0) = 0 := by simp [doubleCosetNormIntegral]
@[simp] theorem quotientIntegral_zero₂ : doubleCosetIntegral N K (fun _ => 0) = 0 := by simp [doubleCosetIntegral]
theorem quotientNorm_const_mul (c : ℂ) : doubleCosetNormIntegral N K (fun x => c * f x) = ‖c‖ₑ * doubleCosetNormIntegral N K f := by
  simp only [doubleCosetNormIntegral, enorm_mul, lintegral_const_mul' _ _ enorm_ne_top, ← ENNReal.tsum_mul_left, mul_left_comm]
theorem quotientIntegral_const_mul (c : ℂ) : doubleCosetIntegral N K (fun x => c * f x) = c * doubleCosetIntegral N K f := by
  simp only [doubleCosetIntegral, integral_const_mul, ← tsum_mul_left, mul_left_comm]
theorem quotientNorm_smul (c : ℂ) : doubleCosetNormIntegral N K (c • f) = ‖c‖ₑ * doubleCosetNormIntegral N K f := quotientNorm_const_mul c
theorem quotientIntegral_smul (c : ℂ) : doubleCosetIntegral N K (c • f) = c * doubleCosetIntegral N K f := quotientIntegral_const_mul c
theorem quotientNorm_add_le (hf : Measurable f) (hg : Measurable g) :
    doubleCosetNormIntegral N K (fun x => f x + g x) ≤ doubleCosetNormIntegral N K f + doubleCosetNormIntegral N K g := by
  rw [quotientNorm_eq_lintegral (f := fun x => f x + g x) (hf.add hg), quotientNorm_eq_lintegral hf, quotientNorm_eq_lintegral hg, ← lintegral_add_left hf.enorm]
  exact lintegral_mono fun _ => enorm_add_le _ _
theorem quotientNorm_lt_top_iff_integrable (hf : Measurable f) : doubleCosetNormIntegral N K f < ⊤ ↔ Integrable f (mQ N K) :=
  ⟨integrable_quotientMeasure_of_norm_lt_top hf, fun h => (quotientNorm_eq_lintegral hf).trans_lt h.2⟩
theorem quotientNorm_sum_lt_top {ι : Type*} (s : Finset ι) {F : ι → G → ℂ} (hm : ∀ i ∈ s, Measurable (F i))
    (h : ∀ i ∈ s, doubleCosetNormIntegral N K (F i) < ⊤) : doubleCosetNormIntegral N K (fun x => ∑ i ∈ s, F i x) < ⊤ :=
  (quotientNorm_lt_top_iff_integrable (Finset.measurable_sum s hm)).2
    (integrable_finsetSum s fun i hi => integrable_quotientMeasure_of_norm_lt_top (hm i hi) (h i hi))
section
variable (hN : IsClosed (N : Set G)) (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G))
include hN ho hc
theorem conjugateVolume_pos (t : G) : 0 < doubleCosetVolume N K t := pos_iff_ne_zero.2 (doubleCosetVolume_ne_zero hN ho hc t)
theorem conjugateVolume_lt_top (t : G) : doubleCosetVolume N K t < ⊤ := (doubleCosetVolume_ne_top hN ho hc t).lt_top
theorem quotientIntegral_add_of_measurable (hf : Measurable f) (hg : Measurable g) (h : doubleCosetNormIntegral N K f < ⊤) (h' : doubleCosetNormIntegral N K g < ⊤) :
    doubleCosetIntegral N K (fun x => f x + g x) = doubleCosetIntegral N K f + doubleCosetIntegral N K g := by
  have a := integrable_quotientMeasure_of_norm_lt_top hf h; have b := integrable_quotientMeasure_of_norm_lt_top hg h'
  rw [quotientIntegral_eq_integral hN ho hc (f := fun x => f x + g x) (a.add b), quotientIntegral_eq_integral hN ho hc a, quotientIntegral_eq_integral hN ho hc b, integral_add a b]
theorem quotientIntegral_sum_of_measurable {ι : Type*} (s : Finset ι) {F : ι → G → ℂ} (hm : ∀ i ∈ s, Measurable (F i))
    (h : ∀ i ∈ s, doubleCosetNormIntegral N K (F i) < ⊤) : doubleCosetIntegral N K (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, doubleCosetIntegral N K (F i) := by
  have a := fun i hi => integrable_quotientMeasure_of_norm_lt_top (hm i hi) (h i hi)
  rw [quotientIntegral_eq_integral hN ho hc (integrable_finsetSum s a), integral_finsetSum s a]
  exact Finset.sum_congr rfl fun i hi => (quotientIntegral_eq_integral hN ho hc (a i hi)).symm
theorem enorm_quotientIntegral_le (hf : Measurable f) : ‖doubleCosetIntegral N K f‖ₑ ≤ doubleCosetNormIntegral N K f := by
  rcases eq_top_or_lt_top (doubleCosetNormIntegral N K f) with h | h
  · simp [h]
  rw [quotientIntegral_eq_integral hN ho hc (integrable_quotientMeasure_of_norm_lt_top hf h), quotientNorm_eq_lintegral hf]; exact enorm_integral_le_lintegral_enorm _
theorem norm_quotientIntegral_le_toReal (hf : Measurable f) (h : doubleCosetNormIntegral N K f < ⊤) : ‖doubleCosetIntegral N K f‖ ≤ (doubleCosetNormIntegral N K f).toReal := by
  rw [← toReal_enorm]; exact ENNReal.toReal_mono h.ne (enorm_quotientIntegral_le hN ho hc hf)
theorem norm_quotientIntegral_le_of_le_ofReal (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B) (h : doubleCosetNormIntegral N K f ≤ ENNReal.ofReal B) :
    ‖doubleCosetIntegral N K f‖ ≤ B := by
  rw [← toReal_enorm]; exact ENNReal.toReal_le_of_le_ofReal hB ((enorm_quotientIntegral_le hN ho hc hf).trans h)
end
section chart
variable {H X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [TopologicalSpace H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H] [LocallyCompactSpace H]
theorem haar_chart [Group H] [IsTopologicalGroup H] (π : Measure X) {e : X → H} (he : Measurable e)
    (h : ∀ a, π.map (fun x => a * e x) = π.map e) {B : Set H} (hc : IsCompact B) (ho : IsOpen B)
    (h1 : π (e ⁻¹' B) = 1) : normalizedHaar H B = π.map e := by
  have : (π.map e).IsMulLeftInvariant := ⟨fun a => by
    rw [map_map (measurable_const_mul a) he]; exact h a⟩
  have e1 : π.map e B = 1 := by rw [map_apply he ho.measurableSet, h1]
  have := isHaarMeasure_of_isCompact_nonempty_interior (π.map e) B hc (by
    rw [ho.interior_eq]; exact nonempty_of_measure_ne_zero (μ := π.map e) (by simp [e1])) (by simp [e1]) (by simp [e1])
  exact (eq_normalizedHaar_of_measure_eq_one _ e1).symm
theorem addHaar_chart [AddGroup H] [IsTopologicalAddGroup H] (π : Measure X) {e : X → H} (he : Measurable e)
    (h : ∀ a, π.map (fun x => a + e x) = π.map e) (ν : Measure H) [ν.IsAddHaarMeasure] {B : Set H}
    (hc : IsCompact B) (ho : IsOpen B) (h1 : π (e ⁻¹' B) = 1) (h2 : ν B = 1) : ν = π.map e := by
  have : (π.map e).IsAddLeftInvariant := ⟨fun a => by
    rw [map_map (measurable_const_add a) he]; exact h a⟩
  have e1 : π.map e B = 1 := by rw [map_apply he ho.measurableSet, h1]
  have := isAddHaarMeasure_of_isCompact_nonempty_interior (π.map e) B hc (by
    rw [ho.interior_eq]; exact nonempty_of_measure_ne_zero (μ := π.map e) (by simp [e1])) (by simp [e1]) (by simp [e1])
  exact addHaar_unique _ _ (h2.trans e1.symm) (by simp [e1]) (by simp [e1])
theorem map_of_mp {Z : Type} [MeasurableSpace Z] {π : Measure X} {e e' : X → Z} (he : Measurable e) {f : X → X}
    (hf : MeasurePreserving f π π) (h : ∀ x, e' x = e (f x)) : π.map e' = π.map e := by
  rw [show e' = e ∘ f from funext h, ← map_map he hf.measurable, hf.map_eq]
theorem map_of_skew {Z : Type} [MeasurableSpace Z] {α : Measure X} {β : Measure Y} [SFinite β] {e e' : X × Y → Z}
    (he : Measurable e) (he' : Measurable e') {f : X → X} (hf : MeasurePreserving f α α)
    (h : ∀ x, ∃ g, MeasurePreserving g β β ∧ ∀ y, e' (x, y) = e (f x, g y)) :
    (α.prod β).map e' = (α.prod β).map e := by
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  rw [lintegral_map hφ he, lintegral_map hφ he', lintegral_prod (fun p => φ (e p)) (hφ.comp he).aemeasurable,
    lintegral_prod (fun p => φ (e' p)) (hφ.comp he').aemeasurable,
    ← hf.lintegral_comp (f := fun x => ∫⁻ y, φ (e (x, y)) ∂β) (hφ.comp he).lintegral_prod_right']
  refine lintegral_congr fun x => ?_
  obtain ⟨g, hg, h⟩ := h x
  simp only [h]
  exact hg.lintegral_comp (f := fun y => φ (e (f x, y))) (hφ.comp (he.comp measurable_prodMk_left))
end chart
theorem conjugateVolume_eq_of_haar_eq_map (ho : IsOpen (K : Set G)) {X : Type} [MeasurableSpace X] {π : Measure X} {e : X → N}
    (he : Measurable e) (h : normalizedHaar N {x | x.1 ∈ K} = π.map e) (t : G) :
    doubleCosetVolume N K t = π {x | t⁻¹ * (e x).1 * t ∈ K} := by
  rw [doubleCosetVolume, h]
  exact map_apply he (ho.preimage (f := fun x : N => t⁻¹ * x.1 * t) (by fun_prop)).measurableSet
section tr
variable {G' : Type} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [T2Space G'] [LocallyCompactSpace G']
  [SecondCountableTopology G'] [MeasurableSpace G'] [BorelSpace G'] {N' K' : Subgroup G'}
theorem normalizedHaar_eq_map_hom (φ : G →* G') (hφ : Continuous φ) (hs : ∀ y ∈ N', ∃ x ∈ N, φ x = y) (h1 : ∀ x ∈ N, φ x ∈ N')
    (h2 : ∀ x ∈ N, φ x ∈ K' ↔ x ∈ K) (hN : IsClosed (N : Set G)) (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G))
    (hN' : IsClosed (N' : Set G')) (ho' : IsOpen (K' : Set G')) (hc' : IsCompact (K' : Set G')) :
    normalizedHaar N' {x | x.1 ∈ K'} = (normalizedHaar N {x | x.1 ∈ K}).map fun x => ⟨φ x.1, h1 _ x.2⟩ := by
  have := locallyCompactSpace_closed_subgroup hN; have := locallyCompactSpace_closed_subgroup hN'
  have := (normalizedHaar_isHaarMeasure_and_eq_one hN ho hc).1
  have m : Measurable fun x : N => (⟨φ x.1, h1 _ x.2⟩ : N') := Continuous.measurable (by fun_prop)
  refine haar_chart _ m (fun a => ?_) (hN'.isClosedEmbedding_subtypeVal.isCompact_preimage hc')
    (ho'.preimage continuous_subtype_val) ?_
  · obtain ⟨x, hx, e⟩ := hs a.1 a.2
    exact map_of_mp m (measurePreserving_mul_left _ ⟨x, hx⟩) fun y => Subtype.ext (by simp [e])
  · rw [← (normalizedHaar_isHaarMeasure_and_eq_one hN ho hc).2]; congr 1; ext x; exact h2 _ x.2
variable (e : G ≃ₜ* G') (h1 : ∀ x, e x ∈ N' ↔ x ∈ N) (h2 : ∀ x, e x ∈ K' ↔ x ∈ K)
  (hN : IsClosed (N : Set G)) (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G))
include h1 h2 hN ho hc
theorem tr_top : IsClosed (N' : Set G') ∧ IsOpen (K' : Set G') ∧ IsCompact (K' : Set G') :=
  ⟨e.toHomeomorph.isClosed_preimage.1 (by convert hN using 1; exact Set.ext h1),
    e.toHomeomorph.isOpen_preimage.1 (by convert ho using 1; exact Set.ext h2),
    e.toHomeomorph.isCompact_preimage.1 (by convert hc using 1; exact Set.ext h2)⟩
theorem conjugateVolume_equiv (t : G) : doubleCosetVolume N' K' (e t) = doubleCosetVolume N K t := by
  obtain ⟨a, b, c⟩ := tr_top e h1 h2 hN ho hc
  rw [conjugateVolume_eq_of_haar_eq_map b (Continuous.measurable (e.continuous.comp continuous_subtype_val |>.subtype_mk _))
    (normalizedHaar_eq_map_hom (N := N) (K := K) e.toMonoidHom e.continuous
    (fun y hy => ⟨e.symm y, (h1 _).1 (by simpa), e.apply_symm_apply _⟩) (fun x => (h1 x).2) (fun x _ => h2 x)
    hN ho hc a b c), doubleCosetVolume]
  congr 1; ext x
  refine Iff.trans ?_ (h2 (t⁻¹ * x.1 * t)); rw [map_mul, map_mul, map_inv]; rfl
theorem normalizedHaar_univ_eq_map_equiv : normalizedHaar K' univ = (normalizedHaar K univ).map fun k => ⟨e k.1, (h2 _).2 k.2⟩ := by
  obtain ⟨-, b, c⟩ := tr_top e h1 h2 hN ho hc
  have := normalizedHaar_eq_map_hom (N := K) (K := K) (N' := K') (K' := K') e.toMonoidHom e.continuous
    (fun y hy => ⟨e.symm y, (h2 _).1 (by simpa), e.apply_symm_apply _⟩) (fun x => (h2 x).2) (fun x _ => h2 x)
    hc.isClosed ho hc c.isClosed b c
  simp only [SetLike.coe_mem, ofPred_true] at this
  exact this
theorem quotientNorm_and_quotientIntegral_comp_equiv (hR : (normalizedHaar N' {x | x.1 ∈ K'}).IsMulRightInvariant) (f : G' → ℂ) (hf : Measurable f)
    (hi : ∀ x ∈ N', ∀ g, f (x * g) = f g) :
    doubleCosetNormIntegral N K (fun x => f (e x)) = doubleCosetNormIntegral N' K' f ∧ doubleCosetIntegral N K (fun x => f (e x)) = doubleCosetIntegral N' K' f := by
  obtain ⟨a, b, c⟩ := tr_top e h1 h2 hN ho hc
  have := quotientIntegral_eq_tsum_representatives a b c hR (fun d : DoubleCoset.Quotient (N : Set G) K => e d.out) (fun g => by
    simpa only [← h1, ← h2, ← e.surjective.exists (p := fun x => x ∈ N' ∧ _)] using
      (existsUnique_congr fun d => ⟨fun ⟨x, p, k, q, r⟩ => ⟨e x, (h1 _).2 p, e k, (h2 _).2 q, by
        rw [← map_mul, ← map_mul, ← r, e.apply_symm_apply]⟩, fun ⟨x, p, k, q, r⟩ =>
        ⟨e.symm x, (h1 _).1 (by simpa), e.symm k, (h2 _).1 (by simpa), by simp [r]⟩⟩).1
        (existsUnique_doubleCoset_out (N := N) (K := K) (e.symm g))) f hi
  have m : Measurable fun k : K => (⟨e k.1, (h2 _).2 k.2⟩ : K') := Continuous.measurable (by fun_prop)
  rw [this.1, this.2, normalizedHaar_univ_eq_map_equiv e h1 h2 hN ho hc]
  simp only [conjugateVolume_equiv e h1 h2 hN ho hc]
  refine ⟨tsum_congr fun d => ?_, tsum_congr fun d => ?_⟩
  · rw [lintegral_map (f := fun k : K' => ‖f (e d.out * k.1)‖ₑ) (hf.comp (measurable_const_mul_subtype_val _)).enorm m]; simp
  · rw [integral_map (f := fun k : K' => f (e d.out * k.1)) m.aemeasurable
      (hf.comp (measurable_const_mul_subtype_val _)).aestronglyMeasurable]; simp
end tr
end UnitaryLift
end
end
section
open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.UnipotentQuotientIntegral₂
open SymplecticTransfer
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {N K : Subgroup G}
theorem quotientNorm_le_tsum_cells {I : Type} (hN : IsClosed (N : Set G)) (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G))
    (hR : (normalizedHaar N {x | x.1 ∈ K}).IsMulRightInvariant) [IsProbabilityMeasure (normalizedHaar K univ)]
    (t : I → G) {F : G → ℂ} {b : I → ℝ≥0∞} (hF : ∀ x ∈ N, ∀ g, ‖F (x * g)‖ = ‖F g‖)
    (hs : ∀ g, (∃ k ∈ K, F (g * k) ≠ 0) → ∃ i, ∃ x ∈ N, ∃ k ∈ K, g = x * t i * k)
    (hb : ∀ i, ∀ k ∈ K, (doubleCosetVolume N K (t i))⁻¹ * ‖F (t i * k)‖ₑ ≤ b i) : doubleCosetNormIntegral N K F ≤ ∑' i, b i := by
  classical
  let Q := DoubleCoset.Quotient (N : Set G) K
  let S : Set Q := {d | ∃ k ∈ K, F (d.out * k) ≠ 0}
  let T : Q → ℝ≥0∞ := fun d => (doubleCosetVolume N K d.out)⁻¹ * ∫⁻ k : K, ‖F (d.out * k.1)‖ₑ ∂normalizedHaar K univ
  have h0 : Function.support T ⊆ S := fun d hd => by
    by_contra hS
    refine hd ?_
    have : ∀ k : K, ‖F (d.out * k.1)‖ₑ = 0 := fun k => by
      have : F (d.out * k.1) = 0 := by
        by_contra hne
        exact hS ⟨k.1, k.2, hne⟩
      simp [this]
    simp [T, this]
  choose ix x hx κ hκ e using fun d : S => hs d.1.out d.2
  have hT : ∀ d : S, T d ≤ b (ix d) := fun d => by
    have e1 := e d
    have hv : doubleCosetVolume N K (d.1.out) = doubleCosetVolume N K (t (ix d)) := by
      rw [e1]; exact doubleCosetVolume_mul_mul hN ho hc hR (hx d) (hκ d) _
    simp only [T]
    rw [hv, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (doubleCosetVolume_ne_zero hN ho hc _))]
    refine (lintegral_mono (g := fun _ => b (ix d)) fun k => ?_).trans (by simp)
    have e2 : ‖F (d.1.out * k.1)‖ₑ = ‖F (t (ix d) * (κ d * k.1))‖ₑ := by
      rw [← enorm_norm, ← enorm_norm (F (t _ * _))]
      congr 1
      conv_lhs => rw [e1]
      rw [show x d * t (ix d) * κ d * k.1 = x d * (t (ix d) * (κ d * k.1)) by group]
      exact hF _ (hx d) _
    dsimp only
    rw [e2]
    exact hb _ _ (K.mul_mem (hκ d) k.2)
  have hinj : Function.Injective ix := fun a b hab => by
    have ea := e a
    have eb := e b
    refine Subtype.ext (doubleCoset_eq_of_out_eq_mul (x := x a * (x b)⁻¹) (k := (κ b)⁻¹ * κ a)
      (N.mul_mem (hx a) (N.inv_mem (hx b))) (K.mul_mem (K.inv_mem (hκ b)) (hκ a)) ?_)
    rw [ea]
    conv_rhs => rw [eb]
    rw [hab]; group
  calc doubleCosetNormIntegral N K F = ∑' d, T d := rfl
    _ = ∑' d : S, T d := (tsum_subtype_eq_of_support_subset h0).symm
    _ ≤ ∑' d : S, b (ix d) := ENNReal.tsum_le_tsum hT
    _ ≤ ∑' i, b i := ENNReal.tsum_comp_le_tsum_of_injective hinj b
end UnitaryLift.UnipotentQuotientIntegral₂
end
end
section
open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Xa
open SymplecticTransfer
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
theorem measure_mul_lintegral_haar_eq_setLIntegral (μ : Measure G) [μ.IsHaarMeasure] {J : Subgroup G} (ho : IsOpen (J : Set G))
    (hc : IsCompact (J : Set G)) (φ : G → ℝ≥0∞) :
    μ J * ∫⁻ j : J, φ j.1 ∂normalizedHaar J univ = ∫⁻ g in (J : Set G), φ g ∂μ := by
  have : CompactSpace J := isCompact_iff_compactSpace.1 hc
  have em : MeasurableEmbedding (Subtype.val : J → G) := MeasurableEmbedding.subtype_coe ho.measurableSet
  have h0 : μ J ≠ 0 := (ho.measure_pos μ ⟨1, J.one_mem⟩).ne'
  have h1 : μ J ≠ ⊤ := hc.measure_lt_top.ne
  have hu : μ.comap (Subtype.val : J → G) univ = μ J := by
    rw [em.comap_apply, image_univ, Subtype.range_coe]
  have inv : (μ.comap (Subtype.val : J → G)).IsMulLeftInvariant := ⟨fun a => Measure.ext fun s hs => by
    rw [map_apply (measurable_const_mul a) hs, em.comap_apply, em.comap_apply,
      ← measure_preimage_mul μ a.1 (Subtype.val '' s)]
    congr 1; ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨a * y, hy, rfl⟩
    · rintro ⟨y, hy, e⟩
      refine ⟨a⁻¹ * y, by simpa using hy, ?_⟩
      change a.1⁻¹ * y.1 = x
      rw [e]; group⟩
  have hh : (μ.comap (Subtype.val : J → G)).IsHaarMeasure :=
    isHaarMeasure_of_isCompact_nonempty_interior _ univ isCompact_univ (by simp) (by rw [hu]; exact h0)
      (by rw [hu]; exact h1)
  have hs : ((μ J)⁻¹ • μ.comap (Subtype.val : J → G)).IsHaarMeasure :=
    IsHaarMeasure.smul _ (by simpa using h1) (by simpa using h0)
  have e := eq_normalizedHaar_of_measure_eq_one ((μ J)⁻¹ • μ.comap (Subtype.val : J → G)) (B := univ) (by
    rw [Measure.smul_apply, hu, smul_eq_mul, ENNReal.inv_mul_cancel h0 h1])
  rw [← e, lintegral_smul_measure, smul_eq_mul, ENNReal.mul_inv_cancel_left h0 h1]
  exact lintegral_subtype_comap ho.measurableSet φ
theorem int_of_lint {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {A : Measure X} {B : Measure Y} {a b : ℝ≥0∞}
    {F : X → ℂ} {F' : Y → ℂ} (hF : Measurable F) (hF' : Measurable F')
    (h : ∀ t : ℂ → ℝ≥0∞, Measurable t → t 0 = 0 → a * ∫⁻ x, t (F x) ∂A = b * ∫⁻ y, t (F' y) ∂B) :
    a.toReal • ∫ x, F x ∂A = b.toReal • ∫ y, F' y ∂B := by
  have e : a • (A.map F).restrict {0}ᶜ = b • (B.map F').restrict {0}ᶜ := Measure.ext fun s hs => by
    have m0 : MeasurableSet ({0}ᶜ : Set ℂ) := (measurableSet_singleton _).compl
    have := h ((s ∩ {0}ᶜ).indicator 1) (measurable_one.indicator (hs.inter m0)) (by simp)
    simp only [Measure.smul_apply, smul_eq_mul, restrict_apply hs, map_apply hF (hs.inter m0),
      map_apply hF' (hs.inter m0)]
    rw [← lintegral_indicator_one (hF (hs.inter m0)), ← lintegral_indicator_one (hF' (hs.inter m0))]
    exact this
  have k : ∀ {Z : Type} [MeasurableSpace Z] (C : Measure Z) (f : Z → ℂ), Measurable f →
      ∫ z, f z ∂C = ∫ w, w ∂(C.map f).restrict {0}ᶜ := fun C f hf => by
    rw [← integral_map (φ := f) (f := fun w => w) hf.aemeasurable aestronglyMeasurable_id]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (by simp)).symm
  rw [k A F hF, k B F' hF', ← integral_smul_measure, ← integral_smul_measure, e]
end UnitaryLift.Xa
end
end
section
open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Xa
open SymplecticTransfer
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {ι : H →* G} {J N K : Subgroup G} {N₁ K₁ : Subgroup H}
def translateIndicatorMass (ι : H →* G) (J : Subgroup G) (m : Measure H) (g : G) : ℝ≥0∞ :=
  ∫⁻ h, (J : Set G).indicator 1 ((ι h)⁻¹ * g) ∂m
section
variable (hι : Continuous ι) (hJo : IsOpen (J : Set G))
include hι hJo
theorem measurable_indicator_inv_mul : Measurable fun p : G × H => (J : Set G).indicator (1 : G → ℝ≥0∞) ((ι p.2)⁻¹ * p.1) :=
  (measurable_one.indicator hJo.measurableSet).comp (Continuous.measurable (by fun_prop))
theorem measurable_tJ (m : Measure H) [SFinite m] : Measurable (translateIndicatorMass ι J m) := (measurable_indicator_inv_mul hι hJo).lintegral_prod_right'
theorem stA (μ : Measure G) [μ.IsHaarMeasure] [SFinite μ] (hJc : IsCompact (J : Set G)) (m : Measure H) [SFinite m]
    {φ : G → ℝ≥0∞} (hφ : Measurable φ) :
    μ J * ∫⁻ h, ∫⁻ j : J, φ (ι h * j.1) ∂normalizedHaar J univ ∂m = ∫⁻ g, φ g * translateIndicatorMass ι J m g ∂μ := by
  have mch := measurable_indicator_inv_mul hι hJo
  have mJ : MeasurableSet (J : Set G) := hJo.measurableSet
  calc _ = ∫⁻ h, μ J * ∫⁻ j : J, φ (ι h * j.1) ∂normalizedHaar J univ ∂m :=
        (lintegral_const_mul' _ _ hJc.measure_lt_top.ne).symm
    _ = ∫⁻ h, ∫⁻ g, (J : Set G).indicator 1 ((ι h)⁻¹ * g) * φ g ∂μ ∂m := lintegral_congr fun h => by
        rw [measure_mul_lintegral_haar_eq_setLIntegral μ hJo hJc (fun y => φ (ι h * y)), ← lintegral_indicator mJ,
          ← lintegral_mul_left_eq_self (μ := μ) (fun g => (J : Set G).indicator 1 ((ι h)⁻¹ * g) * φ g) (ι h)]
        refine lintegral_congr fun g => ?_
        by_cases hg : g ∈ (J : Set G) <;> simp [hg]
    _ = ∫⁻ g, ∫⁻ h, (J : Set G).indicator 1 ((ι h)⁻¹ * g) * φ g ∂m ∂μ :=
        lintegral_lintegral_swap (((mch.comp measurable_swap).mul (hφ.comp measurable_snd)).aemeasurable)
    _ = _ := lintegral_congr fun g => by
        exact (lintegral_mul_const _ (mch.comp measurable_prodMk_left)).trans (mul_comm _ _)
end
section
variable (hι : Continuous ι) (hJo : IsOpen (J : Set G)) (hN₁ : IsClosed (N₁ : Set H)) (hK₁o : IsOpen (K₁ : Set H))
  (hK₁c : IsCompact (K₁ : Set H)) (hH : (normalizedHaar H K₁).IsMulRightInvariant)
  (hR₁ : (normalizedHaar N₁ {x | x.1 ∈ K₁}).IsMulRightInvariant)
include hι hJo hN₁ hK₁o hK₁c hH hR₁
theorem stB {h₀ : H} {j₀ : G} (hj : j₀ ∈ J) :
    ∫⁻ n : N₁, translateIndicatorMass ι J (mQ N₁ K₁) (ι n.1 * (ι h₀ * j₀)) ∂normalizedHaar N₁ {x | x.1 ∈ K₁} =
      normalizedHaar H K₁ {h | ι h ∈ J} := by
  have := locallyCompactSpace_closed_subgroup hN₁
  have := (normalizedHaar_isHaarMeasure_and_eq_one hN₁ hK₁o hK₁c).1
  have := haar_inv_of_right (normalizedHaar N₁ {x | x.1 ∈ K₁})
  have := sfinite_quotientMeasure (N := N₁) hK₁o hK₁c
  obtain ⟨_, -⟩ := normalizedHaar_spec_of_isCompact_isOpen hK₁c hK₁o ⟨1, K₁.one_mem⟩
  set g := ι h₀ * j₀
  set ξ : H → ℝ≥0∞ := fun h => (J : Set G).indicator 1 ((ι h)⁻¹ * g)
  have mξ : Measurable ξ := (measurable_indicator_inv_mul hι hJo).comp (measurable_const.prodMk measurable_id)
  have mp : Measurable fun p : H × N₁ => ξ (p.2.1 * p.1) := mξ.comp (Continuous.measurable (by fun_prop))
  have e1 : ∫⁻ x : N₁, translateIndicatorMass ι J (mQ N₁ K₁) (ι x⁻¹.1 * g) ∂normalizedHaar N₁ {x | x.1 ∈ K₁} =
      ∫⁻ x : N₁, ∫⁻ h, ξ (x.1 * h) ∂mQ N₁ K₁ ∂normalizedHaar N₁ {x | x.1 ∈ K₁} :=
    lintegral_congr fun x => lintegral_congr fun h => by simp [ξ, mul_assoc]
  have e2 : ∫⁻ y, ξ y ∂normalizedHaar H K₁ = ∫⁻ h, ∫⁻ x : N₁, ξ (x.1 * h) ∂normalizedHaar N₁ {x | x.1 ∈ K₁} ∂mQ N₁ K₁ := by
    conv_lhs => rw [haar_eq_map_quotientMeasure_prod hN₁ hK₁o hK₁c hH]
    rw [lintegral_map mξ (Continuous.measurable (by fun_prop)), lintegral_prod _ mp.aemeasurable]
  have e3 : (fun h => (ι h)⁻¹ * g ∈ (J : Set G)) = fun h => h₀⁻¹ * h ∈ {h | ι h ∈ J} := funext fun h => by
    refine propext ?_
    change (ι h)⁻¹ * (ι h₀ * j₀) ∈ J ↔ ι (h₀⁻¹ * h) ∈ J
    rw [← mul_assoc, J.mul_mem_cancel_right hj, ← J.inv_mem_iff]
    simp
  have mC : MeasurableSet {h | ι h ∈ J} := (hJo.preimage hι).measurableSet
  have e4 : ξ = ((fun h => h₀⁻¹ * h) ⁻¹' {h | ι h ∈ J}).indicator 1 := funext fun h => by
    have e := congrFun e3 h
    by_cases q : (ι h)⁻¹ * g ∈ (J : Set G)
    · have q' : h ∈ (fun h => h₀⁻¹ * h) ⁻¹' {h | ι h ∈ J} := e.mp q
      simp only [ξ]; rw [indicator_of_mem q, indicator_of_mem q']; rfl
    · have q' : h ∉ (fun h => h₀⁻¹ * h) ⁻¹' {h | ι h ∈ J} := fun r => q (e.mpr r)
      simp only [ξ]; rw [indicator_of_notMem q, indicator_of_notMem q']
  rw [← lintegral_inv_eq_self, e1, lintegral_lintegral_swap
    (show Measurable (Function.uncurry fun (x : N₁) h => ξ (x.1 * h)) from mp.comp measurable_swap).aemeasurable,
    ← e2, e4,
    lintegral_indicator_one ((measurable_const_mul _) mC), measure_preimage_mul]
end
section
variable {X : Type} [MeasurableSpace X] {lam : Measure X} [SFinite lam] {u : X → G}
  (hι : Continuous ι) (hJo : IsOpen (J : Set G)) (hJc : IsCompact (J : Set G)) (hN₁ : IsClosed (N₁ : Set H))
  (hK₁o : IsOpen (K₁ : Set H)) (hK₁c : IsCompact (K₁ : Set H)) (hH : (normalizedHaar H K₁).IsMulRightInvariant)
  (hR₁ : (normalizedHaar N₁ {x | x.1 ∈ K₁}).IsMulRightInvariant)
  (hN : IsClosed (N : Set G)) (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G))
  (hG : (normalizedHaar G K).IsMulRightInvariant) (hu : Measurable u)
  (hch : ∀ φ : G → ℝ≥0∞, Measurable φ → ∫⁻ y : N, φ y.1 ∂normalizedHaar N {x | x.1 ∈ K} =
    ∫⁻ x, ∫⁻ n : N₁, φ (ι n.1 * u x) ∂normalizedHaar N₁ {x | x.1 ∈ K₁} ∂lam)
include hι hJo hJc hN₁ hK₁o hK₁c hH hR₁ hN hKo hKc hG hu hch
theorem stage_l {φ : G → ℝ≥0∞} (hφ : Measurable φ) (hinv : ∀ n ∈ N₁, ∀ g, φ (ι n * g) = φ g)
    (hs : ∀ g, φ g ≠ 0 → ∃ h, ∃ j ∈ J, g = ι h * j) :
    normalizedHaar G K J * ∫⁻ h, ∫⁻ j : J, φ (ι h * j.1) ∂normalizedHaar J univ ∂mQ N₁ K₁ =
      normalizedHaar H K₁ {h | ι h ∈ J} * ∫⁻ g, ∫⁻ x, φ (u x * g) ∂lam ∂mQ N K := by
  have := locallyCompactSpace_closed_subgroup hN₁
  have := locallyCompactSpace_closed_subgroup hN
  have := (normalizedHaar_isHaarMeasure_and_eq_one hN₁ hK₁o hK₁c).1
  have := (normalizedHaar_isHaarMeasure_and_eq_one hN hKo hKc).1
  have := sfinite_quotientMeasure (N := N₁) hK₁o hK₁c
  have := sfinite_quotientMeasure (N := N) hKo hKc
  obtain ⟨_, -⟩ := normalizedHaar_spec_of_isCompact_isOpen hKc hKo ⟨1, K.one_mem⟩
  have mT := measurable_tJ hι hJo (mQ N₁ K₁)
  have mF : Measurable fun g => φ g * translateIndicatorMass ι J (mQ N₁ K₁) g := hφ.mul mT
  have mi : Measurable fun g => ∫⁻ y : N, φ (y.1 * g) * translateIndicatorMass ι J (mQ N₁ K₁) (y.1 * g) ∂normalizedHaar N {x | x.1 ∈ K} :=
    Measurable.lintegral_prod_right' (f := fun p : G × N => φ (p.2.1 * p.1) * translateIndicatorMass ι J (mQ N₁ K₁) (p.2.1 * p.1))
      (mF.comp (Continuous.measurable (by fun_prop)))
  have mo : Measurable fun g => ∫⁻ x, φ (u x * g) ∂lam :=
    Measurable.lintegral_prod_right' (f := fun p : G × X => φ (u p.2 * p.1))
      (hφ.comp ((hu.comp measurable_snd).mul measurable_fst))
  rw [stA hι hJo _ hJc _ hφ, unfold_l hN hKo hKc hG _ mF]
  refine Eq.trans (lintegral_quotientMeasure_eq_tsum mi).symm ?_
  rw [← lintegral_const_mul _ mo]
  refine lintegral_congr fun g => ?_
  rw [hch (fun y => φ (y * g) * translateIndicatorMass ι J (mQ N₁ K₁) (y * g)) (mF.comp (measurable_mul_const g)),
    ← lintegral_const_mul (f := fun x => φ (u x * g)) _ (hφ.comp (hu.mul_const g))]
  refine lintegral_congr fun x => ?_
  have mn : Measurable fun n : N₁ => translateIndicatorMass ι J (mQ N₁ K₁) (ι n.1 * (u x * g)) :=
    mT.comp (Continuous.measurable (by fun_prop))
  simp only [mul_assoc, hinv _ (Subtype.coe_prop _)]
  rw [lintegral_const_mul _ mn]
  by_cases q : φ (u x * g) = 0
  · simp [q]
  obtain ⟨h, j, hj, e'⟩ := hs _ q
  have := stB hι hJo hN₁ hK₁o hK₁c hH hR₁ (h₀ := h) hj
  rw [← e'] at this
  rw [this, mul_comm]
theorem stage_c {Φ : G → ℂ} (hΦ : Measurable Φ) (hinv : ∀ n ∈ N₁, ∀ g, Φ (ι n * g) = Φ g)
    (hs : ∀ g, Φ g ≠ 0 → ∃ h, ∃ j ∈ J, g = ι h * j) (hC : ∀ h, ι h ∈ J → h ∈ K₁)
    (hfin : ∫⁻ h, ∫⁻ j : J, ‖Φ (ι h * j.1)‖ₑ ∂normalizedHaar J univ ∂mQ N₁ K₁ < ⊤) :
    ((normalizedHaar G K J).toReal : ℂ) * doubleCosetIntegral N₁ K₁ (fun h => ∫ j : J, Φ (ι h * j.1) ∂normalizedHaar J univ) =
      ((normalizedHaar H K₁ {h | ι h ∈ J}).toReal : ℂ) * doubleCosetIntegral N K (fun g => ∫ x, Φ (u x * g) ∂lam) := by
  have : CompactSpace J := isCompact_iff_compactSpace.1 hJc
  have := sfinite_quotientMeasure (N := N₁) hK₁o hK₁c
  have := sfinite_quotientMeasure (N := N) hKo hKc
  obtain ⟨_, h1⟩ := normalizedHaar_spec_of_isCompact_isOpen hKc hKo ⟨1, K.one_mem⟩
  obtain ⟨_, h2⟩ := normalizedHaar_spec_of_isCompact_isOpen hK₁c hK₁o ⟨1, K₁.one_mem⟩
  have a0 : normalizedHaar G K J ≠ ⊤ := hJc.measure_lt_top.ne
  have b0 : normalizedHaar H K₁ {h | ι h ∈ J} ≠ 0 := ((hJo.preimage hι).measure_pos _ ⟨1, by simp⟩).ne'
  have b1 : normalizedHaar H K₁ {h | ι h ∈ J} ≠ ⊤ := ((measure_mono hC).trans_lt (by rw [h2]; simp)).ne
  have mA : Measurable fun p : H × J => ι p.1 * p.2.1 := Continuous.measurable (by fun_prop)
  have mB : Measurable fun p : G × X => u p.2 * p.1 := (hu.comp measurable_snd).mul measurable_fst
  have key : ∀ t : ℂ → ℝ≥0∞, Measurable t → t 0 = 0 →
      normalizedHaar G K J * ∫⁻ p : H × J, t (Φ (ι p.1 * p.2.1)) ∂(mQ N₁ K₁).prod (normalizedHaar J univ) =
        normalizedHaar H K₁ {h | ι h ∈ J} * ∫⁻ p : G × X, t (Φ (u p.2 * p.1)) ∂(mQ N K).prod lam := fun t ht h0 => by
    rw [lintegral_prod (fun p : H × J => t (Φ (ι p.1 * p.2.1))) (ht.comp (hΦ.comp mA)).aemeasurable,
      lintegral_prod (fun p : G × X => t (Φ (u p.2 * p.1))) (ht.comp (hΦ.comp mB)).aemeasurable]
    refine stage_l hι hJo hJc hN₁ hK₁o hK₁c hH hR₁ hN hKo hKc hG hu hch (ht.comp hΦ)
      (fun n hn g => congrArg t (hinv n hn g)) fun g hg => hs g fun q => hg ?_
    simp [q, h0]
  have iA : Integrable (fun p : H × J => Φ (ι p.1 * p.2.1)) ((mQ N₁ K₁).prod (normalizedHaar J univ)) :=
    ⟨(hΦ.comp mA).aestronglyMeasurable, by
      rw [HasFiniteIntegral, lintegral_prod (fun p : H × J => ‖Φ (ι p.1 * p.2.1)‖ₑ) (hΦ.comp mA).enorm.aemeasurable]
      exact hfin⟩
  have iB : Integrable (fun p : G × X => Φ (u p.2 * p.1)) ((mQ N K).prod lam) :=
    ⟨(hΦ.comp mB).aestronglyMeasurable, by
      have k := key _ measurable_enorm (by simp)
      have f : ∫⁻ p : H × J, ‖Φ (ι p.1 * p.2.1)‖ₑ ∂(mQ N₁ K₁).prod (normalizedHaar J univ) < ⊤ := iA.2
      have : normalizedHaar H K₁ {h | ι h ∈ J} * ∫⁻ p : G × X, ‖Φ (u p.2 * p.1)‖ₑ ∂(mQ N K).prod lam < ⊤ := by
        rw [← k]; exact ENNReal.mul_lt_top a0.lt_top f
      rcases ENNReal.mul_lt_top_iff.1 this with h | h | h
      · exact h.2
      · exact absurd h b0
      · exact (show _ < ⊤ by rw [h]; exact ENNReal.zero_lt_top)⟩
  have e := int_of_lint (hΦ.comp mA) (hΦ.comp mB) key
  rw [quotientIntegral_eq_integral hN₁ hK₁o hK₁c iA.integral_prod_left, quotientIntegral_eq_integral hN hKo hKc iB.integral_prod_left,
    ← integral_prod _ iA, ← integral_prod _ iB]
  simpa only [Complex.real_smul, Function.comp] using e
end
end UnitaryLift.Xa
end
end
