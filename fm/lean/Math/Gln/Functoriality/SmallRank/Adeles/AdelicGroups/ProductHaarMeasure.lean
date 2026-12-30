import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.ThetaEisensteinHypotheses
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
import Gln.Functoriality.SmallRank.PadicGroups.GeometricLemma.CompactLifting
import Gln.Functoriality.SmallRank.PadicGroups.SmoothRepresentations.SchurLemmaHeisenberg
section
open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped Pointwise ENNReal NNReal
set_option linter.unusedSectionVars false
namespace WhittakerFunctionals
open SymplecticTransfer
theorem inProdHaar : InProdHaar := by
  intro H _ _ _ _ _ _ _ _ A B μ α β hA hB hC hO hμ hr hα hβ
  have := locallyCompactSpace_closed_subgroup hA
  have := locallyCompactSpace_closed_subgroup hB
  set Ω := {g | ∃ a ∈ A, ∃ b ∈ B, g = a * b} with hΩ
  obtain ⟨K, hK, hK1, hKΩ⟩ := exists_compact_subset hO (show (1 : H) ∈ Ω from ⟨1, A.one_mem, 1, B.one_mem, by simp⟩)
  obtain ⟨D, d1, d2, d3⟩ := GeometricLemmaDoubleCoset.baire A B hA hB 1 Ω (fun g => by simp [hΩ]) hO.isLocallyClosed K hK hKΩ
  let lam := α.prod β
  have : lam.IsHaarMeasure := inferInstance
  have pr : IsCompact {p : A × B | p.1.1 * (p.2.1)⁻¹ ∈ K} := by
    let D' : Set H := D⁻¹ * ((A ⊓ B : Subgroup H) : Set H)
    have hD' : IsCompact D' := d1.inv.mul hC
    have c1 := hA.isClosedEmbedding_subtypeVal.isCompact_preimage (hK.mul hD')
    have c2 := hB.isClosedEmbedding_subtypeVal.isCompact_preimage hD'
    refine (c1.prod c2).of_isClosed_subset (hK.isClosed.preimage (by fun_prop)) ?_
    rintro ⟨a, b⟩ h
    obtain ⟨a', ha', d, hd, e⟩ := d3 _ h
    have e : a.1 * (b.1)⁻¹ = a' * d := by simpa using e
    have hb : b.1 ∈ D' := ⟨d⁻¹, by simpa using hd, d * b.1, ⟨by
      have : d * b.1 = a'⁻¹ * a.1 := by
        rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← e]; simp
      rw [this]; exact A.mul_mem (A.inv_mem ha') a.2, B.mul_mem (d2 hd) b.2⟩, by simp⟩
    exact ⟨⟨_, h, _, hb, by simp⟩, hb⟩
  have op : ∀ f : A × B → H, Continuous f → f 1 = 1 → lam (f ⁻¹' K) ≠ 0 := fun f hf h1 =>
    (measure_pos_of_mem_nhds lam (hf.continuousAt.preimage_mem_nhds
      (h1.symm ▸ mem_interior_iff_mem_nhds.1 hK1))).ne'
  let I : (H → ℝ≥0∞) → H → ℝ≥0∞ := fun φ x => ∫⁻ p, φ (p.1.1 * x * (p.2.1)⁻¹) ∂lam
  have mI : ∀ φ : H → ℝ≥0∞, Measurable φ → ∀ x, Measurable fun p : A × B => φ (p.1.1 * x * (p.2.1)⁻¹) :=
    fun φ hφ x => hφ.comp (Continuous.measurable (by fun_prop))
  have scale : ∀ x ∈ Ω, ∃ c : ℝ≥0, ∀ φ, Measurable φ → I φ x = c * I φ 1 := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    let g : A × B := (⟨a, ha⟩, ⟨b, hb⟩⁻¹)
    refine ⟨modularCharacterFun g, fun φ hφ => ?_⟩
    have := lintegral_map (μ := lam) (mI φ hφ 1) (measurable_mul_const g)
    rw [map_right_mul_eq_modularCharacterFun_smul, lintegral_smul_measure] at this
    refine Eq.trans ?_ this.symm
    simp [I, g, mul_assoc]
  let ch := lam {p : A × B | (p.1.1)⁻¹ * p.2.1 ∈ K}
  have ch0 : ch ≠ 0 := op (fun p => (p.1.1)⁻¹ * p.2.1) (by fun_prop) (by simp)
  have ch1 : ch ≠ ⊤ := by
    have : {p : A × B | (p.1.1)⁻¹ * p.2.1 ∈ K} = {p : A × B | p.1.1 * (p.2.1)⁻¹ ∈ K}⁻¹ := by
      ext p; simp
    exact (this ▸ pr.inv).measure_lt_top.ne
  have hKm := hK.measurableSet
  have key : ∀ φ : H → ℝ≥0∞, Measurable φ → ∫⁻ x in K, I φ x ∂μ = ch * ∫⁻ x in Ω, φ x ∂μ := by
    intro φ hφ
    let F : H → A × B → ℝ≥0∞ := fun y p => K.indicator 1 ((p.1.1)⁻¹ * y * p.2.1) * φ y
    have mF : Measurable (Function.uncurry F) :=
      ((measurable_one.indicator hKm).comp (Continuous.measurable (by fun_prop))).mul (hφ.comp measurable_fst)
    have e1 : ∫⁻ x in K, I φ x ∂μ = ∫⁻ p, ∫⁻ y, F y p ∂μ ∂lam := by
      simp only [I]
      rw [lintegral_lintegral_swap (f := fun (x : H) (p : A × B) => φ (p.1.1 * x * (p.2.1)⁻¹))
        ((hφ.comp (Continuous.measurable (f := fun z : H × (A × B) =>
        z.2.1.1 * z.1 * (z.2.2.1)⁻¹) (by fun_prop))).aemeasurable)]
      refine lintegral_congr fun p => ?_
      rw [← lintegral_mul_left_eq_self (μ := μ) (fun y => F y p) p.1.1,
        ← lintegral_mul_right_eq_self (μ := μ) (fun y => F (p.1.1 * y) p) (p.2.1)⁻¹,
        ← lintegral_indicator hKm]
      refine lintegral_congr fun y => ?_
      by_cases h : y ∈ K <;> simp [F, h, mul_assoc]
    rw [e1, ← lintegral_lintegral_swap mF.aemeasurable, ← lintegral_const_mul _ hφ,
      ← lintegral_indicator hO.measurableSet]
    refine lintegral_congr fun y => ?_
    have mm : ∀ y : H, Measurable fun p : A × B => K.indicator (1 : H → ℝ≥0∞) ((p.1.1)⁻¹ * y * p.2.1) :=
      fun y => (measurable_one.indicator hKm).comp (Continuous.measurable (by fun_prop))
    simp only [F]
    rw [lintegral_mul_const _ (mm y)]
    by_cases hy : y ∈ Ω
    · rw [indicator_of_mem hy]
      obtain ⟨a, ha, b, hb, rfl⟩ := hy
      congr 1
      rw [← lintegral_mul_left_eq_self _ ((⟨a, ha⟩, ⟨b, hb⟩⁻¹) : A × B)]
      refine Eq.trans (lintegral_congr fun p => ?_) (lintegral_indicator_one (hKm.preimage
        (Continuous.measurable (f := fun p : A × B => (p.1.1)⁻¹ * p.2.1) (by fun_prop))))
      have : (a * p.1.1)⁻¹ * (a * b) * (b⁻¹ * p.2.1) = (p.1.1)⁻¹ * p.2.1 := by group
      change K.indicator 1 ((a * p.1.1)⁻¹ * (a * b) * (b⁻¹ * p.2.1)) = _
      rw [this]; rfl
    · rw [indicator_of_notMem hy]
      have : ∀ p : A × B, K.indicator (1 : H → ℝ≥0∞) ((p.1.1)⁻¹ * y * p.2.1) = 0 := fun p =>
        indicator_of_notMem (fun h => hy (by
          obtain ⟨a, ha, b, hb, e⟩ := hKΩ h
          exact ⟨p.1.1 * a, A.mul_mem p.1.2 ha, b * (p.2.1)⁻¹, B.mul_mem hb (B.inv_mem p.2.2), by
            rw [mul_assoc, ← mul_assoc a, ← e]; simp [mul_assoc]⟩)) _
      simp [this]
  let φ0 : H → ℝ≥0∞ := K.indicator 1
  have m0 : Measurable φ0 := measurable_one.indicator hKm
  have i0 : I φ0 1 = lam {p : A × B | p.1.1 * (p.2.1)⁻¹ ∈ K} := by
    rw [← lintegral_indicator_one pr.measurableSet]
    refine lintegral_congr fun p => ?_
    simp [φ0, indicator]
  have j0 : I φ0 1 ≠ 0 := i0 ▸ op (fun p => p.1.1 * (p.2.1)⁻¹) (by fun_prop) (by simp)
  have j1 : I φ0 1 ≠ ⊤ := i0 ▸ pr.measure_lt_top.ne
  have k0 : ∫⁻ x in Ω, φ0 x ∂μ = μ K := by
    rw [lintegral_indicator_one hKm, restrict_apply hKm, inter_eq_left.2 hKΩ]
  have mK0 : μ K ≠ 0 := (measure_pos_of_mem_nhds μ (mem_interior_iff_mem_nhds.1 hK1)).ne'
  refine ⟨μ K / I φ0 1, ENNReal.div_ne_zero.2 ⟨mK0, j1⟩, ENNReal.div_ne_top hK.measure_lt_top.ne j0,
    fun φ hφ => ?_⟩
  have mII : ∀ φ : H → ℝ≥0∞, Measurable φ → Measurable (I φ) := fun φ hφ =>
    Measurable.lintegral_prod_right' (hφ.comp (Continuous.measurable (f := fun z : H × (A × B) =>
        z.2.1.1 * z.1 * (z.2.2.1)⁻¹) (by fun_prop)))
  have e2 : (∫⁻ x in K, I φ x ∂μ) * I φ0 1 = (∫⁻ x in K, I φ0 x ∂μ) * I φ 1 := by
    rw [← lintegral_mul_const _ (mII φ hφ), ← lintegral_mul_const _ (mII φ0 m0)]
    refine setLIntegral_congr_fun hKm fun x hx => ?_
    obtain ⟨c, hc⟩ := scale x (hKΩ hx)
    simp only [hc φ hφ, hc φ0 m0]; ring
  rw [key φ hφ, key φ0 m0, k0, mul_assoc, mul_assoc, ENNReal.mul_right_inj ch0 ch1] at e2
  have e3 : I φ 1 = ∫⁻ a, ∫⁻ b, φ (a.1 * (b.1)⁻¹) ∂β ∂α := by
    have := lintegral_prod (μ := α) (ν := β) _ (mI φ hφ 1).aemeasurable
    simpa [I] using this
  rw [← e3, ENNReal.div_eq_inv_mul, mul_assoc, ← e2, mul_comm (∫⁻ x in Ω, _ ∂μ), ← mul_assoc,
    ENNReal.inv_mul_cancel j0 j1, one_mul]
end WhittakerFunctionals
end
section
open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped Pointwise ENNReal NNReal
set_option linter.unusedSectionVars false
namespace WhittakerFunctionals
open SymplecticTransfer
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {N K : Subgroup H} (μ : Measure H) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  (ν : Measure N) [ν.IsHaarMeasure] (κ : Measure K) [κ.IsHaarMeasure] [IsProbabilityMeasure κ]
theorem cell_open (ho : IsOpen (K : Set H)) (t : H) : IsOpen {g | ∃ x ∈ N, ∃ k ∈ K, g = x * t * k} := by
  have : {g | ∃ x ∈ N, ∃ k ∈ K, g = x * t * k} = ⋃ x ∈ N, (fun g => (x * t)⁻¹ * g) ⁻¹' K := by
    ext g; simp only [mem_ofPred_eq, mem_iUnion, mem_preimage, SetLike.mem_coe]
    exact ⟨fun ⟨x, a, k, b, e⟩ => ⟨x, a, by rwa [e, inv_mul_cancel_left]⟩, fun ⟨x, a, b⟩ => ⟨x, a, _, b, by group⟩⟩
  rw [this]
  exact isOpen_biUnion fun x _ => ho.preimage (by fun_prop)
theorem lintegral_iwasawa_cell (hN : IsClosed (N : Set H)) (hc : IsCompact (K : Set H)) (ho : IsOpen (K : Set H)) (t : H)
    (φ : H → ℝ≥0∞) (hφ : Measurable φ) : ν {x | t⁻¹ * x.1 * t ∈ K} *
      ∫⁻ g in {g | ∃ x ∈ N, ∃ k ∈ K, g = x * t * k}, φ g ∂μ = μ K * ∫⁻ k, ∫⁻ x, φ (x.1 * t * k.1) ∂ν ∂κ := by
  have := locallyCompactSpace_closed_subgroup hN
  have : CompactSpace K := isCompact_iff_compactSpace.1 hc
  let B := K.comap (MulAut.conj t⁻¹).toMonoidHom
  have mB : ∀ u, u ∈ K ↔ t * u * t⁻¹ ∈ B := fun u => by simp [B, mul_assoc]
  let e := conjSubgroupEquiv₂ t mB
  have hB : IsCompact (B : Set H) :=
    ((Homeomorph.mulLeft t⁻¹).trans (Homeomorph.mulRight t⁻¹⁻¹)).isClosedEmbedding.isCompact_preimage hc
  have : CompactSpace B := isCompact_iff_compactSpace.1 hB
  have e0 : {g | ∃ a ∈ N, ∃ b ∈ B, g = a * b} = (· * t) ⁻¹' {g | ∃ x ∈ N, ∃ k ∈ K, g = x * t * k} := by
    ext g
    exact ⟨fun ⟨a, h1, b, h2, e⟩ => ⟨a, h1, t⁻¹ * b * t, by simpa [B] using h2, by simp [e, mul_assoc]⟩,
      fun ⟨a, h1, b, h2, e⟩ => ⟨a, h1, _, (mB b).1 h2, by
        rw [← mul_assoc, ← mul_assoc, ← show g * t = _ from e]; simp⟩⟩
  have oc := cell_open (N := N) ho t
  obtain ⟨c, c0, c1, hc'⟩ := inProdHaar H N B μ ν (κ.map e) hN hB.isClosed (hB.inter_left hN)
    (e0 ▸ oc.preimage (continuous_mul_const t)) inferInstance inferInstance inferInstance (e.isHaarMeasure_map κ)
  have key : ∀ φ : H → ℝ≥0∞, Measurable φ → ∫⁻ g in {g | ∃ x ∈ N, ∃ k ∈ K, g = x * t * k}, φ g ∂μ =
      c * ∫⁻ k, ∫⁻ x, φ (x.1 * t * k.1) ∂ν ∂κ := fun φ hφ => by
    have h1 := hc' (fun g => φ (g * t)) (hφ.comp (measurable_mul_const t))
    rw [e0, ← lintegral_indicator (oc.measurableSet.preimage (measurable_mul_const t))] at h1
    rw [← lintegral_indicator oc.measurableSet, ← lintegral_mul_right_eq_self _ t]
    refine Eq.trans (lintegral_congr fun g => rfl) (h1.trans ?_)
    congr 1
    rw [← lintegral_lintegral_swap (f := fun (x : N) (k : K) => φ (x.1 * t * k.1))
      (hφ.comp (Continuous.measurable (f := fun z : N × K => z.1.1 * t * z.2.1) (by fun_prop))).aemeasurable]
    refine lintegral_congr fun a => ?_
    refine (e.toHomeomorph.measurableEmbedding.lintegral_map _).trans ?_
    rw [← lintegral_inv_eq_self]
    refine lintegral_congr fun k => ?_
    change φ (a.1 * (t * (k.1)⁻¹ * t⁻¹)⁻¹ * t) = _
    congr 1; group
  have m : MeasurableSet ((t⁻¹ * ·) ⁻¹' (K : Set H)) := hc.measurableSet.preimage (measurable_const_mul _)
  have h2 := key _ (measurable_one.indicator m)
  have i1 : ∀ k : K, ∫⁻ x : N, ((t⁻¹ * ·) ⁻¹' (K : Set H)).indicator 1 (x.1 * t * k.1) ∂ν =
      ν {x | t⁻¹ * x.1 * t ∈ K} := fun k => by
    refine Eq.trans (lintegral_congr fun x => ?_) (lintegral_indicator_one (hc.measurableSet.preimage
      (Continuous.measurable (f := fun x : N => t⁻¹ * x.1 * t) (by fun_prop))))
    have : (x.1 * t * k.1 ∈ (t⁻¹ * ·) ⁻¹' (K : Set H)) ↔ x ∈ (fun x : N => t⁻¹ * x.1 * t) ⁻¹' K := by
      change t⁻¹ * (x.1 * t * k.1) ∈ K ↔ t⁻¹ * x.1 * t ∈ K
      rw [← mul_assoc, K.mul_mem_cancel_right k.2, ← mul_assoc]
    by_cases h : x ∈ (fun x : N => t⁻¹ * x.1 * t) ⁻¹' K
    · exact (indicator_of_mem (this.2 h) _).trans (indicator_of_mem h (1 : N → ℝ≥0∞)).symm
    · exact (indicator_of_notMem (mt this.1 h) _).trans (indicator_of_notMem h (1 : N → ℝ≥0∞)).symm
  rw [lintegral_indicator_one m, restrict_apply m, inter_eq_left.2 (show (t⁻¹ * ·) ⁻¹' (K : Set H) ⊆ {g | ∃ x ∈ N, ∃ k ∈ K, g = x * t * k} from
      fun g hg => ⟨1, N.one_mem, _, hg, by simp⟩),
    measure_preimage_mul] at h2
  simp only [i1, lintegral_const, measure_univ, mul_one] at h2
  rw [key φ hφ, h2]; ring
theorem iwasawa_integration_formula (hN : IsClosed (N : Set H)) (hc : IsCompact (K : Set H)) (ho : IsOpen (K : Set H))
    {I : Type} [Countable I] (t : I → H) (d : I → ℝ≥0∞)
    (hd : ∀ a, d a * ν {x | (t a)⁻¹ * x.1 * t a ∈ K} = ν {x | x.1 ∈ K})
    (cov : ∀ g, ∃ a, ∃ x ∈ N, ∃ k ∈ K, g = x * t a * k)
    (dis : ∀ a b, ∀ x ∈ N, ∀ k ∈ K, t a = x * t b * k → a = b) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ φ : H → ℝ≥0∞, Measurable φ →
      ∫⁻ g, φ g ∂μ = c * ∑' a, d a * ∫⁻ k, ∫⁻ x, φ (x.1 * t a * k.1) ∂ν ∂κ := by
  have := locallyCompactSpace_closed_subgroup hN
  have n0 : ν {x | x.1 ∈ K} ≠ 0 := ((ho.preimage continuous_subtype_val).measure_pos ν ⟨1, K.one_mem⟩).ne'
  have n1 : ν {x | x.1 ∈ K} ≠ ⊤ := (hN.isClosedEmbedding_subtypeVal.isCompact_preimage hc).measure_lt_top.ne
  refine ⟨μ K / ν {x | x.1 ∈ K}, ENNReal.div_ne_zero.2 ⟨(ho.measure_pos μ ⟨1, K.one_mem⟩).ne', n1⟩,
    ENNReal.div_ne_top hc.measure_lt_top.ne n0, fun φ hφ => ?_⟩
  have u : (⋃ a, {g | ∃ x ∈ N, ∃ k ∈ K, g = x * t a * k}) = univ :=
    eq_univ_of_forall fun g => mem_iUnion.2 (cov g)
  rw [← setLIntegral_univ, ← u, lintegral_iUnion (fun a => (cell_open ho (t a)).measurableSet)
    (fun a b hab => disjoint_left.2 fun g ⟨x, h1, k, h2, e⟩ ⟨x', h3, k', h4, e'⟩ => hab
      (dis a b (x⁻¹ * x') (N.mul_mem (N.inv_mem h1) h3) (k' * k⁻¹) (K.mul_mem h4 (K.inv_mem h2)) (by
        calc t a = x⁻¹ * (x * t a * k) * k⁻¹ := by group
          _ = _ := by rw [← e, e']; group))), ← ENNReal.tsum_mul_left]
  refine tsum_congr fun a => ?_
  rw [ENNReal.div_eq_inv_mul, mul_assoc, mul_left_comm (μ K), ← lintegral_iwasawa_cell μ ν κ hN hc ho (t a) φ hφ,
    ← mul_assoc (d a), hd, ← mul_assoc, ENNReal.inv_mul_cancel n0 n1, one_mul]
theorem quot_inv (hN : IsClosed (N : Set H)) [ν.IsMulRightInvariant] (T : (H → ℝ≥0∞) → ℝ≥0∞)
    (hT : ∀ φ : H → ℝ≥0∞, Measurable φ → ∫⁻ g, φ g ∂μ = T fun g => ∫⁻ x, φ (x.1 * g) ∂ν)
    (f : H → ℝ≥0∞) (hf : Measurable f) (hi : ∀ x ∈ N, ∀ g, f (x * g) = f g) (g : H) :
    T (fun h => f (h * g)) = T f := by
  obtain ⟨β, b1, b2⟩ := inBruhat H N hN ν inferInstance inferInstance
  have mb : Measurable fun h => (β h : ℝ≥0∞) := b1.measurable.coe_nnreal_ennreal
  have k : ∀ y g' : H, ∫⁻ x : N, (β (x.1 * y * g') : ℝ≥0∞) * f (x.1 * y * g') ∂ν = f (y * g') := fun y g' => by
    simp only [mul_assoc, hi _ (Subtype.prop _)]
    rw [lintegral_mul_const (f := fun x : N => (β (x.1 * (y * g')) : ℝ≥0∞)) _ (mb.comp (Continuous.measurable (f := fun x : N => x.1 * (y * g')) (by fun_prop))),
      b2, one_mul]
  have h1 := hT (fun h => β h * f h) (mb.mul hf)
  have h2 := hT (fun h => β (h * g) * f (h * g)) ((mb.mul hf).comp (measurable_mul_const g))
  rw [lintegral_mul_right_eq_self (fun h => (β h : ℝ≥0∞) * f h) g, h1] at h2
  simp only [k] at h2
  rw [← h2]; congr 1; funext y; simpa using k y 1
end WhittakerFunctionals
end
