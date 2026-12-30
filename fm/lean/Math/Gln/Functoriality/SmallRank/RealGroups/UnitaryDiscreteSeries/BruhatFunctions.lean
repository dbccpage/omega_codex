import Gln.Functoriality.SmallRank.RealGroups.UnitaryDiscreteSeries.Defs
import Gln.Functoriality.SmallRank.RealGroups.UnitaryDiscreteSeries.InductionStep
import Gln.Functoriality.SmallRank.PadicGroups.SmoothRepresentations.SchurLemmaHeisenberg
section
open MeasureTheory Measure Topology Set
open scoped NNReal ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.DualPairNonvanishing
open SymplecticTransfer
section
variable {U X : Type} [Group U] [MeasurableSpace U] [MeasurableInv U] [MeasurableSpace X] {ν : Measure U} [SFinite ν]
  [ν.IsInvInvariant] {m : Measure X} [SFinite m] {a : U → X → X}
structure Act (m : Measure X) (a : U → X → X) : Prop where
  ms : Measurable fun p : U × X => a p.1 p.2
  mp : ∀ u, MeasurePreserving (a u) m m
  iv : ∀ u x, a u⁻¹ (a u x) = x
theorem unfold (h : Act m a) {β φ : X → ℝ≥0∞} (mb : Measurable β) (mf : Measurable φ)
    (b : ∀ x, ∫⁻ u, β (a u x) ∂ν = 1) : ∫⁻ x, β x * ∫⁻ u, φ (a u x) ∂ν ∂m = ∫⁻ x, φ x ∂m := by
  have ms := h.ms
  have m1 : Measurable fun p : X × U => a p.2 p.1 := ms.comp measurable_swap
  have m2 : Measurable fun p : U × X => a p.1⁻¹ p.2 := ms.comp (measurable_fst.inv.prodMk measurable_snd)
  have m3 : ∀ u, Measurable (a u) := fun u => (h.mp u).measurable
  calc _ = ∫⁻ x, ∫⁻ u, β x * φ (a u x) ∂ν ∂m := lintegral_congr fun x =>
        (lintegral_const_mul _ (mf.comp (m1.comp measurable_prodMk_left))).symm
    _ = ∫⁻ u, ∫⁻ x, β (a u⁻¹ x) * φ x ∂m ∂ν := by
        rw [lintegral_lintegral_swap ((mb.comp measurable_fst).mul (mf.comp m1)).aemeasurable]
        refine lintegral_congr fun u => ?_
        rw [← (h.mp u).lintegral_comp (f := fun x => β (a u⁻¹ x) * φ x) ((mb.comp (m3 _)).mul mf)]
        simp only [h.iv]
    _ = _ := by
        rw [lintegral_lintegral_swap ((mb.comp m2).mul (mf.comp measurable_snd)).aemeasurable]
        refine lintegral_congr fun x => ?_
        rw [lintegral_mul_const (f := fun u => β (a u⁻¹ x)) _ (mb.comp (m2.comp measurable_prodMk_right)),
          lintegral_inv_eq_self fun u => β (a u x), b, one_mul]
theorem indepL (h : Act m a) {β β' φ : X → ℝ≥0∞} (mb : Measurable β) (mb' : Measurable β') (mf : Measurable φ)
    (b : ∀ x, ∫⁻ u, β (a u x) ∂ν = 1) (b' : ∀ x, ∫⁻ u, β' (a u x) ∂ν = 1) (i : ∀ u x, φ (a u x) = φ x) :
    ∫⁻ x, β x * φ x ∂m = ∫⁻ x, β' x * φ x ∂m := by
  have m1 : ∀ x, Measurable fun u => a u x := fun x => h.ms.comp measurable_prodMk_right
  rw [← unfold (φ := fun x => β x * φ x) h mb' (mb.mul mf) b']
  refine lintegral_congr fun x => ?_
  simp only [i]
  rw [lintegral_mul_const (f := fun u => β (a u x)) _ (mb.comp (m1 x)), b, one_mul]
theorem indep (h : Act m a) {β β' : X → ℝ≥0} {Ψ : X → ℂ} (mb : Measurable β) (mb' : Measurable β') (mf : Measurable Ψ)
    (b : ∀ x, ∫⁻ u, β (a u x) ∂ν = 1) (b' : ∀ x, ∫⁻ u, β' (a u x) ∂ν = 1) (i : ∀ u x, Ψ (a u x) = Ψ x) :
    ∫ x, β x • Ψ x ∂m = ∫ x, β' x • Ψ x ∂m ∧
      (Integrable (fun x => β x • Ψ x) m → Integrable (fun x => β' x • Ψ x) m) := by
  have e : (m.withDensity fun x => β x).map Ψ = (m.withDensity fun x => β' x).map Ψ := Measure.ext fun s hs => by
    have hi : Measurable fun x => s.indicator (1 : ℂ → ℝ≥0∞) (Ψ x) := (measurable_one.indicator hs).comp mf
    rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs, lintegral_map (measurable_one.indicator hs) mf,
      lintegral_map (measurable_one.indicator hs) mf, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hi,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hi]
    exact indepL h (by fun_prop) (by fun_prop) hi b b' fun u x => by rw [i]
  have k : ∀ n : Measure X, ∫ x, Ψ x ∂n = ∫ z, z ∂n.map Ψ := fun n =>
    (integral_map mf.aemeasurable aestronglyMeasurable_id).symm
  have k' : ∀ n : Measure X, Integrable Ψ n ↔ Integrable id (n.map Ψ) := fun n =>
    (integrable_map_measure aestronglyMeasurable_id mf.aemeasurable).symm
  rw [← integral_withDensity_eq_integral_smul mb, ← integral_withDensity_eq_integral_smul mb',
    ← integrable_withDensity_iff_integrable_smul mb, ← integrable_withDensity_iff_integrable_smul mb', k, k, k', k', e]
  exact ⟨rfl, id⟩
end
theorem fac_meas {G Z : Type} [TopologicalSpace G] [SigmaCompactSpace G] [TopologicalSpace Z] [T2Space Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] {p : G → Z} (hp : Continuous p) {F : G → ℂ} (hF : Continuous F)
    (f : F.FactorsThrough p) : Measurable (Function.extend p F 0) := by
  have s : ∀ C : Set G, IsClosed C → MeasurableSet (p '' C) := fun C hC => by
    obtain ⟨K, a, b⟩ := (isSigmaCompact_univ.of_isClosed_subset hC (subset_univ _)).image hp
    rw [← b]; exact .iUnion fun n => (a n).measurableSet
  refine measurable_of_isClosed fun C hC => ?_
  have : Function.extend p F 0 ⁻¹' C = p '' (F ⁻¹' C) ∪ ((p '' univ)ᶜ ∩ {_x | (0 : ℂ) ∈ C}) := by
    ext x
    by_cases h : ∃ g, p g = x
    · obtain ⟨g, rfl⟩ := h
      simp only [mem_preimage, f.extend_apply, mem_union, mem_inter_iff, mem_compl_iff, mem_image_of_mem p (mem_univ g),
        not_true, false_and, or_false]
      exact ⟨fun h => ⟨g, h, rfl⟩, fun ⟨g', h, e⟩ => f e ▸ h⟩
    · have h1 : x ∉ p '' (F ⁻¹' C) := fun ⟨g, _, e⟩ => h ⟨g, e⟩
      have h2 : x ∉ p '' univ := fun ⟨g, _, e⟩ => h ⟨g, e⟩
      simp only [mem_preimage, Function.extend_apply' _ _ _ h, mem_union, h1, mem_inter_iff, mem_compl_iff, h2]
      simp
  rw [this]
  exact (s _ (hC.preimage hF)).union ((s _ isClosed_univ).compl.inter (MeasurableSet.const _))
theorem poly_le {κ : Type} [Fintype κ] (P : MvPolynomial (κ ⊕ κ) ℂ) : ∃ C R : ℝ, ∀ x : κ → ℂ,
    ‖MvPolynomial.eval (Sum.elim x (star x)) P‖ ≤ C * Real.exp (R * ‖x‖) := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨‖c‖, 0, by simp⟩
  | add P Q a b =>
    obtain ⟨C, R, a⟩ := a; obtain ⟨C', R', b⟩ := b
    refine ⟨|C| + |C'|, max R R', fun x => ?_⟩
    rw [map_add, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ((a x).trans ?_) ((b x).trans ?_)) <;> gcongr <;>
      first | exact le_abs_self _ | simp
  | mul_X P i a =>
    obtain ⟨C, R, a⟩ := a
    refine ⟨C, R + 1, fun x => ?_⟩
    have : ‖Sum.elim x (star x) i‖ ≤ Real.exp ‖x‖ := by
      refine le_trans ?_ ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
      rcases i with i | i <;> simpa using norm_le_pi_norm x i
    rw [map_mul, MvPolynomial.eval_X, norm_mul, add_mul, one_mul, Real.exp_add, ← mul_assoc]
    exact mul_le_mul (a x) this (norm_nonneg _) ((norm_nonneg _).trans (a x))
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [T2Space G] {N U : Subgroup G}
theorem conj_inv (hU : IsClosed (U : Set G)) (nm : ∀ n ∈ N, ∀ x, x ∈ U ↔ n * x * n⁻¹ ∈ U)
    (h : ∀ n ∈ N, ∀ V ∈ 𝓝 (1 : G), ∃ t, (∀ x, x ∈ U ↔ t * x * t⁻¹ ∈ U) ∧ t * n * t⁻¹ ∈ V)
    (ν : Measure U) [ν.IsHaarMeasure] {n : G} (hn : n ∈ N) {φ : G → ℝ≥0∞} (mf : Measurable φ) :
    ∫⁻ u : U, φ (n * u * n⁻¹) ∂ν = ∫⁻ u : U, φ u ∂ν := by
  have := locallyCompactSpace_closed_subgroup hU
  let M := Subgroup.normalizer (U : Set G)
  have mM : ∀ t, t ∈ M ↔ ∀ x, x ∈ U ↔ t * x * t⁻¹ ∈ U := fun t => Subgroup.mem_normalizer_iff
  let c : M → U ≃ₜ* U := fun t => conjSubgroupEquiv₂ t.1 ((mM _).1 t.2)
  have cv : ∀ (t : M) (u : U), (c t u).1 = t.1 * u.1 * t.1⁻¹ := fun _ _ => rfl
  let δ : M →* ℝ≥0 := ⟨⟨fun t => mulEquivHaarChar (c t), by
    have : c 1 = .refl U := ContinuousMulEquiv.ext fun u : U => Subtype.ext (by rw [cv]; simp)
    rw [this, mulEquivHaarChar_refl]⟩, fun s t => by
    have : c (s * t) = (c t).trans (c s) := ContinuousMulEquiv.ext fun u : U => Subtype.ext
      (by rw [ContinuousMulEquiv.trans_apply, cv, cv, cv, Subgroup.coe_mul]; group)
    simp only [this, mulEquivHaarChar_trans, mul_comm]⟩
  have cm : ∀ t, Measurable (c t) := fun t => (c t).continuous.measurable
  have e : ∀ t : M, δ t • ν.map (c t) = ν := fun t => mulEquivHaarChar_smul_map ν (c t)
  obtain ⟨V, hV, h1⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨K, hK, k1⟩ := exists_compact_mem_nhds (1 : U)
  have hL : IsCompact (Subtype.val ⁻¹' ((fun p : G × U => p.1 * p.2 * p.1⁻¹) '' V ×ˢ K) : Set U) :=
    hU.isClosedEmbedding_subtypeVal.isCompact_preimage ((hV.prod hK).image (by fun_prop))
  set L := (Subtype.val ⁻¹' ((fun p : G × U => p.1 * p.2 * p.1⁻¹) '' V ×ˢ K) : Set U)
  have p0 : ν K ≠ 0 := (measure_pos_of_mem_nhds ν k1).ne'
  have bd : ∀ t : M, t.1 ∈ V → δ t ≤ (ν L / ν K).toNNReal := fun t ht => by
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (ENNReal.div_ne_top hL.measure_lt_top.ne p0),
      ENNReal.le_div_iff_mul_le (Or.inl p0) (Or.inl hK.measure_lt_top.ne)]
    conv_rhs => rw [← e t, Measure.smul_apply, map_apply (cm t) hL.measurableSet]
    exact mul_le_mul_right (measure_mono fun x hx => mem_image_of_mem (fun p : G × U => p.1 * p.2 * p.1⁻¹) (mk_mem_prod ht hx)) _
  have d1 : δ ⟨n, (mM _).2 (nm n hn)⟩ = 1 := WhittakerFunctionals.char_one δ (B := (ν L / ν K).toNNReal) fun k => by
    obtain ⟨t, a, b⟩ := h _ (N.zpow_mem hn k) V h1
    let t' : M := ⟨t, (mM _).2 a⟩
    have := bd (t' * ⟨n, (mM _).2 (nm n hn)⟩ ^ k * t'⁻¹) (by simpa using b)
    rwa [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul] at this
  conv_rhs => rw [← e ⟨n, (mM _).2 (nm n hn)⟩, d1, one_smul]
  rw [lintegral_map (f := fun u : U => φ u) (mf.comp measurable_subtype_coe) (cm _)]; rfl
theorem act_left_mul_subgroup (le : U ≤ N) (ν : Measure N) [ν.IsMulLeftInvariant] :
    Act ν fun (u : U) (n : N) => (⟨u.1, le u.2⟩ * n : N) where
  ms := Continuous.measurable (by fun_prop)
  mp u := measurePreserving_mul_left ν _
  iv u x := Subtype.ext (by simp)
end UnitaryWhittaker.DualPairNonvanishing
end
end
section
open MeasureTheory Measure Topology Set
open scoped NNReal ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.DualPairNonvanishing
open SymplecticTransfer
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [T2Space G] {N U : Subgroup G}
theorem nonvan (hM : DeterminacyOfMoments) {κ : Type} [Fintype κ] (μ : Measure G) [μ.IsHaarMeasure] (hN : IsClosed (N : Set G))
    (hU : IsClosed (U : Set G)) (le : U ≤ N) (ν : Measure N) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (ν' : Measure U) [ν'.IsHaarMeasure] [ν'.IsMulRightInvariant] {β : G → ℝ≥0} (cb : Continuous β)
    (b : ∀ x, ∫⁻ u : U, β (u * x) ∂ν' = 1) {𝔪 H χ : G → ℂ} (cm : Continuous 𝔪) (cH : Continuous H)
    (cχ : Continuous χ) {p : G → κ → ℂ} (cp : Continuous p) (H0 : ∀ g, H g ≠ 0) (χ0 : ∀ g, χ g ≠ 0)
    (HU : ∀ u ∈ U, ∀ g, χ u * H (u * g) = H g) (χm : ∀ n ∈ N, ∀ n' ∈ N, χ (n * n') = χ n * χ n')
    (fib : ∀ g g', p g = p g' → g' * g⁻¹ ∈ U) (cw : Continuous fun g => ∫ n : N, 𝔪 (n * g) * (χ n)⁻¹ ∂ν)
    {g0 : G} (w0 : ∫ n : N, 𝔪 (n * g0) * (χ n)⁻¹ ∂ν ≠ 0)
    (hi : ∀ R : ℝ, Integrable (fun q : N × G => (β q.1 • (𝔪 q.2 * χ q.1 * H (q.1 * q.2))) *
      Real.exp (R * ‖p (q.1 * q.2)‖)) (ν.prod μ)) :
    ∃ P : MvPolynomial (κ ⊕ κ) ℂ, ∫ g, 𝔪 g * ∫ n : N, (β n • χ n) *
      (MvPolynomial.eval (Sum.elim (p (n * g)) (star (p (n * g)))) P * H (n * g)) ∂ν ∂μ ≠ 0 := by
  have := locallyCompactSpace_closed_subgroup hN
  have := locallyCompactSpace_closed_subgroup hU
  have := haar_inv_of_right ν
  have := haar_inv_of_right ν'
  by_contra! h0
  set w := fun g => ∫ n : N, 𝔪 (n * g) * (χ n)⁻¹ ∂ν with hw
  have χ1 : χ 1 = 1 := mul_left_cancel₀ (χ0 1) (by rw [← χm 1 N.one_mem 1 N.one_mem, mul_one, mul_one])
  have χi : ∀ n ∈ N, χ n⁻¹ = (χ n)⁻¹ := fun n hn =>
    eq_inv_of_mul_eq_one_left (by rw [← χm _ (N.inv_mem hn) _ hn, inv_mul_cancel, χ1])
  have wU : ∀ u ∈ U, ∀ g, w (u * g) = χ u * w g := fun u hu g => by
    simp only [hw]
    rw [← integral_const_mul, ← integral_mul_right_eq_self (fun n : N => χ u * (𝔪 (n * g) * (χ n)⁻¹)) ⟨u, le hu⟩]
    refine integral_congr_ae (.of_forall fun n => ?_)
    simp only [Subgroup.coe_mul, χm _ n.2 _ (le hu), mul_assoc]
    have := χ0 u; have := χ0 n
    field_simp
  let T := fun g => w g * H g
  have cT : Continuous T := cw.mul cH
  have TU : ∀ u ∈ U, ∀ g, T (u * g) = T g := fun u hu g => by
    simp only [T]; rw [wU u hu, ← HU u hu g]; ring
  let F := fun g => star (T g) / (1 + ‖T g‖ : ℝ)
  have pos : ∀ g, 0 < 1 + ‖T g‖ := fun g => by positivity
  have cF : Continuous F := cT.star.div (by fun_prop) fun g => by exact_mod_cast (pos g).ne'
  have FU : ∀ u ∈ U, ∀ g, F (u * g) = F g := fun u hu g => by simp only [F, TU u hu]
  have F1 : ∀ g, ‖F g‖ ≤ 1 := fun g => by
    simp only [F]
    rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (pos g).le, div_le_one (pos g)]; linarith
  have ft : F.FactorsThrough p := fun g g' e => by rw [← FU _ (fib g g' e) g]; simp
  let Gy : N × G → ℂ := fun q => β q.1 • (𝔪 q.2 * χ q.1 * H (q.1 * q.2))
  have cG : Continuous Gy := by fun_prop
  have cq : Continuous fun q : N × G => p (q.1 * q.2) := by fun_prop
  have z := hM κ _ (ν.prod μ) _ Gy cq.measurable hi (fun P => by
    obtain ⟨C, R, e⟩ := poly_le P
    have i : Integrable (fun q : N × G => Gy q * MvPolynomial.eval (Sum.elim (p (q.1 * q.2)) (star (p (q.1 * q.2)))) P)
        (ν.prod μ) := ((hi R).norm.const_mul C).mono' (cG.mul ((MvPolynomial.continuous_eval P).comp (continuous_pi
          fun i => by rcases i with i | i <;> simp <;> fun_prop))).aestronglyMeasurable (.of_forall fun q => by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (e _) (norm_nonneg _))
    rw [integral_prod_symm _ i, ← h0 P]
    refine integral_congr_ae (.of_forall fun g => ?_)
    simp only [← integral_const_mul, Gy, NNReal.smul_def, Complex.real_smul]
    congr 1; funext n; ring) _ (fac_meas cp cF ft) ⟨1, fun x => by
      by_cases h : ∃ g, p g = x
      · obtain ⟨g, rfl⟩ := h; rw [ft.extend_apply]; exact F1 g
      · rw [Function.extend_apply' _ _ _ h]; simp⟩
  simp only [ft.extend_apply] at z
  have i0 : Integrable (fun q => Gy q * F (q.1 * q.2)) (ν.prod μ) :=
    (hi 0).norm.mono' (cG.mul (by fun_prop)).aestronglyMeasurable (.of_forall fun q => by
      simp only [zero_mul, Real.exp_zero, Complex.ofReal_one, mul_one]
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (F1 _))
  let Ψ : N × G → ℂ := fun q => 𝔪 q.2 * χ q.1 * H (q.1 * q.2) * F (q.1 * q.2)
  have cΨ : Continuous Ψ := by fun_prop
  have ac : Act (ν.prod μ) fun (u : U) (q : N × G) => ((⟨u.1, le u.2⟩ * q.1 : N), q.2) :=
    ⟨Continuous.measurable (by fun_prop), fun u => ((act_left_mul_subgroup le ν).mp u).prod (MeasurePreserving.id μ),
      fun u q => Prod.ext ((act_left_mul_subgroup le ν).iv u q.1) rfl⟩
  obtain ⟨e1, e2⟩ := indep (ν := ν') ac (β := fun q => β q.1) (β' := fun q => β (q.1 * q.2)) (Ψ := Ψ)
    (Continuous.measurable (by fun_prop)) (Continuous.measurable (by fun_prop)) cΨ.measurable (fun q => b _)
    (fun q => by simpa [mul_assoc] using b (q.1 * q.2)) fun u q => by
      simp only [Ψ, Subgroup.coe_mul, mul_assoc u.1, FU _ u.2, χm _ (le u.2) _ q.1.2, ← HU _ u.2 (q.1 * q.2)]; ring
  simp only [Gy, smul_mul_assoc] at z i0
  replace e2 := e2 i0
  rw [z] at e1
  have sh : MeasurePreserving (fun q : N × G => (q.1, (q.1.1)⁻¹ * q.2)) (ν.prod μ) (ν.prod μ) :=
    (MeasurePreserving.id ν).skew_product (g := fun n g => (n.1)⁻¹ * g) (Continuous.measurable (by fun_prop))
      (.of_forall fun n => map_mul_left_eq_self μ _)
  have c2 : Continuous fun q : N × G => β (q.1 * q.2) • Ψ q := by fun_prop
  have e3 := (sh.integrable_comp c2.aestronglyMeasurable).2 e2
  rw [← sh.map_eq, integral_map sh.measurable.aemeasurable c2.aestronglyMeasurable] at e1
  have e4 := e3.integral_prod_right
  erw [integral_prod_symm _ e3] at e1
  let E : G → ℝ := fun g => β g * (‖T g‖ ^ 2 / (1 + ‖T g‖))
  have k : ∀ g, ∫ n : N, ((fun q : N × G => β (q.1 * q.2) • Ψ q) ∘ fun q : N × G => (q.1, (q.1.1)⁻¹ * q.2)) (n, g) ∂ν =
      E g := fun g => by
    rw [← integral_inv_eq_self]
    calc _ = ∫ n : N, (β g * H g * F g) * (𝔪 (n * g) * (χ n)⁻¹) ∂ν := by
          congr 1; funext n
          simp only [Function.comp, Ψ, mul_inv_cancel_left, Subgroup.coe_inv, inv_inv, inv_mul_cancel_left, χi _ n.2,
            NNReal.smul_def, Complex.real_smul]; ring
      _ = β g * ((T g * star (T g)) / (1 + ‖T g‖ : ℝ)) := by rw [integral_const_mul]; simp only [F, T]; ring
      _ = _ := by rw [RCLike.star_def, Complex.mul_conj']; simp [E]
  simp only [k] at e1 e4
  rw [integral_complex_ofReal, eq_comm, Complex.ofReal_eq_zero] at e1
  have cE : Continuous E := (NNReal.continuous_coe.comp cb).mul ((cT.norm.pow 2).div (by fun_prop) fun g => (pos g).ne')
  have E0 := (cE.ae_eq_iff_eq μ continuous_zero).1 ((integral_eq_zero_iff_of_nonneg
    (fun g => by simp only [E]; positivity) (by simpa using e4.re)).1 e1)
  · have : ∀ u : U, β (u * g0) = 0 := fun u => by
      have := congrFun E0 (u * g0)
      simp only [E, TU _ u.2, Pi.zero_apply, mul_eq_zero, div_eq_zero_iff, (pos g0).ne', or_false, NNReal.coe_eq_zero,
        pow_eq_zero_iff two_ne_zero, norm_eq_zero, T, H0 g0] at this
      exact this.resolve_right w0
    have := b g0
    simp_all
end UnitaryWhittaker.DualPairNonvanishing
end
end
section
open MeasureTheory Matrix Topology Filter
open scoped Kronecker NNReal ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.DualPairNonvanishing
open SymplecticTransfer LocalHarmonicAnalysis
variable {ι ι' κ : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype κ] [DecidableEq κ]
  {S : Matrix ι ι ℂ} {S' : Matrix ι' ι' ℂ}
theorem norm_e (g : UC (SplitHermitianForm₃ κ)) (x) : ‖gam ((mat g).toBlocks₁₂ * (mat g).toBlocks₁₁ᴴ) x‖ = 1 := by
  have iv := mat_mul_inv g
  rw [inv_blk] at iv
  conv_lhs at iv => rw [← fromBlocks_toBlocks (mat g)]
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂] at iv
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at iv
  have h : ((mat g).toBlocks₁₂ * (mat g).toBlocks₁₁ᴴ)ᴴ = (mat g).toBlocks₁₂ * (mat g).toBlocks₁₁ᴴ := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, ← neg_add_eq_zero, ← Matrix.mul_neg, iv.2.1]
  generalize (mat g).toBlocks₁₂ * (mat g).toBlocks₁₁ᴴ = Z at h
  have : star ((x ᵥ* Z) ⬝ᵥ star x) = (x ᵥ* Z) ⬝ᵥ star x := by
    rw [← star_dotProduct_star, star_vecMul, h, star_star, dotProduct_mulVec]
  rw [gam, ← Complex.conj_eq_iff_re.1 this, Complex.norm_exp]; simp
theorem w_cont (hS : IsHermitianInvolution S) {N : Subgroup (UC S)} (hN : IsClosed (N : Set (UC S))) (ν : Measure N) [ν.IsHaarMeasure]
    {𝔪 χ : UC S → ℂ} (cm : Continuous 𝔪) (cχ : Continuous χ) (n1 : ∀ n, ‖χ n‖ = 1) {C κ : ℝ}
    (hκ : 4 * (Fintype.card ι : ℝ) ^ 2 + 1 ≤ κ) (hb : ∀ g, ‖𝔪 g‖ ≤ C * nrm g ^ (-κ)) :
    Continuous fun g => ∫ n : N, 𝔪 (n * g) * (χ n)⁻¹ ∂ν := by
  have := locallyCompactSpace_closed_subgroup hN
  have χ0 : ∀ n, χ n ≠ 0 := fun n h => by simpa [h] using n1 n
  have ci : Continuous fun n => (χ n)⁻¹ := cχ.inv₀ χ0
  have C0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hb 1)) (Real.rpow_pos_of_pos (nrm_pos _) _)
  have k0 : 0 ≤ κ := le_trans (by positivity) hκ
  refine continuous_iff_continuousAt.2 fun g0 => continuousAt_of_dominated
    (bound := fun n : N => C * (cS S * (nrm g0 + 1)) ^ κ * nrm n.1 ^ (-κ))
    (.of_forall fun g => ((cm.comp (by fun_prop)).mul (ci.comp continuous_subtype_val)).aestronglyMeasurable) ?_
    (((stVol ι S hS).2.2 N hN ν inferInstance κ hκ).const_mul _) (.of_forall fun n => Continuous.continuousAt (by fun_prop))
  filter_upwards [nrm_cont.continuousAt.eventually (gt_mem_nhds (lt_add_one (nrm g0)))] with g hg
  refine .of_forall fun n => ?_
  rw [norm_mul, norm_inv, n1, inv_one, mul_one, mul_assoc]
  refine (hb _).trans (mul_le_mul_of_nonneg_left ?_ C0)
  have c1 : 0 < cS S := one_pos.trans_le one_le_cS
  have p0 := nrm_pos g0
  have : nrm n.1 / (cS S * (nrm g0 + 1)) ≤ nrm (n.1 * g) := by
    rw [div_le_iff₀ (by positivity)]
    calc nrm n.1 = nrm (n.1 * g * g⁻¹) := by simp
      _ ≤ _ := nrm_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left ((nrm_inv hS g).trans (by gcongr)) (nrm_pos _).le
  refine (Real.rpow_le_rpow_of_nonpos (div_pos (nrm_pos _) (by positivity)) this (by linarith)).trans_eq ?_
  rw [Real.div_rpow (nrm_pos _).le (by positivity), Real.rpow_neg (x := _ * _) (by positivity), div_inv_eq_mul, mul_comm]
theorem quot_int (hS : IsHermitianInvolution S) {N U : Subgroup (UC S)} (hN : IsClosed (N : Set (UC S))) (hU : IsClosed (U : Set (UC S)))
    (le : U ≤ N) (ν : Measure N) [ν.IsHaarMeasure] (ν' : Measure U) [ν'.IsHaarMeasure] [ν'.IsMulRightInvariant]
    {β : UC S → ℝ≥0} (cb : Continuous β) (b : ∀ x, ∫⁻ u : U, β (u * x) ∂ν' = 1) {y : N → ℝ} (cy : Continuous y)
    (y0 : ∀ n, 0 ≤ y n) {C : ℝ} {M : ℕ} (h : ∀ n : N, ∃ u ∈ U, nrm (u * n.1) ≤ C * (1 + y n) ^ M) :
    Integrable (fun n : N => (β n : ℝ) * (1 + y n) ^ (-((M * (4 * Fintype.card ι ^ 2 + 1) : ℕ) : ℝ))) ν := by
  have := locallyCompactSpace_closed_subgroup hN
  have := locallyCompactSpace_closed_subgroup hU
  have := haar_inv_of_right ν'
  set k : ℝ := 4 * (Fintype.card ι : ℝ) ^ 2 + 1 with hk
  have k0 : 0 ≤ k := by positivity
  have cn : Continuous fun g : UC S => nrm g ^ (-k) := nrm_cont.rpow_const fun g => .inl (nrm_pos g).ne'
  have cW : Continuous fun n : N => (1 + y n) ^ (-((M * (4 * Fintype.card ι ^ 2 + 1) : ℕ) : ℝ)) :=
    (continuous_const.add cy).rpow_const fun n => .inl (add_pos_of_pos_of_nonneg one_pos (y0 n)).ne'
  have cI : Continuous fun n : N => (β n : ℝ) * (1 + y n) ^ (-((M * (4 * Fintype.card ι ^ 2 + 1) : ℕ) : ℝ)) :=
    (NNReal.continuous_coe.comp (cb.comp continuous_subtype_val)).mul cW
  have C0 : 0 < C := by
    obtain ⟨u, -, e⟩ := h 1
    have := y0 1
    exact (pos_iff_pos_of_mul_pos ((nrm_pos _).trans_le e)).2 (by positivity)
  have m1 : Measurable fun u : U => ENNReal.ofReal (nrm u.1 ^ (-k) * C ^ (-k)) :=
    ((cn.comp continuous_subtype_val).mul continuous_const).measurable.ennreal_ofReal
  have u := unfold (ν := ν') (act_left_mul_subgroup le ν) (β := fun n => β n) (φ := fun n => .ofReal (nrm n.1 ^ (-k)))
    (Continuous.measurable (ENNReal.continuous_coe.comp (by fun_prop))) (cn.comp continuous_subtype_val).measurable.ennreal_ofReal
    (fun n => b _)
  have fin := ((stVol ι S hS).2.2 N hN ν inferInstance k le_rfl).lintegral_lt_top
  set c0 := ∫⁻ u : U, ENNReal.ofReal (nrm u.1 ^ (-k) * C ^ (-k)) ∂ν'
  have c1 : c0 ≠ 0 := by
    refine ((lintegral_pos_iff_support m1).2 ?_).ne'
    rw [Set.eq_univ_of_forall (s := Function.support _) fun u =>
      (ENNReal.ofReal_pos.2 (mul_pos (Real.rpow_pos_of_pos (nrm_pos _) _) (Real.rpow_pos_of_pos C0 _))).ne']
    exact isOpen_univ.measure_pos _ Set.univ_nonempty
  refine ⟨cI.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall fun n => by
    have := y0 n; positivity)).2 (ENNReal.lt_top_of_mul_ne_top_left (ne_top_of_le_ne_top (u ▸ fin).ne ?_) c1)⟩
  rw [← lintegral_mul_const _ cI.measurable.ennreal_ofReal]
  refine lintegral_mono fun n => ?_
  obtain ⟨u0, hu, e⟩ := h n
  have p := y0 n
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal, mul_assoc, ← lintegral_const_mul _ m1,
    ← lintegral_mul_right_eq_self (fun u : U => ENNReal.ofReal (nrm (⟨u.1, le u.2⟩ * n : N).1 ^ (-k))) ⟨u0, hu⟩]
  refine mul_le_mul_right (lintegral_mono fun u => ?_) _
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (Real.rpow_le_rpow_of_nonpos (nrm_pos _)
    (y := nrm u.1 * (C * (1 + y n) ^ M)) ?_ (by linarith)))
  · rw [Real.mul_rpow (nrm_pos _).le (by positivity), Real.mul_rpow C0.le (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
    push_cast; rw [← hk, mul_neg]; ring
  · simp only [Subgroup.coe_mul, mul_assoc]
    exact (nrm_mul _ _).trans (mul_le_mul_of_nonneg_left e (nrm_pos _).le)
theorem core (hA : ExistsPairIntegralFunctional) (hM : DeterminacyOfMoments) (hS : IsHermitianInvolution S) (hS' : IsHermitianInvolution S') (O : OscillatorRepresentation κ) (Q : Matrix (κ ⊕ κ) (ι × ι') ℂ)
    (em : UC S × UC S' →* UC (SplitHermitianForm₃ κ)) (q1 : Q * Qᴴ = 1) (q2 : Qᴴ * Q = 1)
    (he : ∀ p, mat (em p) = Q * (mat p.1 ⊗ₖ mat p.2) * Qᴴ) (ce : Continuous em) {Ce : ℝ}
    (ne : ∀ g, nrm (em (g, 1)) ≤ Ce * nrm g) (z : κ → Prop) [DecidablePred z] (hz : ∀ g, LowerLeftColumnsVanish z (em (g, 1)))
    {N U : Subgroup (UC S)} (hU : IsClosed (U : Set (UC S))) (le : U ≤ N) (nm : ∀ n ∈ N, ∀ x, x ∈ U ↔ n * x * n⁻¹ ∈ U)
    (ct : ∀ n ∈ N, ∀ V ∈ 𝓝 (1 : UC S), ∃ t, (∀ x, x ∈ U ↔ t * x * t⁻¹ ∈ U) ∧ t * n * t⁻¹ ∈ V)
    (hd : ∀ n ∈ N, (mat (em (n, 1))).toBlocks₂₁ = 0 ∧ (mat (em (n, 1))).toBlocks₁₁.det = 1) (M : ℕ) :
    ∃ r r1 : ℝ, 0 ≤ r ∧ ∀ (N' : Subgroup (UC S')) (χ' : UC S' → ℂ) (χ : UC S → ℂ) (x : κ → ℂ), IsCh N χ →
      (∀ g g', pz z (em (g, 1)) x = pz z (em (g', 1)) x → g' * g⁻¹ ∈ U) → (∀ u ∈ U, Fix x (em (u, 1)) (χ u)⁻¹) →
      (∃ C, ∀ n ∈ N, ∃ u ∈ U, nrm (u * n) ≤ C * (1 + ‖pz z (em (n, 1)) x‖) ^ M) →
      (∀ h ∈ N', ∃ n ∈ N, Fix x (em (n, h)) ((χ' h)⁻¹ * (χ n)⁻¹)) → ∃ P : Pair S S' N' χ' r,
      ∀ (σ : URep (UC S)) (k : ℝ), Decay σ k → r1 ≤ k → Gen σ N χ → ∃ u u' φ, IsKFiniteVector₃ (ur σ) u ∧ IsKFiniteVector₃ (ur σ) u' ∧
        ∀ μ : Measure (UC S), μ.IsHaarMeasure → ∫ g, starRingEnd ℂ (σ.co u u' g) * P.lam (P.F φ (g, 1)) ∂μ ≠ 0 := by
  set A := M * (4 * Fintype.card ι ^ 2 + 1)
  obtain ⟨r, r0, hP⟩ := hA ι ι' κ S S' hS hS' O Q em q1 q2 he A
  obtain ⟨r1, gr⟩ := O.grow A
  refine ⟨r, |r1| + 4 * (Fintype.card ι : ℝ) ^ 2 + 1, r0, fun N' χ' χ x ⟨hN, cχ, n1, χm, hr⟩ fib fu ⟨C, hC⟩ fn => ?_⟩
  have := locallyCompactSpace_closed_subgroup hN
  have := locallyCompactSpace_closed_subgroup hU
  let ν : Measure N := Measure.haar
  let ν' : Measure U := Measure.haar
  have := hr ν inferInstance
  have := WhittakerFunctionals.right_of_contract hU (fun u hu => ct u (le hu)) ν'
  have := haar_inv_of_right ν'
  obtain ⟨β, cb, b⟩ := WhittakerFunctionals.inBruhat _ U hU ν' inferInstance inferInstance
  have χ0 : ∀ n, χ n ≠ 0 := fun n h => by simpa [h] using n1 n
  let y : N → κ → ℂ := fun n => x ᵥ* (mat (em (n, 1))).toBlocks₁₁
  let e : N → ℂ := fun n => gam ((mat (em (n, 1))).toBlocks₁₂ * (mat (em (n, 1))).toBlocks₁₁ᴴ) x
  have cm : ∀ I J, Continuous fun g : UC S => mat (em (g, 1)) I J := fun I J =>
    (continuous_unitary_mat.comp (ce.comp (by fun_prop))).matrix_elem I J
  have cv : Continuous fun g : UC S => x ᵥ* (mat (em (g, 1))).toBlocks₁₁ := continuous_pi fun i => by
    simp only [vecMul, dotProduct, toBlocks₁₁, of_apply]; fun_prop
  have cy : Continuous y := cv.comp continuous_subtype_val
  have cE : Continuous e := by
    simp only [e, gam, vecMul, dotProduct, toBlocks₁₁, toBlocks₁₂, mul_apply, conjTranspose_apply, of_apply]; fun_prop
  have ev : ∀ (n : N) (f : PolynomialGaussianSpace κ) g h, (O.Ω (em (n * g, h)) f).1 x = e n * (O.Ω (em (g, h)) f).1 (y n) := fun n f g h => by
    rw [show (n * g, h) = (n.1, 1) * (g, h) by simp, map_mul, map_mul, Module.End.mul_apply, O.ΩP _ _ (hd _ n.2).1,
      (hd _ n.2).2, star_one, one_mul]
  have I := quot_int hS hN hU le ν ν' cb b cy.norm (fun _ => norm_nonneg _) (C := |C|) (M := M) fun n => by
    obtain ⟨u, hu, a⟩ := hC n n.2
    refine ⟨u, hu, a.trans ?_⟩
    have : ‖pz z (em (n, 1)) x‖ ≤ ‖y n‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
      unfold pz; split_ifs; exacts [norm_le_pi_norm (y n) i, by simp]
    gcongr; exact le_abs_self C
  have cΦ : ∀ (f : PolynomialGaussianSpace κ) h, Continuous fun g => (O.Ω (em (g, h)) f).1 x := fun f h =>
    (O.cont2 f).comp (f := fun g => (em (g, h), x)) (by fun_prop)
  have ΦU : ∀ (f : PolynomialGaussianSpace κ) h, ∀ u ∈ U, ∀ g, χ u * (O.Ω (em (u * g, h)) f).1 x = (O.Ω (em (g, h)) f).1 x :=
    fun f h u hu g => by
      rw [show (u * g, h) = (u, 1) * (g, h) by simp, map_mul, (fu u hu).ev, mul_inv_cancel_left₀ (χ0 u)]
  obtain ⟨P, hP⟩ := hP N' χ' N ν y (fun n => (β n • χ n) * e n) cy.measurable (Continuous.measurable (by fun_prop))
    (I.congr (.of_forall fun n => by simp only [norm_mul, e, norm_e, NNReal.smul_def, norm_smul, n1, mul_one, NNReal.norm_eq]; rfl)) fun f g h h0 hh => by
      simp only [mul_assoc, ← ev, smul_mul_assoc]
      obtain ⟨n0, m0, fx⟩ := fn h0 hh
      rw [← integral_mul_left_eq_self _ (⟨n0, m0⟩ : N), (indep (ν := ν') (act_left_mul_subgroup le ν) (β := fun n => β n)
        (β' := fun n => β (n0 * n)) (Ψ := fun n => χ n * (O.Ω (em (n * g, h)) f).1 x)
        (Continuous.measurable (by fun_prop)) (Continuous.measurable (by fun_prop))
        (Continuous.measurable ((cχ.comp continuous_subtype_val).mul ((cΦ f h).comp (by fun_prop)))) (fun n => b _)
        (fun n => by
          rw [← b (n0 * n), ← conj_inv hU nm ct ν' m0 (φ := fun u => β (u * (n0 * n))) (by fun_prop)]
          simp [mul_assoc]) fun u n => by
          rw [Subgroup.coe_mul, χm _ (le u.2) _ n.2, mul_assoc u.1, ← ΦU f h u u.2 (n * g)]; ring).1, ← integral_const_mul]
      congr 1; funext n
      rw [Subgroup.coe_mul, χm _ m0 _ n.2, show (n0 * n * g, h0 * h) = (n0, h0) * (n * g, h) by simp [mul_assoc], map_mul,
        fx.ev]
      have := χ0 n0
      simp only [NNReal.smul_def, Complex.real_smul]; field_simp
  refine ⟨P, fun σ k dec hk ⟨u, u', ku, ku', g0, w0⟩ => ?_⟩
  obtain ⟨D, hD⟩ := dec u u' ku ku'
  have c𝔪 : Continuous fun g => starRingEnd ℂ (σ.co u u' g) :=
    Complex.continuous_conj.comp (continuous_const.inner (σ.cont u))
  have hD' : ∀ g, ‖starRingEnd ℂ (σ.co u u' g)‖ ≤ D * nrm g ^ (-k) := fun g => by rw [RCLike.norm_conj]; exact hD g
  have cp : Continuous fun g : UC S => pz z (em (g, 1)) x := continuous_pi fun i => by
    unfold pz; split_ifs; exacts [(continuous_apply i).comp cv, continuous_const]
  obtain ⟨f1, ga⟩ := gauss O z
  obtain ⟨C1, h1⟩ := gr f1
  obtain ⟨p, hp⟩ := nonvan hM (Measure.haar : Measure (UC S)) hN hU le ν ν' cb b c𝔪 (cΦ (DualPairNonvanishing.g0 κ) 1) cχ cp
    (fun g => g0_ne O _ _) χ0 (ΦU _ 1) χm fib (w_cont hS hN ν c𝔪 cχ n1 (by linarith [abs_nonneg r1]) hD')
    (w0 ν inferInstance) fun R => by
      obtain ⟨C2, h2⟩ := ga R
      refine ((I.mul_prod (integrable_nrm_rpow_neg hS Measure.haar (κ := k - |r1|) (by linarith))).const_mul
        (|D| * |C2| * |C1| * |Ce| ^ |r1|)).mono' (Continuous.aestronglyMeasurable ?_) (.of_forall fun q => ?_)
      · have cq : Continuous fun q : N × UC S => q.1.1 * q.2 := by fun_prop
        exact ((cb.comp (by fun_prop)).smul (((c𝔪.comp continuous_snd).mul (cχ.comp (by fun_prop))).mul
          ((cΦ (DualPairNonvanishing.g0 κ) 1).comp cq))).mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
            (continuous_const.mul (cp.comp cq).norm)))
      · have a := h2 _ (hz (q.1 * q.2)) x
        have a1 := h1 (em (q.2, 1)) (y q.1)
        have p1 := nrm_pos q.2
        have a2 : nrm (em (q.2, 1)) ^ r1 ≤ |Ce| ^ |r1| * nrm q.2 ^ |r1| := by
          rw [← Real.mul_rpow (abs_nonneg _) p1.le]
          exact (Real.rpow_le_rpow_of_exponent_le (one_le_nrm _) (le_abs_self _)).trans
            (Real.rpow_le_rpow (nrm_pos _).le ((ne _).trans (by gcongr; exact le_abs_self _)) (abs_nonneg _))
        rw [ev _ f1, norm_mul, norm_e, one_mul] at a
        have p2 := nrm_pos (em (q.2, 1))
        rw [norm_mul, NNReal.smul_def, norm_smul, norm_mul, norm_mul, n1, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, NNReal.norm_eq, mul_assoc, mul_assoc, neg_sub, sub_eq_add_neg,
          Real.rpow_add p1]
        calc _ ≤ (β q.1 : ℝ) * ((|D| * nrm q.2 ^ (-k)) * (|C2| * (|C1| * (|Ce| ^ |r1| * nrm q.2 ^ |r1|) *
              (1 + ‖y q.1‖) ^ (-(A : ℝ))))) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul ((hD' _).trans (by gcongr; exact le_abs_self _))
                (a.trans (mul_le_mul (le_abs_self _) (a1.trans ?_) (norm_nonneg _) (abs_nonneg _)))
                (by positivity) (by positivity)) (by positivity)
              gcongr; exact le_abs_self _
          _ = _ := by ring
  obtain ⟨f, hf, ef⟩ := poly_ex O z p
  obtain ⟨φ, hφ⟩ := hP f hf
  refine ⟨u, u', φ, ku, ku', fun μ hμ => ?_⟩
  simp only [hφ, mul_assoc, ← ev]
  simp only [ef _ (hz _)]
  rw [Measure.isMulLeftInvariant_eq_smul μ Measure.haar, integral_smul_nnreal_measure]
  exact smul_ne_zero (Measure.haarScalarFactor_pos_of_isHaarMeasure _ _).ne' hp
end UnitaryWhittaker.DualPairNonvanishing
end
end
