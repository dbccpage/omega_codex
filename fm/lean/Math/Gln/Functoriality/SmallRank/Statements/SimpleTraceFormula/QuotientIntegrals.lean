import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.Traces
section
open scoped Topology ENNReal
open MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
class LG (H : Type) [Group H] [TopologicalSpace H] [MeasurableSpace H] : Prop extends
  IsTopologicalGroup H, LocallyCompactSpace H, T2Space H, SecondCountableTopology H, BorelSpace H
class IsTwoSidedHaarMeasure {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] (μ : Measure H) : Prop extends
  μ.IsHaarMeasure, μ.IsMulRightInvariant, μ.IsInvInvariant
section defs
variable {T H : Type} [Group T] [MeasurableSpace T] [Group H] [MeasurableSpace H]
def IsBruhatFunction (i : T →* H) (ν : Measure T) (a : H → ℝ≥0∞) : Prop := Measurable a ∧ ∀ x, ∫⁻ t, a (i t * x) ∂ν = 1
def qm (i : T →* H) (ν : Measure T) (μ : Measure H) : Measure H := μ.withDensity (Classical.epsilon (IsBruhatFunction i ν))
def Inv {X : Type} (i : T →* H) (F : H → X) : Prop := ∀ t x, F (i t * x) = F x
def CptMod [TopologicalSpace H] (i : T →* H) (S : Set H) : Prop := ∃ Q, IsCompact Q ∧ ∀ x ∈ S, ∃ t, ∃ q ∈ Q, x = i t * q
def IsTwistedConjProperMod [TopologicalSpace H] (i : T →* H) (θ : H → H) (δ : H) : Prop :=
  ∀ Q, IsCompact Q → CptMod i {x | (θ x)⁻¹ * δ * x ∈ Q}
def TwistedOrbitalIntegral₂ (i : T →* H) (ν : Measure T) (μ : Measure H) (θ : H → H) (δ : H) (φ : H → ℂ) : ℂ :=
  ∫ x, φ ((θ x)⁻¹ * δ * x) ∂qm i ν μ
def cvF [TopologicalSpace H] (μ : Measure H) : ∀ m, (Fin (m + 1) → H → ℂ) → H → ℂ
  | 0, φ => φ 0
  | m + 1, φ => fun g => ∫ y, φ (Fin.last _) y * cvF μ m (Fin.init φ) (y⁻¹ * g) ∂μ
end defs
def Emb (P : ∀ (T H : Type) [Group T] [TopologicalSpace T] [MeasurableSpace T] [LG T] [Group H] [TopologicalSpace H]
    [MeasurableSpace H] [LG H] (ν : Measure T) [IsTwoSidedHaarMeasure ν] (μ : Measure H) [IsTwoSidedHaarMeasure μ], (T →* H) → Prop) : Prop :=
  ∀ (T H : Type) [Group T] [TopologicalSpace T] [MeasurableSpace T] [LG T] [Group H] [TopologicalSpace H]
    [MeasurableSpace H] [LG H] (ν : Measure T) [IsTwoSidedHaarMeasure ν] (μ : Measure H) [IsTwoSidedHaarMeasure μ] (i : T →* H),
    Topology.IsClosedEmbedding i → P T H ν μ i
def QuotientIntegralExistence : Prop := Emb fun T H _ _ _ _ _ _ _ _ ν _ μ _ i => (∃ a, IsBruhatFunction i ν a) ∧
  (∀ a, IsBruhatFunction i ν a → (∀ F : H → ℝ≥0∞, Measurable F → Inv i F → ∫⁻ x, F x ∂qm i ν μ = ∫⁻ x, F x ∂μ.withDensity a) ∧
    ∀ F : H → ℂ, Measurable F → Inv i F → (Integrable F (qm i ν μ) ↔ Integrable F (μ.withDensity a)) ∧
      ∫ x, F x ∂qm i ν μ = ∫ x, F x ∂μ.withDensity a) ∧
  (∀ F : H → ℂ, Measurable F → Inv i F → (∃ C, ∀ x, ‖F x‖ ≤ C) → CptMod i {x | F x ≠ 0} → Integrable F (qm i ν μ)) ∧
  (∀ F : H → ℂ, Continuous F → Inv i F → (∀ x, 0 ≤ (F x).re ∧ (F x).im = 0) → Integrable F (qm i ν μ) →
    ∫ x, F x ∂qm i ν μ = 0 → F = 0) ∧
  (∀ f : H → ℂ, Measurable f → Integrable f μ → Integrable (fun x => ∫ t, f (i t * x) ∂ν) (qm i ν μ) ∧
    ∫ x, ∫ t, f (i t * x) ∂ν ∂qm i ν μ = ∫ x, f x ∂μ) ∧
  ∀ (Λ : Subgroup T) [Countable Λ] (E : Set T) (D : Set H), IsFundamentalDomain Λ E ν →
    IsFundamentalDomain (Λ.map i) D μ →
    (∀ F : H → ℝ≥0∞, Measurable F → Inv i F → ∫⁻ x in D, F x ∂μ = ν E * ∫⁻ x, F x ∂qm i ν μ) ∧
    ∀ F : H → ℂ, Measurable F → Inv i F → Integrable F (qm i ν μ) → ν E < ⊤ →
      IntegrableOn F D μ ∧ ∫ x in D, F x ∂μ = ν.real E * ∫ x, F x ∂qm i ν μ
def QuotientIntegralTransport : Prop := Emb fun T H _ _ _ _ _ _ _ _ ν _ μ _ i => Emb fun T' H' _ _ _ _ _ _ _ _ ν' _ μ' _ i' =>
  (∀ (s : T ≃ᵐ T') (e : H ≃ᵐ H') (c c' : NNReal), c ≠ 0 → c' ≠ 0 → ν.map s = c • ν' → μ.map e = c' • μ' →
    (∀ t x, e (i t * x) = i' (s t) * e x) → ∀ F : H' → ℂ, Measurable F → Inv i' F →
    (Integrable (F ∘ e) (qm i ν μ) ↔ Integrable F (qm i' ν' μ')) ∧
    (c : ℂ) * ∫ x, F (e x) ∂qm i ν μ = c' * ∫ x, F x ∂qm i' ν' μ') ∧
  (∀ (s : T ≃ᵐ T') (j : H →* H') (β : H' → ℝ), ν.map s = ν' → Continuous j → (∀ t, j (i t) = i' (s t)) →
    Measurable β → (∀ x, 0 ≤ β x) → Integrable β μ' → ∀ (F : H → ℂ) (F' : H' → ℂ), Measurable F → Inv i F →
    Integrable F (qm i ν μ) → Measurable F' → (∀ x, F' x = ∫ g, F g * β ((j g)⁻¹ * x) ∂μ) →
    Integrable F' (qm i' ν' μ') ∧ ∫ x, F' x ∂qm i' ν' μ' = (∫ x, β x ∂μ' : ℝ) * ∫ x, F x ∂qm i ν μ) ∧
  ∀ (F : H → ℂ) (F' : H' → ℂ), Measurable F → Inv i F → Measurable F' → Inv i' F' →
    Integrable F (qm i ν μ) → Integrable F' (qm i' ν' μ') →
    Integrable (fun x : H × H' => F x.1 * F' x.2) (qm (i.prodMap i') (ν.prod ν') (μ.prod μ')) ∧
    ∫ x, F x.1 * F' x.2 ∂qm (i.prodMap i') (ν.prod ν') (μ.prod μ') = (∫ x, F x ∂qm i ν μ) * ∫ x, F' x ∂qm i' ν' μ'
def QuotientIntegralProduct : Prop := ∀ (ι : Type) [Fintype ι] (T H : ι → Type) [∀ k, Group (T k)] [∀ k, TopologicalSpace (T k)]
  [∀ k, MeasurableSpace (T k)] [∀ k, LG (T k)] [∀ k, Group (H k)] [∀ k, TopologicalSpace (H k)]
  [∀ k, MeasurableSpace (H k)] [∀ k, LG (H k)] (ν : ∀ k, Measure (T k)) [∀ k, IsTwoSidedHaarMeasure (ν k)] (μ : ∀ k, Measure (H k))
  [∀ k, IsTwoSidedHaarMeasure (μ k)] (i : ∀ k, T k →* H k), (∀ k, Topology.IsClosedEmbedding (i k)) → ∀ (F : ∀ k, H k → ℂ),
  (∀ k, Measurable (F k) ∧ Inv (i k) (F k) ∧ Integrable (F k) (qm (i k) (ν k) (μ k))) →
  ∀ j : (∀ k, T k) →* ∀ k, H k, (∀ t k, j t k = i k (t k)) →
  Integrable (fun x => ∏ k, F k (x k)) (qm j (Measure.pi ν) (Measure.pi μ)) ∧
    ∫ x, ∏ k, F k (x k) ∂qm j (Measure.pi ν) (Measure.pi μ) = ∏ k, ∫ x, F k x ∂qm (i k) (ν k) (μ k)
def OrbitalIntegralCyclicShift : Prop := Emb fun T H _ _ _ _ _ _ _ _ ν _ μ _ i => ∀ (m : ℕ) (δ : Fin (m + 1) → H) (γ : H)
  (j : T →* (Fin (m + 1) → H)), (∀ t k, j t k = i t) → (∀ t k, Commute (δ k) (i t)) →
  γ = (List.ofFn δ).reverse.prod → IsTwistedConjProperMod i id γ → IsTwistedConjProperMod j (fun x k => x (k + 1)) δ ∧
  ∀ φ : Fin (m + 1) → H → ℂ, (∀ k, Continuous (φ k) ∧ HasCompactSupport (φ k)) →
    Continuous (cvF μ m φ) ∧ HasCompactSupport (cvF μ m φ) ∧
    TwistedOrbitalIntegral₂ j ν (Measure.pi fun _ => μ) (fun x k => x (k + 1)) δ (fun x => ∏ k, φ k (x k)) = TwistedOrbitalIntegral₂ i ν μ id γ (cvF μ m φ)
def GeometricSideExpansion : Prop := ∀ (H : Type) [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H] (μ : Measure H) [IsTwoSidedHaarMeasure μ]
  (Γ : Subgroup H) [Countable Γ] (D : Set H), IsFundamentalDomain Γ D μ → ∀ (θ : H →* H), Continuous θ →
  (∀ γ ∈ Γ, θ γ ∈ Γ) → ∀ φ : H → ℂ, Measurable φ → ∀ (ι : Type) [Fintype ι] (T : ι → Type) [∀ k, Group (T k)]
  [∀ k, TopologicalSpace (T k)] [∀ k, MeasurableSpace (T k)] [∀ k, LG (T k)] (ν : ∀ k, Measure (T k)) [∀ k, IsTwoSidedHaarMeasure (ν k)]
  (i : ∀ k, T k →* H) (Λ : ∀ k, Subgroup (T k)) (E : ∀ k, Set (T k)) (δ : ι → H),
  (∀ k, Topology.IsClosedEmbedding (i k) ∧ IsFundamentalDomain (Λ k) (E k) (ν k) ∧ ν k (E k) < ⊤ ∧ δ k ∈ Γ ∧
    (∀ t, (θ (i k t))⁻¹ * δ k * i k t = δ k) ∧
    (∀ b, b ∈ (Λ k).map (i k) ↔ b ∈ Γ ∧ (θ b)⁻¹ * δ k * b = δ k) ∧
    Integrable (fun x => φ ((θ x)⁻¹ * δ k * x)) (qm (i k) (ν k) μ)) →
  (∀ k k', ∀ b ∈ Γ, (θ b)⁻¹ * δ k * b = δ k' → k = k') →
  (∀ γ ∈ Γ, ∀ x, φ ((θ x)⁻¹ * γ * x) ≠ 0 → ∃ k, ∃ b ∈ Γ, γ = (θ b)⁻¹ * δ k * b) →
  ∫ x in D, ∑' γ : Γ, φ ((θ x)⁻¹ * γ * x) ∂μ = ∑ k, (ν k).real (E k) * TwistedOrbitalIntegral₂ (i k) (ν k) μ θ (δ k) φ
end SimpleTraceFormula
end
end
section
open scoped Topology ENNReal
open MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
section
variable {H H' : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H]
  [Group H'] [TopologicalSpace H'] [MeasurableSpace H'] [LG H']
instance LG.prod : LG (H × H') := {}
theorem LG.sub (Λ : Subgroup H) (h : IsClosed (Λ : Set H)) : LG Λ :=
  have := h.locallyCompactSpace
  { toLocallyCompactSpace := this }
theorem IsTwoSidedHaarMeasure.of_right (μ : Measure H) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] : IsTwoSidedHaarMeasure μ := by
  have : μ.inv.IsHaarMeasure := {}
  have hc := Measure.isMulLeftInvariant_eq_smul μ.inv μ
  set c := Measure.haarScalarFactor μ.inv μ
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : H)
  have h0 : μ (K ∩ K⁻¹) ≠ 0 := (Measure.measure_pos_of_mem_nhds μ (inter_mem hK1 (inv_mem_nhds_one H hK1))).ne'
  have h1 : μ (K ∩ K⁻¹) ≠ ⊤ := ((measure_mono Set.inter_subset_left).trans_lt hK.measure_lt_top).ne
  have e : μ.inv (K ∩ K⁻¹) = μ (K ∩ K⁻¹) := by
    rw [Measure.inv_apply]; simp [Set.inter_comm]
  rw [hc, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at e
  have : (c : ℝ≥0∞) = 1 := (ENNReal.mul_left_inj h0 h1).1 (by rw [e, one_mul])
  have : c = 1 := by exact_mod_cast this
  have : μ.IsInvInvariant := ⟨by rw [hc, this, one_smul]⟩
  exact {}
instance IsTwoSidedHaarMeasure.prod (μ : Measure H) [IsTwoSidedHaarMeasure μ] (μ' : Measure H') [IsTwoSidedHaarMeasure μ'] : IsTwoSidedHaarMeasure (μ.prod μ') := IsTwoSidedHaarMeasure.of_right _
instance IsTwoSidedHaarMeasure.smul (μ : Measure H) [IsTwoSidedHaarMeasure μ] (c : NNReal) [NeZero c] : IsTwoSidedHaarMeasure (c • μ) :=
  have := Measure.IsHaarMeasure.nnreal_smul μ (NeZero.ne c)
  IsTwoSidedHaarMeasure.of_right _
theorem IsTwoSidedHaarMeasure.ex (h : ∃ μ : Measure H, μ.IsHaarMeasure ∧ μ.IsMulRightInvariant) : ∃ μ : Measure H, IsTwoSidedHaarMeasure μ :=
  let ⟨μ, _, _⟩ := h; ⟨μ, IsTwoSidedHaarMeasure.of_right μ⟩
end
theorem IsTwoSidedHaarMeasure.of_comm {H : Type} [CommGroup H] [TopologicalSpace H] [MeasurableSpace H] [LG H] (μ : Measure H)
    [μ.IsHaarMeasure] : IsTwoSidedHaarMeasure μ := IsTwoSidedHaarMeasure.of_right μ
theorem IsTwoSidedHaarMeasure.of_comm' {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H] (μ : Measure H)
    [μ.IsHaarMeasure] (h : ∀ x y : H, x * y = y * x) : IsTwoSidedHaarMeasure μ :=
  have : μ.IsMulRightInvariant := ⟨fun g => by simpa only [h _ g] using map_mul_left_eq_self μ g⟩
  IsTwoSidedHaarMeasure.of_right μ
section
variable {ι : Type} [Fintype ι] {H : ι → Type} [∀ k, Group (H k)] [∀ k, TopologicalSpace (H k)]
  [∀ k, MeasurableSpace (H k)] [∀ k, LG (H k)]
instance LG.pi : LG (∀ k, H k) := {}
instance IsTwoSidedHaarMeasure.pi (μ : ∀ k, Measure (H k)) [∀ k, IsTwoSidedHaarMeasure (μ k)] : IsTwoSidedHaarMeasure (Measure.pi μ) := {}
end
end SimpleTraceFormula
end
end
section
open scoped Topology ENNReal
open MeasureTheory Filter Function
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.BruhatQuotientIntegral
section gen
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {m : Measure X} {m' : Measure Y}
theorem of_map {F : X → ℂ} {F' : Y → ℂ} (hF : Measurable F) (hF' : Measurable F') {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : m.map F = c • m'.map F') : (Integrable F' m' → Integrable F m) ∧ (c ≠ 0 → Integrable F m → Integrable F' m') ∧
    ∫ x, F x ∂m = c.toReal * ∫ x, F' x ∂m' := by
  have e := integrable_map_measure (g := id) (μ := m) aestronglyMeasurable_id hF.aemeasurable
  have e' := integrable_map_measure (g := id) (μ := m') aestronglyMeasurable_id hF'.aemeasurable
  simp only [id_comp] at e e'
  refine ⟨fun h' => e.1 (h ▸ (e'.2 h').smul_measure hc),
    fun c0 h' => e'.1 ((integrable_smul_measure c0 hc).1 (h ▸ e.2 h')), ?_⟩
  have := integral_map (f := id) (μ := m) hF.aemeasurable aestronglyMeasurable_id
  have t' := integral_map (f := id) (μ := m') hF'.aemeasurable aestronglyMeasurable_id
  simp only [id] at this t'
  rw [← this, ← t', h, integral_smul_measure, Complex.real_smul]
theorem map_of_lint {F : X → ℂ} {F' : Y → ℂ} (hF : Measurable F) (hF' : Measurable F') {c : ℝ≥0∞}
    (h : ∀ g : ℂ → ℝ≥0∞, Measurable g → ∫⁻ x, g (F x) ∂m = c * ∫⁻ x, g (F' x) ∂m') : m.map F = c • m'.map F' := by
  ext s hs
  have mg : Measurable (s.indicator (1 : ℂ → ℝ≥0∞)) := measurable_one.indicator hs
  rw [Measure.smul_apply, ← lintegral_indicator_one hs, ← lintegral_indicator_one hs, lintegral_map mg hF,
    lintegral_map mg hF', h _ mg, smul_eq_mul]
theorem of_lint {F : X → ℂ} {F' : Y → ℂ} (hF : Measurable F) (hF' : Measurable F') {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ∀ g : ℂ → ℝ≥0∞, Measurable g → ∫⁻ x, g (F x) ∂m = c * ∫⁻ x, g (F' x) ∂m') :
    (Integrable F' m' → Integrable F m) ∧ (c ≠ 0 → Integrable F m → Integrable F' m') ∧
    ∫ x, F x ∂m = c.toReal * ∫ x, F' x ∂m' := of_map hF hF' hc (map_of_lint hF hF' h)
end gen
variable {T H : Type} [Group T] [TopologicalSpace T] [MeasurableSpace T] [LG T] [Group H] [TopologicalSpace H]
  [MeasurableSpace H] [LG H] {ν : Measure T} [IsTwoSidedHaarMeasure ν] {μ : Measure H} [IsTwoSidedHaarMeasure μ] {i : T →* H}
theorem measurable_hom_mul (hi : Continuous i) : Measurable fun p : H × T => i p.2 * p.1 := Continuous.measurable (by fun_prop)
theorem mact' (hi : Continuous i) : Measurable fun p : H × T => (i p.2)⁻¹ * p.1 := Continuous.measurable (by fun_prop)
theorem measurable_lintegral_left_translate (hi : Continuous i) {b : H → ℝ≥0∞} (hb : Measurable b) : Measurable fun x => ∫⁻ t, b (i t * x) ∂ν :=
  (hb.comp (measurable_hom_mul hi)).lintegral_prod_right'
theorem swap (hi : Continuous i) {G a b : H → ℝ≥0∞} (hG : Measurable G) (iG : Inv i G) (ha : Measurable a)
    (hb : Measurable b) :
    ∫⁻ x, G x * a x * ∫⁻ t, b (i t * x) ∂ν ∂μ = ∫⁻ x, G x * b x * ∫⁻ t, a (i t * x) ∂ν ∂μ := by
  have m1 : ∀ {c : H → ℝ≥0∞}, Measurable c → ∀ x, Measurable fun t => c (i t * x) := fun hc x =>
    hc.comp (Continuous.measurable (by fun_prop))
  have e1 : ∀ x, G x * a x * ∫⁻ t, b (i t * x) ∂ν = ∫⁻ t, G x * a x * b (i t * x) ∂ν := fun x =>
    (lintegral_const_mul _ (m1 hb x)).symm
  have e2 : ∀ x, G x * b x * ∫⁻ t, a (i t * x) ∂ν = ∫⁻ t, G x * b x * a ((i t)⁻¹ * x) ∂ν := fun x => by
    rw [← lintegral_const_mul _ (m1 ha x), ← lintegral_inv_eq_self]; simp only [map_inv]
  simp only [e1, e2]
  rw [lintegral_lintegral_swap (μ := μ), lintegral_lintegral_swap (μ := μ)]
  · refine lintegral_congr fun t => ?_
    rw [← lintegral_mul_left_eq_self (fun x => G x * b x * a ((i t)⁻¹ * x)) (i t)]
    refine lintegral_congr fun x => ?_
    simp only [iG t x, inv_mul_cancel_left]; ring
  · exact (((hG.mul hb).comp measurable_fst).mul (ha.comp (mact' hi))).aemeasurable
  · exact (((hG.mul ha).comp measurable_fst).mul (hb.comp (measurable_hom_mul hi))).aemeasurable
theorem bru_epsilon {a : H → ℝ≥0∞} (ha : IsBruhatFunction i ν a) : IsBruhatFunction i ν (Classical.epsilon (IsBruhatFunction i ν)) :=
  Classical.epsilon_spec ⟨a, ha⟩
theorem lint_wd {a G : H → ℝ≥0∞} (ha : Measurable a) (hG : Measurable G) :
    ∫⁻ x, G x ∂μ.withDensity a = ∫⁻ x, G x * a x ∂μ := by
  rw [lintegral_withDensity_eq_lintegral_mul _ ha hG]; simp only [Pi.mul_apply, mul_comm]
theorem lintegral_quotientMeasure_eq_bruhat (hi : Continuous i) {a G : H → ℝ≥0∞} (ha : IsBruhatFunction i ν a) (hG : Measurable G) (iG : Inv i G) :
    ∫⁻ x, G x ∂qm i ν μ = ∫⁻ x, G x * a x ∂μ := by
  have := swap (ν := ν) (μ := μ) hi hG iG ha.1 (bru_epsilon ha).1
  simp only [ha.2, (bru_epsilon ha).2, mul_one] at this
  rw [qm, lint_wd (bru_epsilon ha).1 hG, this]
theorem integral_quotientMeasure_eq_withDensity (hi : Continuous i) {a : H → ℝ≥0∞} (ha : IsBruhatFunction i ν a) {F : H → ℂ} (hF : Measurable F) (iF : Inv i F) :
    (Integrable F (qm i ν μ) ↔ Integrable F (μ.withDensity a)) ∧
      ∫ x, F x ∂qm i ν μ = ∫ x, F x ∂μ.withDensity a := by
  have := of_lint (m := qm i ν μ) (m' := μ.withDensity a) hF hF ENNReal.one_ne_top fun g hg => by
    rw [one_mul]
    exact (lintegral_quotientMeasure_eq_bruhat hi ha (hg.comp hF) fun t x => congrArg g (iF t x)).trans (lint_wd ha.1 (hg.comp hF)).symm
  exact ⟨⟨this.2.1 one_ne_zero, this.1⟩, by simpa using this.2.2⟩
theorem lat (hi : Continuous i) {a : H → ℝ≥0∞} (ha : IsBruhatFunction i ν a) {Λ : Subgroup T} [Countable Λ] {E : Set T}
    (hE : IsFundamentalDomain Λ E ν) {Γ : Subgroup H} [Countable Γ] {D : Set H} (hD : IsFundamentalDomain Γ D μ)
    {R : Type} [Countable R] (r : R → H) (e : R × Λ ≃ Γ) (he : ∀ p, (e p : H) = (i p.2)⁻¹ * r p.1)
    {G : H → ℝ≥0∞} (hG : Measurable G) (iG : Inv i G) :
    ∑' ρ, ∫⁻ x in D, G (r ρ * x) ∂μ = ν E * ∫⁻ x, G x ∂qm i ν μ := by
  let c : H → ℝ≥0∞ := fun x => ∫⁻ t in E, a ((i t)⁻¹ * x) ∂ν
  have mc : Measurable c := (ha.1.comp (mact' hi)).lintegral_prod_right'
  have s1 : ∀ x, ∑' l : Λ, c ((i l)⁻¹ * x) = 1 := fun x => by
    rw [← ha.2 x, ← lintegral_inv_eq_self, hE.lintegral_eq_tsum'']
    refine tsum_congr fun l => lintegral_congr fun t => ?_
    simp [Subgroup.smul_def, mul_assoc]
  have iG' : ∀ t x, G ((i t)⁻¹ * x) = G x := fun t x => by rw [← map_inv, iG]
  have h1 : ∫⁻ x, G x * c x ∂μ = ν E * ∫⁻ x, G x ∂qm i ν μ := by
    have : ∀ x, G x * c x = ∫⁻ t in E, G x * a ((i t)⁻¹ * x) ∂ν := fun x =>
      (lintegral_const_mul _ (ha.1.comp (Continuous.measurable (by fun_prop)))).symm
    simp only [this]
    rw [lintegral_lintegral_swap ((hG.comp measurable_fst).mul (ha.1.comp (mact' hi))).aemeasurable,
      lintegral_quotientMeasure_eq_bruhat hi ha hG iG, mul_comm, ← setLIntegral_const]
    refine lintegral_congr fun t => ?_
    rw [← lintegral_mul_left_eq_self (fun x => G x * a x) (i t)⁻¹]
    simp only [iG']
  rw [← h1, hD.lintegral_eq_tsum'', ← e.tsum_eq, ENNReal.tsum_prod']
  refine tsum_congr fun ρ => ?_
  rw [← lintegral_tsum]
  · refine lintegral_congr fun x => ?_
    simp only [Subgroup.smul_def, smul_eq_mul, he, mul_assoc, iG']
    rw [ENNReal.tsum_mul_left, s1, mul_one]
  · exact fun l => ((hG.mul mc).comp (measurable_const_mul _)).aemeasurable
end SimpleTraceFormula.BruhatQuotientIntegral
end
end
section
open scoped Topology ENNReal Pointwise
open MeasureTheory Filter Function Set
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.BruhatQuotientIntegral
variable {T H : Type} [Group T] [TopologicalSpace T] [MeasurableSpace T] [LG T] [Group H] [TopologicalSpace H]
  [MeasurableSpace H] [LG H] {ν : Measure T} [IsTwoSidedHaarMeasure ν] {μ : Measure H} [IsTwoSidedHaarMeasure μ] {i : T →* H}
instance : SFinite (qm i ν μ) := by unfold qm; infer_instance
theorem invariant_lintegral_average (b : H → ℝ≥0∞) : Inv i fun x => ∫⁻ t, b (i t * x) ∂ν := fun s x => by
  beta_reduce
  rw [← lintegral_mul_right_eq_self (fun t => b (i t * x)) s]; simp only [map_mul, mul_assoc]
theorem lintegral_average_indicator (hi : Continuous i) {K : Set H} (hK : MeasurableSet K) (x : H) :
    ∫⁻ t, K.indicator 1 (i t * x) ∂ν = ν {t | i t * x ∈ K} :=
  lintegral_indicator_one (s := {t | i t * x ∈ K}) ((Continuous.measurable (by fun_prop) :
    Measurable fun t => i t * x) hK)
theorem exists_bru_ne_top (hi : Topology.IsClosedEmbedding i) : ∃ a, IsBruhatFunction i ν a ∧ ∀ x, a x ≠ ⊤ := by
  classical
  have hc := hi.continuous
  let K := CompactExhaustion.choice H
  have mK : ∀ n, MeasurableSet (K n) := fun n => (K.isCompact n).measurableSet
  let A : ℕ → H → ℝ≥0∞ := fun n x => ∫⁻ t, (K n).indicator 1 (i t * x) ∂ν
  have mA : ∀ n, Measurable (A n) := fun n => measurable_lintegral_left_translate hc (measurable_one.indicator (mK n))
  have iA : ∀ n t x, A n (i t * x) = A n x := fun n => invariant_lintegral_average _
  have fA : ∀ n x, A n x ≠ ⊤ := fun n x => by
    simp only [A, lintegral_average_indicator hc (mK n)]
    exact (((Homeomorph.mulRight x).isClosedEmbedding.comp hi).isCompact_preimage (K.isCompact n)).measure_lt_top.ne
  have pA : ∀ x, ∃ n, A n x ≠ 0 := fun x => by
    obtain ⟨n, hn⟩ := K.exists_mem_nhds x
    refine ⟨n, ?_⟩
    simp only [A, lintegral_average_indicator hc (mK n)]
    have : ContinuousAt (fun t => i t * x) 1 := by fun_prop
    exact (Measure.measure_pos_of_mem_nhds ν (this.preimage_mem_nhds (by simpa using hn))).ne'
  refine ⟨fun x => (A (Nat.find (pA x)) x)⁻¹ * (K (Nat.find (pA x))).indicator 1 x, ⟨?_, fun x => ?_⟩, fun x =>
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (Nat.find_spec (pA x)))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (indicator_le_self _ _ x))⟩
  · exact Measurable.find (f := fun n x => (A n x)⁻¹ * (K n).indicator 1 x)
      (fun n => (mA n).inv.mul (measurable_one.indicator (mK n)))
      (fun n => (mA n) (measurableSet_singleton 0).compl) pA
  · simp only [iA]
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (Nat.find_spec (pA x)))]
    exact ENNReal.inv_mul_cancel (Nat.find_spec (pA x)) (fA _ _)
theorem exists_bru₂ (hi : Topology.IsClosedEmbedding i) : ∃ a, IsBruhatFunction i ν a :=
  let ⟨a, h, _⟩ := exists_bru_ne_top (ν := ν) hi; ⟨a, h⟩
theorem exists_bru_nnreal (hi : Topology.IsClosedEmbedding i) : ∃ a : H → NNReal, Measurable a ∧ IsBruhatFunction i ν fun x => a x := by
  obtain ⟨a, h, f⟩ := exists_bru_ne_top (ν := ν) hi
  exact ⟨fun x => (a x).toNNReal, h.1.ennreal_toNNReal, by simpa only [ENNReal.coe_toNNReal (f _)] using h⟩
theorem lint_qm' {a G : H → ℝ≥0∞} (ha : IsBruhatFunction i ν a) (hG : Measurable G) :
    ∫⁻ x, G x ∂qm i ν μ = ∫⁻ x, G x * Classical.epsilon (IsBruhatFunction i ν) x ∂μ := lint_wd (bru_epsilon ha).1 hG
theorem weil (hi : Continuous i) {a G b : H → ℝ≥0∞} (ha : IsBruhatFunction i ν a) (hG : Measurable G) (iG : Inv i G)
    (hb : Measurable b) : ∫⁻ x, G x * ∫⁻ t, b (i t * x) ∂ν ∂qm i ν μ = ∫⁻ x, G x * b x ∂μ := by
  have := swap (ν := ν) (μ := μ) hi hG iG (bru_epsilon ha).1 hb
  simp only [(bru_epsilon ha).2, mul_one] at this
  rw [← this]
  refine (lint_qm' ha (hG.mul (measurable_lintegral_left_translate hi hb))).trans (lintegral_congr fun x => ?_)
  simp only [Pi.mul_apply]; ring
theorem int_bdd (hi : Continuous i) {a : H → ℝ≥0∞} (ha : IsBruhatFunction i ν a) {F : H → ℂ} (hF : Measurable F) (iF : Inv i F)
    (hb : ∃ C, ∀ x, ‖F x‖ ≤ C) (hs : CptMod i {x | F x ≠ 0}) : Integrable F (qm i ν μ) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨Q, hQ, hs⟩ := hs
  obtain ⟨V, hV, hV1⟩ := exists_compact_mem_nhds (1 : T)
  have hK : IsCompact (i '' V * Q) := (hV.image hi).mul hQ
  have v0 := (Measure.measure_pos_of_mem_nhds ν hV1).ne'
  have w := weil (μ := μ) hi ha hF.enorm (fun t x => congrArg enorm (iF t x))
    (measurable_one.indicator hK.measurableSet)
  refine ⟨hF.aestronglyMeasurable, ?_⟩
  have h1 : (∫⁻ x, ‖F x‖ₑ ∂qm i ν μ) * ν V ≤ ENNReal.ofReal C * μ (i '' V * Q) := by
    rw [← lintegral_mul_const _ hF.enorm, ← lintegral_indicator_one hK.measurableSet,
      ← lintegral_const_mul _ (measurable_one.indicator hK.measurableSet)]
    refine le_trans (lintegral_mono fun x => ?_) (w.le.trans (lintegral_mono fun x => ?_))
    · by_cases h : F x = 0
      · simp [h]
      obtain ⟨t, q, hq, rfl⟩ := hs x h
      gcongr
      refine le_of_le_of_eq ?_ (invariant_lintegral_average (ν := ν) (i := i) _ t q).symm
      beta_reduce
      rw [lintegral_average_indicator hi hK.measurableSet]
      exact measure_mono fun s hs => mul_mem_mul ⟨s, hs, rfl⟩ hq
    · gcongr
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hC x)
  by_contra h
  rw [hasFiniteIntegral_iff_enorm, not_lt, top_le_iff] at h
  rw [h, ENNReal.top_mul v0, top_le_iff] at h1
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK.measure_lt_top.ne h1
theorem eq_zero (hi : Continuous i) {a : H → ℝ≥0∞} (ha : IsBruhatFunction i ν a) {F : H → ℂ} (hF : Continuous F) (iF : Inv i F)
    (h0 : ∀ x, 0 ≤ (F x).re ∧ (F x).im = 0) (hI : Integrable F (qm i ν μ)) (hz : ∫ x, F x ∂qm i ν μ = 0) : F = 0 := by
  have e : ∀ x, F x = (‖F x‖ : ℝ) := fun x => by
    have : F x = ((F x).re : ℂ) := Complex.ext rfl (by simp [(h0 x).2])
    rw [this, Complex.norm_real, Real.norm_of_nonneg (h0 x).1]
  rw [funext e, integral_complex_ofReal, Complex.ofReal_eq_zero, integral_norm_eq_lintegral_enorm hI.1,
    ENNReal.toReal_eq_zero_iff] at hz
  have hz := hz.resolve_right hI.2.ne
  have w := weil (μ := μ) (b := fun _ => 1) hi ha hF.measurable.enorm (fun t x => congrArg enorm (iF t x)) measurable_const
  simp only [lintegral_const, mul_one] at w
  rw [lintegral_mul_const _ hF.measurable.enorm, hz, zero_mul, eq_comm,
    lintegral_eq_zero_iff hF.measurable.enorm] at w
  refine (Continuous.ae_eq_iff_eq μ hF continuous_zero).1 ?_
  filter_upwards [w] with x hx using by simpa using hx
theorem mp_act (hi : Continuous i) {a : H → ℝ≥0∞} (ha : IsBruhatFunction i ν a) :
    MeasurePreserving (fun p : H × T => i p.2 * p.1) ((qm i ν μ).prod ν) μ := by
  refine ⟨measurable_hom_mul hi, Measure.ext fun s hs => ?_⟩
  have mg : Measurable (s.indicator (1 : H → ℝ≥0∞)) := measurable_one.indicator hs
  have w := weil (μ := μ) (G := fun _ => 1) hi ha measurable_const (fun _ _ => rfl) mg
  simp only [one_mul] at w
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs, lintegral_map mg (measurable_hom_mul hi), ← w]
  exact lintegral_prod _ (mg.comp (measurable_hom_mul hi)).aemeasurable
theorem lat1 (hi : Topology.IsClosedEmbedding i) {Λ : Subgroup T} [Countable Λ] {E : Set T}
    (hE : IsFundamentalDomain Λ E ν) {D : Set H} (hD : IsFundamentalDomain (Λ.map i) D μ)
    {G : H → ℝ≥0∞} (hG : Measurable G) (iG : Inv i G) :
    ∫⁻ x in D, G x ∂μ = ν E * ∫⁻ x, G x ∂qm i ν μ := by
  obtain ⟨a, ha⟩ := exists_bru₂ (ν := ν) hi
  let e := (Λ.equivMapOfInjective i hi.injective).toEquiv
  have : Countable (Λ.map i) := e.symm.injective.countable
  have := lat hi.continuous ha hE hD (fun _ : Unit => 1) ((Equiv.uniqueProd _ _).trans ((Equiv.inv _).trans e))
    (fun p => by simp [e]) hG iG
  simpa using this
end SimpleTraceFormula.BruhatQuotientIntegral
namespace SimpleTraceFormula
open BruhatQuotientIntegral
theorem qm' : QuotientIntegralExistence := by
  intro T H _ _ _ _ _ _ _ _ ν _ μ _ i hi
  have hc := hi.continuous
  obtain ⟨a, ha⟩ := exists_bru₂ (ν := ν) hi
  refine ⟨⟨a, ha⟩, fun b hb => ⟨fun F hF iF => (lintegral_quotientMeasure_eq_bruhat hc hb hF iF).trans (lint_wd hb.1 hF).symm,
    fun F hF iF => integral_quotientMeasure_eq_withDensity hc hb hF iF⟩, fun F => int_bdd hc ha, fun F => eq_zero hc ha, fun f _ hf => ?_,
    fun Λ _ E D hE hD => ⟨fun F => lat1 hi hE hD, fun F hF iF hI hv => ?_⟩⟩
  · have mp := mp_act (μ := μ) hc ha
    have h := mp.integrable_comp_of_integrable hf
    refine ⟨h.integral_prod_left, ?_⟩
    have e := integral_map (f := f) (μ := (qm i ν μ).prod ν) mp.aemeasurable (mp.map_eq.symm ▸ hf.1)
    rw [mp.map_eq] at e
    rw [e]; exact (integral_prod _ h).symm
  · have := of_lint (m := μ.restrict D) (m' := qm i ν μ) hF hF hv.ne fun g hg =>
      lat1 hi hE hD (hg.comp hF) fun t x => congrArg g (iF t x)
    exact ⟨this.1 hI, this.2.2⟩
end SimpleTraceFormula
end
end
section
open scoped Topology ENNReal Pointwise
open MeasureTheory Filter Function Set
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.BruhatQuotientIntegral
variable {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H] {μ : Measure H} [IsTwoSidedHaarMeasure μ]
theorem continuous_hasCompactSupport_integral_mul {f g : H → ℂ} (hf : Continuous f ∧ HasCompactSupport f) (hg : Continuous g ∧ HasCompactSupport g) :
    Continuous (fun x => ∫ y, f y * g (y⁻¹ * x) ∂μ) ∧ HasCompactSupport fun x => ∫ y, f y * g (y⁻¹ * x) ∂μ := by
  refine ⟨continuousOn_univ.1 (continuousOn_integral_of_compact_support (f := fun x y => f y * g (y⁻¹ * x)) hf.2
    (Continuous.continuousOn ?_) fun p x _ hx => ?_), HasCompactSupport.intro (hf.2.isCompact.mul hg.2.isCompact) fun x hx => ?_⟩
  · exact (hf.1.comp continuous_snd).mul (hg.1.comp (continuous_snd.inv.mul continuous_fst))
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  · refine (integral_congr_ae (Eventually.of_forall fun y => ?_)).trans (integral_zero _ _)
    by_contra h
    exact hx ⟨y, subset_tsupport _ (left_ne_zero_of_mul h), _, subset_tsupport _ (right_ne_zero_of_mul h), by simp⟩
theorem continuous_hasCompactSupport_iterConvolution : ∀ (m : ℕ) (φ : Fin (m + 1) → H → ℂ), (∀ k, Continuous (φ k) ∧ HasCompactSupport (φ k)) →
    Continuous (cvF μ m φ) ∧ HasCompactSupport (cvF μ m φ)
  | 0, _, h => h 0
  | m + 1, φ, h => continuous_hasCompactSupport_integral_mul (h _) (continuous_hasCompactSupport_iterConvolution m (Fin.init φ) fun _ => h _)
def ch {m : ℕ} (φ : Fin m → H → ℂ) (δ : Fin m → H) (p : Fin (m + 1) → H) : ℂ :=
  ∏ k, φ k ((p k.succ)⁻¹ * δ k * p k.castSucc)
theorem continuous_chainProduct {m : ℕ} {φ : Fin m → H → ℂ} (h : ∀ k, Continuous (φ k)) (δ : Fin m → H) : Continuous (ch φ δ) :=
  continuous_finsetProd _ fun k _ => (h k).comp (by fun_prop)
theorem ch_snoc_eq_mul_ch_init {m : ℕ} (φ : Fin (m + 1) → H → ℂ) (δ : Fin (m + 1) → H) (p : Fin (m + 1) → H) (z : H) :
    ch φ δ (Fin.snoc p z) = φ (Fin.last _) (z⁻¹ * δ (Fin.last _) * p (Fin.last _)) * ch (Fin.init φ) (Fin.init δ) p := by
  rw [ch, Fin.prod_univ_castSucc, mul_comm]
  simp only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, Fin.succ_castSucc]
  rfl
theorem norm_chainProduct {m : ℕ} (φ : Fin m → H → ℂ) (δ : Fin m → H) (p : Fin (m + 1) → H) :
    (‖ch φ δ p‖ : ℂ) = ch (fun k x => (‖φ k x‖ : ℂ)) δ p := by simp [ch]
theorem gam_succ {m : ℕ} (δ : Fin (m + 1) → H) :
    (List.ofFn δ).reverse.prod = δ (Fin.last _) * (List.ofFn (Fin.init δ)).reverse.prod := by
  rw [List.ofFn_succ']; simp; rfl
theorem measurePreserving_and_measurableEmbedding_insertNth (m : ℕ) (k : Fin (m + 1)) : MeasurePreserving (fun p : H × (Fin m → H) => (k.insertNth p.1 p.2 : Fin (m + 1) → H))
    (μ.prod (Measure.pi fun _ => μ)) (Measure.pi fun _ => μ) ∧
    MeasurableEmbedding (fun p : H × (Fin m → H) => (k.insertNth p.1 p.2 : Fin (m + 1) → H)) :=
  ⟨(measurePreserving_piFinSuccAbove (fun _ => μ) k).symm _,
    (MeasurableEquiv.piFinSuccAbove (fun _ => H) k).symm.measurableEmbedding⟩
theorem integral_chainProduct : ∀ (m : ℕ) (φ : Fin (m + 1) → H → ℂ) (δ : Fin (m + 1) → H) (x z : H),
    (∀ k, Continuous (φ k) ∧ HasCompactSupport (φ k)) →
    Integrable (fun y : Fin m → H => ch φ δ (Fin.cons x (Fin.snoc y z))) (Measure.pi fun _ => μ) ∧
    ∫ y : Fin m → H, ch φ δ (Fin.cons x (Fin.snoc y z)) ∂(Measure.pi fun _ => μ) =
      cvF μ m φ (z⁻¹ * (List.ofFn δ).reverse.prod * x)
  | 0, φ, δ, x, z, h => by
    have : ∀ y : Fin 0 → H, ch φ δ (Fin.cons x (Fin.snoc y z)) = φ 0 (z⁻¹ * δ 0 * x) := fun y => by
      simp [ch, Fin.snoc]
    simp [this, cvF, Measure.real]
  | m + 1, φ, δ, x, z, h => by
    obtain ⟨mp, me⟩ := measurePreserving_and_measurableEmbedding_insertNth (μ := μ) m (Fin.last m)
    simp only [Fin.insertNth_last'] at mp me
    set γ := (List.ofFn (Fin.init δ)).reverse.prod
    let G : H × (Fin m → H) → ℂ := fun p => φ (Fin.last _) (z⁻¹ * δ (Fin.last _) * p.1) *
      ch (Fin.init φ) (Fin.init δ) (Fin.cons x (Fin.snoc p.2 p.1))
    have e : ∀ p : H × (Fin m → H), ch φ δ (Fin.cons x (Fin.snoc (Fin.snoc p.2 p.1) z)) = G p := fun p => by
      rw [Fin.cons_snoc_eq_snoc_cons, ch_snoc_eq_mul_ch_init]; simp [G]
    have cG : Continuous G := ((h _).1.comp (by fun_prop)).mul ((continuous_chainProduct (fun k => (h _).1) _).comp
      (continuous_const.finCons (Continuous.finSnoc (A := fun _ => H) continuous_snd continuous_fst)))
    have ih := fun w => integral_chainProduct m (Fin.init φ) (Fin.init δ) x w fun _ => h _
    let ψ : Fin (m + 1) → H → ℂ := fun k x => (‖Fin.init φ k x‖ : ℂ)
    have hψ : ∀ k, Continuous (ψ k) ∧ HasCompactSupport (ψ k) := fun k =>
      ⟨Complex.continuous_ofReal.comp (h _).1.norm, (h _).2.norm.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)⟩
    have ih' := fun w => (integral_chainProduct m ψ (Fin.init δ) x w hψ).2
    have I : Integrable G (μ.prod (Measure.pi fun _ => μ)) := by
      rw [integrable_prod_iff cG.aestronglyMeasurable]
      refine ⟨Eventually.of_forall fun w => (ih w).1.const_mul (φ (Fin.last _) (z⁻¹ * δ (Fin.last _) * w)), ?_⟩
      have : ∀ w, ∫ y, ‖G (w, y)‖ ∂(Measure.pi fun _ => μ) =
          ‖φ (Fin.last _) (z⁻¹ * δ (Fin.last _) * w) * cvF μ m ψ (w⁻¹ * γ * x)‖ := fun w => by
        rw [← ih' w]
        simp only [G, ψ, norm_mul, integral_const_mul, ← norm_chainProduct, integral_complex_ofReal, Complex.norm_real]
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      simp only [this]
      refine (Continuous.integrable_of_hasCompactSupport
        (((h _).1.comp (by fun_prop)).mul ((continuous_hasCompactSupport_iterConvolution m ψ hψ).1.comp (by fun_prop))) ?_).norm
      exact ((h _).2.comp_homeomorph (Homeomorph.mulLeft _)).mul_right
    refine ⟨(mp.integrable_comp_emb me).1 (by simpa only [comp_def, e] using I), ?_⟩
    rw [← mp.integral_comp me]
    simp only [e]
    rw [integral_prod _ I, gam_succ, cvF]
    refine Eq.trans ?_ (integral_mul_left_eq_self _ (z⁻¹ * δ (Fin.last _)))
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [G, integral_const_mul, (ih w).2]
    simp only [γ, mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel_left, inv_mul_cancel_left]
end SimpleTraceFormula.BruhatQuotientIntegral
end
end
section
open scoped Topology ENNReal Pointwise
open MeasureTheory Filter Function Set
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.BruhatQuotientIntegral
variable {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H]
theorem cpt_pow {K : Set H} (hK : IsCompact K) : ∀ n : ℕ, IsCompact (K ^ n)
  | 0 => by rw [pow_zero]; exact isCompact_singleton
  | n + 1 => by rw [pow_succ]; exact (cpt_pow hK n).mul hK
theorem chain {m : ℕ} {K : Set H} (δ : Fin m → H) (p : Fin (m + 1) → H)
    (h : ∀ k, (p k.succ)⁻¹ * δ k * p k.castSucc ∈ K) (k : Fin (m + 1)) :
    (p k)⁻¹ * ((List.ofFn δ).take k).reverse.prod * p 0 ∈ K ^ (k : ℕ) := by
  induction k using Fin.induction with
  | zero => simp
  | succ k ih =>
    rw [Fin.val_succ, pow_succ', List.take_succ_eq_append_getElem (by simp)]
    refine Set.mem_of_eq_of_mem ?_ (mul_mem_mul (h k) ih)
    simp [mul_assoc]
theorem snoc_succ {m : ℕ} (x : Fin (m + 1) → H) (k : Fin (m + 1)) :
    (Fin.snoc x (x 0) : Fin (m + 2) → H) k.succ = x (k + 1) := by
  induction k using Fin.lastCases with
  | last => simp
  | cast k => rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.coeSucc_eq_succ]
end SimpleTraceFormula.BruhatQuotientIntegral
namespace SimpleTraceFormula
open BruhatQuotientIntegral
theorem qs : OrbitalIntegralCyclicShift := by
  intro T H _ _ _ _ _ _ _ _ ν _ μ _ i hi m δ γ j hj hδ hγ hP
  have hc := hi.continuous
  have cj : Continuous j := continuous_pi fun k => by simpa only [hj] using hc
  have cm : ∀ t n, Commute ((List.ofFn δ).take n).reverse.prod (i t) := fun t n =>
    Commute.list_prod_left _ _ fun x hx => by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 (List.mem_of_mem_take (List.mem_reverse.1 hx))
      exact hδ t k
  have eγ : ((List.ofFn δ).take (m + 1)).reverse.prod = γ := by rw [hγ, List.take_of_length_le (by simp)]
  have P : IsTwistedConjProperMod j (fun x k => x (k + 1)) δ := by
    intro Q hQ
    have hK : IsCompact (⋃ k, (fun x => x k) '' Q) := isCompact_iUnion fun k => hQ.image (continuous_apply k)
    set K := ⋃ k, (fun x : Fin (m + 1) → H => x k) '' Q
    obtain ⟨Q', hQ', h⟩ := hP _ (cpt_pow hK (m + 1))
    refine ⟨univ.pi fun k => {((List.ofFn δ).take k).reverse.prod} * Q' * (K ^ (k : ℕ))⁻¹,
      isCompact_univ_pi fun k => (isCompact_singleton.mul hQ').mul (cpt_pow hK _).inv, fun x hx => ?_⟩
    have c := chain (K := K) δ (Fin.snoc x (x 0)) fun k => by
      rw [snoc_succ, Fin.snoc_castSucc]; exact mem_iUnion.2 ⟨k, _, hx, rfl⟩
    have p0 : (Fin.snoc x (x 0) : Fin (m + 2) → H) 0 = x 0 := Fin.snoc_castSucc (α := fun _ => H) _ _ 0
    obtain ⟨t, q, hq, e⟩ := h (x 0) (by simpa [p0, ← eγ] using c (Fin.last _))
    refine ⟨t, (j t)⁻¹ * x, fun k _ => ?_, by simp⟩
    have := c k.castSucc
    rw [p0, Fin.snoc_castSucc, Fin.val_castSucc] at this
    refine ⟨_, mul_mem_mul rfl hq, _, Set.inv_mem_inv.2 this, ?_⟩
    simp only [Pi.mul_apply, Pi.inv_apply, hj, e, mul_inv_rev, inv_inv]
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_inv_cancel_right, (cm t k).inv_right.eq]; group
  refine ⟨P, fun φ hφ => ⟨(continuous_hasCompactSupport_iterConvolution m φ hφ).1, (continuous_hasCompactSupport_iterConvolution m φ hφ).2, ?_⟩⟩
  obtain ⟨a, ma, ha⟩ := exists_bru_nnreal (ν := ν) hi
  have ma' : Measurable fun x : Fin (m + 1) → H => a (x 0) := ma.comp (measurable_pi_apply 0)
  have hb : IsBruhatFunction j ν fun x => a (x 0) := ⟨ma'.coe_nnreal_ennreal, fun x => by simpa [hj] using ha.2 (x 0)⟩
  let G : (Fin (m + 1) → H) → ℂ := fun x => ∏ k, φ k ((x (k + 1))⁻¹ * δ k * x k)
  have cG : Continuous G := continuous_finsetProd _ fun k _ => (hφ k).1.comp (by fun_prop)
  have act : ∀ {d : H} {t} (x y : H), Commute d (i t) → (i t * x)⁻¹ * d * (i t * y) = x⁻¹ * d * y := fun x y h => by
    rw [mul_assoc, ← mul_assoc _ (i _), h.eq]; group
  have iG : Inv j G := fun t x => by simp only [G, Pi.mul_apply, hj, act _ _ (hδ _ _)]
  have I : Integrable G (qm j ν (Measure.pi fun _ => μ)) := by
    refine int_bdd cj hb cG.measurable iG ?_ ?_
    · choose C hC using fun k => (hφ k).1.bounded_above_of_compact_support (hφ k).2
      exact ⟨∏ k, C k, fun x => by
        rw [norm_prod]; exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => hC k _⟩
    · obtain ⟨Q, hQ, h⟩ := P _ (isCompact_univ_pi fun k => (hφ k).2.isCompact)
      exact ⟨Q, hQ, fun x hx => h x fun k _ => subset_tsupport _ (Finset.prod_ne_zero_iff.1 hx k (Finset.mem_univ _))⟩
  have h1 := integral_quotientMeasure_eq_withDensity (μ := Measure.pi fun _ => μ) cj hb cG.measurable iG
  rw [integrable_withDensity_iff_integrable_smul ma', integral_withDensity_eq_integral_smul ma'] at h1
  have h2 := (integral_quotientMeasure_eq_withDensity (μ := μ) (F := fun x => cvF μ m φ (x⁻¹ * γ * x)) hc ha
    ((continuous_hasCompactSupport_iterConvolution m φ hφ).1.comp (by fun_prop)).measurable fun t x => by simp only [act _ _ (eγ ▸ cm t _)]).2
  rw [integral_withDensity_eq_integral_smul ma] at h2
  refine h1.2.trans (Eq.trans ?_ h2.symm)
  obtain ⟨mp, me⟩ := measurePreserving_and_measurableEmbedding_insertNth (μ := μ) m 0
  have I2 := (mp.integrable_comp_emb me).2 (h1.1.1 I)
  rw [← mp.integral_comp me]
  refine (integral_prod _ I2).trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
  simp only [comp, Fin.insertNth_zero', Fin.cons_zero, NNReal.smul_def, integral_smul]
  rw [hγ, ← (integral_chainProduct m φ δ x x hφ).2]
  congr 2 with y
  have := snoc_succ (Fin.cons x y : Fin (m + 1) → H)
  simp only [Fin.cons_zero] at this
  simp only [G, ch, Fin.cons_snoc_eq_snoc_cons, this, Fin.snoc_castSucc]
end SimpleTraceFormula
end
end
section
open scoped Topology ENNReal Pointwise
open MeasureTheory Filter Function Set
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.SupercuspidalOrbitalVanishing
variable {T H N : Type} [Group T] [TopologicalSpace T] [MeasurableSpace T] [LG T] [Group H] [TopologicalSpace H]
  [MeasurableSpace H] [LG H] [Group N] [TopologicalSpace N] [MeasurableSpace N] [LG N]
  {ν : Measure T} [IsTwoSidedHaarMeasure ν] {μ : Measure H} [IsTwoSidedHaarMeasure μ] {η : Measure N} [IsTwoSidedHaarMeasure η] {i : T →* H} {j : N →* H}
theorem exists_bruhatFunction_product (hi : Continuous i) (hj : Continuous j) (nm : ∀ t n, ∃ n', i t * j n = j n' * i t)
    (pr : ∀ C, IsCompact C → IsCompact {p : T × N | j p.2 * i p.1 ∈ C}) :
    ∃ b : H → ℝ≥0∞, Measurable b ∧ ∀ x, ∫⁻ t, ∫⁻ n, b (j n * (i t * x)) ∂η ∂ν = 1 := by
  classical
  let K := CompactExhaustion.choice H
  have mK : ∀ n, MeasurableSet (K n) := fun n => (K.isCompact n).measurableSet
  let A : ℕ → H → ℝ≥0∞ := fun m x => ∫⁻ t, ∫⁻ n, (K m).indicator 1 (j n * (i t * x)) ∂η ∂ν
  have mA : ∀ m, Measurable (A m) := fun m => by
    have : Measurable fun p : (H × T) × N => (K m).indicator (1 : H → ℝ≥0∞) (j p.2 * (i p.1.2 * p.1.1)) :=
      (measurable_one.indicator (mK m)).comp (Continuous.measurable (by fun_prop))
    exact this.lintegral_prod_right'.lintegral_prod_right'
  have iA : ∀ m s x, A m (i s * x) = A m x := fun m s x =>
    BruhatQuotientIntegral.invariant_lintegral_average (ν := ν) (i := i) (fun y => ∫⁻ n, (K m).indicator 1 (j n * y) ∂η) s x
  have jA : ∀ m s x, A m (j s * x) = A m x := fun m s x => lintegral_congr fun t => by
    obtain ⟨n', e⟩ := nm t s
    rw [← mul_assoc (i t), e, mul_assoc]
    exact BruhatQuotientIntegral.invariant_lintegral_average (ν := η) (i := j) _ n' _
  have eA : ∀ m x, A m x = ν.prod η {p : T × N | j p.2 * (i p.1 * x) ∈ K m} := fun m x => by
    have ms : MeasurableSet {p : T × N | j p.2 * (i p.1 * x) ∈ K m} :=
      (Continuous.measurable (by fun_prop) : Measurable fun p : T × N => j p.2 * (i p.1 * x)) (mK m)
    rw [← lintegral_indicator_one ms, lintegral_prod _ (measurable_one.indicator ms).aemeasurable]; rfl
  have fA : ∀ n x, A n x ≠ ⊤ := fun n x => by
    rw [eA]
    refine ((measure_mono fun p hp => ?_).trans_lt
      (pr _ ((K.isCompact n).image (continuous_mul_const x⁻¹))).measure_lt_top).ne
    exact ⟨_, hp, by simp [← mul_assoc]⟩
  have pA : ∀ x, ∃ n, A n x ≠ 0 := fun x => by
    obtain ⟨n, hn⟩ := K.exists_mem_nhds x
    refine ⟨n, ?_⟩
    rw [eA]
    have : ContinuousAt (fun p : T × N => j p.2 * (i p.1 * x)) 1 := by fun_prop
    exact (Measure.measure_pos_of_mem_nhds _ (this.preimage_mem_nhds (by simpa using hn))).ne'
  refine ⟨fun x => (A (Nat.find (pA x)) x)⁻¹ * (K (Nat.find (pA x))).indicator 1 x, ?_, fun x => ?_⟩
  · exact Measurable.find (f := fun n x => (A n x)⁻¹ * (K n).indicator 1 x)
      (fun n => (mA n).inv.mul (measurable_one.indicator (mK n)))
      (fun n => (mA n) (measurableSet_singleton 0).compl) pA
  · simp only [jA, iA]
    simp only [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (Nat.find_spec (pA x)))]
    exact ENNReal.inv_mul_cancel (Nat.find_spec (pA x)) (fA _ _)
theorem van_abs (hi : Continuous i) (hj : Continuous j) (nm : ∀ t n, ∃ n', i t * j n = j n' * i t)
    (pr : ∀ C, IsCompact C → IsCompact {p : T × N | j p.2 * i p.1 ∈ C}) {F : H → ℂ} (hF : Measurable F) (iF : Inv i F)
    (h0 : ∀ x, ∫ n, F (j n * x) ∂η = 0) : ∫ x, F x ∂qm i ν μ = 0 := by
  obtain ⟨b, mb, hb⟩ := exists_bruhatFunction_product (ν := ν) (η := η) hi hj nm pr
  have ma := BruhatQuotientIntegral.measurable_lintegral_left_translate (ν := η) hj mb
  rw [(BruhatQuotientIntegral.integral_quotientMeasure_eq_withDensity hi ⟨ma, hb⟩ hF iF).2]
  have mφ := BruhatQuotientIntegral.mact' hj
  have e : μ.withDensity (fun x => ∫⁻ n, b (j n * x) ∂η) =
      ((μ.withDensity b).prod η).map fun p : H × N => (j p.2)⁻¹ * p.1 := by
    refine Measure.ext_of_lintegral _ fun G hG => ?_
    have mG : Measurable fun p : H × N => G ((j p.2)⁻¹ * p.1) := hG.comp mφ
    rw [lintegral_map hG mφ, lintegral_prod _ mG.aemeasurable, BruhatQuotientIntegral.lint_wd ma hG,
      BruhatQuotientIntegral.lint_wd mb mG.lintegral_prod_right']
    have m1 : ∀ x, Measurable fun n => b (j n * x) := fun x => mb.comp (Continuous.measurable (by fun_prop))
    have m2 : ∀ x, Measurable fun n => G ((j n)⁻¹ * x) := fun x => hG.comp (Continuous.measurable (by fun_prop))
    simp only [← lintegral_const_mul _ (m1 _), ← lintegral_mul_const _ (m2 _)]
    rw [lintegral_lintegral_swap (μ := μ), lintegral_lintegral_swap (μ := μ)]
    · refine lintegral_congr fun t => ?_
      rw [← lintegral_mul_left_eq_self (fun x => G ((j t)⁻¹ * x) * b x) (j t)]
      simp only [inv_mul_cancel_left]
    · exact ((hG.comp mφ).mul (mb.comp measurable_fst)).aemeasurable
    · exact ((hG.comp measurable_fst).mul (mb.comp (BruhatQuotientIntegral.measurable_hom_mul hj))).aemeasurable
  rw [e, integral_map mφ.aemeasurable hF.aestronglyMeasurable]
  by_cases h : Integrable (fun p : H × N => F ((j p.2)⁻¹ * p.1)) ((μ.withDensity b).prod η)
  · rw [integral_prod _ h]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
    simp only [← map_inv]
    exact (integral_inv_eq_self (fun n => F (j n * x)) η).trans (h0 x)
  · exact integral_undef h
theorem orbitalIntegral_centralizer_eq_zero {g γ h : H} (e : h * γ * h⁻¹ = g) {U L : Subgroup H} (cN : IsClosed (U : Set H))
    (cmN : ∀ a ∈ U, ∀ b ∈ U, a * b = b * a)
    (cmT : ∀ a ∈ Subgroup.centralizer {g}, ∀ b ∈ Subgroup.centralizer {g}, a * b = b * a)
    (lv : ∀ t ∈ Subgroup.centralizer {γ}, t ∈ L) (nrm : ∀ l ∈ L, ∀ u ∈ U, l * u * l⁻¹ ∈ U)
    (cp : ∀ C, IsCompact C → ∃ C', IsCompact C' ∧ ∀ u ∈ U, ∀ t ∈ L, u * t ∈ C → t ∈ C') {φ : U →* U}
    (bij : Bijective φ) (eφ : ∀ u, (φ u).1 = γ⁻¹ * u.1⁻¹ * γ * u.1) {f : H → ℂ} (hf : Continuous f)
    (hc : ∀ η : Measure U, η.IsHaarMeasure → ∀ x y, ∫ u, f (x * u.1 * y) ∂η = 0)
    (ν : Measure (Subgroup.centralizer {g} : Subgroup H)) [ν.IsHaarMeasure] :
    TwistedOrbitalIntegral₂ (Subgroup.centralizer {g}).subtype ν μ id g f = 0 := by
  have cT : IsClosed ((Subgroup.centralizer {g} : Subgroup H) : Set H) := Set.isClosed_centralizer _
  have := LG.sub _ cT
  have := LG.sub _ cN
  have := IsTwoSidedHaarMeasure.of_comm' ν fun x y => Subtype.ext (cmT _ x.2 _ y.2)
  have := IsTwoSidedHaarMeasure.of_comm' (Measure.haar : Measure U) fun x y => Subtype.ext (cmN _ x.2 _ y.2)
  have lv : ∀ t : (Subgroup.centralizer {g} : Subgroup H), h⁻¹ * t.1 * h ∈ L := fun t =>
    lv _ (Subgroup.mem_centralizer_singleton_iff.2 (by
      have := Subgroup.mem_centralizer_singleton_iff.1 t.2
      calc _ = h⁻¹ * (t.1 * (h * γ * h⁻¹)) * h := by group
        _ = h⁻¹ * ((h * γ * h⁻¹) * t.1) * h := by rw [e, this]
        _ = _ := by group))
  refine van_abs (η := (Measure.haar : Measure U)) (j := (MulAut.conj h).toMonoidHom.comp U.subtype)
    continuous_subtype_val (show Continuous fun u : U => h * u.1 * h⁻¹ by fun_prop)
    (fun t u => ⟨⟨_, nrm _ (lv t) _ u.2⟩, show t.1 * (h * u.1 * h⁻¹) = h * (_ * _ * _) * h⁻¹ * t.1 by group⟩)
    (fun C hC => ?_) (Continuous.measurable (by simp only [id]; fun_prop)) (fun t x => ?_) fun x => ?_
  · have c1 := hC.image (f := fun x => h⁻¹ * x * h) (by fun_prop)
    obtain ⟨C', c2, hC'⟩ := cp _ c1
    refine ((cT.isClosedEmbedding_subtypeVal.isCompact_preimage (c2.image (f := fun x => h * x * h⁻¹) (by fun_prop))).prod
      (cN.isClosedEmbedding_subtypeVal.isCompact_preimage (c1.mul c2.inv))).of_isClosed_subset
      (hC.isClosed.preimage (show Continuous fun p : (Subgroup.centralizer {g} : Subgroup H) × U =>
        h * p.2.1 * h⁻¹ * p.1.1 by fun_prop)) fun ⟨t, u⟩ hp => ?_
    have m1 : u.1 * (h⁻¹ * t.1 * h) ∈ (fun x => h⁻¹ * x * h) '' C :=
      ⟨_, hp, show h⁻¹ * (h * u.1 * h⁻¹ * t.1) * h = _ by group⟩
    have m2 := hC' _ u.2 _ (lv t) m1
    exact ⟨⟨_, m2, by simp only; group⟩, ⟨_, m1, _, Set.inv_mem_inv.2 m2, by simp only; group⟩⟩
  · have := Subgroup.mem_centralizer_singleton_iff.1 t.2
    show f ((t.1 * x)⁻¹ * _ * (t.1 * x)) = f (x⁻¹ * _ * x)
    congr 1
    calc _ = x⁻¹ * t.1⁻¹ * (g * t.1) * x := by group
      _ = _ := by rw [← this]; group
  · have cφ : Continuous φ := continuous_induced_rng.2 (by simp only [comp_def, eφ]; fun_prop)
    let ε := MulEquiv.ofBijective _ bij
    have := ε.isHaarMeasure_map Measure.haar cφ
      (ε.toEquiv.toHomeomorphOfContinuousOpen cφ (φ.isOpenMap_of_sigmaCompact bij.2 cφ)).symm.continuous
    have h1 := (integral_map cφ.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))).symm.trans
      (hc _ this (x⁻¹ * h * γ) (h⁻¹ * x))
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun u => ?_)) h1
    show f ((h * u.1 * h⁻¹ * x)⁻¹ * g * (h * u.1 * h⁻¹ * x)) = f (_ * (φ u).1 * _)
    rw [← e, eφ]; congr 1; group
end SimpleTraceFormula.SupercuspidalOrbitalVanishing
end
end
section
open scoped Topology ENNReal Pointwise
open MeasureTheory Filter Function Set
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
open BruhatQuotientIntegral
theorem qt : QuotientIntegralTransport := by
  intro T H _ _ _ _ _ _ _ _ ν _ μ _ i hi T' H' _ _ _ _ _ _ _ _ ν' _ μ' _ i' hi'
  have hc := hi.continuous
  have hc' := hi'.continuous
  obtain ⟨a, ha⟩ := exists_bru₂ (ν := ν) hi
  obtain ⟨a', ha'⟩ := exists_bru₂ (ν := ν') hi'
  have m' : ∀ {b : H' → ℝ≥0∞}, Measurable b → ∀ x, Measurable fun t => b (i' t * x) := fun hb x =>
    hb.comp (Continuous.measurable (by fun_prop))
  refine ⟨fun s e c c' c0 c0' hs he hc2 F hF iF => ?_, fun s j β hs hj hji mβ β0 iβ F F' hF iF hI hF' e => ?_,
    fun F F' hF iF hF' iF' hI hI' => ?_⟩
  · have k0 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast c0
    have hb : IsBruhatFunction i ν fun x => (c : ℝ≥0∞)⁻¹ * a' (e x) := by
      refine ⟨(ha'.1.comp e.measurable).const_mul _, fun x => ?_⟩
      simp only [hc2]
      rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 k0), ← lintegral_map (m' ha'.1 (e x)) s.measurable, hs,
        lintegral_smul_measure, ha'.2]
      simp [ENNReal.smul_def, ENNReal.inv_mul_cancel k0]
    have := of_lint (m := qm i ν μ) (m' := qm i' ν' μ') (c := (c : ℝ≥0∞)⁻¹ * c') (hF.comp e.measurable) hF
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 k0) ENNReal.coe_ne_top) fun g hg => by
      rw [lintegral_quotientMeasure_eq_bruhat (G := fun x => g ((F ∘ e) x)) hc hb (hg.comp (hF.comp e.measurable))
        (fun t x => by simp only [comp, hc2, iF _ _]),
        lintegral_quotientMeasure_eq_bruhat (G := fun x => g (F x)) hc' ha' (hg.comp hF) (fun t x => by simp only [iF _ _]), mul_assoc]
      have := lintegral_map (μ := μ) (f := fun x => g (F x) * a' x) ((hg.comp hF).mul ha'.1) e.measurable
      rw [he, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul] at this
      rw [this, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 k0)]
      exact lintegral_congr fun x => by simp only [comp]; ring
    refine ⟨⟨this.2.1 (mul_ne_zero (by simp) (by exact_mod_cast c0')), this.1⟩, ?_⟩
    have h := this.2.2
    simp only [comp] at h
    have : ((c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast c0
    rw [h]; simp; field_simp
  · let J : T →* H × H' := i.prod (j.comp i)
    have cJ : Continuous J := hc.prodMk (hj.comp hc)
    have b1 : IsBruhatFunction J ν fun p => Classical.epsilon (IsBruhatFunction i ν) p.1 :=
      ⟨(bru_epsilon ha).1.comp measurable_fst, fun p => (bru_epsilon ha).2 p.1⟩
    have b2 : IsBruhatFunction J ν fun p => Classical.epsilon (IsBruhatFunction i' ν') p.2 :=
      ⟨(bru_epsilon ha').1.comp measurable_snd, fun p => by
        have := lintegral_map (μ := ν) (m' (bru_epsilon ha').1 p.2) s.measurable
        rw [hs, (bru_epsilon ha').2 p.2] at this
        simp only [← hji] at this; exact this.symm⟩
    let G : H × H' → ℂ := fun p => F p.1 * β ((j p.1)⁻¹ * p.2)
    have mG : Measurable G := (hF.comp measurable_fst).mul (Complex.measurable_ofReal.comp
      (mβ.comp (Continuous.measurable (by fun_prop))))
    have iG : Inv J G := fun t p => by simp [G, J, iF _ _, mul_assoc]
    have h1 := integral_quotientMeasure_eq_withDensity (μ := μ.prod μ') cJ b1 mG iG
    have h2 := integral_quotientMeasure_eq_withDensity (μ := μ.prod μ') cJ b2 mG iG
    rw [← prod_withDensity_left (bru_epsilon ha).1] at h1
    rw [← prod_withDensity_right (bru_epsilon ha').1] at h2
    have I1 : Integrable G ((qm i ν μ).prod μ') := by
      rw [integrable_prod_iff mG.aestronglyMeasurable]
      refine ⟨Eventually.of_forall fun g => ((iβ.comp_mul_left (j g)⁻¹).ofReal (𝕜 := ℂ)).const_mul (F g), ?_⟩
      have : ∀ g, ∫ y, ‖G (g, y)‖ ∂μ' = ‖F g‖ * ∫ y, ‖β y‖ ∂μ' := fun g => by
        simp only [G, norm_mul, Complex.norm_real, integral_const_mul]
        rw [integral_mul_left_eq_self (fun y => ‖β y‖)]
      simp only [this]; exact hI.norm.mul_const _
    have I2 : Integrable G (μ.prod (qm i' ν' μ')) := h2.1.1 (h1.1.2 I1)
    rw [funext e]
    refine ⟨I2.integral_prod_right, ?_⟩
    have e2 := (integral_prod_symm _ I2).symm.trans (h2.2.symm.trans (h1.2.trans (integral_prod _ I1)))
    refine e2.trans ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    simp only [G, integral_const_mul, integral_complex_ofReal]
    rw [integral_mul_left_eq_self β, mul_comm]
  · have b : IsBruhatFunction (i.prodMap i') (ν.prod ν') fun p =>
        Classical.epsilon (IsBruhatFunction i ν) p.1 * Classical.epsilon (IsBruhatFunction i' ν') p.2 :=
      ⟨((bru_epsilon ha).1.comp measurable_fst).mul ((bru_epsilon ha').1.comp measurable_snd), fun p => by
        have := lintegral_prod_mul (μ := ν) (ν := ν') (f := fun t => Classical.epsilon (IsBruhatFunction i ν) (i t * p.1))
          ((bru_epsilon ha).1.comp (Continuous.measurable (by fun_prop))).aemeasurable
          (m' (bru_epsilon ha').1 p.2).aemeasurable
        rw [(bru_epsilon ha).2, (bru_epsilon ha').2, mul_one] at this
        exact this⟩
    have h := integral_quotientMeasure_eq_withDensity (μ := μ.prod μ') (F := fun x : H × H' => F x.1 * F' x.2) (hc.prodMap hc') b
      ((hF.comp measurable_fst).mul (hF'.comp measurable_snd)) (fun t p => by simp [iF _ _, iF' _ _])
    rw [← prod_withDensity (bru_epsilon ha).1 (bru_epsilon ha').1] at h
    exact ⟨h.1.2 (hI.mul_prod hI'), h.2.trans (integral_prod_mul _ _)⟩
theorem qp : QuotientIntegralProduct := by
  intro ι _ T H _ _ _ _ _ _ _ _ ν _ μ _ i hi F hF j hj
  choose a ma ha using fun k => exists_bru_nnreal (ν := ν k) (hi k)
  have hc := fun k => (hi k).continuous
  have cj : Continuous j := continuous_pi fun k => by simp only [hj]; exact (hc k).comp (continuous_apply k)
  have mA : Measurable fun x : ∀ k, H k => ∏ k, a k (x k) :=
    Finset.measurable_prod _ fun k _ => (ma k).comp (measurable_pi_apply k)
  have b : IsBruhatFunction j (Measure.pi ν) fun x => ((∏ k, a k (x k) : NNReal) : ℝ≥0∞) := by
    refine ⟨mA.coe_nnreal_ennreal, fun x => ?_⟩
    have m : ∀ k, Measurable fun t => a k (i k t * x k) := fun k =>
      (ma k).comp (Continuous.measurable (by have := hc k; fun_prop))
    have I : ∀ k, Integrable (fun t => (a k (i k t * x k) : ℝ)) (ν k) := fun k =>
      ⟨(m k).coe_nnreal_real.aestronglyMeasurable, by
        rw [hasFiniteIntegral_iff_enorm]; simp [(ha k).2 (x k)]⟩
    have e : ∀ k, ∫ t, (a k (i k t * x k) : ℝ) ∂ν k = 1 := fun k => by
      have := lintegral_coe_eq_integral _ (I k)
      rw [(ha k).2 (x k)] at this
      exact (ENNReal.ofReal_eq_one.1 this.symm)
    have I' := Integrable.fintype_prod_dep I
    rw [lintegral_coe_eq_integral _ (by simpa [hj] using I')]
    simp only [Pi.mul_apply, hj, NNReal.coe_prod]
    rw [integral_fintype_prod_eq_prod (fun k t => (a k (i k t * x k) : ℝ))]; simp [e]
  have h := integral_quotientMeasure_eq_withDensity (μ := Measure.pi μ) (F := fun x => ∏ k, F k (x k)) cj b
    (Finset.measurable_prod _ fun k _ => (hF k).1.comp (measurable_pi_apply k))
    (fun t x => by simp only [Pi.mul_apply, hj, (hF _).2.1 _ _])
  have hk := fun k => integral_quotientMeasure_eq_withDensity (μ := μ k) (hc k) (ha k) (hF k).1 (hF k).2.1
  simp only [integrable_withDensity_iff_integrable_smul (ma _), integral_withDensity_eq_integral_smul (ma _)] at hk
  rw [integrable_withDensity_iff_integrable_smul mA, integral_withDensity_eq_integral_smul mA] at h
  have e : ∀ x : ∀ k, H k, (∏ k, a k (x k)) • ∏ k, F k (x k) = ∏ k, a k (x k) • F k (x k) := fun x =>
    (Finset.prod_smul _ _ _).symm
  simp only [e] at h
  refine ⟨h.1.2 (Integrable.fintype_prod_dep fun k => (hk k).1.1 (hF k).2.2), ?_⟩
  rw [h.2, integral_fintype_prod_eq_prod (fun k x => a k x • F k x)]
  simp only [(hk _).2]
end SimpleTraceFormula
end
end
section
open scoped Topology ENNReal Pointwise
open MeasureTheory Filter Function Set
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.BruhatQuotientIntegral
theorem hasSum_int {X H : Type} [Countable X] [MeasurableSpace H] {μ : Measure H} {F : X → H → ℂ}
    (mF : ∀ x, Measurable (F x)) (hf : ∑' x, ∫⁻ y, ‖F x y‖ₑ ∂μ ≠ ⊤) :
    HasSum (fun x => ∫ y, F x y ∂μ) (∫ y, ∑' x, F x y ∂μ) := by
  rw [integral_tsum (fun x => (mF x).aestronglyMeasurable) hf]
  exact (Summable.of_enorm (ne_top_of_le_ne_top hf
    (ENNReal.tsum_le_tsum fun x => enorm_integral_le_lintegral_enorm _))).hasSum
variable {T H : Type} [Group T] [TopologicalSpace T] [MeasurableSpace T] [LG T] [Group H] [TopologicalSpace H]
  [MeasurableSpace H] [LG H] {ν : Measure T} [IsTwoSidedHaarMeasure ν] {μ : Measure H} [IsTwoSidedHaarMeasure μ] {i : T →* H}
def orb (Γ : Subgroup H) (θ : H →* H) (δ : H) : Type := {γ : Γ // ∃ b ∈ Γ, γ = (θ b)⁻¹ * δ * b}
theorem hasSum_orbit_twistedOrbitalIntegral (hi : Topology.IsClosedEmbedding i) {Γ : Subgroup H} [Countable Γ] {D : Set H}
    (hD : IsFundamentalDomain Γ D μ) {θ : H →* H} (cθ : Continuous θ) (hθ : ∀ γ ∈ Γ, θ γ ∈ Γ) {φ : H → ℂ}
    (mφ : Measurable φ) {Λ : Subgroup T} {E : Set T} {δ : H} (hE : IsFundamentalDomain Λ E ν) (hv : ν E < ⊤)
    (hδ : δ ∈ Γ) (hT : ∀ t, (θ (i t))⁻¹ * δ * i t = δ) (hΛ : ∀ b, b ∈ Λ.map i ↔ b ∈ Γ ∧ (θ b)⁻¹ * δ * b = δ)
    (hI : Integrable (fun x => φ ((θ x)⁻¹ * δ * x)) (qm i ν μ)) :
    ∑' γ : orb Γ θ δ, ∫⁻ x in D, ‖φ ((θ x)⁻¹ * γ.1 * x)‖ₑ ∂μ ≠ ⊤ ∧
    HasSum (fun γ : orb Γ θ δ => ∫ x in D, φ ((θ x)⁻¹ * γ.1 * x) ∂μ) (ν.real E * TwistedOrbitalIntegral₂ i ν μ θ δ φ) := by
  obtain ⟨a, ha⟩ := exists_bru₂ (ν := ν) hi
  have hm : ∀ l : Λ, i l ∈ Γ := fun l => ((hΛ _).1 ⟨l, l.2, rfl⟩).1
  have : Countable Λ := Injective.countable (f := fun l : Λ => (⟨i l, hm l⟩ : Γ))
    fun l l' h => Subtype.ext (hi.injective (congrArg Subtype.val h))
  have : Countable (orb Γ θ δ) := by unfold orb; infer_instance
  choose r hr er using fun γ : orb Γ θ δ => γ.2
  let F : H → ℂ := fun x => φ ((θ x)⁻¹ * δ * x)
  have mF : Measurable F := mφ.comp (Continuous.measurable (by fun_prop))
  have act : ∀ b x, (θ (b * x))⁻¹ * δ * (b * x) = (θ x)⁻¹ * ((θ b)⁻¹ * δ * b) * x := fun b x => by
    simp [mul_assoc]
  have iF : Inv i F := fun t x => by simp only [F, act, hT]
  have eF : ∀ (γ : orb Γ θ δ) x, φ ((θ x)⁻¹ * γ.1 * x) = F (r γ * x) := fun γ x => by simp only [F, act, er]
  let e : orb Γ θ δ × Λ → Γ := fun p => ⟨(i p.2)⁻¹ * r p.1, Γ.mul_mem (Γ.inv_mem (hm _)) (hr _)⟩
  have eb : Bijective e := by
    refine ⟨fun p q h => ?_, fun g => ?_⟩
    · have h : (i p.2)⁻¹ * r p.1 = (i q.2)⁻¹ * r q.1 := congrArg Subtype.val h
      have h1 : p.1 = q.1 := by
        refine Subtype.ext (Subtype.ext ?_)
        have := act (i p.2)⁻¹ (r p.1)
        rw [h, act, ← map_inv i, ← map_inv i, hT, hT] at this
        rw [er, er, this]
      rw [h1, mul_left_inj, inv_inj] at h
      exact Prod.ext h1 (Subtype.ext (hi.injective h))
    · let γ : orb Γ θ δ := ⟨⟨(θ g)⁻¹ * δ * g, Γ.mul_mem (Γ.mul_mem (Γ.inv_mem (hθ _ g.2)) hδ) g.2⟩, g, g.2, rfl⟩
      obtain ⟨l, hl, el⟩ := (hΛ (r γ * g⁻¹)).2 ⟨Γ.mul_mem (hr _) (Γ.inv_mem g.2), by
        rw [act, ← er]; simp [γ, mul_assoc]⟩
      exact ⟨(γ, ⟨l, hl⟩), Subtype.ext (by simp [e, el])⟩
  have L := fun {G : H → ℝ≥0∞} => lat (G := G) hi.continuous ha hE hD r (Equiv.ofBijective e eb) fun _ => rfl
  simp only [eF]
  refine ⟨?_, ?_⟩
  · rw [L mF.enorm fun t x => congrArg enorm (iF t x)]
    exact ENNReal.mul_ne_top hv.ne hI.2.ne
  · have := of_lint (m := Measure.sum fun γ => (μ.restrict D).map (r γ * ·)) (m' := qm i ν μ) mF mF hv.ne
      fun g hg => by
        rw [lintegral_sum_measure, ← L (G := fun x => g (F x)) (hg.comp mF) fun t x => congrArg g (iF t x)]
        exact tsum_congr fun γ => lintegral_map (hg.comp mF) (measurable_const_mul _)
    have h := hasSum_integral_measure (this.1 hI)
    rw [this.2.2] at h
    simp only [integral_map (measurable_const_mul _).aemeasurable mF.aestronglyMeasurable] at h
    exact h
end SimpleTraceFormula.BruhatQuotientIntegral
namespace SimpleTraceFormula
open BruhatQuotientIntegral
theorem geo : GeometricSideExpansion := by
  intro H _ _ _ _ μ _ Γ _ D hD θ cθ hθ φ mφ ι _ T _ _ _ _ ν _ i Λ E δ h hinj hsup
  have h1 := fun k => hasSum_orbit_twistedOrbitalIntegral (h k).1 hD cθ hθ mφ (h k).2.1 (h k).2.2.1 (h k).2.2.2.1 (h k).2.2.2.2.1
    (h k).2.2.2.2.2.1 (h k).2.2.2.2.2.2
  have : ∀ k, Countable (orb Γ θ (δ k)) := fun k => by unfold orb; infer_instance
  let s : (Σ k, orb Γ θ (δ k)) → Γ := fun p => p.2.1
  have si : Injective s := by
    rintro ⟨k, γ, b, hb, e⟩ ⟨k', γ', b', hb', e'⟩ (rfl : γ = γ')
    obtain rfl : k = k' := hinj k k' (b * b'⁻¹) (Γ.mul_mem hb (Γ.inv_mem hb')) (by
      have : δ k = θ b * ((θ b')⁻¹ * δ k' * b') * b⁻¹ := by rw [← e', e]; group
      rw [this, map_mul, map_inv]; group)
    rfl
  have e : ∀ x, ∑' γ : Γ, φ ((θ x)⁻¹ * γ * x) = ∑' p, φ ((θ x)⁻¹ * s p * x) := fun x =>
    (si.tsum_eq (f := fun γ : Γ => φ ((θ x)⁻¹ * γ * x)) fun γ hγ => by
      obtain ⟨k, hk⟩ := hsup γ γ.2 x hγ
      exact ⟨⟨k, γ, hk⟩, rfl⟩).symm
  simp only [e]
  have := hasSum_int (μ := μ.restrict D) (F := fun p x => φ ((θ x)⁻¹ * s p * x))
    (fun p => mφ.comp (Continuous.measurable (by fun_prop))) (by
      rw [ENNReal.tsum_sigma', tsum_fintype]
      exact ENNReal.sum_ne_top.2 fun k _ => (h1 k).1)
  exact (this.sigma fun k => (h1 k).2).unique (hasSum_fintype _)
end SimpleTraceFormula
end
end
section
open scoped Topology ENNReal NNReal
open MeasureTheory Filter Set
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.ConjugationCharts
section un
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {μ' : Measure Y} {f : X → ℂ} {f' : Y → ℂ}
theorem setIntegral_biUnion_lt_congr (hf : Integrable f μ) (hf' : Integrable f' μ') (P : Set X → Set Y → Prop)
    (hi : ∀ a a' b b', P a a' → P b b' → P (a ∩ b) (a' ∩ b'))
    (hP : ∀ a a', P a a' → MeasurableSet a ∧ MeasurableSet a' ∧ ∫ x in a, f x ∂μ = ∫ x in a', f' x ∂μ') (n : ℕ) :
    ∀ (C : ℕ → Set X) (C' : ℕ → Set Y), (∀ i, P (C i) (C' i)) →
      ∫ x in ⋃ i < n, C i, f x ∂μ = ∫ x in ⋃ i < n, C' i, f' x ∂μ' := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro C C' h
    have e {Z : Type} [MeasurableSpace Z] {m : Measure Z} {g : Z → ℂ} (hg : Integrable g m) (B : ℕ → Set Z)
        (hB : ∀ i, MeasurableSet (B i)) : ∫ x in ⋃ i < n + 1, B i, g x ∂m =
        ∫ x in ⋃ i < n, B i, g x ∂m + ∫ x in B n, g x ∂m - ∫ x in ⋃ i < n, (B i ∩ B n), g x ∂m := by
      have h1 := integral_inter_add_diff (μ := m) (f := g) (s := ⋃ i < n, B i) (hB n) hg.integrableOn
      have h2 := setIntegral_union (μ := m) (f := g) (s := (⋃ i < n, B i) \ B n) (t := B n) disjoint_sdiff_left (hB n)
        hg.integrableOn hg.integrableOn
      rw [biUnion_lt_succ, ← diff_union_self, h2, ← h1, iUnion₂_inter]; ring
    rw [e hf C fun i => (hP _ _ (h i)).1, e hf' C' fun i => (hP _ _ (h i)).2.1, ih C C' h, (hP _ _ (h n)).2.2,
      ih _ _ fun i => hi _ _ _ _ (h i) (h n)]
theorem un (hf : Integrable f μ) (hf' : Integrable f' μ') (P : Set X → Set Y → Prop)
    (hi : ∀ a a' b b', P a a' → P b b' → P (a ∩ b) (a' ∩ b'))
    (hP : ∀ a a', P a a' → MeasurableSet a ∧ MeasurableSet a' ∧ ∫ x in a, f x ∂μ = ∫ x in a', f' x ∂μ')
    {ι : Type} {s : Set ι} (hs : s.Countable) (C : ι → Set X) (C' : ι → Set Y) (h : ∀ i ∈ s, P (C i) (C' i)) :
    ∫ x in ⋃ i ∈ s, C i, f x ∂μ = ∫ x in ⋃ i ∈ s, C' i, f' x ∂μ' := by
  rcases s.eq_empty_or_nonempty with rfl | hn
  · simp
  obtain ⟨u, rfl⟩ := hs.exists_eq_range hn
  have e {Z : Type} [MeasurableSpace Z] {m : Measure Z} {g : Z → ℂ} (hg : Integrable g m) (B : ι → Set Z)
      (hB : ∀ i, MeasurableSet (B (u i))) : Tendsto (fun n => ∫ x in ⋃ i < n, B (u i), g x ∂m) atTop
      (𝓝 (∫ x in ⋃ i ∈ range u, B i, g x ∂m)) := by
    have := tendsto_setIntegral_of_monotone (μ := m) (f := g) (s := fun n => ⋃ i < n, B (u i))
      (fun n => .biUnion (to_countable _) fun i _ => hB i)
      (fun a b hab => biUnion_subset_biUnion_left fun i hi => lt_of_lt_of_le hi hab) hg.integrableOn
    convert this using 3
    congr 1
    ext x; simp only [mem_iUnion, mem_range]
    exact ⟨fun ⟨_, ⟨i, rfl⟩, h⟩ => ⟨i + 1, i, by simp, h⟩, fun ⟨_, i, _, h⟩ => ⟨_, ⟨i, rfl⟩, h⟩⟩
  have h' i := h _ (mem_range_self (f := u) i)
  refine tendsto_nhds_unique (e hf C fun i => (hP _ _ (h' i)).1) ?_
  simp only [fun n => setIntegral_biUnion_lt_congr hf hf' P hi hP n (fun i => C (u i)) (fun i => C' (u i)) h']
  exact e hf' C' fun i => (hP _ _ (h' i)).2.1
end un
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] (μ : Measure G) [IsTwoSidedHaarMeasure μ]
theorem swap {f : G → ℂ} (hm : Measurable f) (hf : Integrable f μ) (β : G → G → ℝ≥0) (hβ : Measurable β.uncurry)
    (c : ℝ≥0) (S : Set G) (hS : MeasurableSet S)
    (h : ∀ g, ∫⁻ x, β (x * g * x⁻¹) x ∂μ = S.indicator (fun _ => (c : ℝ≥0∞)) g) :
    c * ∫ g in S, f g ∂μ = ∫ g, ∫ x, (β g x : ℝ) * f (x⁻¹ * g * x) ∂μ ∂μ := by
  have mp : MeasurePreserving (fun p : G × G => (p.1, p.1⁻¹ * p.2 * p.1)) (μ.prod μ) (μ.prod μ) :=
    (MeasurePreserving.id μ).skew_product (g := fun x g => x⁻¹ * g * x) (by fun_prop) (.of_forall fun x =>
      ((measurePreserving_mul_right μ x).comp (measurePreserving_mul_left μ x⁻¹)).map_eq)
  have mb : Measurable fun p : G × G => β (p.1 * p.2 * p.1⁻¹) p.1 :=
    hβ.comp (f := fun p : G × G => (p.1 * p.2 * p.1⁻¹, p.1)) (by fun_prop)
  let Φ : G × G → ℂ := fun p => (β (p.1 * p.2 * p.1⁻¹) p.1 : ℝ) * f p.2
  have mΦ : Measurable Φ := by fun_prop
  have iΦ : Integrable Φ (μ.prod μ) := by
    refine ⟨mΦ.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ mΦ.enorm.aemeasurable]
    calc _ ≤ ∫⁻ g, c * ‖f g‖ₑ ∂μ := lintegral_mono fun g => by
          have (x : G) : ‖Φ (x, g)‖ₑ = β (x * g * x⁻¹) x * ‖f g‖ₑ := by
            simp [Φ, enorm_mul, enorm_eq_nnnorm]
          simp only [this]
          rw [lintegral_mul_const _ (by fun_prop), h]
          exact mul_le_mul_left (indicator_le_self _ _ g) _
      _ < ⊤ := by rw [lintegral_const_mul _ hm.enorm]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top hf.2
  have e1 : ∫ p, Φ p ∂μ.prod μ = c * ∫ g in S, f g ∂μ := by
    rw [integral_prod_symm _ iΦ, ← integral_indicator hS, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun g => ?_)
    simp only [Φ]
    have := integral_toReal (μ := μ) (f := fun x => β (x * g * x⁻¹) x) (by fun_prop) (.of_forall fun _ => ENNReal.coe_lt_top)
    simp only [ENNReal.coe_toReal] at this
    rw [integral_mul_const, integral_complex_ofReal, this, h]
    by_cases hg : g ∈ S <;> simp [hg]
  have i2 := mp.integrable_comp_of_integrable iΦ
  rw [← e1, ← mp.map_eq, integral_map mp.measurable.aemeasurable mΦ.aestronglyMeasurable]
  rw [show (fun p : G × G => Φ (p.1, p.1⁻¹ * p.2 * p.1)) = Φ ∘ _ from rfl, integral_prod_symm _ i2]
  simp [Φ, mul_assoc]
def IsMeasurableZpowersDomain (z : G) (W : Set G) : Prop := MeasurableSet W ∧ (∀ x, z * x = x * z) ∧ ∀ x, ∃! k : ℤ, z ^ k * x ∈ W
theorem IsMeasurableZpowersDomain.fd {z : G} {W : Set G} (h : IsMeasurableZpowersDomain z W) : IsFundamentalDomain (Subgroup.zpowers z) W μ := by
  refine .mk' h.1.nullMeasurableSet fun x => ?_
  obtain ⟨k, hk, hu⟩ := h.2.2 x
  refine ⟨⟨z ^ k, k, rfl⟩, hk, ?_⟩
  rintro ⟨_, k', rfl⟩ h'
  obtain rfl := hu k' h'
  rfl
theorem IsMeasurableZpowersDomain.comm {z : G} {W : Set G} (h : IsMeasurableZpowersDomain z W) (k : ℤ) (x : G) : z ^ k * x = x * z ^ k :=
  (Commute.zpow_left (h.2.1 x) k).eq
theorem IsMeasurableZpowersDomain.pre {z : G} {W : Set G} (h : IsMeasurableZpowersDomain z W) (y : G) : IsMeasurableZpowersDomain z ((y * ·) ⁻¹' W) :=
  ⟨measurable_const_mul y h.1, h.2.1, fun x => by
    simpa only [mem_preimage, ← mul_assoc, ← h.comm _ y] using h.2.2 (y * x)⟩
theorem IsMeasurableZpowersDomain.inv {z : G} {W : Set G} (h : IsMeasurableZpowersDomain z W) : IsMeasurableZpowersDomain z W⁻¹ := ⟨h.1.inv, h.2.1, fun x => by
  obtain ⟨k, hk, hu⟩ := h.2.2 x⁻¹
  refine ⟨-k, by simpa [← h.comm] using hk, fun k' h' => ?_⟩
  rw [← hu (-k') (by simpa [← h.comm, ← zpow_neg] using h'), neg_neg]⟩
theorem IsMeasurableZpowersDomain.meas {z : G} {W W' : Set G} (h : IsMeasurableZpowersDomain z W) (h' : IsMeasurableZpowersDomain z W') {U : Set G} (hU : MeasurableSet U) (g : G) :
    μ (W ∩ {x | x⁻¹ * g * x ∈ U}) = μ (W' ∩ {x | x⁻¹ * g * x ∈ U}) := by
  have : Countable (Subgroup.zpowers z) := (countable_range _).to_subtype
  rw [inter_comm, inter_comm W']
  refine (h.fd μ).measure_set_eq (h'.fd μ) ((by fun_prop : Measurable fun x : G => x⁻¹ * g * x) hU) ?_
  rintro ⟨_, k, rfl⟩
  ext x
  show (z ^ k * x)⁻¹ * g * (z ^ k * x) ∈ U ↔ x⁻¹ * g * x ∈ U
  rw [← mul_assoc, mul_inv_rev, mul_assoc x⁻¹, mul_assoc x⁻¹, mul_assoc _ g, ← h.comm k g, inv_mul_cancel_left]
theorem IsMeasurableZpowersDomain.conj {z : G} {W : Set G} (h : IsMeasurableZpowersDomain z W) {U : Set G} (hU : MeasurableSet U) (g y : G) :
    μ (W ∩ {x | x⁻¹ * (y * g * y⁻¹) * x ∈ U}) = μ (W ∩ {x | x⁻¹ * g * x ∈ U}) := by
  rw [h.meas μ (h.pre y) hU g, ← measure_preimage_mul μ y]
  congr 1; ext x; simp [mul_assoc]
theorem IsMeasurableZpowersDomain.inv_meas {z : G} {W : Set G} (h : IsMeasurableZpowersDomain z W) {U : Set G} (hU : MeasurableSet U) (g : G) :
    μ (W ∩ {x | x * g * x⁻¹ ∈ U}) = μ (W ∩ {x | x⁻¹ * g * x ∈ U}) := by
  rw [h.meas μ h.inv hU g, ← Measure.measure_inv μ]
  congr 1; ext x; simp
theorem cnt {M : Type} [Group M] (J : M →* G) (HL : Subgroup M) (H : Subgroup G) (ho : IsOpen (H : Set G))
    (hJ : ∀ l, J l ∈ H ↔ l ∈ HL) (W : Set G) (hW : ∀ x, ∀ h ∈ H, x * h ∈ W ↔ x ∈ W) :
    μ (W ∩ {x | ∃ l, (J l)⁻¹ * x ∈ H}) = (∑' _ : {q : M ⧸ HL // J q.out ∈ W}, 1) * μ H := by
  let s : {q : M ⧸ HL // J q.out ∈ W} → Set G := fun q => ((J q.1.out)⁻¹ * ·) ⁻¹' H
  have so q : IsOpen (s q) := ho.preimage (by fun_prop)
  have sd : Pairwise (Function.onFun Disjoint s) := fun q q' hq => disjoint_left.2 fun x h h' => hq (by
    have := H.mul_mem h (H.inv_mem h')
    simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left, ← map_inv, ← map_mul, hJ] at this
    exact Subtype.ext (by rw [← q.1.out_eq, ← q'.1.out_eq]; exact QuotientGroup.eq.2 this))
  have := sd.countable_of_isOpen_disjoint so fun q => ⟨J q.1.out, by simp [s]⟩
  have e : W ∩ {x | ∃ l, (J l)⁻¹ * x ∈ H} = ⋃ q, s q := by
    ext x; simp only [mem_inter_iff, mem_setOf_eq, mem_iUnion]
    constructor
    · rintro ⟨hx, l, hl⟩
      obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul HL l
      have : (J (l : M ⧸ HL).out)⁻¹ * x ∈ H := by
        rw [hh, map_mul, mul_inv_rev, mul_assoc]; exact H.mul_mem (H.inv_mem ((hJ _).2 h.2)) hl
      exact ⟨⟨l, (hW _ _ this).1 (by simpa using hx)⟩, this⟩
    · rintro ⟨q, hq⟩
      exact ⟨by simpa using (hW _ _ hq).2 q.2, _, hq⟩
  rw [e, measure_iUnion sd fun q => (so q).measurableSet, ← ENNReal.tsum_mul_right]
  simp [s]
end SimpleTraceFormula.ConjugationCharts
end
end
section
open scoped Topology ENNReal
open MeasureTheory Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.Elem

variable {T H : Type} [Group T] [TopologicalSpace T] [MeasurableSpace T] [LG T] [Group H] [TopologicalSpace H]
  [MeasurableSpace H] [LG H] (ν : Measure T) [IsTwoSidedHaarMeasure ν] (μ : Measure H) [IsTwoSidedHaarMeasure μ]
theorem vol (i : T →* H) (hi : Topology.IsClosedEmbedding i) (y₀ : H) (I : Subgroup H) (hIo : IsOpen (I : Set H))
    (hIc : IsCompact (I : Set H)) (F₀ : H → ℂ) (hF : ∀ x, F₀ x = if ∃ c, ∃ k ∈ I, x = i c * y₀ * k then 1 else 0) :
    ∫ x, F₀ x ∂qm i ν μ = ((μ.real I / ν.real {t | y₀⁻¹ * i t * y₀ ∈ I} : ℝ) : ℂ) := by
  obtain ⟨-, -, -, -, h5, -⟩ := qm' T H ν μ i hi
  have hic : Continuous i := hi.continuous
  set V : Set T := {t | y₀⁻¹ * i t * y₀ ∈ I}
  have Vo : IsOpen V := hIo.preimage ((continuous_const.mul hic).mul continuous_const)
  have V1 : (1 : T) ∈ V := by simp [V]
  have Vc : IsCompact V := by
    have : V = i ⁻¹' ((fun x => y₀ * x * y₀⁻¹) '' (I : Set H)) := by
      ext t; simp only [V, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image]
      exact ⟨fun h => ⟨_, h, by group⟩, fun ⟨k, hk, e⟩ => by rw [← e]; group; exact hk⟩
    rw [this]; exact hi.isCompact_preimage (hIc.image (by fun_prop))
  have V0 : ν V ≠ 0 := Vo.measure_ne_zero ν ⟨1, V1⟩
  have Vt : ν V ≠ ⊤ := Vc.measure_lt_top.ne
  set S : Set H := {x | y₀⁻¹ * x ∈ I}
  have So : IsOpen S := hIo.preimage (continuous_const.mul continuous_id)
  set f : H → ℂ := S.indicator fun _ => 1
  have hf : Measurable f := measurable_const.indicator So.measurableSet
  have Sc : μ S ≠ ⊤ := by
    have : S = (fun x => y₀ * x) '' (I : Set H) := by
      ext x; simp only [S, Set.mem_ofPred_eq, Set.mem_image]
      exact ⟨fun h => ⟨_, h, by group⟩, fun ⟨k, hk, e⟩ => by rw [← e]; group; exact hk⟩
    rw [this]; exact (hIc.image (by fun_prop)).measure_lt_top.ne
  have fi : Integrable f μ := (integrable_indicator_iff So.measurableSet).2 (integrableOn_const Sc)
  have key : ∀ x, ∫ t, f (i t * x) ∂ν = (ν.real V : ℂ) * F₀ x := fun x => by
    have e : (fun t => f (i t * x)) = ({t | y₀⁻¹ * (i t * x) ∈ I} : Set T).indicator fun _ => (1 : ℂ) := by
      ext t; simp [f, S, Set.indicator]
    have hm : MeasurableSet ({t | y₀⁻¹ * (i t * x) ∈ I} : Set T) :=
      (hIo.preimage (continuous_const.mul (hic.mul continuous_const))).measurableSet
    rw [e, integral_indicator_const _ hm, hF]
    split_ifs with h
    · obtain ⟨c, k, hk, rfl⟩ := h
      have : ({t | y₀⁻¹ * (i t * (i c * y₀ * k)) ∈ I} : Set T) = (fun t => t * c) ⁻¹' V := by
        ext t; simp only [V, Set.mem_ofPred_eq, Set.mem_preimage, map_mul]
        rw [show y₀⁻¹ * (i t * (i c * y₀ * k)) = (y₀⁻¹ * (i t * i c) * y₀) * k by group]
        exact (Subgroup.mul_mem_cancel_right _ hk)
      rw [this, Measure.real, measure_preimage_mul_right]; simp [Measure.real, V]
    · have : ({t | y₀⁻¹ * (i t * x) ∈ I} : Set T) = ∅ := by
        ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun ht => h ⟨t⁻¹, _, ht, by simp⟩
      simp [this]
  obtain ⟨-, h2⟩ := h5 f hf fi
  simp only [key, integral_const_mul] at h2
  have hμ : ∫ x, f x ∂μ = (μ.real I : ℂ) := by
    rw [integral_indicator_const _ So.measurableSet]
    have : S = (fun x => y₀⁻¹ * x) ⁻¹' (I : Set H) := rfl
    rw [this, Measure.real, measure_preimage_mul]; simp [Measure.real]
  rw [hμ] at h2
  have : (ν.real V : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero, Measure.real, ENNReal.toReal_eq_zero_iff, not_or]; exact ⟨V0, Vt⟩
  rw [Complex.ofReal_div, eq_div_iff this, mul_comm, h2]
end Elem
end SimpleTraceFormula
end
end
