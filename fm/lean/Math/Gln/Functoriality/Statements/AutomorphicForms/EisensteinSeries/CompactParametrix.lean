import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.Statement
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IsobaricSumTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent)
open RamanujanSelberg (Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (G ArchimedeanGL₃ GF)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG tG aT)
namespace CompactPartParametrix
section gen
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
theorem cover (C V : Set H) (hC : IsCompact C) (hV : V ∈ 𝓝 (1 : H)) :
    ∃ (l : ℕ) (x : Fin l → H) (B : Fin l → Set H), (∀ i, x i ∈ C) ∧ (∀ i, MeasurableSet (B i)) ∧
      (∀ i, ∀ g ∈ B i, (x i)⁻¹ * g ∈ V) ∧ (∀ g ∈ C, ∃ i, g ∈ B i) ∧ ∀ i j g, g ∈ B i → g ∈ B j → i = j := by
  let U : H → Set H := fun x => (fun g => x⁻¹ * g) ⁻¹' interior V
  have hUo : ∀ x, IsOpen (U x) := fun x => isOpen_interior.preimage (continuous_const.mul continuous_id)
  have hxU : ∀ x, x ∈ U x := fun x => by
    change x⁻¹ * x ∈ interior V
    rw [inv_mul_cancel]; exact mem_interior_iff_mem_nhds.2 hV
  obtain ⟨T, hT, hcov⟩ := hC.elim_nhds_subcover U (fun x _ => (hUo x).mem_nhds (hxU x))
  let f : Fin T.card ≃ T := T.equivFin.symm
  let x : Fin T.card → H := fun i => (f i : H)
  refine ⟨T.card, x, fun i => U (x i) \ ⋃ j ∈ {j | j < i}, U (x j), fun i => hT _ (f i).2, fun i => ?_, ?_, ?_, ?_⟩
  · exact (hUo _).measurableSet.diff (MeasurableSet.biUnion (Set.to_countable _) fun j _ => (hUo _).measurableSet)
  · intro i g hg
    exact interior_subset hg.1
  · intro g hg
    have h1 := hcov hg
    simp only [Set.mem_iUnion] at h1
    obtain ⟨y, hy, hgy⟩ := h1
    have hne : (Finset.univ.filter fun i => g ∈ U (x i)).Nonempty :=
      ⟨f.symm ⟨y, hy⟩, by simpa [x] using hgy⟩
    refine ⟨(Finset.univ.filter fun i => g ∈ U (x i)).min' hne, (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2, ?_⟩
    simp only [Set.mem_iUnion, not_exists]
    intro j hj hgj
    have := Finset.min'_le (Finset.univ.filter fun i => g ∈ U (x i)) j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hgj⟩)
    exact absurd hj (not_lt.2 this)
  · intro i j g hi hj
    rcases lt_trichotomy i j with h | h | h
    · exact absurd (Set.mem_biUnion (show i ∈ {k | k < j} from h) hi.1) hj.2
    · exact h
    · exact absurd (Set.mem_biUnion (show j ∈ {k | k < i} from h) hj.1) hi.2
def Lop {l : ℕ} (o : Oper H) (nr : H → H) (E : H → ℂ) (x : Fin l → H) (B : Fin l → Set H) (φ : H → ℂ) (y : H) : ℂ :=
  E y * (o.act φ (nr y) - ∑ i, (B i).indicator (fun _ => (1 : ℂ)) (nr y) * o.act φ (x i))
def Eop {l : ℕ} (nr : H → H) (E : H → ℂ) (B : Fin l → Set H) (i : Fin l) (y : H) : ℂ :=
  E y * (B i).indicator (fun _ => (1 : ℂ)) (nr y)
theorem measurable_partitionCoefficient {l : ℕ} (nr : H → H) (E : H → ℂ) (B : Fin l → Set H) (hnr : Measurable nr) (hE : Measurable E)
    (hB : ∀ i, MeasurableSet (B i)) (i : Fin l) : Measurable (Eop nr E B i) :=
  hE.mul ((measurable_const.indicator (hB i)).comp hnr)
theorem norm_partitionCoefficient_le {l : ℕ} (nr : H → H) (E : H → ℂ) (B : Fin l → Set H) (i : Fin l) (y : H) : ‖Eop nr E B i y‖ ≤ ‖E y‖ := by
  unfold Eop
  rw [norm_mul]
  by_cases h : nr y ∈ B i
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]
theorem weightedOperator_of_partition {l : ℕ} (wt : H → ℝ) (hpos : ∀ g, 0 < wt g) (P : Set H) (o : Oper H) (nr : H → H) (E : H → ℂ)
    (x : Fin l → H) (B : Fin l → Set H) (C C₁ V : Set H) (e M : ℝ) (he : 0 ≤ e) (hM : 0 ≤ M)
    (hE : Measurable E) (hnr : Measurable nr) (hP : ∀ y ∈ P, nr y ∈ C) (hEw : ∀ y ∈ P, ‖E y‖ ≤ wt y)
    (hloc : ∀ φ, MemWeightedSpace wt φ → IsBorelLocallyBounded φ) (hact : ∀ φ, IsBorelLocallyBounded φ → IsBorelLocallyBounded (o.act φ))
    (hadd : ∀ φ ψ, IsBorelLocallyBounded φ → IsBorelLocallyBounded ψ → o.act (φ + ψ) = o.act φ + o.act ψ)
    (hsm : ∀ (c : ℂ) φ, o.act (c • φ) = c • o.act φ)
    (hxC : ∀ i, ∀ z ∈ C₁, wt (x i * z) ≤ M)
    (hS : ∀ φ, IsBorelLocallyBounded φ → ∀ y, ∀ y' ∈ V, ∀ b, (∀ x ∈ C₁, ‖φ (y * x)‖ ≤ b) → ‖o.act φ (y * y') - o.act φ y‖ ≤ e * b)
    (hB : ∀ i, MeasurableSet (B i)) (hBV : ∀ i, ∀ g ∈ B i, (x i)⁻¹ * g ∈ V) (hBC : ∀ g ∈ C, ∃ i, g ∈ B i)
    (hBu : ∀ i j g, g ∈ B i → g ∈ B j → i = j) : IsWeightedOperator wt P (Lop o nr E x B) (e * M) := by
  refine ⟨mul_nonneg he hM, fun φ h => ?_, ?_, ?_, ?_⟩
  · have hm := (hact φ (hloc φ h)).1
    refine hE.mul ((hm.comp hnr).sub (Finset.measurable_sum _ fun i _ => ?_))
    exact ((measurable_const.indicator (hB i)).comp hnr).mul measurable_const
  · intro φ b hb y hy
    have hl : IsBorelLocallyBounded φ := hloc φ ⟨b, hb⟩
    have hb0 : 0 ≤ b := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hb.2 y)) (hpos _)
    obtain ⟨i₀, hi₀⟩ := hBC _ (hP y hy)
    have hsum : ∑ i, (B i).indicator (fun _ => (1 : ℂ)) (nr y) * o.act φ (x i) = o.act φ (x i₀) := by
      rw [Finset.sum_eq_single i₀]
      · simp [Set.indicator_of_mem hi₀]
      · intro j _ hj
        have : nr y ∉ B j := fun h => hj (hBu _ _ _ h hi₀)
        simp [Set.indicator_of_notMem this]
      · simp
    have h1 := hS φ hl (x i₀) _ (hBV i₀ _ hi₀) (b * M) (fun z hz =>
      (hb.2 _).trans (mul_le_mul_of_nonneg_left (hxC i₀ z hz) hb0))
    rw [mul_inv_cancel_left] at h1
    unfold Lop
    rw [hsum, norm_mul]
    calc ‖E y‖ * ‖o.act φ (nr y) - o.act φ (x i₀)‖ ≤ wt y * (e * (b * M)) :=
          mul_le_mul (hEw y hy) h1 (norm_nonneg _) (hpos y).le
      _ = e * M * b * wt y := by ring
  · intro φ ψ hφ hψ y hy
    have e1 := hadd φ ψ (hloc φ hφ) (hloc ψ hψ)
    simp only [Lop, e1, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  · intro c φ hφ y hy
    simp only [Lop, hsm, Pi.smul_apply, smul_eq_mul]
    have : ∑ i, (B i).indicator (fun _ => (1 : ℂ)) (nr y) * (c * o.act φ (x i)) =
        c * ∑ i, (B i).indicator (fun _ => (1 : ℂ)) (nr y) * o.act φ (x i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    ring
theorem mul_act_sub_remainder_eq_sum {l : ℕ} (o : Oper H) (nr : H → H) (E : H → ℂ) (x : Fin l → H) (B : Fin l → Set H) (φ : H → ℂ) (y : H) :
    E y * o.act φ (nr y) - Lop o nr E x B φ y = ∑ i, o.act φ (x i) * Eop nr E B i y := by
  simp only [Lop, Eop, mul_sub, Finset.mul_sum]
  rw [sub_sub_cancel]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem act_cen (o : Oper H) (u : H) (f : ℂ) (φ : H → ℂ) (h : ∀ g, φ (u * g) = f * φ g) (g : H) :
    o.act φ (u * g) = f * o.act φ g := by
  unfold Oper.act
  let _ := o.ms
  have : ∀ z, o.a z * φ (u * g * o.j z) = f * (o.a z * φ (g * o.j z)) := fun z => by
    rw [mul_assoc u, h]; ring
  simp only [this]
  exact integral_const_mul _ _
end gen
theorem inv_loc {d : ℕ} (A : ℂ → Vec d →L[ℂ] Vec d) (hA : Differentiable ℂ A) (t₀ : ℂ)
    (hb : Function.Bijective (A t₀)) : AnalyticAt ℂ (fun t => Ring.inverse (A t)) t₀ ∧
      ∀ᶠ t in 𝓝 t₀, ∀ w, A t (Ring.inverse (A t) w) = w := by
  let e : Vec d ≃ₗ[ℂ] Vec d := LinearEquiv.ofBijective (A t₀ : Vec d →ₗ[ℂ] Vec d) hb
  let u := (e.toContinuousLinearEquiv).toUnit
  have hu : (u : Vec d →L[ℂ] Vec d) = A t₀ := by
    ext1 w
    rfl
  constructor
  · have h1 : AnalyticAt ℂ Ring.inverse (A t₀) := hu ▸ analyticAt_inverse (𝕜 := ℂ) u
    exact h1.comp (hA.analyticAt t₀)
  · have h2 : IsUnit (A t₀) := hu ▸ u.isUnit
    have h3 : ∀ᶠ t in 𝓝 t₀, IsUnit (A t) :=
      hA.continuous.continuousAt.eventually (Units.isOpen.mem_nhds h2)
    filter_upwards [h3] with t ht w
    have := Ring.mul_inverse_cancel _ ht
    exact DFunLike.congr_fun this w
end CompactPartParametrix
end IsobaricSumTheory
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent)
open RamanujanSelberg (Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (G ArchimedeanGL₃ GF)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG tG aT)
namespace CompactPartParametrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem nrm_cont (hB : Bas) : Continuous (normOneProjection : G K n → G K n) := by
  obtain ⟨hL, -, -, -, -, hS, -, hA, -⟩ := hB K n
  have h1 : Continuous fun τ : ℝ => (aSc τ : G K n) := by
    have : (fun τ : ℝ => (aSc τ : G K n)) = fun τ : ℝ => splitTorusElement fun _ => τ := funext hS
    rw [this]
    exact hA.comp (continuous_pi fun _ => continuous_id)
  have h2 : Continuous fun y : G K n => -(LogAbsDet y / (dK K * n)) := (hL.div_const _).neg
  exact (h1.comp h2).mul continuous_id
theorem aSc_add (hB : Bas) (a b : ℝ) : (aSc (a + b) : G K n) = aSc a * aSc b := by
  obtain ⟨-, -, -, -, -, hS, hT, -⟩ := hB K n
  rw [hS, hS, hS, ← hT]
  rfl
theorem aSc_zero (hB : Bas) : (aSc 0 : G K n) = 1 := by
  have h := aSc_add (K := K) (n := n) hB 0 0
  rw [add_zero] at h
  exact (left_eq_mul.1 h)
theorem logAbsDet_centralScalar (hB : Bas) (τ : ℝ) : LogAbsDet (aSc τ : G K n) = dK K * n * τ := by
  obtain ⟨-, -, -, -, hD, hS, -⟩ := hB K n
  rw [hS, hD]
  simp [mul_assoc]
theorem degree_mul_rank_pos (hn : 0 < n) : (0 : ℝ) < dK K * n :=
  mul_pos (by exact_mod_cast dK_pos) (by exact_mod_cast hn)
theorem nrm_eq (hB : Bas) (y : G K n) : aSc (LogAbsDet y / (dK K * n)) * normOneProjection y = y := by
  unfold normOneProjection
  rw [← mul_assoc, ← aSc_add hB, add_neg_cancel, aSc_zero hB, one_mul]
theorem logAbsDet_normalized_eq_zero (hB : Bas) (hn : 0 < n) (y : G K n) : LogAbsDet (normOneProjection y) = 0 := by
  obtain ⟨-, hM, -⟩ := hB K n
  have h := degree_mul_rank_pos (K := K) hn
  unfold normOneProjection
  have h2 : ∀ u L : ℝ, u ≠ 0 → u * -(L / u) + L = 0 := fun u L hu => by field_simp; ring
  rw [hM, logAbsDet_centralScalar hB]
  exact h2 _ _ h.ne'
def CentralExponentialFactor (c : ℂ) (y : G K n) : ℂ := exp (c * (dK K * n * ((LogAbsDet y / (dK K * n) : ℝ) : ℂ)))
theorem measurable_centralExponentialFactor (hB : Bas) (c : ℂ) : Measurable (CentralExponentialFactor c : G K n → ℂ) := by
  obtain ⟨hL, -⟩ := hB K n
  have : Continuous (CentralExponentialFactor c : G K n → ℂ) := by
    unfold CentralExponentialFactor
    have h1 : Continuous fun y : G K n => ((LogAbsDet y / (dK K * n) : ℝ) : ℂ) :=
      continuous_ofReal.comp (hL.div_const _)
    exact Complex.continuous_exp.comp (continuous_const.mul (continuous_const.mul h1))
  exact this.measurable
theorem norm_centralExponentialFactor (c : ℂ) (y : G K n) :
    ‖CentralExponentialFactor c y‖ = Real.exp (c.re * (dK K * n * (LogAbsDet y / (dK K * n)))) := by
  unfold CentralExponentialFactor
  rw [Complex.norm_exp]
  congr 1
  have : (dK K * n * ((LogAbsDet y / (dK K * n) : ℝ) : ℂ) : ℂ) = ((dK K * n * (LogAbsDet y / (dK K * n)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.re_mul_ofReal]
theorem norm_centralExponentialFactor_le_weight (hB : Bas) (hW : Wt1) (hn : 0 < n) (c : ℂ) (r : ℕ) (y : G K n) : ‖CentralExponentialFactor c y‖ ≤ heightWeight₂ c.re r y := by
  obtain ⟨-, hom, -, hwg⟩ := hW hB K n
  obtain ⟨-, -, -, hwc, -⟩ := hwg c.re r
  have h1 : heightWeight₂ c.re r y = Real.exp (c.re * (dK K * n * (LogAbsDet y / (dK K * n)))) * heightWeight₂ c.re r (normOneProjection y) := by
    conv_lhs => rw [← nrm_eq hB y]
    exact hwc _ _
  have h2 : 1 ≤ heightWeight₂ c.re r (normOneProjection y) := by
    unfold heightWeight₂
    rw [logAbsDet_normalized_eq_zero hB hn, mul_zero, Real.exp_zero, one_mul]
    exact one_le_pow₀ (hom _).1
  rw [norm_centralExponentialFactor, h1]
  exact le_mul_of_one_le_right (Real.exp_pos _).le h2
end CompactPartParametrix
open CompactPartParametrix in
theorem parametrix_compact_part : CompactPartParametrix := by
  intro hB hO hW K _ _ n hn d sec c r C hC hSm t₀ δ hδ
  obtain ⟨o, A, hPolynomialPresentation, hbij, hsm⟩ := hSm t₀
  have hsm' : ∃ C₁ : Set (G K n), IsCompact C₁ ∧ ∀ ε > (0 : ℝ), ∃ V ∈ 𝓝 (1 : G K n), ∀ φ, IsBorelLocallyBounded φ → ∀ y, ∀ y' ∈ V, ∀ b,
      (∀ x ∈ C₁, ‖φ (y * x)‖ ≤ b) → ‖o.act φ (y * y') - o.act φ y‖ ≤ ε * b := hsm
  obtain ⟨C₁, hC₁, hSmo⟩ := hsm'
  obtain ⟨-, -, -, hwg⟩ := hW hB K n
  obtain ⟨hwm, hwp, -, -, -, hwb, -⟩ := hwg c.re r
  obtain ⟨-, -, hOact, -⟩ := hO K n
  obtain ⟨han, hev⟩ := inv_loc A hPolynomialPresentation.1 t₀ hbij
  obtain ⟨M, hM⟩ := hwb (C * C₁) (hC.mul hC₁)
  set a : ℂ → Vec d →L[ℂ] Vec d := fun t => Ring.inverse (A t) with ha
  set e : ℝ := δ / ((|M| + 1) * (‖a t₀‖ + 1)) with he
  have hden : 0 < (|M| + 1) * (‖a t₀‖ + 1) := by positivity
  have he0 : 0 < e := div_pos hδ hden
  obtain ⟨V, hV, hS⟩ := hSmo e he0
  obtain ⟨l, x, B, hxC, hBm, hBV, hBC, hBu⟩ := cover C V hC hV
  have hloc : ∀ φ, MemWeightedSpace (heightWeight₂ c.re r : G K n → ℝ) φ → IsBorelLocallyBounded φ := by
    rintro φ ⟨b, hb⟩
    refine ⟨hb.1, fun Q hQ => ?_⟩
    obtain ⟨Cq, hCq⟩ := hwb Q hQ
    have hb0 : 0 ≤ b := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hb.2 1)) (hwp _)
    exact ⟨b * Cq, fun g hg => (hb.2 g).trans (mul_le_mul_of_nonneg_left (hCq g hg) hb0)⟩
  have hnrm : Measurable (normOneProjection : G K n → G K n) := (nrm_cont hB).measurable
  have hW1 : IsWeightedOperator (heightWeight₂ c.re r) {y : G K n | normOneProjection y ∈ C} (Lop o normOneProjection (CentralExponentialFactor c) x B) (e * |M|) :=
    weightedOperator_of_partition _ hwp _ o normOneProjection (CentralExponentialFactor c) x B C C₁ V e |M| he0.le (abs_nonneg _) (measurable_centralExponentialFactor hB c) hnrm (fun y hy => hy)
      (fun y _ => norm_centralExponentialFactor_le_weight hB hW hn c r y) hloc (fun φ h => (hOact o φ).1 h)
      (fun φ ψ h1 h2 => (hOact o φ).2.2.2.1 ψ h1 h2) (fun c' φ => (hOact o φ).2.2.1 c')
      (fun i z hz => (hM _ (Set.mul_mem_mul (hxC i) hz)).trans (le_abs_self _)) hS hBm hBV hBC hBu
  refine ⟨1, fun _ => Lop o normOneProjection (CentralExponentialFactor c) x B, fun _ => e * |M|, fun _ => a, l, Eop normOneProjection (CentralExponentialFactor c) B,
    fun _ => hW1, fun _ => han, ?_, fun i => ⟨measurable_partitionCoefficient _ _ _ hnrm (measurable_centralExponentialFactor hB c) hBm i, 1, fun y _ => ?_⟩, ?_⟩
  · simp only [Finset.univ_unique, Finset.sum_singleton]
    have h1 : e * ((|M| + 1) * (‖a t₀‖ + 1)) = δ := div_mul_cancel₀ _ hden.ne'
    have h2 : |M| * ‖a t₀‖ ≤ (|M| + 1) * (‖a t₀‖ + 1) := by
      have := abs_nonneg M
      have := norm_nonneg (a t₀)
      nlinarith
    calc e * |M| * ‖a t₀‖ = e * (|M| * ‖a t₀‖) := by ring
      _ ≤ e * ((|M| + 1) * (‖a t₀‖ + 1)) := mul_le_mul_of_nonneg_left h2 he0.le
      _ = δ := h1
  · rw [one_mul]
    exact (norm_partitionCoefficient_le _ _ _ _ _).trans (norm_centralExponentialFactor_le_weight hB hW hn c r y)
  · filter_upwards [hev] with t ht ψ hψ _ w
    refine ⟨fun i => o.act (ψ (a t w)) (x i), fun y _ => ?_⟩
    have h1 : o.act (ψ (a t w)) = ψ w := by
      rw [hψ.rel o A hPolynomialPresentation (a t w), ht w]
    have h2 := act_cen o (aSc (LogAbsDet y / (dK K * n))) _ (ψ (a t w)) (fun g => hψ.cen (a t w) _ g) (normOneProjection y)
    rw [nrm_eq hB, h1] at h2
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [h2]
    have h3 := mul_act_sub_remainder_eq_sum o normOneProjection (CentralExponentialFactor c) x B (ψ (a t w)) y
    rw [h1] at h3 ⊢
    exact h3
end IsobaricSumTheory
end
end
