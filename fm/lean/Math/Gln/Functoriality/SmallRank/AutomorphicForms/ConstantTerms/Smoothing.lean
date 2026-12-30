import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.TestFunctions
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.BlockAlgebra
section
open Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.A
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.FlathNumberField LocalHarmonicAnalysis.Red WhittakerFunctionals EisensteinContinuation.K
open LocalHarmonicAnalysis.CuspFormDecay (Ker diff cv wc wc_lt_wc_iff conj_unif' comb)
variable {F R B : Type} [Field F] [CharZero F] [Countable F] [NormedCommRing R] [NormedAlgebra ℝ R] [NormOneClass R]
  [FiniteDimensional ℝ R] [Nontrivial R] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
variable {D : AD F R B} {ι κ : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] [LinearOrder κ]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {j : H →* GL ι (R × B)} {Γ : Subgroup H}
include D in
theorem bump (emb : IsClosedEmbedding j) {U : Set H} (hU : U ∈ 𝓝 1) : ∃ a : H → ℝ,
    Ker (ι → ι → R) (pF.comp j).ker (fun g => dL (j g)) (fun g => (a g : ℂ)) ∧ Continuous a ∧ HasCompactSupport a ∧
    (∀ x, 0 ≤ a x) ∧ a 1 ≠ 0 ∧ (∀ x, a x ≠ 0 → x ∈ U) ∧
    ∀ᶠ w in 𝓝 (1 : GL ι (R × B)), pI w = 1 → ∀ y z, j y = w → a (y⁻¹ * z) = a z := by
  obtain ⟨W, hW, W1⟩ := exists_compact_mem_nhds (1 : H)
  have ind : ∀ V ∈ 𝓝 (1 : H), ∃ V' ∈ 𝓝 (1 : GL ι (R × B)), j ⁻¹' V' ⊆ V := fun V hV => by
    rw [emb.isInducing.nhds_eq_comap, map_one] at hV; exact mem_comap.1 hV
  obtain ⟨V, hV, hVU⟩ := ind _ (inter_mem hU W1)
  obtain ⟨U', hU', hUV⟩ := mem_comap.1 (nhds_L hV)
  obtain ⟨U1, h1, U2, h2, e1⟩ := mem_nhds_prod_iff.1 hU'
  obtain ⟨J, Jo, hJ⟩ := exists_J (D := D) h2
  obtain ⟨f, f1, -, f3, f4, f5⟩ := exists_contDiff_tsupport_subset (n := ⊤) h1
  have pc : Continuous (pF : GL ι (R × B) → _) := glMap_cont continuous_snd
  let b : H → ℝ := fun g => (J : Set _).indicator 1 (pF (j g))
  have bJ : ∀ y z, pF (j y) ∈ J → b (y * z) = b z := fun y z hy => by
    simp only [b, map_mul]
    by_cases hx : pF (j z) ∈ J
    · rw [Set.indicator_of_mem (J.mul_mem hy hx), Set.indicator_of_mem hx]; rfl
    · rw [Set.indicator_of_notMem (fun h => hx ((J.mul_mem_cancel_left hy).1 h)), Set.indicator_of_notMem hx]
  have b01 : ∀ g, b g = 0 ∨ b g = 1 := fun g => by by_cases h : pF (j g) ∈ J <;> simp [b, h]
  have mc := continuous_archimedeanMatrix₂.comp emb.continuous
  have ac : Continuous fun g => f (matL (j g)) * b g := (f3.continuous.comp mc).mul
    ((IsClopen.continuous_indicator ⟨J.isClosed_of_isOpen Jo, Jo⟩ continuous_const).comp (pc.comp emb.continuous))
  have sub : ∀ x, f (matL (j x)) * b x ≠ 0 → x ∈ U ∩ W := fun x hx =>
    hVU (hUV (e1 ⟨f1 (subset_tsupport _ (left_ne_zero_of_mul hx)),
      hJ (Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul hx))⟩))
  have as : HasCompactSupport fun g => f (matL (j g)) * b g :=
    HasCompactSupport.intro hW fun x hx => not_not.1 fun h => hx (sub x h).2
  refine ⟨_, ⟨Complex.continuous_ofReal.comp ac, as.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp), fun V hV => ?_,
    fun g => matL (j g), fun g => lL (matL (j g) - matL (1 : GL ι (R × B))), Fintype.card ι, 1, fun x => (f x : ℂ),
    fun g => (b g : ℂ), mc, by positivity, fun g x => by simp only [step_leftMul_archimedeanMatrix, map_mul],
    fun g => (norm_leftMul_le _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)),
    Complex.ofRealCLM.contDiff.comp f3, fun g => by rcases b01 g with h | h <;> simp [h], fun y hy g => by
      simp only [bJ y g (by rw [show pF (j y) = 1 from hy]; exact one_mem _), Complex.ofReal_mul]⟩, ac, as,
    fun x => mul_nonneg (f4 ⟨_, rfl⟩).1 (by rcases b01 x with h | h <;> simp [h]), by simp [f5, b],
    fun x hx => (sub x hx).1, ?_⟩
  · obtain ⟨V', a, b⟩ := ind V hV
    obtain ⟨δ, d0, hδ⟩ := near_L a
    exact ⟨δ, d0, fun y hy hd => b (hδ _ hy (le_trans (by simp [dL]) hd))⟩
  filter_upwards [(pc.tendsto' 1 1 (map_one _)).eventually (Jo.mem_nhds J.one_mem)] with w hw h1 y z e
  have : matL (j (y⁻¹ * z)) = matL (j z) := by
    have : pI (j (y⁻¹ * z)) = pI (j z) := by simp [e, h1]
    funext a b
    exact congrArg (fun g : GL ι _ => g.val a b) this
  simp only [this, bJ y⁻¹ z (by rw [map_inv, map_inv, e]; exact inv_mem hw)]
def IsArchimedeanOfSize (t : GL ι (R × B)) (h : ℝ) : Prop := pF t = 1 ∧ 0 ≤ h ∧ ‖matL t‖ ≤ Real.exp h ∧ ‖matL t⁻¹‖ ≤ Real.exp h
def Mod (f : GL ι (R × B) → ℂ) : Prop := ∀ Ω₁ Ω₂ : Set (GL ι (R × B)), IsCompact Ω₁ → IsCompact Ω₂ →
  ∃ C p : ℝ, 0 ≤ C ∧ 0 ≤ p ∧ ∀ x ∈ Ω₁, ∀ k ∈ Ω₂, ∀ t h, IsArchimedeanOfSize t h → ‖f (x * t * k)‖ ≤ C * Real.exp (p * h)
structure Sm (f : GL ι (R × B) → ℂ) : Prop where
  cont : Continuous f
  fin : ∀ᶠ w in 𝓝 (1 : GL ι (R × B)), pI w = 1 → ∀ x, f (x * w) = f x
  diff : ∀ Ω₁ Ω₂ : Set (GL ι (R × B)), IsCompact Ω₁ → IsCompact Ω₂ → ∃ p : ℝ, 0 ≤ p ∧ ∀ J : ℕ, ∃ C ε0 : ℝ,
    0 ≤ C ∧ 0 < ε0 ∧ ∀ x ∈ Ω₁, ∀ k ∈ Ω₂, ∀ t h, IsArchimedeanOfSize t h → ∀ (ε : ℝ) (l : List (GL ι (R × B))), 0 ≤ ε → ε ≤ ε0 →
      l.length = J → (∀ y ∈ l, pF y = 1 ∧ dL y ≤ ε) →
      ‖IteratedDifference₅ (l.map fun y u => u * y) (fun y => f (x * t * k * y)) 1‖ ≤ C * ε ^ J * Real.exp (p * h)
def cj (j : H →* GL ι (R × B)) (μ : Measure H) (α : H → ℂ) (f : GL ι (R × B) → ℂ) (g : GL ι (R × B)) : ℂ :=
  ∫ x, α x * f (g * j x) ∂μ
variable {μ : Measure H} [μ.IsHaarMeasure] {α : H → ℂ} {f : GL ι (R × B) → ℂ}
theorem cj_mul_eq_cv (g) (y : H) : cj j μ α f (g * j y) = cv μ α (fun x => f (g * j x)) y := by
  simp only [cj, cv, map_mul, mul_assoc]
theorem continuous_subgroupConvolution [FirstCountableTopology (GL ι (R × B))] [LocallyCompactSpace (GL ι (R × B))] (hj : Continuous j)
    (ac : Continuous α) (as : HasCompactSupport α) (hf : Continuous f) : Continuous (cj j μ α f) := by
  have := continuous_parametric_integral_of_continuous (μ := μ)
    (f := fun (g : GL ι (R × B)) x => α x * f (g * j x)) (by fun_prop) as
  convert this using 2 with a
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]).symm
theorem norm_iteratedDifference_subgroupConvolution_le (hj : Continuous j) (hR : ∀ y, pF y = 1 → ∃ x, j x = y)
    (ka : Ker (ι → ι → R) (pF.comp j).ker (fun g => dL (j g)) α) (hf : Continuous f) (hm : Mod f)
    (Ω₁ Ω₂ : Set (GL ι (R × B))) (h1 : IsCompact Ω₁) (h2 : IsCompact Ω₂) : ∃ p : ℝ, 0 ≤ p ∧ ∀ J : ℕ, ∃ C ε0 : ℝ,
    0 ≤ C ∧ 0 < ε0 ∧ ∀ x ∈ Ω₁, ∀ k ∈ Ω₂, ∀ t h, IsArchimedeanOfSize t h → ∀ (ε : ℝ) (l : List (GL ι (R × B))), 0 ≤ ε → ε ≤ ε0 →
      l.length = J → (∀ y ∈ l, pF y = 1 ∧ dL y ≤ ε) →
      ‖IteratedDifference₅ (l.map fun y u => u * y) (fun y => cj j μ α f (x * t * k * y)) 1‖ ≤ C * ε ^ J * Real.exp (p * h) := by
  obtain ⟨K2, hK2, Hd⟩ := diff (μ := μ) ka
  obtain ⟨C, p, C0, p0, hC⟩ := hm _ _ h1 (h2.mul (hK2.image hj))
  refine ⟨p, p0, fun J => ?_⟩
  obtain ⟨b, ε0, b0, e0, Hd⟩ := Hd J
  refine ⟨b * (C * (μ K2).toReal), ε0, by positivity, e0, fun x hx k hk t h ht ε l a1 a2 a3 a4 => ?_⟩
  choose! s hs using hR
  have := Hd (fun y => f (x * t * k * j y)) (by fun_prop) 1 (C * Real.exp (p * h) * (μ K2).toReal) (by positivity)
    (by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hK2.measure_lt_top.ne, ← setLIntegral_const]
      refine setLIntegral_mono' hK2.measurableSet fun y hy => ?_
      rw [← ofReal_norm, one_mul, mul_assoc _ k]
      exact ENNReal.ofReal_le_ofReal (hC x hx _ ⟨k, hk, _, ⟨y, hy, rfl⟩, rfl⟩ t h ht))
    ε (l.map s) a1 a2 (by simp [a3]) fun y hy => by
      obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hy
      refine ⟨show pF (j (s Y)) = 1 by rw [hs Y (a4 Y hY).1, (a4 Y hY).1], ?_⟩
      simpa [hs Y (a4 Y hY).1, dL, max_comm] using (a4 Y hY).2
  rw [iteratedDifference_eq_of_forall2 (g := fun y => cv μ α (fun y => f (x * t * k * j y)) (1 * y)) (fun _ u y => u = j y) l.length
    (fun _ _ _ h => h) (fun _ u y _ h => by rw [h, cj_mul_eq_cv, one_mul])
    (l' := (l.map s).map fun y u => u * y) ?_ 0 1 1 (by simp) (by simp)]
  · exact this.trans_eq (by ring)
  · rw [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    rintro Y hY k u y rfl
    simp [hs Y (a4 Y hY).1]
theorem exists_subgroupConvolution_ne_zero (emb : IsClosedEmbedding j) (D : AD F R B) (hf : Continuous f) (h0 : f ≠ 0) : ∃ α : H → ℂ,
    Ker (ι → ι → R) (pF.comp j).ker (fun g => dL (j g)) α ∧
    (∀ᶠ w in 𝓝 (1 : GL ι (R × B)), pI w = 1 → ∀ y z, j y = w → α (y⁻¹ * z) = α z) ∧ cj j μ α f ≠ 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h0
  have hj := emb.continuous
  let r : H → ℝ := fun h => (f (a * j h) / f a).re
  have hr : Continuous r := by fun_prop
  have h1 : r 1 = 1 := by
    simp only [r, map_one, mul_one]
    rw [div_self ha]; simp
  obtain ⟨ρ, ka, hc, hcs, hp, hρ, hs, hw⟩ := bump (D := D) emb (U := {h | 0 < r h})
    ((isOpen_lt continuous_const hr).mem_nhds (by simp [h1]))
  refine ⟨_, ka, hw.mono fun w h h' y z e => congrArg _ (h h' y z e), Function.ne_iff.2 ⟨a, fun e => ?_⟩⟩
  have hpos := (hc.mul hr).integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := μ) (x := 1)
    hcs.mul_right (fun g => by
      by_cases hg : ρ g = 0
      · simp [hg]
      · exact mul_nonneg (hp g) (hs g hg).le) (by simpa [h1] using hρ)
  have hi : Integrable (fun h => (ρ h : ℂ) * (f (a * j h) / f a)) μ :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) ka.2.1.mul_right
  have := integral_re hi
  simp only [← mul_div_assoc, integral_div] at this
  rw [show (∫ h, (ρ h : ℂ) * f (a * j h) ∂μ) = 0 from e] at this
  simp only [mul_div_assoc, RCLike.re_to_complex, Complex.re_ofReal_mul, zero_div, Complex.zero_re] at this
  exact hpos.ne' this
open ConstantTermBlocks in
theorem Sm.avg [FirstCountableTopology (GL ι (R × B))] [LocallyCompactSpace (GL ι (R × B))] (hf : Sm f)
    {U : Subgroup H} [LocallyCompactSpace U] [Countable Γ] {ν : Measure U} {E : Set U} (q : IsQ Γ U ν E)
    (hj : Continuous j) : Sm fun g => ∫ u in E, f (j u.1 * g) ∂ν := by
  have c := hf.cont
  refine ⟨q.cont (f := fun g u => f (j u.1 * g)) (by fun_prop), hf.fin.mono fun w h h' x => by
    simp only [← mul_assoc, h h'], fun Ω₁ Ω₂ h1 h2 => ?_⟩
  obtain ⟨K, hK, h⟩ := q.ae
  obtain ⟨p, p0, hp⟩ := hf.diff _ _ ((hK.image (hj.comp continuous_subtype_val)).mul h1) h2
  refine ⟨p, p0, fun J => ?_⟩
  obtain ⟨C, ε0, C0, e0, hC⟩ := hp J
  refine ⟨C, ε0, C0, e0, fun x hx k hk t r ht ε l a1 a2 a3 a4 => ?_⟩
  rw [(iteratedDifference_integral (fun y => q.integrable (by fun_prop)) _ 1).2]
  refine q.norm_le (h.mono fun u hu => ?_)
  simp only [← mul_assoc]
  exact hC _ ⟨_, ⟨u, hu, rfl⟩, x, hx, rfl⟩ k hk t r ht ε l a1 a2 a3 a4
end UnitaryConverseTheorem.A
end
end
section
open Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.A
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.FlathNumberField WhittakerFunctionals EisensteinContinuation.K
open LocalHarmonicAnalysis.Red (IsUpperUnitriangularGL)
open LocalHarmonicAnalysis.CuspFormDecay (Ker diff cv wc wc_lt_wc_iff conj_unif' comb)
variable {F R B : Type} [Field F] [CharZero F] [Countable F] [NormedCommRing R] [NormedAlgebra ℝ R] [NormOneClass R]
  [FiniteDimensional ℝ R] [Nontrivial R] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
variable {D : AD F R B} {ι κ : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] [LinearOrder κ]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {j : H →* GL ι (R × B)} {Γ : Subgroup H}
structure Emb (e : GL ι (R × B) →* GL κ (R × B)) : Prop where
  cont : Continuous e
  hF : ∀ Z, pF Z = 1 → pF (e Z) = 1
  hI : ∀ Z, pI Z = 1 → pI (e Z) = 1
  d : ∀ Z, d1 (e Z) ≤ d1 Z
theorem dec1 (X : IsNormOneEmbedding D j Γ) [Countable Γ] {e : GL ι (R × B) →* GL κ (R × B)} (he : Emb e) (c0 : ι)
    {ω Ω : Set (GL ι (R × B))} {Ω' : Set (GL κ (R × B))} (hω : IsCompact ω) (hΩ : IsCompact Ω) (hΩ' : IsCompact Ω')
    (hU : ∀ u ∈ ω, IsUpperUnitriangularGL u) {f : GL κ (R × B) → ℂ} (fc : Continuous f)
    (ff : ∀ᶠ w in 𝓝 (1 : GL κ (R × B)), pI w = 1 → ∀ x, f (x * w) = f x)
    (hΓ : ∀ γ ∈ Γ, ∀ x, f (e (j γ) * x) = f x)
    (h0 : ∀ ν E, IsQ Γ (ComapUnipotentRadical j c0) ν E → ∀ x, ∫ u in E, f (e (j u.1) * x) ∂ν = 0) :
    ∃ c3 : ℝ, 0 ≤ c3 ∧ ∀ (g : GL κ (R × B)), ∀ υ ∈ ω, ∀ k ∈ Ω, ∀ a ∈ Ω', ∀ τ s,
      (∀ Z, g⁻¹ * e Z * g = a⁻¹ * e ((υ * aT τ * k)⁻¹ * Z * (υ * aT τ * k)) * a) →
      (∀ a b, a ≤ c0 → c0 < b → s ≤ τ a - τ b) → ∀ (J : ℕ) (A : ℝ),
      (∀ l : List (GL κ (R × B)), l.length = J + 1 → (∀ y ∈ l, pF y = 1 ∧ dL y ≤ c3 / Real.exp s) →
        ‖IteratedDifference₅ (l.map fun y u => u * y) (fun y => f (g * y)) 1‖ ≤ A) → ‖f g‖ ≤ A := by
  have : LocallyCompactSpace (ComapUnipotentRadical j c0) := locallyCompactSpace_closed_subgroup X.isClosed_comap_radical
  obtain ⟨ν, E', q⟩ := X.isQ (c := c0)
  obtain ⟨K, hK, hEK⟩ := q.2.2.2
  have aw := (he.cont.tendsto' 1 1 (map_one _)).eventually (conj_unif' hΩ' ff)
  obtain ⟨T, hT, hTN, hred⟩ := reduce D c0 (hK.image (X.emb.continuous.comp continuous_subtype_val))
    (by rintro _ ⟨u, -, rfl⟩; exact mem_unipotentRadicalGL.1 u.2) (conj_unif' hω (conj_unif' hΩ aw))
  obtain ⟨R0, hR0⟩ := (hω.prod (hT.union hT.inv)).exists_bound_of_continuousOn
    (f := fun p => matL (p.1⁻¹ * p.2 * p.1)) (continuous_archimedeanMatrix₂.comp (by fun_prop)).continuousOn
  obtain ⟨R1, hR1⟩ := (hΩ.union hΩ.inv).exists_bound_of_continuousOn continuous_archimedeanMatrix₂.continuousOn
  obtain ⟨R2, hR2⟩ := (hΩ'.union hΩ'.inv).exists_bound_of_continuousOn continuous_archimedeanMatrix₂.continuousOn
  set n : ℝ := (Fintype.card ι : ℝ)
  set m : ℝ := (Fintype.card κ : ℝ)
  set c3 : ℝ := m * (m * (|R2| * (n * (n * (|R1| * |R0|) * |R1|))) * |R2|) with hc3
  refine ⟨c3, by positivity, fun g υ hυ k hk a ha τ s eg hs J A hA => ?_⟩
  have k1 : ∀ Z ∈ T ∪ T⁻¹, Rad (wc c0) Z.val → d1 (g⁻¹ * e Z * g) ≤ c3 / Real.exp s := fun Z h1 h2 => by
    have b0 := (contract (conj_U (hU υ hυ) h2) fun x y h => hs x y (wc_lt_wc_iff.1 h).1 (wc_lt_wc_iff.1 h).2).trans
      (mul_le_mul_of_nonneg_left ((hR0 (υ, Z) ⟨hυ, h1⟩).trans (le_abs_self _)) (Real.exp_pos _).le)
    have b1 := (hR1 k (.inl hk)).trans (le_abs_self _)
    have b2 := (hR1 k⁻¹ (.inr (by simpa using hk))).trans (le_abs_self _)
    have b3 := (hR2 a (.inl ha)).trans (le_abs_self _)
    have b4 := (hR2 a⁻¹ (.inr (by simpa using ha))).trans (le_abs_self _)
    have : 0 ≤ d1 ((aT τ)⁻¹ * (υ⁻¹ * Z * υ) * aT τ) := norm_nonneg _
    have b5 : d1 (e ((υ * aT τ * k)⁻¹ * Z * (υ * aT τ * k))) ≤ n * (n * (|R1| * (Real.exp (-s) * |R0|)) * |R1|) := by
      refine (he.d _).trans ?_
      rw [show (υ * aT τ * k)⁻¹ * Z * (υ * aT τ * k) = k⁻¹ * ((aT τ)⁻¹ * (υ⁻¹ * Z * υ) * aT τ) * k by group]
      exact (d1_conj k _).trans (by gcongr)
    have : 0 ≤ d1 (e ((υ * aT τ * k)⁻¹ * Z * (υ * aT τ * k))) := norm_nonneg _
    rw [eg]
    calc _ ≤ _ := d1_conj a _
      _ ≤ m * (m * (|R2| * (n * (n * (|R1| * (Real.exp (-s) * |R0|)) * |R1|))) * |R2|) := by gcongr
      _ = _ := by rw [hc3, Real.exp_neg]; ring
  have jc := X.emb.continuous
  have ec := he.cont
  have := mz q (S := {Y | j Y.1 ∈ T}) (W := {w | pI (j w.1) = 1 ∧ ∀ x, f (x * (g⁻¹ * e (j w.1) * g)) = f x})
    (f := fun u => f (e (j u.1) * g)) (j := J) (B := A) (fun u hu => ?_) (fun Y hY w hw => ?_) (by fun_prop)
    (fun γ hγ u => by simp only [Subgroup.coe_mul, map_mul, mul_assoc, hΓ _ hγ])
    (fun w hw u => (congrArg f (by rw [Subgroup.coe_mul, map_mul, map_mul]; group)).trans (hw.2 (e (j u.1) * g)))
    fun L h1 h2 => by
      rw [iteratedDifference_eq_of_forall2 (f := fun u : ComapUnipotentRadical j c0 => f (e (j u.1) * g)) (g := fun y => f (g * y))
        (fun _ u x => x = g⁻¹ * e (j u.1) * g) L.length
        (fun _ _ _ h => h) (fun _ u x _ h => congrArg f (by rw [h]; group))
        (l' := (L.map fun Y => g⁻¹ * e (j Y.1) * g).map fun y u => u * y) ?_ 0 1 1 (by simp) (by simp)]
      · refine hA _ (by simp [h1]) fun y hy => ?_
        obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hy
        have hY := h2 Y hY
        refine ⟨by simp [he.hF _ (hTN _ hY).2], max_le (k1 _ (.inl hY) (mem_unipotentRadicalGL.1 Y.2)) ?_⟩
        simpa [mul_assoc] using k1 (j Y.1)⁻¹ (.inr (by simpa using hY)) (mem_unipotentRadicalGL.1 (inv_mem Y.2))
      · rw [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
        rintro Y hY k u x rfl
        simp [mul_assoc]
  · simpa [h0 ν E' q] using this
  · obtain ⟨η, h1, Y, h2, w, h3, h4, h5, h6⟩ := hred _ ⟨u, hEK hu, rfl⟩
    refine ⟨X.mkN _ h1, (X.gam _).2 ⟨η, (X.embedding_mk_radical _ _).symm⟩, X.mkN Y (hTN Y h2).1, by
      rwa [mem_setOf_eq, X.embedding_mk_radical], X.mkN w h4, ?_, Subtype.ext (X.emb.injective ?_)⟩
    · have h7 : pI (υ⁻¹ * w * υ) = 1 := by simp [h5]
      rw [mem_setOf_eq, X.embedding_mk_radical, eg, show (υ * aT τ * k)⁻¹ * w * (υ * aT τ * k) =
        k⁻¹ * ((aT τ)⁻¹ * ((υ⁻¹ * w * υ) * aT τ)) * k by group, fin_comm (aT_F τ) h7, inv_mul_cancel_left]
      refine ⟨h5, h3 υ hυ k hk a ha ?_⟩
      rw [map_mul, map_mul, he.hI _ (by simp [h5])]; simp
    · simp only [Subgroup.coe_mul, map_mul, X.embedding_mk_radical]; exact h6
  · have : Y⁻¹ * w * Y = w := Subtype.ext (X.emb.injective (by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
      rw [mul_assoc, fin_comm (hTN _ hY).2 hw.1, inv_mul_cancel_left]))
    rwa [this]
theorem Sm.fin_bd {f : GL κ (R × B) → ℂ} (hf : Sm f) {Ω₁ Ω₂ : Set (GL κ (R × B))} (h1 : IsCompact Ω₁)
    (h2 : IsCompact Ω₂) {D0 M c3 : ℝ} (M0 : 0 ≤ M) (c0 : 0 ≤ c3) : ∃ C : ℝ, ∀ x ∈ Ω₁, ∀ k ∈ Ω₂, ∀ t (s : ℝ), 0 ≤ s →
      IsArchimedeanOfSize t (D0 + M * s) → (s = 0 ∨ ∃ c, 0 ≤ c ∧ c ≤ c3 ∧ ∀ (J : ℕ) (A : ℝ),
      (∀ l : List (GL κ (R × B)), l.length = J + 1 → (∀ y ∈ l, pF y = 1 ∧ dL y ≤ c / Real.exp s) →
        ‖IteratedDifference₅ (l.map fun y u => u * y) (fun y => f (x * t * k * y)) 1‖ ≤ A) → ‖f (x * t * k)‖ ≤ A) →
      ‖f (x * t * k)‖ ≤ C := by
  obtain ⟨p, p0, hp⟩ := hf.diff _ _ h1 h2
  obtain ⟨J, hJ⟩ := exists_nat_ge (p * M)
  obtain ⟨C0, ε', a0, a1, H0⟩ := hp 0
  obtain ⟨C1, ε0, b0, b1, H1⟩ := hp (J + 1)
  refine ⟨C0 * Real.exp (p * D0) + (C1 + C0 / ε0 ^ (J + 1)) * c3 ^ (J + 1) * Real.exp (p * D0),
    fun x hx k hk t s s0 ht h => ?_⟩
  have base : ‖f (x * t * k)‖ ≤ C0 * Real.exp (p * (D0 + M * s)) := by
    simpa [IteratedDifference₅] using H0 x hx k hk t _ ht 0 [] le_rfl a1.le rfl (by simp)
  rcases h with rfl | ⟨c, c1, c2, h⟩
  · rw [mul_zero, add_zero] at base
    exact base.trans (le_add_of_nonneg_right (by positivity))
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  have q0 : 0 ≤ C0 / ε0 ^ (J + 1) := by positivity
  have key : ‖f (x * t * k)‖ ≤ (C1 + C0 / ε0 ^ (J + 1)) * (c / Real.exp s) ^ (J + 1) *
      Real.exp (p * (D0 + M * s)) := by
    by_cases hε : c / Real.exp s ≤ ε0
    · refine h J _ fun l l1 l2 => (H1 x hx k hk t _ ht _ l (by positivity) hε l1 l2).trans ?_
      gcongr; linarith
    · refine base.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have : ε0 ^ (J + 1) ≤ (c / Real.exp s) ^ (J + 1) := pow_le_pow_left₀ b1.le (not_le.1 hε).le _
      calc C0 = C0 / ε0 ^ (J + 1) * ε0 ^ (J + 1) := by field_simp
        _ ≤ _ := mul_le_mul (by linarith) this (by positivity) (by positivity)
  refine key.trans ?_
  rw [div_pow, ← Real.exp_nat_mul, mul_assoc, mul_assoc, div_mul_eq_mul_div, mul_div_assoc, ← Real.exp_sub]
  gcongr
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hJ s0]
end UnitaryConverseTheorem.A
end
end
