import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.LargeCoefficients
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.PowerSeriesInterpolation
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime] {E : PField p}

section At
variable {t : IntegerSubring₂ E} {f g : IntegralPowerSeries₄ E} {v w : IntegerSubring₂ E}

lemma powerSeries_value_const (t a : IntegerSubring₂ E) : AtX t (cX a) a := by simp [AtX]

lemma powerSeries_value_X (t : IntegerSubring₂ E) : AtX t (xX : IntegralPowerSeries₄ E) t := Ideal.mem_span_singleton_self _

lemma powerSeries_value_add (hf : AtX t f v) (hg : AtX t g w) : AtX t (f + g) (v + w) := by
  unfold AtX at *
  have h := Ideal.add_mem _ hf hg
  convert h using 1
  simp only [cX, map_add]
  ring

lemma powerSeries_value_sub (hf : AtX t f v) (hg : AtX t g w) : AtX t (f - g) (v - w) := by
  unfold AtX at *
  have h := Ideal.sub_mem _ hf hg
  convert h using 1
  simp only [cX, map_sub]
  ring

lemma powerSeries_value_mul (hf : AtX t f v) (hg : AtX t g w) : AtX t (f * g) (v * w) := by
  unfold AtX at *
  have h := Ideal.add_mem _ (Ideal.mul_mem_right g _ hf) (Ideal.mul_mem_left _ (cX v) hg)
  convert h using 1
  simp only [cX, map_mul]
  ring

lemma mem_span_X_sub_of_value_zero (hf : AtX t f 0) : f ∈ Ideal.span {xX - cX t} := by
  simpa [AtX, cX] using hf

lemma mem_prod (ϖ : IntegerSubring₂ E) (hϖ : ϖ ≠ 0) (h0 : AtX 0 f 0) (h1 : AtX ϖ f 0) :
    f ∈ Ideal.span {xX * (xX - cX ϖ)} := by
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.1 (mem_span_X_sub_of_value_zero h0)
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 (mem_span_X_sub_of_value_zero h1)
  have ha' : f = xX * a := by simpa [cX] using ha
  have hc : PowerSeries.constantCoeff (R := IntegerSubring₂ E) b = 0 := by
    have h := congrArg (PowerSeries.constantCoeff (R := IntegerSubring₂ E)) (ha'.symm.trans hb)
    simpa [xX, cX, hϖ] using h
  obtain ⟨b', hb'⟩ := PowerSeries.X_dvd_iff.2 hc
  refine Ideal.mem_span_singleton.2 ⟨b', ?_⟩
  rw [hb, hb']
  simp only [xX]
  ring

lemma value_zero_of_mem_span_X_mul_X_sub (ϖ : IntegerSubring₂ E) (hf : f ∈ Ideal.span {xX * (xX - cX ϖ)}) : AtX 0 f 0 ∧ AtX ϖ f 0 := by
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.1 hf
  constructor
  · refine Ideal.mem_span_singleton.2 ⟨(xX - cX ϖ) * a, ?_⟩
    simp only [cX, map_zero, sub_zero]
    ring
  · refine Ideal.mem_span_singleton.2 ⟨xX * a, ?_⟩
    simp only [cX, map_zero, sub_zero]
    ring

end At

section Unif
variable {ϖ : IntegerSubring₂ E}

lemma unif_ne (h : IsUniformiserCubeDvd ϖ) : ϖ ≠ 0 := by
  rintro rfl
  obtain ⟨o, ho⟩ := h.2.2
  have h0 : ((p : IntegerSubring₂ E) : PadicAlgCl p) = 0 := by rw [ho]; simp
  simp [(Fact.out : p.Prime).ne_zero] at h0

lemma unif_pow (h : IsUniformiserCubeDvd ϖ) {c : IntegerSubring₂ E} (hc : c ≠ 0) : ∃ (m : ℕ) (q : IntegerSubring₂ E), q * c = ϖ ^ m := by
  have hc' : (c : PadicAlgCl p) ≠ 0 := fun e => hc (Subtype.ext e)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 hc') h.1
  refine ⟨m, ⟨(ϖ : PadicAlgCl p) ^ m / (c : PadicAlgCl p), ?_, ?_⟩, Subtype.ext ?_⟩
  · exact div_mem (pow_mem ϖ.2.1 m) c.2.1
  · rw [norm_div, norm_pow, div_le_one (norm_pos_iff.2 hc')]
    exact hm.le
  · simp [div_mul_cancel₀ _ hc']

end Unif

section Cont
variable {T : Type} [TopologicalSpace T] {A : Type} [CommRing A]

def IsAdicallyContinuous₃ (f : T → A) : Prop := ∀ (n : ℕ) (t : T), ∀ᶠ t' in nhds t, f t' - f t ∈ Ring.jacobson A ^ n

lemma of_isCont {f : T → A} (hf : IsCont A f) : IsAdicallyContinuous₃ f := by
  obtain ⟨N, -, -, h⟩ := hf
  intro n t
  filter_upwards [h n t] with t' ht'
  have hle : Ring.jacobson A ^ n • N ≤ Ring.jacobson A ^ n := by
    refine Submodule.smul_le.2 fun r hr x _ => ?_
    exact Ideal.mul_mem_right x _ hr
  exact hle ht'

lemma isCont_of_continuous {f : T → A} (hf : IsAdicallyContinuous₃ f) : IsCont A f := by
  refine ⟨⊤, Module.Finite.fg_top, fun t => trivial, fun n t => ?_⟩
  filter_upwards [hf n t] with t' ht'
  simpa using ht'

lemma isAdicallyContinuous_const (a : A) : IsAdicallyContinuous₃ fun _ : T => a := fun n t => Filter.Eventually.of_forall fun _ => by simp

lemma cts_add {f g : T → A} (hf : IsAdicallyContinuous₃ f) (hg : IsAdicallyContinuous₃ g) : IsAdicallyContinuous₃ fun t => f t + g t := by
  intro n t
  filter_upwards [hf n t, hg n t] with t' h1 h2
  convert Ideal.add_mem _ h1 h2 using 1
  ring

lemma isAdicallyContinuous_sub {f g : T → A} (hf : IsAdicallyContinuous₃ f) (hg : IsAdicallyContinuous₃ g) : IsAdicallyContinuous₃ fun t => f t - g t := by
  intro n t
  filter_upwards [hf n t, hg n t] with t' h1 h2
  convert Ideal.sub_mem _ h1 h2 using 1
  ring

lemma isAdicallyContinuous_mul {f g : T → A} (hf : IsAdicallyContinuous₃ f) (hg : IsAdicallyContinuous₃ g) : IsAdicallyContinuous₃ fun t => f t * g t := by
  intro n t
  filter_upwards [hf n t, hg n t] with t' h1 h2
  convert Ideal.add_mem _ (Ideal.mul_mem_right (g t') _ h1) (Ideal.mul_mem_left _ (f t) h2) using 1
  ring

lemma isAdicallyContinuous_comp {S : Type} [TopologicalSpace S] {f : T → A} (hf : IsAdicallyContinuous₃ f) {u : S → T} (hu : Continuous u) :
    IsAdicallyContinuous₃ fun s => f (u s) := fun n s => (hu.tendsto s).eventually (hf n (u s))

lemma jac_map (O : Type) [CommRing O] :
    Ideal.map (PowerSeries.C (R := O)) (Ring.jacobson O) ≤ Ring.jacobson (PowerSeries O) := by
  refine Ideal.map_le_iff_le_comap.2 fun x hx => ?_
  rw [Ideal.mem_comap]
  rw [← Ideal.jacobson_bot] at hx ⊢
  refine Ideal.mem_jacobson_bot.2 fun y => ?_
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simpa using Ideal.mem_jacobson_bot.1 hx (PowerSeries.constantCoeff (R := O) y)

end Cont

lemma cts_cX_comp {T : Type} [TopologicalSpace T] {f : T → IntegerSubring₂ E} (hf : IsAdicallyContinuous₃ f) : IsAdicallyContinuous₃ fun t => cX (f t) := by
  intro n t
  filter_upwards [hf n t] with t' ht'
  have h := Ideal.mem_map_of_mem (PowerSeries.C (R := IntegerSubring₂ E)) ht'
  rw [Ideal.map_pow, map_sub] at h
  exact Ideal.pow_right_mono (jac_map (IntegerSubring₂ E)) n h

theorem interp {𝒦 : PField p} {ϖ : IntegerSubring₂ E} (hϖ : IsUniformiserCubeDvd ϖ) {ψ : 𝒦.fixingSubgroup →* (IntegralPowerSeries₄ E)ˣ}
    (hψ : IsCont (IntegralPowerSeries₄ E) fun s => (ψ s : IntegralPowerSeries₄ E)) {c : IntegerSubring₂ E} (hc : c ≠ 0)
    (hK : Kills2 ψ (xX * (xX - cX ϖ)) c) : Interp ψ ϖ := by
  intro ψ₀ ψ₁ h₀ h₁ γ₀ γ₁ hγ₀ hγ₁
  obtain ⟨m, q, hq⟩ := unif_pow hϖ hc
  obtain ⟨f, hfdef⟩ : ∃ f : 𝒦.fixingSubgroup → IntegralPowerSeries₄ E, f = fun g => cX ϖ * cX (γ₀ g) + (cX (γ₁ g) - cX (γ₀ g)) * xX :=
    ⟨_, rfl⟩
  have cγ₀ := of_isCont hγ₀.1
  have cγ₁ := of_isCont hγ₁.1
  have cψ := of_isCont hψ
  have cf : IsAdicallyContinuous₃ f := by
    rw [hfdef]
    exact cts_add (isAdicallyContinuous_mul (isAdicallyContinuous_const _) (cts_cX_comp cγ₀)) (isAdicallyContinuous_mul (isAdicallyContinuous_sub (cts_cX_comp cγ₁) (cts_cX_comp cγ₀)) (isAdicallyContinuous_const _))
  have f0 : ∀ g, AtX 0 (f g) (ϖ * γ₀ g) := by
    intro g
    have h := powerSeries_value_add (powerSeries_value_mul (powerSeries_value_const 0 ϖ) (powerSeries_value_const 0 (γ₀ g)))
      (powerSeries_value_mul (powerSeries_value_sub (powerSeries_value_const 0 (γ₁ g)) (powerSeries_value_const 0 (γ₀ g))) (powerSeries_value_X 0))
    rw [mul_zero, add_zero] at h
    simpa [hfdef] using h
  have f1 : ∀ g, AtX ϖ (f g) (ϖ * γ₁ g) := by
    intro g
    have h := powerSeries_value_add (powerSeries_value_mul (powerSeries_value_const ϖ ϖ) (powerSeries_value_const ϖ (γ₀ g)))
      (powerSeries_value_mul (powerSeries_value_sub (powerSeries_value_const ϖ (γ₁ g)) (powerSeries_value_const ϖ (γ₀ g))) (powerSeries_value_X ϖ))
    rw [show ϖ * γ₀ g + (γ₁ g - γ₀ g) * ϖ = ϖ * γ₁ g by ring] at h
    simpa [hfdef] using h
  obtain ⟨σ, hσdef⟩ : ∃ σ : 𝒦.fixingSubgroup → 𝒦.fixingSubgroup → IntegralPowerSeries₄ E,
      σ = fun g h => (ψ g : IntegralPowerSeries₄ E) * f h - f (g * h) + f g := ⟨_, rfl⟩
  have hσc : IsCont (IntegralPowerSeries₄ E) fun x : 𝒦.fixingSubgroup × 𝒦.fixingSubgroup => σ x.1 x.2 := by
    apply isCont_of_continuous
    rw [hσdef]
    exact cts_add (isAdicallyContinuous_sub (isAdicallyContinuous_mul (isAdicallyContinuous_comp cψ continuous_fst) (isAdicallyContinuous_comp cf continuous_snd))
      (isAdicallyContinuous_comp cf (continuous_fst.mul continuous_snd))) (isAdicallyContinuous_comp cf continuous_fst)
  have hσ2 : IsPowerSeriesTwoCocycle ψ σ := by
    refine ⟨hσc, fun g h k => ?_⟩
    simp only [hσdef, map_mul, Units.val_mul, mul_assoc g h k]
    ring
  have hσm : ∀ g h, σ g h ∈ Ideal.span {xX * (xX - cX ϖ)} := by
    intro g h
    refine mem_prod ϖ (unif_ne hϖ) ?_ ?_
    · have e := powerSeries_value_add (powerSeries_value_sub (powerSeries_value_mul (h₀ g) (f0 h)) (f0 (g * h))) (f0 g)
      rw [hγ₀.2 g h] at e
      convert e using 1
      · rw [hσdef]
      · ring
    · have e := powerSeries_value_add (powerSeries_value_sub (powerSeries_value_mul (h₁ g) (f1 h)) (f1 (g * h))) (f1 g)
      rw [hγ₁.2 g h] at e
      convert e using 1
      · rw [hσdef]
      · ring
  obtain ⟨τ, hτc, hτm, hτ⟩ := hK σ hσ2 hσm
  refine ⟨m + 1, fun g => cX q * (cX c * f g - τ g), ⟨?_, ?_⟩, fun g => ⟨?_, ?_⟩⟩
  · exact isCont_of_continuous (isAdicallyContinuous_mul (isAdicallyContinuous_const _) (isAdicallyContinuous_sub (isAdicallyContinuous_mul (isAdicallyContinuous_const _) cf) (of_isCont hτc)))
  · intro g h
    have e := hτ g h
    simp only [hσdef] at e
    linear_combination -(cX q) * e
  · have e := powerSeries_value_mul (powerSeries_value_const 0 q) (powerSeries_value_sub (powerSeries_value_mul (powerSeries_value_const 0 c) (f0 g)) (value_zero_of_mem_span_X_mul_X_sub ϖ (hτm g)).1)
    convert e using 1
    linear_combination -(ϖ * γ₀ g) * hq
  · have e := powerSeries_value_mul (powerSeries_value_const ϖ q) (powerSeries_value_sub (powerSeries_value_mul (powerSeries_value_const ϖ c) (f1 g)) (value_zero_of_mem_span_X_mul_X_sub ϖ (hτm g)).2)
    convert e using 1
    linear_combination -(ϖ * γ₁ g) * hq

end ArtinAllFieldsProofs.PowerSeriesInterpolation
