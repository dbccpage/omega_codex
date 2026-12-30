import Gln.AnabelianGeometry.TeichmullerForms.Theta.Height.Places

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Place
open MeasureTheory Theta.Embedding

variable {w : Place} {ℓ : Nat.Primes}

theorem abs_apply (w : Place) (a : Qbar) : w.abs a = chosenAbs w.1 (w.2 a) := rfl

private theorem exists_chosen (ℓ : Nat.Primes) [Fact ℓ.1.Prime] :
    ∃ ι : Qbar →+* ℂ_[ℓ.1], chosenAbs (some ℓ) = NumberField.place ι := ⟨_, rfl⟩

private theorem abs_eq_norm {𝕜 : Type} [NormedField 𝕜] {ι : Qbar →+* 𝕜} {v : Option Nat.Primes}
    (hι : chosenAbs v = NumberField.place ι) (h : w.1 = v) {τ : Qbar ≃ₐ[ℚ] Qbar} (hτ : w.2 = τ) (a : Qbar) :
    w.abs a = ‖ι.comp (τ : Qbar →+* Qbar) a‖ := by
  rw [abs_apply, h, hι, hτ]
  rfl

theorem exists_complex (h : w.1 = none) : ∃ ι : Qbar →+* ℂ, ∀ a, w.abs a = ‖ι a‖ := by
  obtain ⟨v, τ⟩ := w
  subst h
  exact ⟨(IsAlgClosed.lift : Qbar →ₐ[ℚ] ℂ).toRingHom.comp τ, fun _ => rfl⟩

theorem exists_padic [Fact ℓ.1.Prime] (h : w.1 = some ℓ) :
    ∃ ι : Qbar →+* ℂ_[ℓ.1], ∀ a, w.abs a = ‖ι a‖ := by
  obtain ⟨ι, hι⟩ := exists_chosen ℓ
  exact ⟨_, abs_eq_norm hι h rfl⟩

theorem isNonarchimedean (h : w.1 ≠ none) : IsNonarchimedean w.abs := Theta.isNonarchimedean_abs h

theorem abs_ratCast_of_none (h : w.1 = none) (q : ℚ) : w.abs q = |(q : ℝ)| := by
  obtain ⟨ι, hι⟩ := exists_complex h
  simp [hι]

theorem abs_ratCast_of_some (h : w.1 = some ℓ) (q : ℚ) : w.abs q = padicNorm ℓ q := by
  have := Fact.mk ℓ.2
  obtain ⟨ι, hι⟩ := exists_padic h
  rw [hι, ← Padic.eq_padicNorm, ← norm_algebraMap' ℂ_[ℓ.1] (q : ℚ_[ℓ.1]), map_ratCast, map_ratCast]

theorem abs_prime (h : w.1 = some ℓ) : w.abs (ℓ : ℕ) = ((ℓ : ℕ) : ℝ)⁻¹ := by
  have := Fact.mk ℓ.2
  simpa using abs_ratCast_of_some h (ℓ : ℕ)

theorem isNontrivial (w : Place) : w.abs.IsNontrivial := by
  rcases h : w.1 with _ | ℓ
  · exact ⟨(2 : ℚ), by simp, by rw [abs_ratCast_of_none h]; norm_num⟩
  · exact ⟨(ℓ : ℕ), by simpa using ℓ.2.ne_zero, by simpa [abs_prime h] using ℓ.2.ne_one⟩

theorem exists_comp_eq {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (ι₀ ι : Qbar →+* 𝕜) :
    ∃ τ : Qbar ≃ₐ[ℚ] Qbar, ι₀.comp τ = ι := by
  let := ι₀.toAlgebra
  have : IsScalarTower ℚ Qbar 𝕜 := .of_algebraMap_eq' (Subsingleton.elim _ _)
  let ψ : Qbar →ₐ[ℚ] 𝕜 := ⟨ι, fun q => by simp⟩
  exact ⟨ψ.restrictNormal' Qbar, RingHom.ext (ψ.restrictNormal_commutes Qbar)⟩

theorem exists_of_complex (ι : Qbar →+* ℂ) : ∃ w : Place, w.1 = none ∧ ∀ a, w.abs a = ‖ι a‖ := by
  obtain ⟨τ, rfl⟩ := exists_comp_eq (IsAlgClosed.lift : Qbar →ₐ[ℚ] ℂ).toRingHom ι
  exact ⟨(none, τ), rfl, fun _ => rfl⟩

theorem exists_of_padic [Fact ℓ.1.Prime] (ι : Qbar →+* ℂ_[ℓ.1]) :
    ∃ w : Place, w.1 = some ℓ ∧ ∀ a, w.abs a = ‖ι a‖ := by
  obtain ⟨ι₀, hι⟩ := exists_chosen ℓ
  obtain ⟨τ, rfl⟩ := exists_comp_eq ι₀ ι
  exact ⟨(some ℓ, τ), rfl, abs_eq_norm hι rfl rfl⟩

def comp (w : Place) (τ : Qbar ≃ₐ[ℚ] Qbar) : Place := (w.1, w.2 * τ)

@[simp] theorem comp_fst (w : Place) (τ : Qbar ≃ₐ[ℚ] Qbar) : (w.comp τ).1 = w.1 := rfl

@[simp] theorem abs_comp (w : Place) (τ : Qbar ≃ₐ[ℚ] Qbar) (a : Qbar) : (w.comp τ).abs a = w.abs (τ a) := rfl

theorem measurePreserving_comp (τ : Qbar ≃ₐ[ℚ] Qbar) : MeasurePreserving fun w : Place => w.comp τ :=
  let : MeasurableSpace (Option Nat.Primes) := ⊤
  (MeasurePreserving.id (.count : Measure (Option Nat.Primes))).prod
    (measurePreserving_mul_right (volume : Measure Theta.Embedding) (galois.symm τ))

instance instSigmaFiniteVolume : SigmaFinite (volume : Measure Place) :=
  let : MeasurableSpace (Option Nat.Primes) := ⊤
  (inferInstance : SigmaFinite ((.count : Measure (Option Nat.Primes)).prod (volume : Measure Theta.Embedding)))

theorem measurable_comp_fst {α : Type*} [MeasurableSpace α] (h : Option Nat.Primes → α) :
    Measurable fun w : Place => h w.1 :=
  let : MeasurableSpace (Option Nat.Primes) := ⊤
  (measurable_from_top (f := h)).comp (measurable_fst (β := Theta.Embedding))

theorem measurableSet_above (v : Option Nat.Primes) : MeasurableSet {w : Place | w.1 = v} :=
  measurableSet_setOfPred.2 (measurable_comp_fst (· = v))

theorem volume_image_placeOver (v : Option Nat.Primes) (s : Set Theta.Embedding) :
    volume (placeOver v '' s) = volume s := by
  let : MeasurableSpace (Option Nat.Primes) := ⊤
  have := Measure.prod_prod (μ := .count) (ν := volume) {v} s
  rwa [Measure.count_singleton, one_mul, Set.singleton_prod] at this

theorem volume_above (v : Option Nat.Primes) : volume {w : Place | w.1 = v} = 1 := by
  rw [← measure_univ (μ := (volume : Measure Theta.Embedding)), ← volume_image_placeOver v, Set.image_univ]
  congr 1
  exact Set.ext fun w => ⟨fun h => ⟨w.2, Prod.ext h.symm rfl⟩, by rintro ⟨σ, rfl⟩; rfl⟩

theorem exists_of_ae {Q : Place → Prop} (h : ∀ᵐ w, Q w) (v : Option Nat.Primes) :
    ∃ w : Place, w.1 = v ∧ Q w :=
  let ⟨_, h⟩ := (ae_place_iff.1 h v).exists
  ⟨_, rfl, h⟩

theorem integrable_of_summable {c : Option Nat.Primes → Theta.Embedding → ℝ} (h : ∀ v, Integrable (c v))
    (hs : Summable fun v => ∫ σ, ‖c v σ‖) : Integrable fun w : Place => c w.1 (galois.symm w.2) := by
  rw [volume_place]
  exact integrable_sum_measure (fun v => (measurableEmbedding_placeOver v).integrable_map_iff.2 (h v))
    (hs.congr fun v => by rw [(measurableEmbedding_placeOver v).integral_map]; rfl)

theorem integrable_comp_fst {h : Option Nat.Primes → ℝ} (hh : Summable h) :
    Integrable fun w : Place => h w.1 :=
  integrable_of_summable (c := fun v _ => h v) (fun _ => integrable_const _) (by simpa using hh.abs)

theorem exists_integrable_pos : ∃ h : Place → ℝ, Integrable h ∧ ∀ w, 0 < h w := by
  obtain ⟨h, h₀, c, hc, -⟩ := NNReal.exists_pos_sum_of_countable one_ne_zero (Option Nat.Primes)
  exact ⟨_, integrable_comp_fst (NNReal.summable_coe.2 hc.summable), fun w => h₀ w.1⟩

theorem volume_orbit (w : Place) {H : Subgroup (Qbar ≃ₐ[ℚ] Qbar)} (hc : IsClosed (H : Set (Qbar ≃ₐ[ℚ] Qbar)))
    (ho : ¬ IsOpen (H : Set (Qbar ≃ₐ[ℚ] Qbar))) : volume (w.comp '' H) = 0 := by
  have key (H : Subgroup Theta.Embedding) (hc : IsClosed (H : Set Theta.Embedding))
      (ho : ¬ IsOpen (H : Set Theta.Embedding)) (σ : Theta.Embedding) :
      volume ((fun τ => placeOver w.1 (σ * τ)) '' H) = 0 := by
    rw [← Set.image_image, volume_image_placeOver, Set.image_mul_left, measure_preimage_mul]
    by_contra h
    refine ho (H.isOpen_of_mem_nhds (Filter.mem_of_superset
      (Measure.div_mem_nhds_one_of_haar_pos volume _ hc.measurableSet (pos_iff_ne_zero.2 h)) ?_))
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact H.div_mem ha hb
  exact key H hc ho w.2

theorem measurable_abs (a : Qbar) : Measurable fun w : Place => w.abs a := Theta.measurable_abs a

theorem integrable_log_abs (a : Qbar) : Integrable fun w : Place => Real.log (w.abs a) :=
  Theta.integrable_log_abs a

theorem integral_log_abs (a : Qbar) : ∫ w : Place, Real.log (w.abs a) = 0 := Theta.integral_log_abs a

private theorem exists_local {g k : ℕ} {P : ProfiniteGrp.{0}} {Λ : Functional g P k} {𝕜 : Type} [NormedField 𝕜]
    [CharZero 𝕜] {ι : Qbar →+* 𝕜} {h : ℝ} (H : Λ.LocalHeightLE ι h) (ι₀ : Qbar →+* 𝕜) :
    ∃ c : Theta.Embedding → ℝ, Integrable c ∧ ∫ σ, ‖c σ‖ ≤ h ∧
      ∀ᵐ σ, Λ.NormLE (ι₀.comp (galois σ : Qbar →+* Qbar)) (Real.exp (c σ)) := by
  replace H : ∃ (μ : Measure Theta.Embedding) (c : Theta.Embedding → ℝ), IsProbabilityMeasure μ ∧
    μ.IsMulLeftInvariant ∧ 0 ≤ c ∧ Integrable c μ ∧ ∫ σ, c σ ∂μ ≤ h ∧
    ∀ᵐ σ ∂μ, Λ.NormLE (ι.comp (galois σ : Qbar →+* Qbar)) (Real.exp (c σ)) := H
  obtain ⟨μ, c, _, _, h₀, hi, hle, ha⟩ := H
  have := Measure.isHaarMeasure_of_isCompact_nonempty_interior μ .univ isCompact_univ (by simp) (by simp) (by simp)
  obtain rfl : μ = volume := Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _
  obtain ⟨τ, rfl⟩ := exists_comp_eq ι ι₀
  obtain ⟨τ, rfl⟩ := galois.surjective τ
  refine ⟨fun σ => c (τ * σ), hi.comp_mul_left τ, ?_, ?_⟩
  · rw [integral_mul_left_eq_self (‖c ·‖) τ]
    simpa only [Real.norm_of_nonneg (h₀ _)] using hle
  · filter_upwards [(measurePreserving_mul_left volume τ).quasiMeasurePreserving.ae ha] with σ hσ
    have e (a b : Qbar ≃ₐ[ℚ] Qbar) : ((a * b : Qbar ≃ₐ[ℚ] Qbar) : Qbar →+* Qbar) = .comp (a : Qbar →+* Qbar) b :=
      RingHom.ext fun _ => rfl
    rwa [map_mul, e, ← RingHom.comp_assoc] at hσ

theorem exists_normLE {g k : ℕ} {P : ProfiniteGrp.{0}} {Λ : Functional g P k} (hΛ : Λ.HasFiniteHeight) :
    ∃ h : Place → ℝ, Integrable h ∧ ∀ᵐ w : Place,
      (w.1 = none → ∃ ι : Qbar →+* ℂ, (∀ a, w.abs a = ‖ι a‖) ∧ Λ.NormLE ι (Real.exp (h w))) ∧
      ∀ (ℓ : Nat.Primes) [Fact ℓ.1.Prime], w.1 = some ℓ →
        ∃ ι : Qbar →+* ℂ_[ℓ.1], (∀ a, w.abs a = ‖ι a‖) ∧ Λ.NormLE ι (Real.exp (h w)) := by
  obtain ⟨⟨ι, h₀, H₀⟩, h, hs, H⟩ := hΛ
  obtain ⟨c₀, i₀, -, a₀⟩ := exists_local H₀ (IsAlgClosed.lift : Qbar →ₐ[ℚ] ℂ).toRingHom
  have (ℓ : Nat.Primes) : Fact ℓ.1.Prime := ⟨ℓ.2⟩
  choose j hj using fun ℓ => exists_chosen ℓ
  choose c i le a using fun ℓ : Nat.Primes => exists_local (H ℓ).choose_spec (j ℓ)
  refine ⟨_, integrable_of_summable (c := (·.elim c₀ c)) (Option.forall.2 ⟨i₀, i⟩) ?_, ae_place_iff.2 ?_⟩
  · rw [← (Equiv.optionEquivSumPUnit.{0, 0} Nat.Primes).symm.summable_iff]
    exact Summable.sum _ (.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) le
      (hs.comp_injective Nat.Primes.coe_nat_injective)) .of_finite
  rintro (_ | ℓ)
  · filter_upwards [a₀] with σ hσ
    exact ⟨fun _ => ⟨_, fun _ => by rfl, hσ⟩, fun _ _ h => nomatch h⟩
  · filter_upwards [a ℓ] with σ hσ
    refine ⟨nofun, fun ℓ' _ h => ?_⟩
    obtain rfl : ℓ = ℓ' := Option.some.inj h
    exact ⟨_, abs_eq_norm (hj ℓ) rfl (τ := galois σ) rfl, hσ⟩

end MainClauses.AnabelianReciprocity.Forms.Transfer.Place
