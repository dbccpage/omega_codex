import Gln.GaussianModel.AbcAndZeta.Lift.FullNorm.ShearSwap
later_mathlib

open NumberField Discrete CatZeroCone EuclideanCone ModP ParabolicBundle DigitProfile
  SpectralMeasure
open FiltrationCone Set
open scoped NNReal RealInnerProductSpace

variable {κ : Type} [Fintype κ] {P : PolynomialCoords κ} {a C : κ → DigitProfile} {ω : DigitProfile}

namespace ModP.SpectralMeasure.PolynomialCoords

omit [Fintype κ] in
@[simp] theorem comp_rev_comp_rev : (C ∘ P.rev) ∘ P.rev = C := funext (by simp)

variable (P a) in
structure IsInterlaced : Prop where
  interlaced i : Interlaced (a (P.lower i)) (a (P.upper i))
  hasSmallGaps : P.HasSmallGaps a

variable (P a C) in
def IsSaturatedBy : Prop :=
  P.HasLocalParabolicDegreeGE a (C ∘ P.rev) (P.orbitDegreeBound a + profileInner a C)

theorem IsSaturatedBy.add (h : P.IsSaturatedBy a C) (compact : ∀ x, (a x).IsCompactlySupported)
    {D : κ → DigitProfile} (rises : ∀ i, D (P.lower i) ≤ D (P.upper i)) :
    P.IsSaturatedBy a (C + D) := by
  obtain ⟨C', C'', split, small, falls, le⟩ := h
  have falls' (i) : (C'' + D ∘ P.rev) (P.upper i) ≤ (C'' + D ∘ P.rev) (P.lower i) := fun j μ =>
    add_le_add (falls i j μ) <| by
      simpa [lower, upper, Fin.rev_succ, Fin.rev_castSucc] using! rises (i.1, i.2.rev) j μ
  refine ⟨C', C'' + D ∘ P.rev, by rw [← add_assoc, ← split, Pi.add_comp], small, falls', ?_⟩
  simp only [Pi.add_comp, comp_rev_comp_rev, profileInner_add_right compact]
  linarith

theorem isSaturatedBy_flagProfile {ω : κ → DigitProfile} (compact : ∀ x, (a x).IsCompactlySupported)
    (step : ∀ i, ω (P.lower i) = ω (P.upper i)) (same : ∀ x, ω (P.rev x) = ω x)
    (le_step : ∀ x j μ, a x j μ ≠ 0 → μ ≤ ω x j μ) :
    P.IsSaturatedBy a (P.flagProfile ω ∘ P.rev) := by
  obtain ⟨n, l, pos, T, inside⟩ := IsCompactlySupported.exists_forall_isSupportedIn compact
  let low := P.flagProfile (ω · ⊓ onAllDigits (.ramp T.toNNReal))
  let high := P.flagProfile (ω · |>.excessOver (.ramp T.toNNReal))
  have degree_eq : P.orbitDegreeBound a = profileInner a low - profileInner a (low ∘ P.rev) :=
    orbitDegreeBound_eq (by simp [same]) fun x j μ ne => by
      simpa [(inside x).ramp_eq_self_of_ne_zero pos j μ ne] using le_step x j μ ne
  have split : P.flagProfile ω ∘ P.rev = low ∘ P.rev + high ∘ P.rev := by
    ext x j μ : 3
    simp [low, high, ← mul_add, add_comm (min _ _), tsub_add_min]
  have touches : P.HasLocalParabolicDegreeGE a (P.flagProfile ω)
      (profileInner a low + profileInner a (high ∘ P.rev)) :=
        hasLocalParabolicDegreeGE_flagProfile _ step
  rw [IsSaturatedBy, comp_rev_comp_rev, degree_eq, split, profileInner_add_right compact]
  exact touches.mono (by linarith)

variable (P a ω) in
structure IsCoveredByFlag : Prop extends P.IsInterlaced a where
  le_step x j μ : a x j μ ≠ 0 → μ ≤ ω j μ

end ModP.SpectralMeasure.PolynomialCoords

namespace FiltrationCone

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F} [DecidableEq κ]
  {W : SampleSpace → κ → 𝓞 F} {s : 𝓞 F}

theorem digitPoint_randomTaylorCoeffs (hW : IsLocal W)
    (rises : ∀ i, C (P.lower i) ≤ C (P.upper i)) :
    A.digitPoint C (P.randomTaylorCoeffs W s) = A.digitPoint C W :=
  A.digitPoint_linearMap hW (P.chart (.some s)).isUnit_det'.ne_zero
    (P.le_of_chart_ne_zero s rises)

omit [DecidableEq κ] in
theorem digitPoint_randomTaylorCoeffs_infty (hW : IsLocal W) :
    A.digitPoint C (P.randomTaylorCoeffs W .infty) = A.digitPoint (C ∘ P.rev) W := by
  simpa [Function.comp_def, PolynomialCoords.randomTaylorCoeffs, P.chart_infty] using
    A.digitPoint_comp (a := C ∘ P.rev) P.rev.toEmbedding hW (by simp)

theorem harderNarasimhanFibre_eq_coneAdd (hW : IsLocal W)
    (full : ∀ t : 𝓞 F, A.HasFullNorm a (P.randomTaylorCoeffs W t)) (ha : P.IsInterlaced a)
    (hC : P.IsSaturatedBy a C) (compact : ∀ x, (C x).IsCompactlySupported) {ω : A} [IsCentered ω]
    (absorbs : A.AbsorbsTranslation C W (A.reduce ω))
    (le : ⟪A.digitPoint a (P.randomTaylorCoeffs W s), ω⟫ ≤ profileInner a C) {ι : Type} [Fintype ι]
    {node : ι → 𝓞 F} {ν : Option ι ↪ OnePoint F}
    (integral : ∀ v, ν v = (v.elim .infty (node ·) : OnePoint (𝓞 F)).map (algebraMap _ F))
    (off : ↑(s : F) ∉ range ν) : letI ζ (t : 𝓞 F) := A.digitPoint a (P.randomTaylorCoeffs W t)
    harderNarasimhanFibre ν (·.elim ω (ζ <| node ·)) (s : F) = ω ∔ (Fintype.card ι : ℝ≥0) • ζ s := by
  let ζ (t : 𝓞 F) := A.digitPoint a (P.randomTaylorCoeffs W t)
  let y (v : Option ι) := v.elim ω (ζ <| node ·)
  set m := Fintype.card ι
  let d := P.orbitDegreeBound a
  let b (v : Option ι) := v.elim (d + profileInner a C) fun _ => profileInner a a
  have reversed : A.AbsorbsTranslation (C ∘ P.rev) (P.randomTaylorCoeffs W .infty) (A.reduce ω) :=
    absorbs.comp (P.chart .infty).toLinearMap (by simp [P.chart_infty, Pi.single_apply])
  have no_loss : A.taylorNormLoss P a W = 0 := by simp [taylorNormLoss, (full _).normLoss_eq]
  have tests : ∀ v, IsLocalDegreeCondition P a W (v.elim .infty (node ·)) (b v) (y v)
    | none => by
      have contact : P.HasLocalParabolicDegreeGE a (C ∘ P.rev) (d + profileInner a C) := hC
      exact ⟨‹IsCentered ω›, C ∘ P.rev, _, (compact <| P.rev ·), reversed, by simpa [no_loss, b, y]⟩
    | some i => by
      have contact : P.HasLocalParabolicDegreeGE a a (profileInner a a) :=
        ha.hasSmallGaps.hasLocalParabolicDegreeGE
      exact ⟨inferInstanceAs (IsCentered (ζ _)), a, _, (full s).isCompactlySupported,
        (full _).absorbsTranslation, by simpa [no_loss, b, y, ζ]⟩
  have norm_eq (t) : ‖ζ t‖ = √(profileInner a a) := by
    rw [← (full t).norm_sq_eq, Real.sqrt_sq (EuclideanCone.norm_nonneg _)]
  let h := harderNarasimhanFibre ν y (s : F)
  have gain := calc ⟪ζ s, ω⟫ + m * ‖ζ s‖ ^ 2
    _ ≤ profileInner a C + m * profileInner a a := by grw [le, (full s).norm_sq_eq]
    _ = ∑ v, b v - d := by simp [b, m, add_assoc]
    _ ≤ ⟪ζ s, h⟫ :=
        le_inner_harderNarasimhanFibre (full s).isCompactlySupported hW integral off ha.interlaced tests
  let x := (m : ℝ≥0) • ζ s
  have near : dist h ω ≤ ‖x‖ := by
    simpa [x, m, EuclideanCone.norm_smul, norm_eq] using
      dist_harderNarasimhanFibre_elim_le (ζ <| node ·) (s : F) ν ω
  have moved := calc ⟪x, ω⟫ + ‖x‖ ^ 2
    _ = m * (⟪ζ s, ω⟫ + m * ‖ζ s‖ ^ 2) := by
        simp only [x, EuclideanCone.inner_smul_left, EuclideanCone.norm_smul, NNReal.coe_natCast]
        ring
    _ ≤ m * ⟪ζ s, h⟫ := by grw [gain]
    _ = ⟪x, h⟫ := by simp [x, EuclideanCone.inner_smul_left]
  exact eq_coneAdd_of_dist_le near moved

theorem HasFullNorm.harderNarasimhanFibre_eq_digitPoint {γ} (full : A.HasFullNorm (fun _ => γ) W)
    {ϱ : ℝ≥0} (le : ∀ x, a x ≤ ϱ • γ) (C_le : ∀ x, P.flagProfile (fun _ => ω) x ≤ ϱ • γ)
    (covered : P.IsCoveredByFlag a ω) {N : ℕ} (off : ↑(s : F) ∉ range (natMarkedPoints F N)) :
    letI C := P.flagProfile fun _ => ω
    harderNarasimhanFibre (natMarkedPoints F N)
      (fun v => A.digitPoint (v.elim C fun _ => a) (P.randomTaylorCoeffs W (natMarkedPoints _ N v)))
        (s : F) =
      A.digitPoint (C ∘ P.rev + (N : ℝ≥0) • a) (P.randomTaylorCoeffs W s) := by
  set C := P.flagProfile fun _ => ω
  let u := A.digitPoint (C ∘ P.rev) W
  let ζ (t : 𝓞 F) := A.digitPoint a (P.randomTaylorCoeffs W t)
  have data : ∀ v, A.digitPoint (v.elim C fun _ => a)
      (P.randomTaylorCoeffs W (natMarkedPoints _ N v)) =
      v.elim u fun i => ζ i
    | none => digitPoint_randomTaylorCoeffs_infty full.isLocal
    | some _ => rfl
  have shifted : A.digitPoint (C ∘ P.rev) (P.randomTaylorCoeffs W s) = u :=
    digitPoint_randomTaylorCoeffs full.isLocal fun i j μ => by simp [C, P.order_upper, add_mul]
  have full_a (t : 𝓞 F) : A.HasFullNorm a (P.randomTaylorCoeffs W t) := full.randomTaylorCoeffs le t
  have full_flag : A.HasFullNorm (C ∘ P.rev) W := full.of_le_smul (C_le <| P.rev ·)
  have sum_le (x) : C (P.rev x) + (N : ℝ≥0) • a x ≤ (ϱ + N * ϱ) • γ := by
    grw [C_le, le, add_smul, smul_smul]
  have full_sum : A.HasFullNorm (C ∘ P.rev + (N : ℝ≥0) • a) (P.randomTaylorCoeffs W s) :=
    full.randomTaylorCoeffs sum_le s
  have saturated : P.IsSaturatedBy a (C ∘ P.rev) := PolynomialCoords.isSaturatedBy_flagProfile
    (full_a s).isCompactlySupported (fun _ => rfl) (fun _ => rfl) covered.le_step
  have absorbs : A.AbsorbsTranslation (C ∘ P.rev) W (A.reduce u) := full_flag.absorbsTranslation
  have product : ⟪ζ s, u⟫ = profileInner a (C ∘ P.rev) := shifted ▸
    (full.randomTaylorCoeffs (fun _ => le_rfl) s).inner_digitPoint_of_le le (C_le <| P.rev ·)
  have interpolated : harderNarasimhanFibre (natMarkedPoints F N) (·.elim u fun i => ζ i) (s : F) =
      u ∔ (N : ℝ≥0) • ζ s := by
    simpa using harderNarasimhanFibre_eq_coneAdd full.isLocal full_a covered.toIsInterlaced saturated
      full_flag.isCompactlySupported absorbs product.le (node := (↑))
      (integral := Option.rec rfl fun _ => rfl) off
  have added : A.digitPoint (C ∘ P.rev + (N : ℝ≥0) • a) (P.randomTaylorCoeffs W s) =
      u ∔ (N : ℝ≥0) • ζ s := by
    rw [full_sum.digitPoint_add, A.digitPoint_smul, shifted]
  simp only [data, interpolated, added]

end FiltrationCone
