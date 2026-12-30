import Gln.GaussianModel.AbcAndZeta.Lift.DigitPoint.ParabolicDegree
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.DigitProfile.SupportsAndCounts
later_mathlib

open NumberField Function Discrete CatZeroCone EuclideanCone EuclideanCone.Ultralimit ModP
  DigitProfile ParabolicBundle Filter FastGrowingBounds MeasureTheory
open scoped NNReal RealInnerProductSpace Topology

noncomputable section

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F} {κ : Type} [Fintype κ]
  [DecidableEq κ] {n : ℕ} {l l' : ℝ} {a c : κ → DigitProfile}

namespace FiltrationCone

section Charts

omit [NumberField F] [Fintype κ] [DecidableEq κ]

export SpectralMeasure (linearPolynomialCoords)

abbrev charted (s : OnePoint (𝓞 F)) (W : SampleSpace → κ ⊕ κ → 𝓞 F) :=
  (linearPolynomialCoords κ).randomTaylorCoeffs W s

variable (x y : κ → 𝓞 F)

@[simp] theorem chart_infty_elim :
    (linearPolynomialCoords κ).chart .infty (Sum.elim x y) = Sum.elim y x := by
  simp [SpectralMeasure.PolynomialCoords.chart_infty, funext_iff]

@[simp] theorem chart_coe_elim (s : 𝓞 F) :
    (linearPolynomialCoords κ).chart (.some s) (Sum.elim x y) = Sum.elim (x + s • y) y :=
  SpectralMeasure.linearPolynomialCoords_chart_some ..

end Charts

omit [DecidableEq κ] in
theorem profileInner_flagProfile (ω : DigitProfile) :
    letI C := (linearPolynomialCoords κ).flagProfile fun _ => ω
    profileInner (Sum.elim a c) C = profileInner a (fun _ => ω) ∧
      profileInner (Sum.elim a c) (C ∘ (linearPolynomialCoords κ).rev) =
        profileInner c fun _ => ω := by
  simp [profileInner, logInner]

omit [DecidableEq κ] in
theorem EqOneOnSupport.profileInner_eq_profileMass {θ} (full : EqOneOnSupport θ a) :
    profileInner a (fun _ => θ) = profileMass a :=
  FiltrationCone.profileInner_eq_profileMass full

variable (a c) in
def gapWeight (t : ℝ) : ℝ :=
  profileInner a (fun _ => onAllDigits (.ramp t.toNNReal)) - profileInner c fun _ => onAllDigits
    (.ramp t.toNNReal)

variable (n l l' a c) in
structure IsPencilProfile : Prop where
  pos : 0 < l
  inside : ∀ x, (a x).IsSupportedIn n l l'
  interlaced : ∀ x, Interlaced (a x) (c x)

namespace IsPencilProfile

variable (h : IsPencilProfile n l l' a c)
include h
omit [Fintype κ] [DecidableEq κ]

theorem isSupportedIn : ∀ α, (Sum.elim a c α).IsSupportedIn n l l' :=
  Sum.forall.2 ⟨h.inside, fun x => (h.inside x).of_le (h.interlaced x).le⟩

theorem isCompactlySupported (α : κ ⊕ κ) :
    (Sum.elim a c α).IsCompactlySupported := (h.isSupportedIn α).isCompactlySupported h.pos

theorem le : c ≤ a := fun x => (h.interlaced x).le

theorem ne_zero {x i μ} (ne : a x i μ ≠ c x i μ) : a x i μ ≠ 0 :=
  (((h.interlaced x).le i μ).lt_of_ne' ne).ne_bot

theorem mem_of_ne {x i μ} (ne : a x i μ ≠ c x i μ) : i < n ∧ μ ∈ Set.Ioc l l' :=
  h.inside x (h.ne_zero ne)

theorem profileInner_sub_le_sub_of_le_on_gaps [Fintype κ] {b b' : κ → DigitProfile}
    (le : ∀ x i μ, a x i μ ≠ c x i μ → b x i μ ≤ b' x i μ) :
    profileInner a b - profileInner c b ≤ profileInner a b' - profileInner c b' :=
  profileInner_sub_le_sub (h.isCompactlySupported <| .inl ·) h.le le

theorem le_gapWeight_of_le [Fintype κ] {t : ℝ≥0} (below : ∀ x i μ, a x i μ ≠ c x i μ → t ≤ μ) :
    t * profileMass a - t * profileMass c ≤ gapWeight a c t := by
  simp only [← profileInner_one_right, ← profileInner_smul_right]
  exact h.profileInner_sub_le_sub_of_le_on_gaps fun x i μ ne => by
    simp [Profile.ramp, ← NNReal.coe_le_coe, below x i μ ne]

theorem gapWeight_le_of_le [Fintype κ] {t t' : ℝ} (above : ∀ x i μ, a x i μ ≠ c x i μ → μ ≤ t) :
    gapWeight a c t' ≤ gapWeight a c t :=
  h.profileInner_sub_le_sub_of_le_on_gaps fun x i μ ne => by
    simp [Profile.ramp, Real.toNNReal_le_toNNReal (above x i μ ne)]

end IsPencilProfile

open AdelicModel SpectralMeasure.PolynomialCoords

variable {t : ℝ≥0}

variable (a c t) in
def cutBelow (x : κ) : DigitProfile :=
  (a x).indicator (Set.Ioi t) measurableSet_Ioi + (c x).indicator (Set.Iic t) measurableSet_Iic

section Cut

omit [Fintype κ] [DecidableEq κ]

theorem cutBelow_apply (x i μ) : cutBelow a c t x i μ = if t < μ then a x i μ else c x i μ := by
  cases lt_or_ge (t : ℝ) μ <;> simp [cutBelow, *]

theorem lt_and_ne_of_cutBelow_ne {x i μ} (ne : cutBelow a c t x i μ ≠ c x i μ) :
    t < μ ∧ a x i μ ≠ c x i μ := by grind [cutBelow_apply]

theorem cutBelow_mem_Icc (le : c ≤ a) : cutBelow a c t ∈ Set.Icc c a := by
  constructor <;> intro x i μ <;> grind [cutBelow_apply, le x i μ]

theorem tendsto_cutBelow (gap : ∀ x i μ, a x i μ ≠ c x i μ → t < μ) (x i μ) :
    Tendsto (cutBelow a c · x i μ) (𝓝[>] t) (𝓝 (a x i μ)) := by
  obtain eq | ne := eq_or_ne (a x i μ) (c x i μ)
  · simp [cutBelow_apply, eq]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [NNReal.continuous_coe.continuousWithinAt.eventually_lt_const (gap x i μ ne)]
      with s lt using by simp [cutBelow_apply, lt]

end Cut

variable (A) in
theorem tendsto_digitPoint_cutBelow (ha : ∀ x, (a x).IsCompactlySupported) (le : c ≤ a)
    (gap : ∀ x i μ, a x i μ ≠ c x i μ → t < μ) (V) :
    Tendsto (fun s => A.digitPoint (cutBelow a c s) V) (𝓝[>] t) (𝓝 (A.digitPoint a V)) :=
  A.tendsto_digitPoint ha (fun _ => (cutBelow_mem_Icc le).2) le_rfl
    (.of_forall fun _ => (tendsto_cutBelow gap · · _))

variable (a c) in
abbrev pencilNorm : ℝ := √(profileInner (Sum.elim a c) (Sum.elim a c))

variable (ha : IsPencilProfile n l l' a c)
include ha

omit [DecidableEq κ] in
theorem IsPencilProfile.hasLocalParabolicDegreeGE {b e : κ → DigitProfile}
    (le : ∀ x i μ, a x i μ ≠ c x i μ → b x i μ ≤ e x i μ ∧ b x i μ ≤ μ) :
    (linearPolynomialCoords κ).HasLocalParabolicDegreeGE (Sum.elim a c) (Sum.elim e 0)
      (profileInner c e + (profileInner a b - profileInner c b)) := by
  let low (x) := e x ⊓ onAllDigits (.ramp l'.toNNReal)
  let high (x) := (e x).excessOver (.ramp l'.toNNReal)
  have bottoms : profileInner c e = profileInner c low + profileInner c high := by
    rw [← profileInner_add_right (a := c) (ha.isCompactlySupported <| .inr ·)]
    congr
    ext x i μ : 3
    simp [low, high, add_comm (min _ _), tsub_add_min]
  have gaps : profileInner a b - profileInner c b ≤ profileInner a low - profileInner c low :=
    ha.profileInner_sub_le_sub_of_le_on_gaps fun x i μ ne => by
      obtain ⟨le_e, le_μ⟩ := le x i μ ne
      simpa [low, Profile.ramp, ← NNReal.coe_le_coe, le_μ, le_μ.trans (ha.mem_of_ne ne).2.2]
  let P := linearPolynomialCoords κ
  have flag (d : κ → DigitProfile) : P.flagProfile (Sum.elim d d) = Sum.elim d 0 := by
    ext1 (x | x) <;> simp [P, SpectralMeasure.PolynomialCoords.flagProfile]
  have low_part : profileInner (Sum.elim a c)
      (P.flagProfile (Sum.elim e e · ⊓ onAllDigits (.ramp l'.toNNReal))) = profileInner a low := by
    simp [P, low, profileInner, logInner]
  have high_part : profileInner (Sum.elim a c)
      (P.flagProfile (Sum.elim e e · |>.excessOver (.ramp l'.toNNReal)) ∘ P.rev) =
        profileInner c high := by
    simp [P, high, profileInner, logInner]
  have top : P.HasLocalParabolicDegreeGE (Sum.elim a c) (Sum.elim e 0)
      (profileInner a low + profileInner c high) := by
    rw [← flag e, ← low_part, ← high_part]
    exact P.hasLocalParabolicDegreeGE_flagProfile l'.toNNReal fun (_, ⟨0, _⟩) => rfl
  exact top.mono (by linarith)

end FiltrationCone
