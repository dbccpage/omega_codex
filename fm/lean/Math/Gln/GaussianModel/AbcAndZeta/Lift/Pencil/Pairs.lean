import Gln.GaussianModel.AbcAndZeta.Lift.Pencil.InterpolationProblem
import Gln.GaussianModel.AbcAndZeta.Lift.Pencil.Profiles
import Gln.GaussianModel.AbcAndZeta.Lift.DigitPoint.LocalFrame
later_mathlib

open NumberField Function Discrete CatZeroCone EuclideanCone ModP DigitProfile ParabolicBundle
  LimitBundleFiltration Filter
open scoped NNReal RealInnerProductSpace Topology

noncomputable section

namespace FiltrationCone

namespace LocalFrame

variable {F R κ δ : Type} [Field F] [NumberField F] [CommRing R] [Fintype κ] [DecidableEq κ]
  {A : FiltrationCone F} {Φ : LocalFrame A R κ δ} {a c : κ → DigitProfile} {n : ℕ}
  {l l' ε : ℝ}

variable {W : SampleSpace → κ ⊕ κ → 𝓞 F} {s : OnePoint (𝓞 F)} {y : A} {t : ℝ≥0}
  (ha : IsPencilProfile n l l' a c) (hW : IsLocal W)

variable (A) in
def pencil : InterpolationProblem A where
  fibre s := A.digitPoint (Sum.elim a c) (charted s W)
  norm := pencilNorm a c
  degree := gapWeight a c l'
  IsCondition s y b := IsLocalDegreeCondition (linearPolynomialCoords κ) (Sum.elim a c) W s b y
  isCondition_mono test le := have := test.1; test.of_dist_le (by simpa)
  norm_fibre_le _ := A.norm_digitPoint_le ha.isCompactlySupported
  sum_sub_le_inner tests apart off := by
    have degree_eq := (linearPolynomialCoords κ).orbitDegreeBound_eq (ω := fun _ => onAllDigits _)
      (fun _ => rfl) (ha.isSupportedIn · |>.ramp_eq_self_of_ne_zero ha.pos)
    simpa only [degree_eq, profileInner_flagProfile] using!
      le_inner_harderNarasimhanFibre ha.isCompactlySupported hW
        (ν := markedPointEmbedding apart) (fun _ => rfl)
        (fun ⟨i, eq⟩ => off i (Option.map_injective RingOfIntegers.coe_injective eq))
        (fun (x, ⟨0, _⟩) => ha.interlaced x) tests

theorem neg_le_inner_fibre {β} {Z : SampleSpace → β} {o : A} (ho : IsOppositeInfo Z o) (s) :
    -(profileMass a + profileMass c) ≤ ⟪(pencil A ha hW).fibre s, o⟫ := by
  simpa [profileMass] using!
    A.neg_profileMass_le_inner_digitPoint_of_isOppositeInfo ha.isCompactlySupported (hW.comp _) ho

theorem neg_le_inner_redBundleFiltration {ζ} (h : (pencil A ha hW).IsMean ζ) {β}
    {Z : SampleSpace → β} {o : A} (ho : IsOppositeInfo Z o) :
    -(profileMass a + profileMass c) ≤ ⟪Φ.place.redBundleFiltration ζ, const (Φ.place.red o)⟫ :=
  (h.le_inner (neg_le_inner_fibre ha hW ho ·)).trans (Φ.place.inner_const_le_redBundleFiltration ..)

theorem _root_.ResiduePoint.inner_add_inner_le_of_coneAdd_eq {P : ResiduePoint (𝓞 F)} {β}
    {Z : SampleSpace → β}
    (flat : Uniform Z) {w z z' m} (sum : z ∔ z' = P.red (info A Z))
    (cap : ∀ {o : A}, IsOppositeInfo Z o → -m ≤ ⟪w, P.red o⟫) : ⟪w, z⟫ + ⟪w, z'⟫ ≤ m := by
  obtain ⟨o, ho⟩ := flat.exists_isOppositeInfo A
  grw [EuclideanCone.inner_add_inner_le, sum]
  linarith [cap ho, (P.isOpposite_red ho).inner_add_inner_nonpos w]

section Tops

variable [IsCentered y] {e : κ → DigitProfile} (compact : ∀ x, (e x).IsCompactlySupported)
  (error : t * (A.taylorNormLoss (linearPolynomialCoords κ) (Sum.elim a c) W *
    √(profileInner e e)) ≤ ε)
include compact error

theorem isCondition_smul {b T} (absorbs : A.AbsorbsTranslation e T (A.reduce y))
    (tops : ∀ x, e x ≠ 0 → ∀ o, charted s W o (.inl x) = T o x)
    (low : ∀ x i μ, a x i μ ≠ c x i μ → b x i μ ≤ t * e x i μ ∧ b x i μ ≤ μ) :
    (pencil A ha hW).IsCondition s (t • y)
      (t * profileInner c e + (profileInner a b - profileInner c b) - ε) := by
  let C := Sum.elim (t • e) (0 : κ → _)
  let inTop : (κ → 𝓞 F) →ₗ[𝓞 F] κ ⊕ κ → 𝓞 F := .pi (Sum.elim .proj 0)
  have top : A.AbsorbsTranslation C (inTop ∘ T) (t • A.reduce y) :=
    (absorbs.smul t).comp inTop (by simp +contextual [inTop, C, Pi.single_apply])
  have same : ∀ x, C x ≠ 0 → ∀ o, charted s W o x = inTop (T o) x
    | .inl x, ne => tops x (right_ne_zero_of_smul (a := t) ne)
    | .inr _, ne => absurd rfl ne
  have bounded : ∀ x, (C x).IsCompactlySupported :=
    Sum.rec (compact · |>.smul t) (compact · |>.of_le zero_le)
  have norm_eq : profileInner C C = profileInner (t • e) (t • e) := by
    simp [C, profileInner, logInner]
  refine ⟨inferInstance, C, _, bounded, top.congr same, (ha.hasLocalParabolicDegreeGE low).mono ?_⟩
  rw [A.isConeEmbedding_reduce.map_smul, dist_self, norm_eq, sqrt_profileInner_smul,
    profileInner_smul_right]
  linarith

theorem isCondition_smul_of_eq_one (one : ∀ x i μ, a x i μ ≠ 0 → e x i μ = 1)
    (absorbs : A.AbsorbsTranslation e (charted s W · ∘ .inl) (A.reduce y)) :
    (pencil A ha hW).IsCondition s (t • y) (t * profileMass c + gapWeight a c t - ε) := by
  have low (x i μ) (ne : a x i μ ≠ c x i μ) :
      Profile.ramp (t : ℝ).toNNReal μ ≤ t * e x i μ ∧ Profile.ramp (t : ℝ).toNNReal μ ≤ μ := by
    simp [one x i μ (ha.ne_zero ne), Profile.ramp, (ha.pos.trans (ha.mem_of_ne ne).2.1).le]
  have mass_eq : profileInner c e = profileMass c :=
    profileInner_eq_profileMass fun x i μ ne => one x i μ (ne.bot_lt.trans_le (ha.le x i μ)).ne'
  exact mass_eq ▸ isCondition_smul ha hW compact error absorbs (by simp) low

end Tops

variable {ha hW} (test : (pencil A ha hW).IsCondition s y (t * profileMass c + gapWeight a c t - ε))
include test

theorem isCondition_mul_profileMass_sub_of_le_gaps (below : ∀ s i μ, a s i μ ≠ c s i μ → t ≤ μ) :
    (pencil A ha hW).IsCondition s y (t * profileMass a - ε) :=
  InterpolationProblem.isCondition_mono _ test (by linarith [ha.le_gapWeight_of_le below])

theorem isCondition_add_degree (above : ∀ s i μ, a s i μ ≠ c s i μ → μ ≤ t) :
    (pencil A ha hW).IsCondition s y (t * profileMass c - ε + (pencil A ha hW).degree) :=
  InterpolationProblem.isCondition_mono _ test
    (by linarith! [ha.gapWeight_le_of_le (t' := l') above])

end LocalFrame

end FiltrationCone
