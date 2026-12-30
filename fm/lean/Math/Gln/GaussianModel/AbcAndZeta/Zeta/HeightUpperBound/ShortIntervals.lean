import Gln.GaussianModel.AbcAndZeta.Zeta.HeightUpperBound.IsolatedDigitPoint
import Gln.GaussianModel.AbcAndZeta.Zeta.HeightUpperBound.TentFunctions
import Gln.GaussianModel.AbcAndZeta.Zeta.HeightUpperBound.Tree.Growth
import Gln.GaussianModel.AbcAndZeta.Zeta.HeightUpperBound.Tree.Pairing
later_mathlib

open Function Set MeasureTheory Discrete CatZeroCone EuclideanCone NumberField ModP FiltrationCone
  ModP.DigitProfile
open scoped NNReal RealInnerProductSpace

namespace HeightUpperBound

variable {L I : Type} [Field L] [NumberField L] {X : FiltrationCone L} [Fintype I] {w : I → ℝ≥0}
  {ϱ : ℝ≥0}

theorem HasIsometricDigits.sum_mul_randomShiftPairing_le {Γ Δ κ : Type} [Fintype Γ] [Fintype Δ]
    [Fintype κ] [Nonempty Γ] [Nonempty Δ] {γ a} {φ : Γ → κ → 𝓞 L} (h : HasIsometricDigits X γ φ)
    (le : ∀ k, a k ≤ ϱ • γ) (t : Δ → κ → 𝓞 L) (x : I → CenteredFamily X Δ) (J : Finset I) :
    ∑ i ∈ J, w i * randomShiftPairing a φ t (x i) ≤
      randomShiftPairing a φ t (coneSum .univ fun i => w i • x i) ((∑ i ∈ J, w i) • 1) := by
  classical
  let ζ := digitFamily X a (φ ∘ Prod.fst + t ∘ Prod.snd)
  let ω (i) := if i ∈ J then w i else 0
  have superadditive : ∑ i, ⟪ζ, .prod (ω i • 1) (w i • x i)⟫ ≤
      ⟪ζ, .prod ((∑ i, ω i) • 1) (coneSum .univ fun i => w i • x i)⟫ := by
    refine coneSum_induction_on (P := fun s u =>
      ∑ i ∈ s, ⟪ζ, .prod (ω i • 1) (w i • x i)⟫ ≤ ⟪ζ, .prod ((∑ i ∈ s, ω i) • 1) u⟫) _
      ((h.add t).inner_digitFamily_nonneg le _) fun i _ s new u ih => ?_
    grw [Finset.sum_cons, Finset.sum_cons, ih, inner_add_inner_le, CenteredFamily.prod_add_prod,
      smul_coneAdd_smul]
  calc ∑ i ∈ J, w i * randomShiftPairing a φ t (x i)
    _ = ∑ i ∈ J, ⟪ζ, .prod (ω i • 1) (w i • x i)⟫ := Finset.sum_congr rfl fun i mem => by
        simp [ω, mem, ← CenteredFamily.smul_prod, EuclideanCone.inner_smul_right,
          randomShiftPairing,
          inner_comm _ ζ, ζ]
    _ ≤ ∑ i, ⟪ζ, .prod (ω i • 1) (w i • x i)⟫ :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => (h.add t).inner_digitFamily_nonneg le _
    _ ≤ _ := by simpa [ω, randomShiftPairing, inner_comm ζ] using superadditive

open HeightBoundParameters

variable {S : HeightBoundParameters L} {ι : Type} [Fintype ι] [DecidableEq ι] {P : I → ℕ → Probe S}
  {g : DigitProfile} {γ : ModP.Profile}

local notation "κ" => Leaf ι (n S)
local notation "y" => coneSum Finset.univ fun i => w i • clippedTree X ι (P i)
local notation "G" => fun _ : κ => g
local notation "H" i:max => fun _ : κ => onLowDigits 1 (halfSumDensity (P i) (n S))
local notation "V" a:max =>
  randomShiftPairing (fun _ : κ => a) (cubePoint S κ 4) (cubePoint S κ 4) y ((50 / 51 : ℝ≥0) • 1)
local notation "e" => errorUnit S κ

namespace IsLeastLevel

variable (h : IsLeastLevel P w g)
include h

theorem sum_mul_add (u : I → ℝ) (t : ℝ) : ∑ i, w i * (u i + t) = ∑ i, w i * u i + t := by
  simp [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← NNReal.coe_sum, h.sum_eq_one]

theorem heightLE_coneSum_clippedTree {E} (hE : Uniform E) :
    HeightLE ((y) E)
      (S.heightMainTerm (∑ i, w i • H i) + 1000 * S.heightErrorTerm κ) := by
  have compact := S.isCompactlySupported_linearProfile
  let D (i) := S.heightMainTerm (H i)
  let error := 1000 * S.heightErrorTerm κ
  have each (i) : HeightLE (clippedTree X ι (P i) E) (D i + error) := by
    refine (heightLE_tree le_rfl hE).mono le_rfl (le_of_eq ?_)
    simp [D, error, heightMainTerm, profileInner, heightErrorTerm,
      logInner_halfSumDensity _ _ compact]
    ring
  have mean : HeightLE ((y) E) (∑ i, w i * (D i + error)) := by
    simpa [CenteredFamily.coneSum_apply] using
      NearHeightLE.coneSum (s := .univ) fun i _ => (each i).smul (w i)
  simpa only [h.sum_mul_add, D, heightMainTerm_sum, heightMainTerm_smul] using mean

theorem profileMass_le_inner_coneSum : profileMass G ≤ ⟪y, S.cubeDigitFamily X G⟫ + e ^ 2 := by
  have le := S.le_fullWindow h.le_support
  have chart := S.hasIsometricDigits_cubePoint κ X
  set p := S.cubeDigitFamily X G
  have each (i) : profileMass G ≤ ⟪clippedTree X ι (P i), p⟫ + e ^ 2 := by
    grw [HeightUpperBound.profileMass_le_randomShiftPairing (X := X) le (h.le_halfSumDensity i),
      chart.randomShiftPairing_le_inner S.cubeDigitFamily_fullWindow (fun _ => le) chart]
  calc profileMass G = ∑ i, w i * profileMass G := by
        simp [← Finset.sum_mul, ← NNReal.coe_sum, h.sum_eq_one]
    _ ≤ ∑ i, w i * (⟪clippedTree X ι (P i), p⟫ + e ^ 2) := by gcongr with i; exact each i
    _ ≤ ⟪y, p⟫ + e ^ 2 := by
        simpa [h.sum_mul_add, inner_comm p, EuclideanCone.inner_smul_left] using
          sum_inner_le_inner_coneSum p .univ fun i => w i • clippedTree X ι (P i)

theorem sum_le_randomShiftPairing {a} (le : a ≤ ϱ • S.fullWindow) (flat : a = onLowDigits S.n γ) :
    profileInner (fun _ => a) (∑ i, w i • H i) ≤
      V a + profileInner (fun _ => a) ((51⁻¹ : ℝ≥0) • G) := by
  classical
  have chart := S.hasIsometricDigits_cubePoint κ X
  let low (μ i) := halfSumDensity (P i) S.n μ ≤ ∑ j ∈ .range S.n, g j μ
  refine (chart.add _).profileInner_le_of_pieces (fun _ => le) (label := low)
    (by measurability) (toFinite _) fun μ₀ mem A hA single => ?_
  let γ' := γ.indicator A hA
  let a' := onLowDigits S.n γ'
  suffices profileInner (fun _ => a') (∑ i, w i • H i) ≤
      V a' + profileInner (fun _ => a') ((51⁻¹ : ℝ≥0) • G) by
    rwa [flat, indicator_onLowDigits]
  have γ'_le : γ' ≤ ϱ • S.fullWindow 0 :=
    (indicator_le_self _ _).trans (by simpa [flat, S.n_pos] using le 0)
  have compact : a'.IsCompactlySupported := isCompactlySupported_onLowDigits γ'_le S.n
  obtain ⟨J, weight, is_low⟩ := h.exists_low μ₀ (isSupportedIn_window _ _ _ mem).2.1
  have below := calc ∑ i ∈ J, w i * profileInner (fun _ => a') (H i)
    _ ≤ ∑ i ∈ J, w i * profileInner (fun _ => a') G := by
        gcongr with i hi
        refine Finset.sum_le_sum fun _ _ => logInner_onLowDigits_le compact fun μ ne => ?_
        have at_μ : low μ i := single μ (mem_of_indicator_ne_zero ne) ▸ is_low i hi
        simpa [DFunLike.ite_apply, S.n_pos] using at_μ
    _ = (51⁻¹ : ℝ≥0) * profileInner (fun _ => a') G := by
      rw [← weight, NNReal.coe_sum, Finset.sum_mul]
  have rest : ∑ i ∈ Jᶜ, w i = 50 / 51 := by
    have total := (Finset.sum_compl_add_sum J w).trans h.sum_eq_one
    rify [weight] at total ⊢
    linarith
  have seen := calc ∑ i ∈ Jᶜ, w i * profileInner (fun _ => a') (H i)
    _ ≤ ∑ i ∈ Jᶜ, w i * randomShiftPairing (fun _ => a') _ _ (clippedTree X ι (P i)) := by
        gcongr with i
        exact profileInner_halfSumDensity_le γ'_le le_rfl
    _ ≤ V a' := rest ▸
        chart.sum_mul_randomShiftPairing_le (fun _ => S.box_le_smul_fullWindow le_rfl γ'_le) _ _ Jᶜ
  simpa only [profileInner_sum_right fun _ => compact, profileInner_smul_right,
    Finset.sum_compl_add_sum] using add_le_add seen below

theorem inner_one_sub_randomShiftPairing_le {lo : ℝ} (hlo : lo ∈ Ioc 0 S.supportLowerEnd)
    (le : window S.n lo S.upperEnd ≤ (1 : ℝ≥0) • S.fullWindow) :
    ⟪y, 1⟫ - (51⁻¹ : ℝ≥0) * profileMass G - V (window S.n lo S.upperEnd) ≤
      Fintype.card κ * S.n * (lo / S.leastWeight) + e ^ 2 := by
  set a := window S.n lo S.upperEnd
  set error := Fintype.card κ * S.n * (lo / S.leastWeight) + e ^ 2
  have compact (_ : κ) : a.IsCompactlySupported := isCompactlySupported_window _ hlo.1 _
  have mass_le := calc ⟪y, 1⟫
    _ = ∑ i, ⟪w i • clippedTree X ι (P i), 1⟫ := inner_one_eq_sum fun _ _ u => by
        simpa only [CenteredFamily.coneSum_apply, inner_comm u] using
          sum_inner_le_inner_coneSum u _ _
    _ ≤ ∑ i, w i * (profileInner (fun _ => a) (H i) + error) := by
        simp only [EuclideanCone.inner_smul_left]
        gcongr with i
        exact (inner_clippedTree_one_le
          ⟨hlo.1, hlo.2.trans S.supportLowerEnd_le_upperEnd⟩).trans_eq (add_assoc ..)
    _ = profileInner (fun _ => a) (∑ i, w i • H i) + error := by
        simp only [h.sum_mul_add, profileInner_sum_right compact, profileInner_smul_right]
  have inside : g.IsSupportedIn S.n lo S.upperEnd :=
    (((isSupportedIn_window ..).smul 1).of_le h.le_support).mono le_rfl hlo.2 le_rfl
  have seen := calc profileInner (fun _ => a) (∑ i, w i • H i)
    _ ≤ V a + profileInner (fun _ => a) ((51⁻¹ : ℝ≥0) • G) := h.sum_le_randomShiftPairing le rfl
    _ = V a + (51⁻¹ : ℝ≥0) * profileMass G := by
        rw [profileInner_smul_right, profileInner_comm, profileInner_window fun _ => inside]
  linarith only [mass_le, seen]

theorem heightLEMainTerm_shortVectors [Nonempty ι] :
    S.HeightLEMainTerm X (10 ^ 6) G (shortVectors (S.cubeSide 4) 1) := by
  have : Nonempty κ :=
    Fintype.card_pos_iff.1 (by simp [Leaf.card_eq, Fintype.card_pos])
  have cap : LeAlong id y 1 (2 * (2 * √(Fintype.card κ))) := by
    simpa [h.sum_eq_one] using CenteredFamily.LeAlong.coneSum (s := .univ)
      (w := w) fun i => tree_le_one
      (P := P i) (l := 0)
  let M := ⟪y, 1⟫ - (51⁻¹ : ℝ≥0) * profileMass G
  have pos := S.leastWeight_pos
  have nonneg := S.errorUnit_nonneg κ
  have seen := calc M - V S.fullWindow
    _ ≤ Fintype.card κ * S.n * (S.fullWindowLowerEnd / S.leastWeight) + e ^ 2 :=
        h.inner_one_sub_randomShiftPairing_le
          ⟨S.fullWindowLowerEnd_pos, S.fullWindowLowerEnd_le_supportLowerEnd⟩ (one_smul ..).ge
    _ ≤ Fintype.card κ * S.n * (S.δ ^ 2 * S.Q ^ 1) + e ^ 2 := by
        grw [S.fullWindowLowerEnd_le, mul_div_cancel_right₀ _ pos.ne', ← S.one_le_Q_pow, mul_one]
    _ = 2 * e ^ 2 := by
        rw [errorUnit, mul_pow, lengthUnit_sq]
        ring
  have support : M - V S.supportWindow ≤
      Fintype.card κ * S.n * (S.supportLowerEnd / S.leastWeight) + e ^ 2 :=
    h.inner_one_sub_randomShiftPairing_le ⟨S.supportLowerEnd_pos, le_rfl⟩
      (S.le_fullWindow (one_smul ..).ge)
  have below : S.upperEnd * S.heightPerWeight *
      (Fintype.card κ * S.n * (S.supportLowerEnd / S.leastWeight)) = S.heightErrorTerm κ := by
    rw [eq_comm, ← mul_div_assoc, ← mul_div_assoc, eq_div_iff pos.ne']
    push_cast [heightErrorTerm, heightPerWeight, leastWeight]
    ring
  have e_sq_le : e ^ 2 ≤ S.lengthUnit κ * e := by nlinarith [S.mul_errorUnit_le_lengthUnit κ]
  have missed : S.upperEnd * S.heightPerWeight * (M - V S.supportWindow) ≤
      2 * S.heightErrorTerm κ := by
    have price_pos := S.heightPerWeight_pos
    grw [support, e_sq_le, mul_add, below, S.heightPerWeight_mul_le, two_mul]
  have main : S.heightMainTerm (∑ i, w i • H i) ≤
      S.heightMainTerm ((51⁻¹ : ℝ≥0) • G) + Real.log S.Q * V S.linearProfile := by
    grw [heightMainTerm, heightMainTerm, ← mul_add, add_comm,
      h.sum_le_randomShiftPairing (S.le_fullWindow S.linearProfile_le) rfl]
  have height : S.HeightLEUpToLoss κ 1000 ((y) (uniformVariable _))
      (S.heightMainTerm ((51⁻¹ : ℝ≥0) • G) + Real.log S.Q * V S.linearProfile) :=
    (h.heightLE_coneSum_clippedTree (uniform_uniformVariable _)).mono (by positivity)
      (add_le_add_left main _)
  have isolated : S.HeightLEMainTerm X (2 * (3 * 1000 + 7)) ((51⁻¹ : ℝ≥0) • G)
      (shortVectors (S.cubeSide 4) 1) :=
    heightLEMainTerm_of_randomShiftPairing (sum := by norm_num) cap (fun _ => h.le_support)
      h.profileMass_le_inner_coneSum (seen := sub_le_iff_le_add'.1 seen) missed height
  have scaled := isolated.smul 51
  rw [smul_inv_smul₀ (by norm_num)] at scaled
  exact scaled.mono (by norm_num)

end IsLeastLevel

omit [DecidableEq ι] in
variable (X S) in
theorem HeightBoundParameters.heightLEMainTerm_take_windowStack {a : ℝ}
    (ha : a ∈ Icc (4 * S.leastWeight) S.ϖ) {h : ℕ} (hh : 1 < h)
    (hn : 16 * h ≤ S.n) (k : ℕ) [Nonempty ι] (dvd : 2 ^ S.n ∣ Fintype.card ι) :
    S.HeightLEMainTerm X (10 ^ 6) (fun _ : ι => (windowStack (32 / 27) a h).take k)
      (shortVectors (S.cubeSide 4) 1) := by
  obtain ⟨I, _, P, w, least⟩ := exists_isLeastLevel ha hh hn k
  obtain ⟨K, card_eq⟩ := dvd
  have : NeZero K := ⟨(Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_eq card_eq)).ne'⟩
  let π : Leaf (Fin K) S.n ≃ ι := Fintype.equivOfCardEq (by simp [Leaf.card_eq, card_eq, mul_comm])
  exact least.heightLEMainTerm_shortVectors.of_comp π.toEmbedding (fun _ => rfl) (by simp)
    (comp_mem_shortVectors _)

end HeightUpperBound
