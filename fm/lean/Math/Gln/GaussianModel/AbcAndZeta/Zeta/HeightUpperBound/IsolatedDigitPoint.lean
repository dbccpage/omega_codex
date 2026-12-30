import Gln.GaussianModel.AbcAndZeta.Zeta.HeightUpperBound.MainTerm
later_mathlib

open Function Set Discrete CatZeroCone EuclideanCone NumberField ModP FiltrationCone
  ModP.DigitProfile LatticeBox
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace HeightUpperBound

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {Γ κ : Type}
    [Fintype Γ] [Fintype κ]
  {θ c C : ℝ≥0} {δ r D : ℝ}

omit [Fintype Γ] in
theorem _root_.FiltrationCone.NearHeightLE.of_coneAdd_smul_info {x : X} [IsCentered x]
    {E : SampleSpace → Γ} (hE : Uniform E) (hx : DependsOnVar x E)
    (h : NearHeightLE r (x ∔ θ • info X E) D) : NearHeightLE r x D := by
  obtain ⟨o, reads⟩ := hE.exists_isOppositeInfo X
  have removed : x ∔ θ • info X E ∔ θ • o = x :=
    ((reads.splits hx).smul_pair θ).coneAdd_coneAdd_eq_self (reads.isOpposite.smul θ)
  simpa [removed] using h.coneAdd_smul reads.heightLE θ

section Join

variable [AddCommGroup Γ] {x y u : CenteredFamily X Γ}

variable (x) in
abbrev onSum : CenteredFamily X (Γ × Γ) := x.comap _ (CenteredFamily.isBalanced_coprod (.id Γ))

theorem onSum_pair {E D} (h : Uniform (pair E D)) : onSum x (pair E D) = x (E + D) :=
  CenteredFamily.comap_apply _ _ _ h

variable (x y u) in
abbrev paddedJoin : CenteredFamily X Γ := (x.prod y ∔ onSum u ∔ onSum 1).map _ isBalanced_snd

variable (u) in
theorem exists_add_eq_paddedJoin (sum : θ + c = 1) (cap : LeAlong id y 1 δ) :
    ∃ k, k ∔ θ • 1 = paddedJoin (θ • 1) y u ∧ LeAlong id k (c • 1) δ ∧
      ⟪k, 1⟫ + ⟪(θ • 1 : CenteredFamily X Γ).prod y, onSum 1⟫ ≤ ⟪y, 1⟫ := by
  set F : CenteredFamily X Γ := 1
  set w := (θ • F).prod y
  set j := paddedJoin (θ • F) y u
  have θ_le : θ • F ≤ F := by
    simpa using CenteredFamily.smul_mono (le_self_add.trans sum.le) CenteredFamily.one_le_one
  have first : LeAlong Prod.fst (θ • F) (w ∔ onSum u ∔ onSum F) :=
    ((CenteredFamily.one_le_one.smul θ).prod_fst.coneAdd_right _).coneAdd_right _
  have both : LeAlong (fun q => q.1 + q.2) (θ • F) (w ∔ onSum u ∔ onSum F) :=
    (θ_le.comap_right _).coneAdd_left _
  have above : LeAlong id (θ • F) j := .map_right ((both.sub first).congr (by simp))
  obtain ⟨k, eq⟩ : ∃ k, k ∔ θ • F = j := ⟨_, above.subSmulOne_add injective_id⟩
  have moves : LeAlong (fun d => (-d, d)) w F δ := θ_le.neg.prod_left cap
  have fixed (v : CenteredFamily X Γ) : LeAlong (fun d : Γ => (-d, d)) (onSum v) 0 :=
    CenteredFamily.LeAlong.zero.comap_left _ _ (by simp [funext_iff])
  have below : LeAlong id j F δ := by
    simpa using! ((moves.coneAdd (fixed u)).coneAdd (fixed F)).map_left (.snd Γ Γ) isBalanced_snd
  have forget := calc ⟪k, F⟫ + ⟪θ • F, F⟫ + (⟪onSum F, w⟫ + ⟪F, u⟫ + ⟪F, F⟫)
    _ ≤ ⟪j, F⟫ + ⟪w ∔ onSum u ∔ onSum F, onSum F⟫ := by
        grw [← eq, inner_coneAdd_one, inner_comm _ (onSum F), ← inner_add_inner_le,
          ← inner_add_inner_le,
          CenteredFamily.inner_comap, CenteredFamily.inner_comap]
    _ ≤ ⟪w ∔ onSum u ∔ onSum F, 1⟫ :=
      CenteredFamily.inner_map_one_add_le
        ((Equiv.prodComm Γ Γ).trans (.prodShear (.refl Γ) .addRight)).bijective ..
    _ = ⟪θ • F, F⟫ + ⟪y, F⟫ + ⟪u, F⟫ + ⟪F, F⟫ := by
      simp only [w, F, CenteredFamily.prod, inner_coneAdd_one, inner_comap_one]
  refine ⟨k, eq, .of_add_smul_one (θ := θ) ?_, by linarith [inner_comm w (onSum F), inner_comm u F]⟩
  rwa [eq, smul_coneAdd_smul, add_comm, sum, one_smul]

variable (x u) in
theorem inner_le_inner_paddedJoin (v : CenteredFamily X Γ) : ⟪y, v⟫ ≤ ⟪paddedJoin x y u, v⟫ := by
  obtain ⟨D, E, hP⟩ := exists_uniform_pair Γ Γ
  let v' := v.comap _ (isBalanced_snd (α := Γ))
  have on_D : ⟪v', x.prod y⟫ = ⟪v, y⟫ := by
    simp [show v' = .prod 0 v by simp [v', CenteredFamily.prod]]
  have on_sum (z : CenteredFamily X Γ) : ⟪v', onSum z⟫ = 0 := by
    rw [← CenteredFamily.inner_apply _ _ (pair D E), onSum_pair hP,
      CenteredFamily.comap_apply _ _ _ hP]
    exact v.inner_eq_zero z (hP.shear id).swap
  calc ⟪y, v⟫
    _ = ⟪v', x.prod y⟫ + ⟪v', onSum u⟫ + ⟪v', onSum 1⟫ := by simp [on_D, on_sum, inner_comm y]
    _ ≤ ⟪v', x.prod y ∔ onSum u ∔ onSum 1⟫ := by grw [inner_add_inner_le, inner_add_inner_le]
    _ ≤ ⟪paddedJoin x y u, v⟫ := by grw [inner_comm, CenteredFamily.inner_comap_le_inner_map]

end Join

section Splitting

variable {α β : Type} {U : SampleSpace → α} {E : SampleSpace → β}
  {V V' : SampleSpace → κ → 𝓞 L} {a w : κ → DigitProfile} (hP : Uniform (pair U E))
  (hV : V.FactorsThrough U) (hV' : V'.FactorsThrough E) (ha : HasFullNorm X a V)
  (hw : HasFullNorm X w V') (sum : HasFullNorm X (w + a) (V + V'))
  (level : ∀ k, w k = (w k + a k) ⊓ θ • 1)
include hP hV hV' ha hw sum level

theorem _root_.FiltrationCone.NearHeightLE.of_digitPoint_add
    (h : NearHeightLE r (X.digitPoint (w + a) (V + V')) D) :
    NearHeightLE r (X.digitPoint a V ∔ digitPoint w V') D := by
  classical
  obtain ⟨c, le⟩ := exists_le_smul_one a
  have indep := hP.independent
  have bounded : w + a ≤ (θ + c) • 1 := add_smul θ c (1 : κ → DigitProfile) ▸
    add_le_add (fun k j μ => congr($(level k) j μ).trans_le (min_le_right ..)) le
  obtain ⟨-, cut⟩ := ha.lifts_and_coneAdd_info_eq hw sum level bounded hP.fst indep.symm hV hV'
    sum.reduce_digitPoint
  have ha' : DependsOnVar (X.digitPoint a V) U := dependsOnVar_digitPoint.mono hV
  have hw' : DependsOnVar (X.digitPoint w V') E := dependsOnVar_digitPoint.mono hV'
  have on_U := (dependsOnVar_info (X := X) indep.left).nnreal_smul
  have on_E := (dependsOnVar_info (X := X) indep.right).nnreal_smul
  have padded := calc
    X.digitPoint (w + a) (V + V') ∔ θ • info X U ∔ (θ + c) • info X E ∔ c • info X U
      = (digitPoint a V ∔ (θ + c) • info X U) ∔ (digitPoint w V' ∔ (θ + c) • info X E) := by
        rw [cut, indep.coneAdd_right_comm (ha'.coneAdd (on_U _)) (hw'.coneAdd (on_E _)) (on_U _),
          coneAdd_smul_coneAdd_smul]
    _ = digitPoint a V ∔ digitPoint w V' ∔ (θ + c) • info X (pair U E) := by
        rw [info_pair indep, smul_coneAdd,
          indep.coneAdd_coneAdd_coneAdd_comm ha' hw' (on_U _) (on_E _)]
  have free {γ} (Z : SampleSpace → γ) : HeightLE (info X Z) 0 := heightLE_info_zero Z
  refine .of_coneAdd_smul_info (θ := θ + c) hP ((ha'.pair_left E).coneAdd (hw'.pair_right U)) ?_
  rw [← padded]
  exact ((h.coneAdd_smul (free U) θ).coneAdd_smul (free E) (θ + c)).coneAdd_smul (free U) c

end Splitting

namespace HeightBoundParameters

variable [DecidableEq κ] [Nonempty κ] {S : HeightBoundParameters L}

variable (θ) in
theorem HeightLEMainTerm.of_add {p q : κ → DigitProfile} {B B'}
    (h : S.HeightLEMainTerm X C (p + q) B)
    (level : (∀ k, p k = (p k + q k) ⊓ θ • 1) ∨ ∀ k, q k = (q k + p k) ⊓ θ • 1)
    (T : (κ → 𝓞 L) ≃ₗ[𝓞 L] κ → 𝓞 L) (room : ∀ v ∈ B', ∀ u, v + T (S.cubePoint κ 2 u) ∈ B) :
    S.HeightLEMainTerm X (3 * C + 1) p B' := by
  have hp (k) : p k ≤ C • S.supportWindow := (h.le_support k).trans' (by simp)
  have hq (k) : q k ≤ C • S.supportWindow := (h.le_support k).trans' (by simp)
  have C_le : C ≤ 3 * C + 1 := by linarith [zero_le (a := C)]
  refine ⟨fun k => (hp k).trans (smul_le_smul_of_nonneg_right C_le zero_le), fun V mem on_V => ?_⟩
  obtain ⟨I, hI⟩ := on_V.isLocal
  have known : V.FactorsThrough (pattern I) := Discrete.dependsOn_iff_factorsThrough.1 hI
  obtain ⟨E, hE, fresh⟩ := (isLocal_pattern I).exists_uniform_independent (S.Cube κ 2)
  have hP : Uniform (pair E (pattern I)) := uniform_pair_iff.2 ⟨hE, uniform_pattern I, fresh⟩
  let W := (T ∘ S.cubePoint κ 2) ∘ E
  have known' : W.FactorsThrough E := .comp_left .rfl _
  have cube : HasFullNorm X (p + q) W := .of_le_smul
    (((S.hasIsometricDigits_supportWindow_cubePoint X _).linearEquiv_comp T).hasFullNorm hE)
      h.le_support
  have on_W : HasFullNorm X q W := cube.of_le (by simp)
  have sum : HasFullNorm X (p + q) (W + V) := cube.add_of_independent (fresh.mono known' known)
  have whole : S.HeightLEUpToLoss κ C (X.digitPoint (p + q) (W + V))
      (S.heightMainTerm p + S.heightMainTerm q) := by
    rw [← heightMainTerm_add]
    exact h.nearHeightLEOn _ (fun o => by simpa [add_comm] using! room _ (mem o) (E o)) sum
  have both : S.HeightLEUpToLoss κ C (X.digitPoint p V ∔ digitPoint q W)
      (S.heightMainTerm p + S.heightMainTerm q) := by
    obtain low | high := level
    · rw [coneAdd_comm]
      exact whole.of_digitPoint_add hP known' known on_W on_V sum low
    · rw [add_comm p, add_comm W] at whole sum
      exact whole.of_digitPoint_add hP.swap known known' on_V on_W sum high
  rw [← digitFamily_apply hE] at both
  exact both.of_add_heightMainTerm (b := 0) (by norm_num) hq hE fresh.symm
    (dependsOnVar_digitPoint.mono known)

variable (θ) in
theorem HeightLEMainTerm.cut {a : κ → DigitProfile} {B B'} (h : S.HeightLEMainTerm X C a B)
    (T : (κ → 𝓞 L) ≃ₗ[𝓞 L] κ → 𝓞 L) (room : ∀ v ∈ B', ∀ u, v + T (S.cubePoint κ 2 u) ∈ B) :
    S.HeightLEMainTerm X (3 * C + 1) (a · ⊓ θ • 1) B' ∧
      S.HeightLEMainTerm X (3 * C + 1) (a · |>.excessOver (θ • 1)) B' := by
  set low := (a · ⊓ θ • 1)
  set high := (a · |>.excessOver (θ • 1))
  have sum_eq : low + high = a := by
    ext
    simp [low, high, add_comm (min _ _), tsub_add_min]
  have level (k) : low k = (low k + high k) ⊓ θ • 1 := by rw [← Pi.add_apply, sum_eq]
  exact ⟨of_add θ (by rwa [sum_eq]) (.inl level) T room,
    of_add θ (by rwa [add_comm, sum_eq]) (.inr level) T room⟩

theorem heightLEMainTerm_of_cover {N : ℕ} {a : ℕ → κ → DigitProfile} {g : κ → DigitProfile}
    (h : ∀ i < N, S.HeightLEMainTerm X C (a i) (houseBall (r + S.cubeSide 2)))
    (indicator : IsIndicator g) (inside : ∀ i < N, ∀ k j μ, g k j μ = 0 → a i k j μ = 0)
    (cover : ∀ k j μ, g k j μ = 1 → ∃ i < N, 1 ≤ a i k j μ) :
    S.HeightLEMainTerm X (3 * (N * C) + 1) g (houseBall r) := by
  let s := ∑ i ∈ .range N, a i
  have total : S.HeightLEMainTerm X (N * C) s (houseBall (r + S.cubeSide 2)) := by
    simpa using HeightLEMainTerm.sum fun i mem => h i (Finset.mem_range.1 mem)
  obtain rfl : (s · ⊓ (1 : ℝ≥0) • 1) = g := by
    ext k j μ : 3
    obtain zero | one := indicator k j μ
    · simpa [s, DigitProfile.sum_apply, zero] using (inside · · k j μ zero)
    obtain ⟨i, lt, large⟩ := cover k j μ one
    have le : a i ≤ s := Finset.single_le_sum (by simp) (Finset.mem_range.2 lt)
    simpa [one] using large.trans (le k j μ)
  refine (total.cut 1 (T := 1) fun v small u k => ?_).1
  have cube : house (S.cubePoint κ 2 u k : L) ≤ S.cubeSide 2 := by
    simpa [piIntCastHom] using abs_leastResidue_le u k
  exact (house_add_le ..).trans (add_le_add (small k) cube)

variable {y : CenteredFamily X (S.Cube κ 4)}

variable (sum : θ + c = 1) (cap : LeAlong id y 1 (2 * (2 * √(Fintype.card κ))))
include sum cap

local notation "ν" => lengthUnit S κ
local notation "e" => errorUnit S κ
local notation "ε" => (2 * √(Fintype.card κ))
local notation "F" => (1 : CenteredFamily X (Cube S κ 4))
local notation "w" => CenteredFamily.prod (θ • F) y
local notation "ζ" a:max => onSum (cubeDigitFamily S X fun _ : κ => a)
local notation "V" a:max =>
  randomShiftPairing (fun _ : κ => a) (cubePoint S κ 4) (cubePoint S κ 4) y (θ • F)

omit [Nonempty κ] in
theorem randomShiftPairing_le_inner_onSum {a} {ϱ : ℝ≥0} (le : a ≤ ϱ • S.fullWindow) :
    V a ≤ ⟪w, ζ a⟫ + ϱ * e ^ 2 := by
  obtain ⟨D, E, hP⟩ := exists_uniform_pair (S.Cube κ 4) (S.Cube κ 4)
  have near : dist (ζ a)
      (digitFamily X (fun _ => a) (S.cubePoint κ 4 ∘ Prod.fst + S.cubePoint κ 4 ∘ Prod.snd)) ≤
      4 * ϱ * ε := by
    rw [← CenteredFamily.dist_apply _ _ (pair D E), onSum_pair hP, digitFamily_apply hP]
    exact (S.hasSmallCarry_cubePoint κ).dist_digitFamily_le
      ((S.hasIsometricDigits_cubePoint κ X).le_smul_one fun _ => le) hP
  have F_le : ‖F‖ ≤ ν := S.norm_one_le κ X (by omega)
  have short := calc ‖w‖
    _ ≤ θ * ‖F‖ + (‖F‖ + 2 * ε) := by
        grw [CenteredFamily.prod, norm_coneAdd_le, CenteredFamily.norm_comap,
          CenteredFamily.norm_comap,
          cap.norm_le, EuclideanCone.norm_smul]
    _ ≤ (1 : ℝ≥0) * ν + (ν + ν) := by
        grw [F_le, S.two_mul_carry_le, show θ ≤ 1 from le_self_add.trans sum.le]
        exact S.lengthUnit_nonneg κ
  calc _ ≤ ⟪w, ζ a⟫ + 4 * ϱ * ε * ‖w‖ := by
        simpa only [randomShiftPairing, inner_comm w] using inner_le_inner_add_of_dist_le near w
    _ ≤ ⟪w, ζ a⟫ + ϱ * (12 * (ε * ν)) := by
        grw [short]
        exact le_of_eq (by push_cast; ring)
    _ ≤ _ := by grw [show 12 * (ε * ν) ≤ e ^ 2 by linarith [S.mul_carry_mul_le κ, sq_nonneg e]]

omit [Nonempty κ] in
theorem le_localContribution {D E} (hP : Uniform (pair D E)) {M : ℝ}
    (light : ⟪w, onSum F⟫ ≤ M + e ^ 2)
    (missed : S.upperEnd * S.heightPerWeight * (M - V S.supportWindow) ≤ 2 * S.heightErrorTerm κ) :
    Real.log S.Q * V S.linearProfile - 3 * S.heightErrorTerm κ ≤
      S.localContribution (D + E) (w (pair D E)) := by
  have linear : V S.linearProfile - (S.R * S.upperEnd : ℝ≥0) * e ^ 2 ≤ ⟪w, ζ S.linearProfile⟫ :=
    sub_le_iff_le_add.2 <|
      randomShiftPairing_le_inner_onSum sum cap (S.le_fullWindow S.linearProfile_le)
  have support : V S.supportWindow ≤ ⟪w, ζ S.supportWindow⟫ + (1 : ℝ≥0) * e ^ 2 :=
    randomShiftPairing_le_inner_onSum sum cap (S.le_fullWindow (one_smul ..).ge)
  have off_support : ⟪w, onSum F⟫ - ⟪w, ζ S.supportWindow⟫ ≤ M - V S.supportWindow + 2 * e ^ 2 := by
    push_cast at support
    linarith only [light, support]
  have error_le : S.upperEnd * S.heightPerWeight * (3 * e * e) ≤ S.heightErrorTerm κ := by
    have nonneg := S.errorUnit_nonneg κ
    have le_ν : 3 * e ≤ ν := by linarith [S.mul_errorUnit_le_lengthUnit κ]
    grw [le_ν, S.heightPerWeight_mul_le]
    positivity [S.heightPerWeight_pos]
  calc Real.log S.Q * V S.linearProfile - 3 * S.heightErrorTerm κ
    _ ≤ Real.log S.Q * (V S.linearProfile - (S.R * S.upperEnd : ℝ≥0) * e ^ 2) -
        S.upperEnd * S.heightPerWeight * (M - V S.supportWindow + 2 * e ^ 2) := by
        push_cast [heightPerWeight] at missed error_le ⊢
        linear_combination missed + error_le
    _ ≤ Real.log S.Q * ⟪w, ζ S.linearProfile⟫ -
        S.upperEnd * S.heightPerWeight * (⟪w, onSum F⟫ - ⟪w, ζ S.supportWindow⟫) := by
        have pos := S.heightPerWeight_pos
        grw [linear, off_support]
    _ = S.localContribution (D + E) (w (pair D E)) := by
        simp only [localContribution, ← CenteredFamily.one_apply hP.add, ← onSum_pair hP,
          CenteredFamily.inner_apply]

variable {g : κ → DigitProfile} (inside : ∀ k, g k ≤ (1 : ℝ≥0) • S.supportWindow)
  (fills : profileMass g ≤ ⟪y, S.cubeDigitFamily X g⟫ + errorUnit S κ ^ 2)
  (seen : ⟪y, 1⟫ - c * profileMass g ≤ randomShiftPairing (fun _ => S.fullWindow) (S.cubePoint κ 4)
    (S.cubePoint κ 4) y (θ • 1) + 2 * errorUnit S κ ^ 2)
include inside fills seen

omit [Nonempty κ] in
theorem exists_posPart_dist_le (u) : ∃ k, k ∔ θ • 1 = paddedJoin (θ • 1) y u ∧
    dist k (c • S.cubeDigitFamily X g) ≤ 3 * e ∧
      ⟪w, onSum 1⟫ ≤ ⟪y, 1⟫ - c * profileMass g + e ^ 2 := by
  obtain ⟨k, k_eq, k_le, light⟩ : ∃ k, k ∔ θ • 1 = paddedJoin (θ • 1) y u ∧
      LeAlong id k (c • 1) (2 * ε) ∧ ⟪k, F⟫ + ⟪w, onSum F⟫ ≤ ⟪y, 1⟫ :=
    exists_add_eq_paddedJoin u sum cap
  set p := S.cubeDigitFamily X g
  have chart := S.hasIsometricDigits_cubePoint κ X
  have g_le (k) := S.le_fullWindow (inside k)
  have mass_eq : ⟪p, F⟫ = profileMass g := chart.inner_digitFamily_one g_le
  have le_mass : ∀ x, ⟪x, p⟫ ≤ ⟪x, F⟫ :=
    chart.inner_digitFamily_le S.cubeDigitFamily_fullWindow g_le
  have p_sq_le : ⟪p, p⟫ ≤ profileMass g := (le_mass p).trans_eq mass_eq
  have F_le : ‖F‖ ≤ ν := S.norm_one_le κ X (by omega)
  have join_sees := calc profileMass g
    _ ≤ ⟪k ∔ θ • F, p⟫ + e ^ 2 := by grw [k_eq, ← inner_le_inner_paddedJoin, ← fills]
    _ = ⟪k, p⟫ + θ * profileMass g + e ^ 2 := by
        rw [inner_comm, CenteredFamily.inner_add_smul_one, mass_eq, inner_comm]
    _ = ⟪k, p⟫ + (1 - c) * profileMass g + e ^ 2 := by
        rw [← NNReal.coe_one, ← sum, NNReal.coe_add, add_sub_cancel_right]
  have sees : c * profileMass g - e ^ 2 ≤ ⟪k, p⟫ := by linarith only [join_sees]
  have carry : V S.fullWindow ≤ ⟪w, onSum F⟫ + e ^ 2 := by
    simpa [cubeDigitFamily_fullWindow] using
      randomShiftPairing_le_inner_onSum sum cap (one_smul ..).ge
  have mass_le := calc ⟪k, F⟫
    _ ≤ ⟪y, 1⟫ - ⟪w, onSum F⟫ := le_sub_iff_add_le.2 light
    _ ≤ c * profileMass g + 3 * e ^ 2 := by linarith only [seen, carry]
  have converse := calc ⟪w, onSum F⟫
    _ ≤ ⟪y, 1⟫ - ⟪k, F⟫ := le_sub_iff_add_le'.2 light
    _ ≤ ⟪y, 1⟫ - ⟪k, p⟫ := by grw [le_mass k]
    _ ≤ ⟪y, 1⟫ - c * profileMass g + e ^ 2 := by linarith only [sees]
  have c_le : c ≤ 1 := le_add_self.trans sum.le
  have short := calc ‖k‖
    _ ≤ c * ‖F‖ + 2 * ε := by grw [k_le.norm_le, EuclideanCone.norm_smul]
    _ ≤ 2 * ν := by
        grw [F_le, S.two_mul_carry_le, c_le, NNReal.coe_one, one_mul, two_mul]
        exact S.lengthUnit_nonneg κ
  have k_sq_le := calc ⟪k, k⟫
    _ ≤ c * ⟪k, F⟫ + 2 * ε * ‖k‖ := by
        simpa only [EuclideanCone.inner_smul_right] using k_le.inner_le_add k
    _ ≤ c * (c * profileMass g + 3 * e ^ 2) + 2 * ε * (2 * ν) := by grw [mass_le, short]
  have near := calc dist k (c • p) ^ 2
    _ = ⟪k, k⟫ + c ^ 2 * ⟪p, p⟫ - 2 * c * ⟪k, p⟫ := by
        simp only [dist_sq_eq, inner_self, EuclideanCone.norm_smul, EuclideanCone.inner_smul_right]
        ring
    _ ≤ c * (c * profileMass g + 3 * e ^ 2) + 2 * ε * (2 * ν) + c ^ 2 * profileMass g -
          2 * c * (c * profileMass g - e ^ 2) := by grw [k_sq_le, p_sq_le, ← sees]
    _ = c * (5 * e ^ 2) + 4 * (ε * ν) := by ring
    _ ≤ 5 * e ^ 2 + 4 * (ε * ν) := by grw [c_le, NNReal.coe_one, one_mul]
    _ ≤ (3 * e) ^ 2 := by linarith only [S.mul_carry_mul_le κ, sq_nonneg e]
  exact ⟨k, k_eq, le_of_sq_le_sq near (by positivity [S.errorUnit_nonneg κ]), converse⟩

theorem heightLEMainTerm_of_randomShiftPairing {U}
    (missed : S.upperEnd * S.heightPerWeight * (⟪y, 1⟫ - c * profileMass g - V S.supportWindow) ≤
      2 * S.heightErrorTerm κ)
    (height : S.HeightLEUpToLoss κ C (y U)
      (S.heightMainTerm (c • g) + Real.log S.Q * V S.linearProfile)) :
    S.HeightLEMainTerm X (2 * (3 * C + 7)) (c • g) (shortVectors (S.cubeSide 4) 1) := by
  obtain ⟨D, E, hP⟩ := exists_uniform_pair (S.Cube κ 4) (S.Cube κ 4)
  generalize H_eq : S.heightMainTerm (c • g) + _ = H at height
  have start : S.HeightLEUpToLoss κ C (w (pair D E)) H := by
    have w_eq : w (pair D E) = y E ∔ θ • info X D := by
      rw [CenteredFamily.prod_pair hP, coneAdd_comm, CenteredFamily.nnreal_smul_apply,
        CenteredFamily.one_apply hP.fst]
    rw [w_eq]
    exact (height.equivariantFamily_apply E).coneAdd_smul (heightLE_info_zero D) θ
  let H' := H - S.localContribution (D + E) (w (pair D E))
  obtain ⟨u, lowered⟩ : ∃ u : CenteredFamily X (S.Cube κ 4),
      S.HeightLEUpToLoss κ (3 * C + 1) (w (pair D E) ∔ u (D + E)) H' :=
    start.exists_coneAdd (b := 2) hP.add (by norm_num) (CenteredFamily.isFinitelySupported _ hP)
  obtain ⟨k, k_eq, near, light⟩ := exists_posPart_dist_le sum cap inside fills seen u
  have join_eq := calc (k ∔ θ • F) E
    _ = condProj E ((w ∔ onSum u ∔ onSum F) (pair D E)) := by
        rw [k_eq]
        exact CenteredFamily.map_apply _ _ _ hP
    _ = condProj E (w (pair D E) ∔ u (D + E) ∔ (1 : ℝ≥0) • info X (D + E)) := by
        simp only [CenteredFamily.add_apply, onSum_pair hP,
          CenteredFamily.one_apply hP.add, one_smul]
  have on_join : S.HeightLEUpToLoss κ (3 * C + 1) (k E ∔ θ • info X E) H' := by
    rw [show k E ∔ θ • info X E = (k ∔ θ • F) E by simp [hP.snd], join_eq]
    exact (lowered.coneAdd_smul (heightLE_info_zero (D + E)) 1).condProj E
  have on_k : S.HeightLEUpToLoss κ (3 * C + 1) (k E) H' :=
    on_join.of_coneAdd_smul_info hP.snd (k.dependsOnVar hP.snd)
  have rest : H' ≤ S.heightMainTerm (c • g) + (3 : ℝ≥0) * S.heightErrorTerm κ := by
    rw [NNReal.coe_ofNat]
    linear_combination le_localContribution sum cap hP light missed - H_eq
  have isolated :
      S.HeightLEUpToLoss κ (3 * C + 7) (S.cubeDigitFamily X (c • g) E)
        (S.heightMainTerm (c • g)) := by
    rw [show 3 * C + 7 = 3 * C + 1 + 3 + 3 by ring,
      show S.cubeDigitFamily X (c • g) = c • S.cubeDigitFamily X g from digitFamily_smul c]
    exact (on_k.of_le_add rest).of_dist_le ((k.dist_apply ..).trans_le near)
  refine heightLEMainTerm_of_cube (T := 1) (fun i => ?_) isolated
  grw [Pi.smul_apply, inside i, one_smul]
  exact smul_le_smul_of_nonneg_right (by linarith [zero_le (a := θ), zero_le (a := C)]) zero_le

end HeightBoundParameters

end HeightUpperBound
