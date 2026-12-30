import Gln.GaussianModel.AbcAndZeta.Lift.Pencil.Pairs
import Gln.GaussianModel.AbcAndZeta.Lift.Residue.Supermodular
later_mathlib

open NumberField Function Discrete CatZeroCone EuclideanCone ModP Filter ParabolicBundle LatticeBox
open scoped NNReal RealInnerProductSpace Topology

noncomputable section

namespace FiltrationCone.LocalFrame

variable {F R κ δ α : Type} [Field F] [NumberField F] [CommRing R] [Fintype κ] [DecidableEq κ]
  {A : FiltrationCone F} {Φ : LocalFrame A R κ δ} {a c : κ → DigitProfile} {n : ℕ} {l l' : ℝ}
  {lo : ℝ≥0}

inductive _root_.FiltrationCone.InterpolationProblem.IsInfoCondition (h : ℝ)
    (𝒞 : InterpolationProblem A)
    (𝒩 : Set (OnePoint (𝓞 F))) (τ : ℝ≥0) (s : OnePoint (𝓞 F)) : A → ℝ → Prop
  | intro {β} {U : SampleSpace → β} {t b} (test : 𝒞.IsCondition s (t • info A U) b) (mem : s ∈ 𝒩)
    (le : t ≤ τ) (flat : Uniform U) (light : entropy U ≤ h) :
    IsInfoCondition h 𝒞 𝒩 τ s (t • info A U) b

theorem _root_.FiltrationCone.InterpolationProblem.IsInfoCondition.norm_sq_le {h}
    {𝒞 : InterpolationProblem A}
    {𝒩 τ s y b} (test : 𝒞.IsInfoCondition h 𝒩 τ s y b) : ‖y‖ ^ 2 ≤ τ ^ 2 * h := by
  obtain ⟨-, -, le, flat, light⟩ := test
  grw [EuclideanCone.norm_smul, mul_pow, norm_info_sq flat.isLocal, le, light]
  exact entropy_nonneg flat.isLocal

omit [DecidableEq κ] in
theorem _root_.FiltrationCone.IsPencilProfile.le_gapWeight_add (ha : IsPencilProfile n l l' a c)
    (le : a ≤ (1 : ℝ≥0) • 1) (pos : 0 < lo) (below : ∀ x i μ, a x i μ ≠ c x i μ → lo < μ)
    (θ : ℝ≥0) :
    letI t : ℝ≥0 := (1 + θ) * lo
    t * (profileMass a - profileMass c) ≤ gapWeight a c t + lo * (Fintype.card κ * n * θ ^ 2) := by
  set t : ℝ≥0 := (1 + θ) * lo
  let w (_ : κ) := DigitProfile.window n lo t
  have lo_le : (lo : ℝ) ≤ t := le_mul_of_one_le_left lo.2 (by simp)
  have strip := calc profileInner a w
    _ ≤ profileMass w := by
        grw [profileInner_comm, profileInner_mono (a := w)
          (fun _ => DigitProfile.isCompactlySupported_window _ pos _) le_rfl le, one_smul,
          profileInner_one_right]
    _ = Fintype.card κ * (n * Real.log (1 + θ)) := by
        simp only [profileMass, w, DigitProfile.logMass_window (NNReal.coe_pos.2 pos) lo_le]
        simp [t, pos.ne']
    _ ≤ Fintype.card κ * (n * θ) := by
        grw [Real.log_le_sub_one_of_pos (by positivity), add_sub_cancel_left]
  let b := (fun _ => .onAllDigits (.ramp (t : ℝ).toNNReal)) + (θ * lo) • w
  have cut : profileInner a (t • 1) - profileInner c (t • 1) ≤
      profileInner a b - profileInner c b :=
    ha.profileInner_sub_le_sub_of_le_on_gaps fun x i μ ne => by
      obtain low | high := le_or_gt μ t
      · have t_le : t ≤ μ.toNNReal + θ * lo := by
          grw [← NNReal.le_toNNReal_of_coe_le (below x i μ ne).le, ← one_add_mul]
        simpa [b, w, Profile.ramp, DigitProfile.window_apply, (ha.mem_of_ne ne).1,
          below x i μ ne, low,
          Real.toNNReal_le_iff_le_coe.2 low] using t_le
      · simp [b, Profile.ramp, NNReal.le_toNNReal_of_coe_le high.le]
  rw [profileInner_add_right (a := a) (ha.isCompactlySupported <| .inl ·),
    profileInner_add_right (a := c) (ha.isCompactlySupported <| .inr ·)] at cut
  simp only [profileInner_smul_right, profileInner_one_right, NNReal.coe_mul θ] at cut
  rw [gapWeight]
  linear_combination cut + θ * lo * strip + θ * lo * profileInner_nonneg c w

variable {Γ Γ' : Type} [AddCommGroup Γ] [AddCommGroup Γ'] [Fintype Γ] [Fintype Γ'] [Fintype δ]
  {ρ : R →+ Γ} {π : R →+ Γ'} {ϖ : R} {ϖ' : 𝓞 F}

variable (Φ a c n l l' lo Γ π) in
structure IsOneDigitExtension : Prop extends IsPencilProfile n l l' a c where
  isIndicator : IsIndicator (Sum.elim a c)
  lo_pos : 0 < lo
  gap : ∀ s i μ, a s i μ ≠ c s i μ → μ ∈ Set.Ioc (lo : ℝ) (Φ.p * lo)
  profileMass_left : profileMass a = Real.log (Fintype.card Γ)
  profileMass_right : profileMass c = Real.log (Fintype.card Γ')
  reducedDigitPoint_eq : ∀ {V}, IsLocal V → Uniform (π ∘ V) →
    Φ.reducedDigitPoint c V = Φ.reducedInfo (π ∘ V)

open Classical in
variable (ϖ') in
def viewPoints (p q : ℕ) : Finset (OnePoint (𝓞 F)) := insert .infty <| .image (↑) <|
  Finset.univ.image (fun u : Fin p => (u : 𝓞 F)) ∪ {ϖ', (q ^ 2 : 𝓞 F)}

omit [NumberField F] in
theorem card_viewPoints_le (p q : ℕ) : (viewPoints ϖ' p q).card ≤ p + 3 := by
  classical
  grw [viewPoints, Finset.card_insert_le, Finset.card_image_le, Finset.card_union_le,
    Finset.card_image_le, Finset.card_le_two, Finset.card_fin]

namespace IsOneDigitExtension

variable (h : Φ.IsOneDigitExtension a c n l l' lo Γ π)
include h

omit [DecidableEq κ] [Fintype δ] [AddCommGroup Γ] in
theorem profileInner_eq :
    profileInner (Sum.elim a c) (Sum.elim a c) = profileMass a + profileMass c := by
  simpa [profileMass] using h.isIndicator.profileInner_self

omit [DecidableEq κ] [Fintype δ] [AddCommGroup Γ] in
theorem hasSmallGaps {r : ℝ≥0} (le : r ≤ lo) :
    (linearPolynomialCoords κ).HasSmallGaps (r • Sum.elim a c) := by
  intro (s, ⟨0, _⟩) i μ pos
  show (r * a s i μ : ℝ) ≤ r * c s i μ + μ
  obtain same | ne := eq_or_ne (a s i μ) (c s i μ)
  · simpa [same] using pos.le
  · have one : a s i μ = 1 := (h.isIndicator (.inl s) i μ).resolve_left (h.ne_zero ne)
    calc (r * a s i μ : ℝ) = r := by simp [one]
      _ ≤ μ := (NNReal.coe_le_coe.2 le).trans (h.gap s i μ ne).1.le
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

omit [DecidableEq κ] [Fintype δ] [AddCommGroup Γ] in
theorem norm_info_sq {E : SampleSpace → Γ} {D : SampleSpace → Γ'} (joint : Uniform (pair E D)) :
    ‖info A (pair E D)‖ ^ 2 = profileMass a + profileMass c := by
  obtain ⟨_, _⟩ := And.intro joint.fst.nonempty joint.snd.nonempty
  simp [joint.norm_info_sq, h.profileMass_left, h.profileMass_right, Real.log_mul]

variable {q B i : ℕ} [NeZero q] {k : ℝ} {X Y : SampleSpace → R}
  (box : IsBoxPair Φ.basis q B k X Y) (hW : IsLocal (Φ.pairSheetImages X Y))
  {θ : ℝ≥0} (hθ : θ ∈ Set.Ioc 0 1) (small : A.taylorNormLoss (linearPolynomialCoords κ)
    (Sum.elim a c) (Φ.pairSheetImages X Y) * pencilNorm a c +
      pencilNorm a c * (2 * √(Fintype.card δ) / k) ≤ θ ^ 2) (p_le : Φ.p ≤ B)
include box hθ small p_le

local notation "𝒞" => pencil A (toIsPencilProfile h) hW
local notation "𝐅" => info A
local notation "Test" => InterpolationProblem.IsInfoCondition (Fintype.card δ * (5 * Real.log q)) 𝒞
  (viewPoints ϖ' (ResiduePoint.p (place Φ)) q) (ResiduePoint.p (place Φ) * lo)
local notation "ε" => (ResiduePoint.p (place Φ) * lo * ((1 + Fintype.card κ * n) * θ ^ 2) : ℝ)
local notation "𝐂" => ((1 + ResiduePoint.p (place Φ)) *
  (ResiduePoint.p (place Φ) * (1 + Fintype.card κ * n) + 1 / lo) : ℝ)

omit [AddCommGroup Γ] hθ p_le in
theorem isInfoCondition {s S} (top : (charted s (Φ.pairSheetImages X Y) · ∘ .inl) = Φ.hom ∘ S)
    (mem : s ∈ viewPoints ϖ' Φ.p q) (hi : i ≤ 5) (fills : FillsBox Φ.basis (q ^ i) k S)
    {t : ℝ≥0} (t_le : t ≤ Φ.p * lo) {b} (le : b ≤ t * profileMass c + gapWeight a c t - t * θ ^ 2) :
    Test s (t • 𝐅 (coordMod Φ.basis (q ^ i) ∘ S)) b := by
  set U := coordMod Φ.basis (q ^ i) ∘ S
  have ⟨hS, flat, _⟩ := fills.uniformMod
  have indicator : IsIndicator a := fun x => h.isIndicator (.inl x)
  have absorbs : A.AbsorbsTranslation a (Φ.hom ∘ S) (A.reduce (𝐅 S)) := by
    simpa using A.absorbsTranslation_info hS (.comp_left .rfl Φ.hom) indicator.le_one
  set loss := A.taylorNormLoss (linearPolynomialCoords κ) (Sum.elim a c) (Φ.pairSheetImages X Y)
  have exact : (𝒞).IsCondition s (t • 𝐅 S)
      (t * profileMass c + gapWeight a c t - t * (loss * √(profileInner a a))) :=
    isCondition_smul_of_eq_one _ _ (fun x => h.isCompactlySupported (.inl x)) le_rfl
      (fun x i μ => (indicator x i μ).resolve_left) (top ▸ absorbs)
  have errors : loss * √(profileInner a a) + pencilNorm a c * dist (𝐅 S) (𝐅 U) ≤ θ ^ 2 := by
    have short : profileInner a a ≤ profileInner (Sum.elim a c) (Sum.elim a c) := by
      simpa [profileInner] using profileInner_nonneg c c
    grw [short, fills.dist_info_le box.one_le, small]
    exact (Real.sqrt_nonneg _).trans (sqrt_normLoss_le_taylorNormLoss 0)
  have test : (𝒞).IsCondition s (t • 𝐅 U) b := by
    refine IsLocalDegreeCondition.of_dist_le exact ?_
    rw [dist_smul_smul, dist_comm]
    linear_combination le + (t : ℝ) * errors
  have light : entropy U ≤ Fintype.card δ * (5 * Real.log q) := by
    grw [entropy_eq_card_mul_log flat, Nat.cast_pow, Real.log_pow, hi, Nat.cast_ofNat]
  exact ⟨test, mem, t_le, flat, light⟩

omit [AddCommGroup Γ] p_le in
theorem isInfoCondition_coe {s : R} {u : 𝓞 F} (image : ∀ k, Φ.hom s k = u)
    (mem : ↑u ∈ viewPoints ϖ' Φ.p q) (hi : i ≤ 5) (fills : FillsBox Φ.basis (q ^ i) k (X + s • Y)) :
    letI t : ℝ≥0 := (1 + θ) * lo
    Test u (t • 𝐅 (coordMod Φ.basis (q ^ i) ∘ (X + s • Y))) (t * profileMass a - ε) := by
  set t : ℝ≥0 := (1 + θ) * lo
  have gap : t * (profileMass a - profileMass c) ≤
      gapWeight a c t + lo * (Fintype.card κ * n * θ ^ 2) :=
    h.le_gapWeight_add (h.isIndicator.le_one <| .inl ·) h.lo_pos (h.gap · · · · |>.1) θ
  have t_le : t ≤ Φ.p * lo := by
    unfold t
    grw [hθ.2, ← Φ.prime.out.two_le]
    norm_num
  have error : t * θ ^ 2 + lo * (Fintype.card κ * n * θ ^ 2) ≤ ε := by
    have lo_le : (lo : ℝ) ≤ Φ.p * lo := le_mul_of_one_le_left lo.2 (mod_cast Φ.prime.out.one_le)
    linear_combination θ ^ 2 * (mod_cast t_le : (t : ℝ) ≤ Φ.p * lo) +
      Fintype.card κ * n * θ ^ 2 * lo_le
  exact h.isInfoCondition box hW small (by simp [funext_iff, image]) mem hi fills t_le
    (by linear_combination gap + error)

omit [AddCommGroup Γ] hθ p_le in
theorem isInfoCondition_infty : Test .infty ((Φ.p * lo) • 𝐅 (coordMod Φ.basis (q ^ 3) ∘ Y))
    (Φ.p * lo * profileMass c - ε + (𝒞).degree) := by
  have fills : FillsBox Φ.basis (q ^ 3) k Y :=
    ⟨box.uniformMod_right.unconditional, 0, box.nearBox_right, by simp⟩
  have degree : (𝒞).degree ≤ gapWeight a c (Φ.p * lo) := h.gapWeight_le_of_le (h.gap · · · · |>.2)
  have error : Φ.p * lo * θ ^ 2 ≤ ε := by
    grw [← show (1 : ℝ) ≤ 1 + Fintype.card κ * n from le_add_of_nonneg_right (by positivity), one_mul]
  exact h.isInfoCondition box hW small
    (by simp [funext_iff]) (by simp [viewPoints]) (by norm_num) fills
    le_rfl (by push_cast; linarith only [degree, error])

omit [AddCommGroup Γ] in
theorem profileMass_le_inner_fibre {ξ : LimitBundleFiltration A}
    (meets : ξ.MeetsConditions Test ((𝒞).degree + θ ^ 2))
    (cap : ∀ r {β} {Z : SampleSpace → β} {o : A}, IsOppositeInfo Z o →
      -(profileMass a + profileMass c) ≤ ⟪(Φ.redBundleFiltration ξ).fibre r, Φ.place.red o⟫)
    {s : R} (u : 𝓞 F) (image : ∀ k, Φ.hom s k = u) (mem : ↑u ∈ viewPoints ϖ' Φ.p q)
    (zero : Φ.toResidue u = 0) (hi : i ≤ 5) (fills : FillsBox Φ.basis (q ^ i) k (X + s • Y)) :
    profileMass a ≤ ⟪(Φ.redBundleFiltration ξ).fibre (Φ.toResidue 0),
      Φ.reducedInfo (coordMod Φ.basis (q ^ i) ∘ (X + s • Y))⟫ + 𝐂 * θ := by
  set ζ := Φ.redBundleFiltration ξ
  set t : ℝ≥0 := (1 + θ) * lo
  let U (v : Fin Φ.p) := coordMod Φ.basis (q ^ 4) ∘ (X + (v : R) • Y)
  have finite (v : Fin Φ.p) : Test (v : 𝓞 F) (t • 𝐅 (U v)) (t * profileMass a - ε) := by
    have short : CoordLE Φ.basis ((v : R) • Y) (B * q ^ 3) := Nat.cast_smul_eq_nsmul R v.1 Y ▸
      (box.nearBox_right.coordLE.nsmul v).mono (by grw [v.2, p_le, add_zero])
    exact h.isInfoCondition_coe box hW hθ small (by simp) (by simp [viewPoints]) (Nat.le_succ 4)
      (box.fillsBox_add_smul short)
  let K := coordMod Φ.basis (q ^ 3) ∘ Y
  have infinite := h.isInfoCondition_infty (ϖ' := ϖ') box hW small
  have flat (v) : Uniform (pair (U v) K) :=
    (box.uniformMod_add_smul _).uniform_pair_of_factorsThrough
    box.uniformMod_right.uniform (.comp_left .rfl _)
  have sum_le (v r) : ⟪ζ.fibre r, Φ.reducedInfo (U v)⟫ + ⟪ζ.fibre r, Φ.reducedInfo K⟫ ≤
      profileMass a + profileMass c :=
    Φ.inner_add_inner_le_of_coneAdd_eq (flat v) (Φ.red_info_pair (flat v)).symm (cap r)
  let y := 𝐅 (coordMod Φ.basis (q ^ i) ∘ (X + s • Y))
  have test : Test u (t • y) (t * profileMass a - ε) :=
    h.isInfoCondition_coe box hW hθ small image mem hi fills
  obtain ⟨lo_pos, θ_pos⟩ := And.intro h.lo_pos hθ.1
  have lt : lo < t := lt_mul_left lo_pos (lt_add_of_pos_right _ θ_pos)
  let L : ℝ := (t + Φ.p * lo) * (ε + θ ^ 2) / (t - lo)
  have kept := calc t * profileMass a - ε
    _ ≤ localParabolicDegree (Φ.toResidue u) (Φ.place.red (t • y)) ζ + L :=
        meets.le_localParabolicDegree (sq_nonneg _) lt infinite finite (by simp) (sum_le · _) test
    _ ≤ t * ⟪ζ.fibre (Φ.toResidue 0), Φ.place.red y⟫ + L := by
        grw [zero, map_zero, localParabolicDegree_le_inner_fibre, Φ.red_smul,
          EuclideanCone.inner_smul_left, inner_comm]
  have lost := calc ε + L
    _ ≤ Φ.p * (ε + θ ^ 2) + L := by
        grw [← le_mul_of_one_le_left (a := (Φ.p : ℝ)) (by positivity) (mod_cast Φ.prime.out.one_le),
          ← le_add_of_nonneg_right (sq_nonneg (θ : ℝ))]
    _ = t * (𝐂 * θ) := by
        simp only [L, t, one_add_mul, NNReal.coe_add, add_sub_cancel_left, NNReal.coe_mul]
        field
  exact le_of_mul_le_mul_left (a := (t : ℝ)) (by linarith only [kept, lost]) (by positivity)

theorem dist_sq_add_le {I} (hϖ : Φ.IsResidueStep ρ π I ϖ ϖ' q)
    (short : CoordLE Φ.basis (ϖ • Y) (B * q ^ 3)) {ξ : LimitBundleFiltration A} {N : A → ℝ}
    (sees : ∀ o b, (∀ s : 𝓞 F, b ≤ ⟪(𝒞).fibre s, o⟫) → b - N o ≤ ⟪ξ, .const o⟫)
    (free : ∀ {β} {Z : SampleSpace → β} {o}, IsOppositeInfo Z o → N o = 0)
    (meets : ξ.MeetsConditions Test ((𝒞).degree + θ ^ 2)) :
    dist ((Φ.place.redBundleFiltration ξ).fibre (Φ.toResidue 0))
      (Φ.reducedInfo (pair (ρ ∘ X) (π ∘ Y))) ^ 2 +
      ((𝒞).norm ^ 2 - ‖ξ‖ ^ 2) ≤ 6 * (N (Φ.digitPoint A c Y) + 𝐂 * θ) := by
  set ζ := Φ.place.redBundleFiltration ξ
  replace sees {o b} (le : ∀ s : 𝓞 F, b ≤ ⟪(𝒞).fibre s, o⟫) (r) :
      b ≤ ⟪ζ.fibre r, Φ.place.red o⟫ + N o := by
    grw [← ζ.inner_const_le_inner_fibre, ← Φ.inner_const_le_redBundleFiltration,
      ← sees o b le, sub_add_cancel]
  have cap (r) {β} {Z : SampleSpace → β} {o : A} (ho : IsOppositeInfo Z o) :
      -(profileMass a + profileMass c) ≤ ⟪ζ.fibre r, Φ.place.red o⟫ := by
    simpa only [free ho, add_zero] using sees (neg_le_inner_fibre _ _ ho ·) r
  set y := Φ.digitPoint A c Y
  have residues : Uniform (pair (ρ ∘ X) (π ∘ Y)) := hϖ.uniform_pair box
  have reduces : Φ.place.red y = Φ.reducedInfo (π ∘ Y) :=
    h.reducedDigitPoint_eq box.independent.right residues.snd
  have product : profileInner c c = profileMass c :=
    IsIndicator.profileInner_self (h.isIndicator <| .inr ·)
  have long : ‖y‖ ^ 2 = profileInner c c := by
    rw [← Φ.norm_red, reduces, Φ.norm_red, residues.snd.norm_info_sq, product, h.profileMass_right]
  have seen (s : 𝓞 F) : profileMass c ≤ ⟪(𝒞).fibre s, y⟫ :=
    product.ge.trans <| profileInner_le_inner_digitPoint h.isCompactlySupported (hW.comp _) .inr rfl
      (funext fun _ => by simp) long.ge
  set w := ζ.fibre (Φ.toResidue 0)
  have count {i s} := h.profileMass_le_inner_fibre (i := i) (s := s) box hW hθ small p_le meets cap
  have far := count (q ^ 2) (by simp) (by simp [viewPoints])
    (by simp [(CharP.cast_eq_zero_iff _ Φ.p q).2 hϖ.dvd]) le_rfl box.fillsBox_add_sq_smul
  have zero := count (s := 0) 0 (by simp) (by simp [viewPoints]) (by simp) (by simp)
    (box.fillsBox_add_smul fun _ _ => by simp [mul_nonneg])
  have near := count ϖ' hϖ.hom_eq (by simp [viewPoints]) hϖ.toResidue_eq (by simp)
    (box.fillsBox_add_smul short)
  set z := Φ.reducedInfo (pair (ρ ∘ X) (π ∘ Y))
  have erased : profileMass a + profileMass c - ⟪w, z⟫ ≤
      3 * (profileMass c - ⟪w, Φ.reducedInfo (π ∘ Y)⟫ + 𝐂 * θ) := by
    linarith only [hϖ.sub_inner_reducedInfo_le box (cap _) (w := w), far, zero, near]
  have bottom : profileMass c ≤ ⟪w, Φ.reducedInfo (π ∘ Y)⟫ + N y := reduces ▸ sees seen _
  have norm_z : ‖z‖ ^ 2 = profileMass a + profileMass c := by
    rw [Φ.norm_red, h.norm_info_sq residues]
  have norm_sq : (𝒞).norm ^ 2 = profileMass a + profileMass c :=
    (Real.sq_sqrt (profileInner_nonneg ..)).trans h.profileInner_eq
  have norm_w : ‖w‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
    grw [LimitBundleFiltration.norm_fibre_le, Φ.norm_redBundleFiltration]
    exact EuclideanCone.norm_nonneg _
  linarith only [dist_sq_eq w z, erased, bottom, norm_z, norm_sq, norm_w]

end IsOneDigitExtension

end FiltrationCone.LocalFrame
