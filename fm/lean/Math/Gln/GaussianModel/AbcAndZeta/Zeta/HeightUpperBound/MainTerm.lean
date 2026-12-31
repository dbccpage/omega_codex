import Gln.ForMathlib.LFunction.Artin.PrimeSums
import Gln.GaussianModel.AbcAndZeta.Zeta.FixedPrime.DigitExchange
import Gln.GaussianModel.AbcAndZeta.Zeta.HeightUpperBound.Parameters
later_mathlib

open Function Set Discrete CatZeroCone EuclideanCone NumberField ModP FiltrationCone
  ModP.DigitProfile LatticeBox MeasureTheory
open Real (log)
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace HeightUpperBound.HeightBoundParameters

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {κ κ' ι : Type}
    [Fintype κ] [Fintype κ']
  {S : HeightBoundParameters L} {b : ℕ} {C C' : ℝ≥0} {D D' : ℝ}

variable (S κ C) in
abbrev HeightLEUpToLoss (x : X) (D : ℝ) : Prop :=
  NearHeightLE (C * S.errorUnit κ) x (D + C * S.heightErrorTerm κ)

namespace HeightLEUpToLoss

variable {x x' : X} (h : S.HeightLEUpToLoss κ C x D)
include h

theorem of_le_add (le : D ≤ D' + C' * S.heightErrorTerm κ) :
    S.HeightLEUpToLoss κ (C + C') x D' :=
  have nonneg := S.errorUnit_nonneg κ
  h.mono (by grw [← le_self_add]) (by grw [le, NNReal.coe_add, add_mul, add_right_comm, add_assoc])

theorem of_dist_le (near : dist x x' ≤ C' * S.errorUnit κ) : S.HeightLEUpToLoss κ (C + C') x' D :=
  have nonneg := S.heightErrorTerm_nonneg κ
  (NearHeightLE.of_dist_le h near).mono (by simp [add_mul]) (by grw [← le_self_add (a := C)])

end HeightLEUpToLoss

theorem _root_.FiltrationCone.NearHeightLE.equivariantFamily_apply {Δ : Type} [Fintype Δ]
    [Nonempty Δ] {x : CenteredFamily X Δ} {r : ℝ} {E} (h : NearHeightLE r (x E) D) (E') :
    NearHeightLE r (x E') D := by
  unfold CenteredFamily.toFun at h ⊢
  have centre : NearHeightLE r x.1 D := inv_smul_smul (G := LocalPerm) _ x.1 ▸ h.localPerm_smul _
  exact centre.localPerm_smul _

section PrimeContribution

variable [DecidableEq κ]

variable (X S) in
theorem hasIsometricDigits_supportWindow_cubePoint (b : ℕ) :
    HasIsometricDigits X S.supportWindow (S.cubePoint κ b) :=
  hasIsometricDigits_piIntCastHom (S.isWindowSum_support _).hasWindowModulus
    (uniformMod_leastResidue (pow_dvd_pow _ (le_add_right S.n_le_R)))

variable (S) in
def localContribution (E : SampleSpace → S.Cube κ b) (w : X) : ℝ :=
  letI ζ (t) := digitFamily X (fun _ => t) (S.cubePoint κ b) E
  log S.Q * ⟪w, ζ S.linearProfile⟫ - S.upperEnd * S.heightPerWeight *
    (⟪w, info X E⟫ - ⟪w, ζ S.supportWindow⟫)

theorem inner_linearProfile_le_pair {r : ℕ} (hr : S.R + S.n ≤ r) {W : SampleSpace → κ → ℤ}
    (hW : UniformMod (Pi.basisFun ℤ κ) (S.Q ^ r) W) {𝔭}
    (h𝔭 : 𝔭 ∈ primesAbove L {(S.Q : ℕ)}) {w : X} [IsCentered w]
    (hw : IsFinitelySupported w) :
    ⟪w, (SplittingHoms.intCoordinates L κ).digitPoint X (fun _ => S.linearProfile) W⟫ ≤
      (X.localPairingAt 𝔭).pair w
      ((S.R * S.upperEnd : ℝ≥0) • info X (coordMod (Pi.basisFun ℤ κ) (S.Q ^ r) ∘ W)) := by
  let Φ : LocalFrame X _ κ κ := ⟨.intCoordinates L κ, 𝔭.point, Pi.basisFun ℤ κ⟩
  obtain ⟨φ, laws⟩ : ∃ φ, Φ.IsFrobenius φ := ⟨_, isFrobenius_intCoordinates _⟩
  have above : Φ.p = S.Q := Finset.mem_singleton.1 (mem_primesAbove.1 h𝔭)
  let γ (_ : κ) := Profile.ramp S.upperEnd
  have stack : (fun _ => S.linearProfile) =
      φ.weightedDigits S.supportLowerEnd_pos (.replicate S.n 0) ((S.R : ℝ≥0) • γ) := by
    ext k j μ
    simp [φ.weightedDigits_replicate_apply, above, S.mul_supportLowerEnd, linearProfile, γ,
      window_apply, DFunLike.ite_apply, S.n_pos, ite_and]
  have small (k μ) (lt : μ > S.supportLowerEnd) : γ k μ ≤ μ := by
    simp [γ, Profile.ramp, (S.supportLowerEnd_pos.trans lt).le]
  have bounded : (S.R : ℝ≥0) • γ ≤ (S.R * S.upperEnd : ℝ≥0) • 1 := fun _ _ =>
    (mul_le_mul_right (min_le_right ..) _).trans_eq (mul_one _).symm
  rw [← above] at hW ⊢
  rw [stack]
  exact (Φ.pairing.inner_le_pairing ..).trans
    (laws.pairing_digitPoint_le_pairing_info _ small hW hr bounded hw)

variable {E : SampleSpace → S.Cube κ (b + 2)} (hE : Uniform E)
include hE

local notation "ν" => lengthUnit S κ
local notation "r" => R S + (b + 1) * n S
local notation "W" => leastResidue ∘ E
local notation "A" => coordMod (Pi.basisFun ℤ κ) (Q S ^ r) ∘ W
local notation "ζ" t:max => SplittingHoms.digitPoint (SplittingHoms.intCoordinates L κ) X (fun _ => t) W

theorem digitPoint_support_coneAdd_info : ζ S.supportWindow ∔ info X A = info X E := by
  let ω := Pi.basisFun ℤ κ
  obtain ⟨e, digits⟩ :=
    exists_equiv_boxRep_eq ω (show S.cubeSide (b + 2) = S.Q ^ r * S.Q ^ S.n by ring)
  let D := Prod.fst ∘ e ∘ E
  let T := Prod.snd ∘ e ∘ E
  let V := boxRep ω ∘ T
  have joint : Uniform (pair D T) := hE.comp (.of_bijective e.bijective)
  have division : W = boxRep ω ∘ D + (S.Q ^ r : ℕ) • V := by
    rw [leastResidue_eq]
    exact funext fun _ => (digits _).symm
  have low : A = D := by
    rw [division]
    exact funext fun _ => (coordMod_add_smul ..).trans (coordMod_boxRep ..)
  have fills := S.isWindowSum_support S.n
  have hV : UniformMod ω _ V D := uniformMod_boxRep ω joint.snd joint.independent.symm
  have apart : Independent V D := joint.independent.symm.comp_left _
  rw [low, division]
  calc _ = (SplittingHoms.intCoordinates L κ).digitPoint X (fun _ => S.supportWindow) V ∔ info X D := by
        simpa only [one_smul] using SplittingHoms.digitPoint_add_smul_coneAdd_info
          (fills.hasFullNorm_hom hV) apart
          (.comp_left .rfl _) (by positivity) isIndicator_window.le_one
    _ = info X (pair D T) := by
      rw [fills.digitPoint_eq_info _ joint.snd, info_pair joint.independent, coneAdd_comm]
    _ = info X E := info_comp_of_injective e.injective

theorem HeightLEUpToLoss.exists_coneAdd [Nonempty κ] (hb : b ≤ 3) {w : X} [IsCentered w]
    (hw : IsFinitelySupported w)
    (h : S.HeightLEUpToLoss κ C w D) : ∃ u : CenteredFamily X (S.Cube κ (b + 2)),
      S.HeightLEUpToLoss κ (3 * C + 1) (w ∔ u E) (D - S.localContribution E w) := by
  let s : ℝ≥0 := S.R * S.upperEnd
  let u := s • info X A
  have known : FactorsThrough A E := (FactorsThrough.rfl.comp_left _).comp_left _
  have A_le := calc ‖info X A‖
    _ ≤ ‖(1 : CenteredFamily X (S.Cube κ (b + 2)))‖ := le_of_sq_le_sq (by
        grw [norm_info_sq (hE.isLocal.of_factorsThrough known),
          entropy_le_of_factorsThrough hE.isLocal known, hE.entropy_eq, norm_one_sq])
        (EuclideanCone.norm_nonneg _)
    _ ≤ ν := S.norm_one_le κ X (by nlinarith)
  have short : ‖u‖ ≤ s * ν := by grw [EuclideanCone.norm_smul, A_le]
  have uniform : UniformMod (Pi.basisFun ℤ κ) (S.Q ^ r) W :=
    uniformMod_leastResidue (pow_dvd_pow _ (by grind)) hE
  have gain (𝔭) (h𝔭 : 𝔭 ∈ primesAbove L {(S.Q : ℕ)}) :
      ⟪w, ζ S.linearProfile⟫ ≤ (X.localPairingAt 𝔭).pair w u :=
    inner_linearProfile_le_pair (by grind) uniform h𝔭 hw
  have free : HeightLE u 0 := by simpa using (heightLE_info_zero A).smul s
  let ℓ := S.heightErrorTerm κ
  let ε := s * (ν * S.errorUnit κ)
  have ε_pos : 0 < ε := by
    positivity [S.errorUnit_pos κ, S.lengthUnit_pos κ, S.ϖ_pos, S.n_pos.trans_le S.n_le_R]
  let excess := ⟪w, ζ S.linearProfile⟫ - ⟪w, u⟫
  obtain ⟨K, lowered⟩ : ∃ K : ℝ≥0, NearHeightLE (C * S.errorUnit κ) (w ∔ K • u)
      (D + C * ℓ + 2 * (log S.Q * (s * ν) * (C * S.errorUnit κ)) - log S.Q * (excess - ε)) :=
    h.exists_coneAdd_smul free short (sum_normalizedLogNorm_eq_log S.prime S.not_dvd) gain ε_pos
  have missed : ⟪w, info X A⟫ ≤ ⟪w, info X E⟫ - ⟪w, ζ S.supportWindow⟫ := by
    grw [le_sub_iff_add_le', inner_add_inner_le, digitPoint_support_coneAdd_info hE]
  have rate : S.upperEnd * S.heightPerWeight = log S.Q * s := by
    push_cast [s, heightPerWeight]
    ring
  have contribution_le := calc S.localContribution E w
    _ = log S.Q * (⟪w, ζ S.linearProfile⟫ - s * (⟪w, info X E⟫ - ⟪w, ζ S.supportWindow⟫)) := by
        simp only [localContribution, digitFamily_apply hE, rate, mul_assoc, ← mul_sub]
        rfl
    _ ≤ log S.Q * (⟪w, ζ S.linearProfile⟫ - s * ⟪w, info X A⟫) := by grw [← missed]
    _ = log S.Q * excess := by rw [← EuclideanCone.inner_smul_right]
  have ε_le := calc log S.Q * ε
    _ = S.upperEnd * S.heightPerWeight * (ν * S.errorUnit κ) := by rw [← mul_assoc, ← rate]
    _ ≤ ℓ := S.heightPerWeight_mul_le κ
  have bound : S.HeightLEUpToLoss κ (3 * C + 1) (w ∔ K • u) (D - S.localContribution E w) := by
    refine lowered.mono (by push_cast; nlinarith [C.coe_nonneg, S.errorUnit_nonneg κ]) ?_
    calc _ = D - log S.Q * excess + (C * ℓ + (2 * C + 1) * (log S.Q * ε)) := by ring
      _ ≤ D - S.localContribution E w + (C * ℓ + (2 * C + 1) * ℓ) := by grw [contribution_le, ε_le]
      _ = D - S.localContribution E w + (3 * C + 1 : ℝ≥0) * ℓ := by
          push_cast
          ring
  let F := infoComp X (coordMod (Pi.basisFun ℤ κ) (S.Q ^ r) ∘ leastResidue : S.Cube κ (b + 2) → _)
  have value : (K • s • F) E = K • u := by
    simp only [F, CenteredFamily.nnreal_smul_apply, infoComp_apply _ hE]
    rfl
  exact ⟨K • s • F, by rwa [value]⟩

end PrimeContribution

variable {a a' : κ → DigitProfile} {B B' : Set (κ → 𝓞 L)} {T : (κ → 𝓞 L) ≃ₗ[𝓞 L] κ → 𝓞 L}

variable (S a) in
def heightMainTerm : ℝ := log S.Q * profileInner (fun _ => S.linearProfile) a

theorem heightMainTerm_add :
    S.heightMainTerm (a + a') = S.heightMainTerm a + S.heightMainTerm a' := by
  simp only [heightMainTerm, mul_add,
    profileInner_add_right fun _ => S.isCompactlySupported_linearProfile]

theorem heightMainTerm_sum (I : Finset ι) (a : ι → κ → DigitProfile) :
    S.heightMainTerm (∑ i ∈ I, a i) = ∑ i ∈ I, S.heightMainTerm (a i) :=
  map_sum (AddMonoidHom.mk' S.heightMainTerm fun _ _ => heightMainTerm_add) a I

theorem heightMainTerm_smul (c : ℝ≥0) : S.heightMainTerm (c • a) = c * S.heightMainTerm a := by
  simp only [heightMainTerm, profileInner_smul_right, mul_left_comm]

variable (X S C a B) in
structure HeightLEMainTerm : Prop where
  le_support k : a k ≤ C • S.supportWindow
  nearHeightLEOn : NearHeightLEOn X (C * S.errorUnit κ) B a
    (S.heightMainTerm a + C * S.heightErrorTerm κ)

namespace HeightLEMainTerm

theorem mono (h : S.HeightLEMainTerm X C a B) (le : C ≤ C')
    (subset : B' ⊆ B := by rfl) : S.HeightLEMainTerm X C' a B' :=
  have dist_nonneg := S.errorUnit_nonneg κ
  have loss_nonneg := S.heightErrorTerm_nonneg κ
  ⟨fun k => (h.le_support k).trans (smul_le_smul_of_nonneg_right le zero_le),
    h.nearHeightLEOn.mono (by gcongr) subset (by gcongr)⟩

theorem of_comp {a' : κ' → DigitProfile} {B'} (h : S.HeightLEMainTerm X C a' B') (e : κ' ↪ κ)
    (eq : ∀ k, a' k = a (e k)) (off : ∀ k ∉ range e, a k = 0) (maps : ∀ x ∈ B, x ∘ e ∈ B') :
    S.HeightLEMainTerm X C a B where
  le_support k := by
    obtain ⟨k, rfl⟩ | out := em (k ∈ range e)
    · simpa only [eq] using h.le_support k
    · simp [off k out]
  nearHeightLEOn := by
    have price_eq : S.heightMainTerm a' = S.heightMainTerm a := congrArg _ <|
      Fintype.sum_of_injective e e.injective _ _
        (fun k out => by simp [off k out, logInner]) (by simp [eq])
    have δ_pos := S.δ_pos
    refine (h.nearHeightLEOn.of_comp e eq off maps).mono ?_ le_rfl ?_
    · grw [errorUnit, errorUnit, lengthUnit, lengthUnit, Fintype.card_le_of_embedding e]
    · grw [price_eq, heightErrorTerm, heightErrorTerm, Fintype.card_le_of_embedding e]

theorem smul (h : S.HeightLEMainTerm X C a B) (c : ℝ≥0) :
    S.HeightLEMainTerm X (c * C) (c • a) B where
  le_support k := by grw [Pi.smul_apply, h.le_support, smul_smul]
  nearHeightLEOn V mem detached := by
    rw [heightMainTerm_smul]
    obtain rfl | ne := eq_or_ne c 0
    · simpa [X.digitPoint_zero] using heightLE_zero
    have full : HasFullNorm X a V := detached.of_le_smul (c := c⁻¹) (by simp [ne])
    have scaled : NearHeightLE (c * (C * S.errorUnit κ)) (c • X.digitPoint a V)
        (c * (S.heightMainTerm a + C * S.heightErrorTerm κ)) :=
      (h.nearHeightLEOn V mem full).smul c
    simpa only [X.digitPoint_smul, NNReal.coe_mul, mul_add, mul_assoc] using scaled

theorem sum {I : Finset ι} {a : ι → κ → DigitProfile} {C : ι → ℝ≥0}
    (h : ∀ i ∈ I, S.HeightLEMainTerm X (C i) (a i) B) :
    S.HeightLEMainTerm X (∑ i ∈ I, C i) (∑ i ∈ I, a i) B where
  le_support k := by
    rw [Finset.sum_apply, Finset.sum_smul]
    exact Finset.sum_le_sum fun i hi => (h i hi).le_support k
  nearHeightLEOn V mem detached := by
    have part (i) (hi : i ∈ I) : HasFullNorm X (a i) V :=
      detached.of_le (Finset.single_le_sum (by simp) hi)
    rw [detached.digitPoint_sum, heightMainTerm_sum, NNReal.coe_sum, Finset.sum_mul,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    exact .coneSum fun i hi => (h i hi).nearHeightLEOn V mem (part i hi)

theorem add (h : S.HeightLEMainTerm X C a B) (h' : S.HeightLEMainTerm X C' a' B) :
    S.HeightLEMainTerm X (C + C') (a + a') B := by
  simpa using sum (I := .univ) (a := ![a, a']) (C := ![C, C']) (by simpa using ⟨h, h'⟩)

theorem mul_profileInner_le (h : S.HeightLEMainTerm X C a B) :
    S.upperEnd * S.n * profileInner a a ≤ C ^ 2 * S.heightErrorTerm κ := by
  grw [(S.isWindowSum_support _).profileInner_self_le h.le_support]
  exact le_of_eq (by simp [heightErrorTerm]; ring)

end HeightLEMainTerm

def _root_.HeightUpperBound.shortVectors (ρ : ℝ) (T : (κ → 𝓞 L) ≃ₗ[𝓞 L] κ → 𝓞 L) : Set (κ → 𝓞 L) :=
  T ∘ piIntCastHom κ L '' {A | ∀ k, |(A k : ℝ)| ≤ ρ}

omit [NumberField L] [Fintype κ] [Fintype κ'] in
theorem _root_.HeightUpperBound.comp_mem_shortVectors {ρ : ℝ} (e : κ' → κ) :
    ∀ x ∈ shortVectors ρ 1, x ∘ e ∈ shortVectors (L := L) ρ 1 := by
  rintro _ ⟨A, short, rfl⟩
  exact ⟨A ∘ e, (short <| e ·), rfl⟩

variable [DecidableEq κ]

theorem inner_digitFamily_const (le : ∀ k, a k ≤ C • S.supportWindow) {t}
    (t_le : t ≤ C' • S.supportWindow) :
    ⟪digitFamily X a (T ∘ S.cubePoint κ b), digitFamily X (fun _ => t) (S.cubePoint κ b)⟫ =
      profileInner a fun _ => t := by
  rw [← digitFamily_const_comp T,
    ((S.hasIsometricDigits_supportWindow_cubePoint X b).linearEquiv_comp T).inner_digitFamily le
      fun _ => t_le]

theorem HeightLEUpToLoss.of_add_heightMainTerm [Nonempty κ] (hb : b ≤ 3)
    (le : ∀ k, a k ≤ C' • S.supportWindow)
    {E : SampleSpace → S.Cube κ (b + 2)} (hE : Uniform E) {q : X} [IsCentered q]
    {Z : SampleSpace → ι} (indep : Independent Z E) (hq : DependsOnVar q Z)
    (h : S.HeightLEUpToLoss κ C (q ∔ digitFamily X a (T ∘ S.cubePoint κ _) E)
      (D + S.heightMainTerm a)) :
    S.HeightLEUpToLoss κ (3 * C + 1) q D := by
  set y := digitFamily X a (T ∘ S.cubePoint κ (b + 2))
  obtain ⟨u, lowered⟩ := h.exists_coneAdd hE hb <|
    ((hq.pair_left E).coneAdd ((y.dependsOnVar hE).pair_right Z)).isFinitelySupported
      (indep.left.prodMk hE.isLocal)
  have hidden (t : CenteredFamily X _) : ⟪q ∔ y E, t E⟫ = ⟪y, t⟫ := by
    simpa [coneAdd_comm q] using y.inner_coneAdd_coneAdd t hE indep.symm hq (.zero Z)
  have all := calc ⟪y, digitFamily X (fun _ => S.supportWindow) (S.cubePoint κ _)⟫
    _ = profileInner a fun _ => S.supportWindow := inner_digitFamily_const le (one_smul ..).ge
    _ = profileMass a :=
      profileInner_window fun k => ((isSupportedIn_window ..).smul C').of_le (le k)
    _ = ⟪y, 1⟫ :=
      (((S.hasIsometricDigits_supportWindow_cubePoint X _).linearEquiv_comp T).inner_digitFamily_one
        le).symm
  have contribution : S.localContribution E (q ∔ y E) = S.heightMainTerm a := by
    simp only [localContribution, ← CenteredFamily.one_apply hE, hidden, all, sub_self, mul_zero,
      sub_zero, heightMainTerm, y, inner_digitFamily_const le S.linearProfile_le,
      profileInner_comm a]
  have projected : condProj Z (q ∔ y E ∔ u E) = q := by
    rw [indep.coneAdd_assoc hq (y.dependsOnVar hE) (u.dependsOnVar hE), coneAdd_comm,
      ← CenteredFamily.add_apply,
      indep.symm.condProj_coneAdd (CenteredFamily.dependsOnVar _ hE) hq .rfl,
      hq.condProj_eq_self]
  simpa only [projected, contribution, add_sub_cancel_right] using lowered.condProj Z

theorem heightLEMainTerm_of_cube (le : ∀ k, a k ≤ C • S.supportWindow) {E}
    (h : S.HeightLEUpToLoss κ C (digitFamily X a (T ∘ S.cubePoint κ b) E) (S.heightMainTerm a)) :
    S.HeightLEMainTerm X (2 * C) a (shortVectors (S.cubeSide b) T) := by
  refine ⟨fun k => (le k).trans (by simp [two_mul, add_smul]), fun V mem detached => ?_⟩
  obtain ⟨I, hI⟩ := detached.isLocal
  obtain ⟨ν, rfl⟩ := exists_eq_comp_pattern hI
  have hD := uniform_pattern I
  have values : ∀ d, ν d ∈ shortVectors (S.cubeSide b) T := hD.surjective.forall.2 mem
  choose τ short eq using values
  obtain rfl := funext eq
  obtain ⟨E, hE, fresh⟩ := hD.isLocal.exists_uniform_independent (S.Cube κ b)
  replace le := (S.hasIsometricDigits_supportWindow_cubePoint X b).le_smul_one le
  let y : X := digitPoint a ((T ∘ S.cubePoint κ b) ∘ E + (T ∘ piIntCastHom κ L ∘ τ) ∘ pattern I)
  have joint : Uniform (pair E (pattern I)) := uniform_pair_iff.2 ⟨hE, hD, fresh⟩
  have carries : HasSmallCarry (2 * √(Fintype.card κ) / 1) (T ∘ S.cubePoint κ b) (cubeMod _ ∘ τ)
      (T ∘ piIntCastHom κ L ∘ τ) :=
    ((hasSmallCarry_leastResidue_of_abs_le le_rfl
      (by simpa only [one_pow, one_mul] using! short)).comp _).comp T
  have near := calc dist (digitFamily X a (T ∘ S.cubePoint κ b) (E + (cubeMod _ ∘ τ) ∘ pattern I)) y
    _ ≤ 4 * C * (2 * √(Fintype.card κ) / 1) := carries.dist_digitFamily_le le joint
    _ ≤ C * S.errorUnit κ := by
      nlinarith [S.mul_carry_le_errorUnit κ, S.errorUnit_nonneg κ, C.coe_nonneg]
  have moved : S.HeightLEUpToLoss κ (C + C) y (S.heightMainTerm a) :=
    .of_dist_le (h.equivariantFamily_apply _) near
  have forget : condProj (pattern I) (y ∔ C • info X E) =
      digitPoint a ((T ∘ piIntCastHom κ L ∘ τ) ∘ pattern I) :=
    detached.condProj_digitPoint_add_coneAdd_info fresh (.comp_left .rfl _) (.comp_left .rfl _) le
  have added : S.HeightLEUpToLoss κ (C + C) (y ∔ C • info X E) (S.heightMainTerm a) :=
    moved.coneAdd_smul (heightLE_info_zero E) C
  change S.HeightLEUpToLoss κ (2 * C) (digitPoint a ((T ∘ piIntCastHom κ L ∘ τ) ∘ pattern I) : X) _
  rw [← forget, two_mul]
  exact added.condProj (pattern I)

end HeightUpperBound.HeightBoundParameters
