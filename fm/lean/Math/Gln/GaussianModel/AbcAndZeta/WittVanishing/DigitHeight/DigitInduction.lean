import Gln.GaussianModel.AbcAndZeta.WittVanishing.DigitHeight.InterpolationHeightBound
import Gln.GaussianModel.AbcAndZeta.Lift.FullNorm.ShearSwap
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open NumberField Discrete CatZeroCone EuclideanCone Finset ParabolicBundle FiltrationCone ModP
  LatticeBox DigitProfile LocalFrame Function
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace DigitHeight.HeightScales

variable {F : Type} [Field F] [NumberField F] {n j : ℕ} (S : HeightScales F n)

@[irreducible] def sideRatio : ℕ := 3 ^ S.U ^ 3

instance : NeZero S.sideRatio := ⟨by simp [sideRatio]⟩

theorem sideRatio_mem :
    (S.sideRatio : ℝ) ∈ Set.Icc (Real.exp (S.U ^ 3)) (Real.exp (2 * S.U ^ 3)) := by
  rw [sideRatio, Nat.cast_pow 3, ← Nat.cast_pow S.U, ← Real.exp_one_pow, mul_comm, Real.exp_nat_mul]
  constructor <;> gcongr
  · exact Real.exp_one_lt_three.le
  · linarith [Real.add_one_le_exp 2, show ((3 : ℕ) : ℝ) = 3 from rfl]

theorem J_le_sideRatio : S.J ≤ S.sideRatio :=
  (S.J_le_exp.trans (Real.exp_le_exp.2 S.scales.le_monomial)).trans S.sideRatio_mem.1

variable {S} {l : ℝ≥0} {X Y : SampleSpace → Unit → ℤ}

local notation "ω" => Pi.basisFun ℤ Unit
local notation "ι" => SplittingHoms.hom (SplittingHoms.intCoordinates F Unit)
local notation "ϑ" i:max => fun _ : Unit => window i l (3 * l)

variable (hl : l ∈ Set.Icc 2⁻¹ (3 / 2)) (hj : j < n)
include hl hj

omit hj in
theorem isWindowSum_window_three (i) : IsWindowSum 3 (3 ^ i) (window i l (3 * l)) := by
  simpa using isWindowSum_window Nat.prime_three
    (NNReal.coe_pos.2 (hl.1.trans_lt' (by norm_num))) i 1

omit hl in
theorem lt_U_pow : j < S.U ^ 3 := hj.trans_le (mod_cast (S.scales.le_monomial : (n : ℝ) ≤ S.U ^ 3))

theorem hasFullNorm_boxPair {B k} (box : IsBoxPair ω S.sideRatio B k X Y) :
    S.HasFullNorm (fun _ => window (j + 1) l (3 * l)) (concat (ι ∘ X) (ι ∘ Y)) :=
  have dvd : 3 ^ (j + 1) ∣ S.sideRatio := sideRatio.eq_1 S ▸ pow_dvd_pow 3 (lt_U_pow hj)
  have uniform : UniformMod ((ω).prod ω) (3 ^ (j + 1)) (pair X Y) :=
    (box.uniformMod_left.unconditional.mono (dvd.pow four_ne_zero) .rfl).prodMk
      (box.uniformMod_right.mono (dvd.pow three_ne_zero) .rfl) .rfl
  (isWindowSum_window_three hl _).hasFullNorm_hom
    (C := (SplittingHoms.intCoordinates F Unit).prod) uniform

omit hl hj in
theorem house_le_of_mem_viewPoints :
    ∀ s ∈ viewPoints 3 3 S.sideRatio, house ((s.elim 0 id : 𝓞 F) : F) ≤ Real.exp (S.U ^ 4) := by
  have three_le : 3 ≤ S.sideRatio :=
    mod_cast (S.scales.le_monomial : 3 ≤ S.J).trans S.J_le_sideRatio
  have small (k : ℕ) (le : k ≤ S.sideRatio ^ 2) := calc house ((k : 𝓞 F) : F)
    _ = k := by simp [house]
    _ ≤ Real.exp (2 * S.U ^ 3) ^ 2 := by grw [le, Nat.cast_pow, S.sideRatio_mem.2]
    _ ≤ Real.exp (S.U ^ 4) := by
        rw [← Real.exp_nat_mul]
        exact Real.exp_le_exp.2 (by simpa using S.scales.le_monomial)
  replace three_le := three_le.trans (Nat.le_self_pow two_ne_zero _)
  simp only [viewPoints, forall_mem_insert, forall_mem_image, forall_mem_union, mem_singleton,
    forall_eq, ← Nat.cast_pow S.sideRatio]
  exact ⟨by simpa using small 0, fun u _ => small u (u.2.le.trans three_le), small 3 three_le,
    small _ le_rfl⟩

local notation "𝐚" => Sum.elim (ϑ (j + 1)) (ϑ j)

omit hl hj in
theorem sumElim_window_le (x) : 𝐚 x ≤ (1 : ℝ≥0) • window (j + 1) l (3 * l) := by
  rw [one_smul]
  exact x.rec (fun _ => le_rfl) fun _ => onLowDigits_le_onLowDigits j.le_succ _

section Frame

variable (π : 𝓞 F →+* AlgebraicClosure (ZMod 3))

local notation "Φ" => LocalFrame.mk (G := toFiltrationCone S) (SplittingHoms.intCoordinates F Unit)
  (ResiduePoint.mk 3 π) ω

omit hj in
theorem isOneDigitExtension_window : (Φ).IsOneDigitExtension (ϑ (j + 1)) (ϑ j) (j + 1) l (3 * l) l
    (Unit → ZMod (3 ^ (j + 1))) (coordMod ω (3 ^ j)) := by
  have pos : 0 < l := hl.1.trans_lt' (by norm_num)
  have profile : IsPencilProfile (j + 1) l (3 * l) (ϑ (j + 1)) (ϑ j) :=
    { pos, inside _ := isSupportedIn_window .., interlaced _ := interlaced_onLowDigits .. }
  have mass_eq (i) : profileMass (ϑ i) = Real.log (Fintype.card (Unit → ZMod (3 ^ i))) := by
    simp [profileMass, (isWindowSum_window_three hl i).logMass_eq]
  exact
    { profile with
      isIndicator := Sum.rec isIndicator_window isIndicator_window
      lo_pos := pos
      gap x _ _ ne := (profile.mem_of_ne (x := x) ne).2
      profileMass_left := mass_eq (j + 1)
      profileMass_right := mass_eq j
      reducedDigitPoint_eq {V} hV flat := by
        have uniform : UniformMod ω (3 ^ j) V fun _ => () :=
          ⟨hV, flat, flat.isLocal.independent_unit⟩
        exact (isWindowSum_window_three hl j).reducedDigitPoint_digitPoint uniform }

theorem hasFullContact_and_norm_le {W}
    (full : S.HasFullNorm (fun _ => window (j + 1) l (3 * l)) W) :
    letI 𝒞 := pencil S.toFiltrationCone
      (isOneDigitExtension_window (S := S) (j := j) hl π).toIsPencilProfile full.isLocal
    𝒞.HasFullContact 2⁻¹ ∧ 𝒞.norm ≤ S.U := by
  have le := sumElim_window_le (j := j) (l := l)
  have step := isOneDigitExtension_window (S := S) (j := j) hl π
  have log_le : Real.log (3 ^ (j + 1) : ℕ) ≤ n * 3 := by
    grw [Nat.cast_pow, Real.log_pow, Real.log_le_self (by simp), show j + 1 ≤ n from hj,
      Nat.cast_ofNat]
  have period := isWindowSum_window_three hl (j + 1)
  refine ⟨?contact, Real.sqrt_le_iff.2 ⟨S.U.cast_nonneg, ?norm⟩⟩
  case contact =>
    exact hasFullContact_pencil _ (eqOneOnSupport_window step.inside) full (by simp)
      (step.hasSmallGaps hl.1)
  case norm =>
    grw [period.profileInner_self_le le, log_le]
    simpa using S.scales.le_monomial

end Frame

theorem exists_ht_charted_le (box : IsBoxPair ω S.sideRatio 3 (S.V ^ 7) X Y) :
    ∃ s : 𝓞 F, S.ht (S.digitPoint 𝐚 (charted s (concat (ι ∘ X) (ι ∘ Y)))) ≤
      3 * S.ht (S.digitPoint (ϑ j) (ι ∘ Y)) + S.Λ / S.V := by
  obtain ⟨⟨_, π⟩, rfl⟩ := ResiduePoint.exists_p_eq F Nat.prime_three
  let Φ : LocalFrame S.toFiltrationCone (Unit → ℤ) Unit Unit := ⟨.intCoordinates F Unit, ⟨3, π⟩, ω⟩
  have full := hasFullNorm_boxPair hl hj box
  have step := isOneDigitExtension_window (S := S) (j := j) hl π
  let 𝒞 := pencil S.toFiltrationCone step.toIsPencilProfile full.isLocal
  set h := S.ht (S.digitPoint (ϑ j) (ι ∘ Y))
  obtain ⟨κ, κ_eq⟩ : ∃ κ : ℝ≥0, κ = 1 / (S.V * S.Λ : ℝ) := ⟨.mk _ (by positivity), rfl⟩
  obtain ⟨le_l, l_le⟩ : (l : ℝ) ∈ Set.Icc 2⁻¹ (3 / 2) := id hl
  obtain ⟨exact, short⟩ := hasFullContact_and_norm_le hl hj π full
  have weight_le : Φ.p * l ≤ S.U :=
    mod_cast (by linarith only [l_le, S.thousand_le_U] : 3 * (l : ℝ) ≤ S.U)
  have light : Fintype.card Unit * (5 * Real.log S.sideRatio) ≤ S.U ^ 4 := by
    grw [Real.log_le_iff_le_exp (mod_cast NeZero.pos _) |>.2 S.sideRatio_mem.2]
    simpa using S.scales.le_monomial
  have price_le : κ * S.Λ ≤ (1 : ℝ) := κ_eq ▸ S.scales.le_monomial
  obtain ⟨ζ, ⟨s, cheap : 2 * (κ * S.ht (𝒞.fibre s)) ≤ 𝒞.norm ^ 2 - ‖ζ‖ ^ 2 + (κ * S.Λ) ^ 2⟩,
      sees, meets⟩ :=
    exists_limitBundleFiltration_ht_le exact short light weight_le price_le
      ((card_viewPoints_le 3 S.sideRatio).trans (by norm_num)) house_le_of_mem_viewPoints
  have long : 𝒞.norm ^ 2 - ‖ζ‖ ^ 2 ≤ 6 * (κ * h) + 1 / S.V ^ 2 := by
    obtain ⟨θ, θ_eq⟩ : ∃ θ : ℝ≥0, θ = 1 / (S.V : ℝ) ^ 3 := ⟨.mk _ (by positivity), rfl⟩
    have hθ : (θ : ℝ) ∈ Set.Ioc 0 1 := θ_eq ▸ ⟨S.scales.pos_of_isMonomial, S.scales.le_monomial⟩
    rw [show 1 / S.V ^ 6 = (θ : ℝ) ^ 2 by rw [θ_eq, div_pow, one_pow, ← pow_mul]] at meets
    have lossless := full.taylorNormLoss_eq (P := linearPolynomialCoords _) sumElim_window_le
    have carry : 𝒞.norm * (2 / S.V ^ 7) ≤ θ ^ 2 := by
      grw [short, θ_eq]
      exact S.scales.le_monomial
    have free {β} {Z : SampleSpace → β} {o : S.Cone} (ho : IsOppositeInfo Z o) :
        κ * S.ht o = 0 := by
      simp [ht, ho.lipschitzHeight_eq_zero]
    have scaled : CoordLE ω (((3 : ℕ) : Unit → ℤ) • Y) (3 * S.sideRatio ^ 3) :=
      Nat.cast_smul_eq_nsmul (Unit → ℤ) 3 Y ▸ box.nearBox_right.coordLE.nsmul 3
    let C : ℝ := (1 + 3) * (3 * (1 + Fintype.card Unit * (j + 1 : ℕ)) + 1 / l)
    have uniformizer := sideRatio.eq_1 S ▸ Φ.isResidueStep_coordMod (lt_U_pow (S := S) hj)
    calc 𝒞.norm ^ 2 - ‖ζ‖ ^ 2 ≤ 6 * (κ * h + C * θ) :=
          (le_add_of_nonneg_left (sq_nonneg _)).trans <| step.dist_sq_add_le box full.isLocal hθ
            (by simpa using! add_le_add (mul_eq_zero_of_left lossless _).le carry) le_rfl uniformizer scaled sees free meets
      _ ≤ 6 * (κ * h) + 1 / S.V ^ 2 := by
          unfold C
          grw [mul_add, add_le_add_iff_left, ← le_l, θ_eq,
            show j + 1 ≤ n from hj, Fintype.card_unit,
            Nat.cast_one]
          exact S.scales.le_monomial
  have errors : 1 / S.V ^ 2 + (κ * S.Λ) ^ 2 ≤ 2 * (κ * (S.Λ / S.V : ℝ)) :=
    κ_eq ▸ S.scales.le_monomial
  have κ_pos : (0 : ℝ) < κ := κ_eq ▸ S.scales.pos_of_isMonomial
  have sum : κ * S.ht (𝒞.fibre s) ≤ κ * (3 * h + S.Λ / S.V) := by
    linarith only [cheap, long, errors]
  exact ⟨s, le_of_mul_le_mul_left sum κ_pos⟩

theorem exists_ht_digitPoint_succ_le {V} (small : CoordLE ω V (S.sideRatio ^ 3))
    (full : S.HasFullNorm (ϑ (j + 1)) (ι ∘ V)) :
    ∃ Y, CoordLE ω Y (S.sideRatio ^ 3) ∧ S.HasFullNorm (ϑ j) (ι ∘ Y) ∧
      S.ht (S.digitPoint (ϑ (j + 1)) (ι ∘ V)) ≤
        3 * S.ht (S.digitPoint (ϑ j) (ι ∘ Y)) + S.Λ / S.V := by
  have hV : IsLocal V := full.isLocal.of_factorsThrough fun o o' eq =>
    funext fun i => Int.cast_injective (congrFun eq i)
  have trivial : Uniform ((0 : _ →+ Unit) ∘ V) :=
    ⟨∅, _, ⟨_, id, (Equiv.punitProd _).symm.bijective⟩, rfl⟩
  have short : CoordLE ω V (3 * S.sideRatio ^ 3) := small.mono (by omega)
  have large := calc ((S.V : ℝ) ^ 7) ^ 4 * (2 * 3 + 1)
    _ ≤ S.J := S.scales.le_monomial
    _ ≤ S.sideRatio := S.J_le_sideRatio
  obtain ⟨T, Y, _, P, box : IsBoxPair ω S.sideRatio 3 (S.V ^ 7) (V + T) Y, -, -,
      fresh : Independent P V, known : (pair T Y).FactorsThrough P⟩ :=
    exists_isBoxPair (by simp) trivial hV .rfl short (one_le := S.scales.le_monomial) large
  have both : S.HasFullNorm (fun _ => window (j + 1) l (3 * l)) (concat (ι ∘ (V + T)) (ι ∘ Y)) :=
    hasFullNorm_boxPair hl hj box
  have right : S.HasFullNorm (ϑ j) (ι ∘ Y) :=
    (both.comp_of_injective Sum.inr_injective).of_le fun _ => onLowDigits_le_onLowDigits j.le_succ _
  let W (s : 𝓞 F) := charted s (concat (ι ∘ (V + T)) (ι ∘ Y))
  obtain ⟨s, cheap⟩ : ∃ s, S.ht (S.digitPoint 𝐚 (W s)) ≤
      3 * S.ht (S.digitPoint (ϑ j) (ι ∘ Y)) + S.Λ / S.V := exists_ht_charted_le hl hj box
  let Z := concat (ι ∘ T + s • ι ∘ Y) (ι ∘ Y)
  have whole : S.HasFullNorm 𝐚 (W s) := both.randomTaylorCoeffs sumElim_window_le s
  have noise : Independent (ι ∘ V) Z := (fresh.mono known .rfl).symm.mono (.comp_left .rfl _)
    (by simp +contextual [FactorsThrough, concat, Z])
  have split (o) : W s o = Z o + extend Embedding.inl (ι (V o)) 0 := by
    ext (_ | _) <;> simp [W, Z, extend_def, add_comm (ι (V o) _), add_right_comm _ (ι (V o) _)]
  refine ⟨Y, box.nearBox_right.coordLE, right, ?_⟩
  calc S.ht (S.digitPoint (ϑ (j + 1)) (ι ∘ V))
    _ ≤ S.ht (S.digitPoint 𝐚 (W s)) := by
        have fixed : DependsOnVar (0 : S.Cone) (ι ∘ V) := .zero _
        simpa [BusemannPairing.zero_right] using!
          full.lipschitzHeight_sub_le_of_eq_add (e := .inl) (a := 𝐚) (f := id) (v := 1) (G := 0)
            whole .rfl noise split fixed (by simp)
    _ ≤ 3 * S.ht (S.digitPoint (ϑ j) (ι ∘ Y)) + S.Λ / S.V := cheap

omit hj in
theorem ht_digitPoint_window_le_pow (hj : j ≤ n) {V : SampleSpace → Unit → ℤ}
    (small : CoordLE ω V (S.sideRatio ^ 3)) (full : S.HasFullNorm (ϑ j) (ι ∘ V)) :
    S.ht (S.digitPoint (ϑ j) (ι ∘ V)) ≤ 4 ^ j * (S.Λ / S.V) := by
  induction j generalizing V with
  | zero =>
    have zero : (ϑ 0) = 0 := by ext; simp [window_apply]
    rw [zero, S.digitPoint_zero]
    exact lipschitzHeight_zero.trans_le (by positivity)
  | succ j ih =>
    obtain ⟨Y, small_Y, full_Y, le⟩ := exists_ht_digitPoint_succ_le hl hj small full
    calc _ ≤ 3 * (4 ^ j * (S.Λ / S.V : ℝ)) + 4 ^ j * (S.Λ / S.V) := by
          grw [le, ih (by omega) small_Y full_Y, add_le_add_iff_left]
          exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
      _ = _ := by ring

end DigitHeight.HeightScales
