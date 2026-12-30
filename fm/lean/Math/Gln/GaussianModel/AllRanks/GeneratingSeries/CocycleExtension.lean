import Gln.GaussianModel.AllRanks.GeneratingSeries.Twist.Main
import Gln.GaussianModel.AllRanks.GeneratingSeries.GeneralLinearGenerators
import Gln.GaussianModel.AllRanks.Column.Blocks

noncomputable section

namespace Grand.Series
open Limit Tube Label Finset 𝔸 Filter Column
open RamanujanBound.Cusp (GA global compArch)
open RamanujanBound.Cusp.Volume (corner)
open Grand.Cusp (detNorm)
open Test (slide turn)
open Zeta (theta)
open _root_.Grand.Zero (pullTest level_pullTest value chartTest)

variable {n k M M' : ℕ} [HasField n] {P X Y : Type} [Setting n P] [TopologicalSpace X] [TopologicalSpace Y] {ℓ : Fin 2 → ℕ}

structure Auto (𝓕 : GA k (Fld n) → X) : Prop where
  continuous : Continuous 𝓕
  eq : ∀ δ γ, 𝓕 (global δ * γ) = 𝓕 γ

theorem Auto.map {𝓕 : GA k (Fld n) → X} (h : Auto 𝓕) {f : X → Y} (c : Continuous f) : Auto fun γ => f (𝓕 γ) := ⟨c.comp h.1, fun _ _ => by rw [h.2]⟩
theorem Auto.mul {𝓕 : GA k (Fld n) → Class P} (h : Auto 𝓕) (c : Class P) : Auto fun γ => c * 𝓕 γ := h.map (continuous_const_mul c)
theorem Auto.add {𝓕 𝓖 : GA k (Fld n) → Class P} (h : Auto 𝓕) (h' : Auto 𝓖) : Auto fun γ => 𝓕 γ + 𝓖 γ := ⟨h.1.add h'.1, fun _ _ => by rw [h.2, h'.2]⟩

theorem Auto.sub_smul {𝓕 𝓖 : GA k (Fld n) → Class P} {c : GA k (Fld n) → ℂ} (h : Auto 𝓕) (a : Auto c) (h' : Auto 𝓖) : Auto fun γ => 𝓕 γ - c γ • 𝓖 γ :=
  ⟨h.1.sub (a.1.smul h'.1), fun _ _ => by rw [h.2, a.2, h'.2]⟩

theorem auto_log : Auto fun γ : GA k (Fld n) => (Real.log (detNorm γ) : ℂ) :=
  ⟨Complex.continuous_ofReal.comp (Grand.Cusp.continuous_detNorm.log Grand.Cusp.detNorm_ne_zero), by simp⟩

theorem auto_logDet : Auto (logDet (n := n) (k := k)) := auto_log.map (continuous_id.div_const _)

theorem Auto.ext [T2Space X] {𝓕 𝓖 : GA k (Fld n) → X} (h : Auto 𝓕) (h' : Auto 𝓖) (e : ∀ γ, compArch γ = 1 → 𝓕 γ = 𝓖 γ) (γ) : 𝓕 γ = 𝓖 γ :=
  ext_of_finite h.1 h'.1 h.2 h'.2 e γ

structure Base (M : ℕ) (ℓ : Fin 2 → ℕ) (Ψ : Test (Fin n × Fin k) ℂ) : Prop extends Admissible ℓ Ψ where
  dvd : ∀ i, ℓ i ∣ M
  field : fieldLevel n ∣ M
  level : Ψ.level ∣ M

theorem Base.infPart {Ψ : Test (Fin n × Fin k) ℂ} (b : Base M ℓ Ψ) (δ) : Base M ℓ (turn (infPart δ) Ψ) :=
  ⟨b.1.turn _, b.dvd, b.field, (hasDen_infPart δ).level_one b.level⟩

theorem eventually_base {Ψ : Test (Fin n × Fin k) ℂ} (a : Admissible ℓ Ψ) : ∀ᶠ M in divisible, Base M ℓ Ψ := by
  filter_upwards [eventually_all.2 fun i => divisible_dvd (a.prime i).ne_zero, divisible_dvd (fieldLevel_ne_zero n), divisible_dvd Ψ.level_pos.ne']
    with M x y z using ⟨a, x, y, z⟩

theorem logDet_integral {u : GA k (Fld n)} (h : HasDen 1 u) (r : compArch u = 1) : logDet u = 0 := by
  have := absDet_joinGL (realGL (adelicColumnGL n u)) (hasDen_one.1 h)
  rw [joinGL_parts, realGL_adelicColumnGL_eq_one r, absDet_adelicColumnGL, Units.val_one, Matrix.det_one, abs_one, inv_eq_one,
    pow_eq_one_iff_of_nonneg (Grand.Cusp.detNorm_pos u).le (NeZero.ne _)] at this
  simp [logDet, this]

theorem hasDen_int (γ : GL (Fin k) ℤ) : HasDen 1 (global (.map (Int.castRingHom (Fld n)) γ)) := by
  have key (m : ℤ) (i l) : (adeleMulMatrix n (algebraMap (Fld n) _ m) i l).2 ∈ multiples ((1 : ℕ) : ℚ)⁻¹ := by
    rw [map_intCast, map_intCast, ← Matrix.diagonal_intCast, Matrix.diagonal_apply]
    split_ifs
    exacts [by simpa using algebraMap_mem_multiples.2 ⟨m, one_mul (m : ℚ)⟩, zero_mem _]
  exact ⟨one_ne_zero, fun a c => key (γ.1 a c), fun a c => key (γ⁻¹.1 a c)⟩

theorem exists_finPart_corner (i : Fin k) (a : GaussianFoundations.Ideles.Idele (Fld n)) : ∃ b, GaussianFoundations.Ideles.arch b.1 = 1 ∧ finPart (corner i a) = corner i b := by
  have r := arch_det (compArch_finPart (corner i a))
  refine ⟨_, r, RamanujanBound.Cusp.GA.ext ((compArch_finPart _).trans (compArch_corner i r).symm) fun v => ?_⟩
  have e (g : GA k (Fld n)) : RamanujanBound.Cusp.comp v (corner i g.det) = corner i (RamanujanBound.Cusp.comp v g).det :=
    (RamanujanBound.Cusp.Volume.map_corner ..).trans (congrArg _ (Matrix.GeneralLinearGroup.map_det ..).symm)
  rw [e, comp_finPart, ← e, RamanujanBound.Cusp.Volume.det_corner]

theorem turn_parts {γ : GA k (Fld n)} (r : compArch γ = 1) (δ) (Ψ : Test (Fin n × Fin k) ℂ) : turn (finPart δ * γ) (turn (infPart δ) Ψ) = turn δ (turn γ Ψ) := by
  rw [Test.turn_turn, Test.turn_turn, mul_assoc, ← (commute_infPart r _).eq, ← mul_assoc, finPart_mul_infPart]

variable [NeZero n] [NeZero M] [NeZero M'] {Ψ : Test (Fin n × Fin (k + 1)) ℂ} {γ : GA (k + 1) (Fld n)} {δ : GL (Fin (k + 1)) (Fld n)}

namespace Kind

variable (K : Kind P k) (U : Chart n (.sym M))

def cocycle (δ : GL (Fin (k + 1)) (Fld n)) (Ψ : Test (Fin n × Fin (k + 1)) ℂ) : Class P :=
  K.V U Ψ - K.V U (turn (global δ) Ψ) + logDet (finPart (global δ)) • K.Z U Ψ

theorem mul_cocycle {c} (h : c ∈ avoid (timeOf P U)) (l : Ψ.level ∣ M) (l' : (turn (global δ) Ψ).level ∣ M) : c * K.cocycle U δ Ψ = 0 := by
  simp [cocycle, mul_sub, mul_add, K.mul_V h l, K.mul_V h l', K.mul_Z h]

theorem label_global (d : fieldLevel n ∣ M) (r : compArch γ = 1) (δ) :
    labAt U (turn (infPart (global δ)) Ψ) (finPart (global δ) * γ) * K.D U = labAt U Ψ γ * K.D U :=
  mul_congr_patch (K.supports U) fun _ m => labAt_global d m Ψ δ r

theorem Z_turn (b : Base M ℓ Ψ) (l : (turn (global δ) Ψ).level ∣ M) : K.Z U (turn (global δ) Ψ) = K.Z U Ψ := by
  have e := turn_parts (map_one _) (global δ) Ψ
  rw [Test.turn_one] at e
  have := K.sum_Z_turn U (γ := finPart (global δ) * 1) b.field (b.infPart (global δ)).level (by simp) dvd_rfl (e ▸ l)
  rwa [e, K.sum_Z U dvd_rfl l, logPart, K.label_global U b.field (map_one _), labAt_one] at this

theorem extend_global (b : Base M ℓ Ψ) (r : compArch γ = 1) (dv : M ∣ M') (l : (turn γ Ψ).level ∣ M') (l' : (turn (global δ) (turn γ Ψ)).level ∣ M') :
    K.extend U Ψ γ = K.extend U (turn (infPart (global δ)) Ψ) (finPart (global δ) * γ) + ∑ U' ∈ U.sheets (.sym M'), K.cocycle U' δ (turn γ Ψ) := by
  simp only [cocycle, sum_add_distrib, sum_sub_distrib, ← smul_sum, K.sum_Z_turn U b.field b.level r dv l, extend, turn_parts r, K.arch_eq U dv l,
    K.arch_eq U dv l', logPart, K.label_global U b.field r, logDet_mul, add_smul]
  abel

theorem cocycle_eq (b : Base M ℓ Ψ) (l : (turn (global δ) Ψ).level ∣ M) :
    K.cocycle U δ Ψ = K.T U 0 Ψ - K.extend U (turn (infPart (global δ)) Ψ) (finPart (global δ)) := by
  have := K.extend_global U (δ := δ) b (map_one _) dvd_rfl (by simpa using b.level) (by simpa)
  simp only [K.extend_one U b.level, mul_one, Test.turn_one, cocycle, sum_add_distrib, sum_sub_distrib, ← smul_sum, K.sum_V U dvd_rfl l,
    K.sum_V U dvd_rfl b.level, K.sum_Z U dvd_rfl b.level] at this
  exact eq_sub_of_add_eq' this.symm

theorem cocycle_int (γ : GL (Fin (k + 1)) ℤ) (l : Ψ.level ∣ M) :
    K.cocycle U (.map (Int.castRingHom _) γ) Ψ = K.T U 0 Ψ - K.T U 0 (turn (global (.map (Int.castRingHom (Fld n)) γ)) Ψ) := by
  rw [cocycle, logDet_integral (hasDen_int γ).finPart (compArch_finPart _), show Matrix.GeneralLinearGroup.map (Int.castRingHom (Fld n)) γ =
    .map (algebraMap ℚ _) (.map (Int.castRingHom ℚ) γ) by ext; simp, Test.turn_rat]
  simp [V, label_of_mem_integralGL l (integral_int γ)]

end Kind

variable (P) in
theorem Base.twist (b : Base M ℓ Ψ) (h : 3 ≤ (Window.sym M).size) {a : GaussianFoundations.Ideles.Idele (Fld n)} (r : GaussianFoundations.Ideles.arch a.1 = 1) :
    Obeys (P := P) h fun K U => K.extend U Ψ (corner (.last k) a) := obeys_twist P h b.field b.1 b.dvd b.level r

variable (k P) in
def good : Subgroup (GL (Fin (k + 1)) (Fld n)) where
  carrier := {δ | ∀ {ℓ Ψ}, Admissible ℓ Ψ → ∀ᶠ M in divisible, ∀ [NeZero M] h, Obeys (P := P) (M := M) h fun K U => K.cocycle U δ Ψ}
  one_mem' _ := .of_forall fun _ _ _ => Obeys.zero.congr (by simp [Kind.cocycle])
  mul_mem' {δ δ'} u v _ Ψ a := by
    filter_upwards [u (a.turn (global δ')), v a, eventually_base a, eventually_base (a.turn (global δ'))] with M x y b b' _ h
    refine ((x h).add (y h)).congr fun K U => ?_
    simp only [Kind.cocycle, K.Z_turn U b b'.level, Test.turn_turn, map_mul, logDet_mul, add_smul]; abel
  inv_mem' {δ} u _ Ψ a := by
    filter_upwards [u (a.turn (global δ⁻¹)), eventually_base a, eventually_base (a.turn (global δ⁻¹))] with M x b b' _ h
    refine (x h).neg.congr fun K U => ?_
    rw [Kind.cocycle, Kind.cocycle, K.Z_turn U b b'.level]
    simp only [Test.turn_turn, map_inv, mul_inv_cancel, Test.turn_one, logDet_inv, neg_smul]; abel

variable (P) in
theorem mem_good (δ) : δ ∈ good k P := by
  refine no_implicit_lambda% mem_of_generators (good k P) (.last k) (fun γ _ Ψ a => ?_) (fun u _ Ψ a => ?_) δ
  · filter_upwards [eventually_base a, eventually_base (a.turn (global (.map (Int.castRingHom _) γ)))] with M b b' _ h
    exact ((obeys_T h a b.level).sub (obeys_T h b'.1 b'.level)).congr fun K U => K.cocycle_int U γ b.level
  · filter_upwards [eventually_base a, eventually_base (a.turn (global (coordinateScalingGL (.last k) u)))] with M b b' _ h
    obtain ⟨c, r, e⟩ := exists_finPart_corner (.last k) (GaussianFoundations.Ideles.diag u)
    have i := b.infPart (global (coordinateScalingGL (.last k) u))
    exact ((obeys_T h a b.level).sub (i.twist P h r)).congr fun K U => by rw [K.cocycle_eq U b b'.level, ← e, ← global_corner]; rfl

variable (P) in
theorem Base.obeys (b : Base M ℓ Ψ) (h : 3 ≤ (Window.sym M).size) (r : compArch γ = 1) : Obeys (P := P) h fun K U => K.extend U Ψ γ := by
  obtain ⟨δ, u, e, f, i, fix⟩ := exists_decompose (.last k) (mul_ne_zero (fieldLevel_ne_zero n) (NeZero.ne M)) r
  obtain ⟨M', o, x, y, dv, ne⟩ := ((mem_good P δ⁻¹ (b.1.turn γ)).and <| (eventually_base (b.1.turn γ)).and <| (eventually_base ((b.1.turn γ).turn (global δ⁻¹))).and <|
    (divisible_dvd (NeZero.ne M)).and divisible_ne_zero).exists
  have := NeZero.mk ne
  have c := b.infPart (global δ⁻¹)
  refine ((c.twist P h (arch_det r)).add
    ((o _).descend (h := h) dv fun K U _ m => K.mul_cocycle U m x.level y.level)).congr fun K U => ?_
  have q : finPart (global δ⁻¹) * γ = corner (.last k) γ.det * u := by rw [map_inv, map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← e]
  have l (Φ : Test (Fin n × Fin (k + 1)) ℂ) (g) : labAt (P := P) U Φ (g * u) = labAt U Φ g := by
    rw [labAt, ← theta_turn, fix (chartTest U Φ) (Zero.level_straight U ((Zero.level_mapSlices _ _).trans (level_pullTest U.datum Φ))), labAt]
  rw [K.extend_global U b r dv x.level y.level, q, Kind.extend, ← Test.turn_turn, fix _ (c.level.mul_left _), Kind.logPart, l, logDet_mul, logDet_integral i f, add_zero]
  rfl

namespace Kind

variable (K : Kind P k) (U : Chart n (.sym M)) (Ψ) in
structure IsMain (𝓕 : GA (k + 1) (Fld n) → Class P) : Prop where
  auto : Auto 𝓕
  eq : ∀ {γ M'} [NeZero M'], compArch γ = 1 → M ∣ M' → (spin U γ (pullTest U.datum Ψ)).level ∣ M' → 𝓕 γ = K.W M' U (spin U γ (pullTest U.datum Ψ))

variable {K : Kind P k} {U : Chart n (.sym M)} {𝓕 : GA (k + 1) (Fld n) → Class P}

theorem IsMain.finite (h : K.IsMain Ψ U 𝓕) (b : Base M ℓ Ψ) (r : compArch γ = 1) : 𝓕 γ = cls (labAt U Ψ γ * K.D U) * K.X U + K.arch U (turn γ Ψ) :=
  (h.eq r (dvd_mul_right _ _) (dvd_mul_left _ _)).trans (K.W_spin U b.field b.level r (dvd_mul_right _ _) (dvd_mul_left _ _))

theorem IsMain.sub_log (h : K.IsMain Ψ U 𝓕) (b : Base M ℓ Ψ) (r : compArch γ = 1) : 𝓕 γ - logDet γ • K.logPart U Ψ γ = K.extend U Ψ γ := by
  rw [h.finite b r, extend]

end Kind

end Grand.Series
