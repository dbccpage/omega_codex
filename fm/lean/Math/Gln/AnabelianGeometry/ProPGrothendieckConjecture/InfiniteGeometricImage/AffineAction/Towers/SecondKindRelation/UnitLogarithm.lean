import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RootMultiplicityStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.Cocycles.InducedCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Growth.NaturalOperators
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Steps.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.LeastTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.JordanBlocks.InnerCriterion

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Filter Topology Multiplicative ProPGrothendieck.SO.C ProPGrothendieck.IR
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open ProPGrothendieck.SO.U (PreservesSubgroupFamily PowerHasSingleRoot FrattiniTowerStep FrattiniTowerIntersection Kb)
open ProPGrothendieck.SO.F (HasGeneralizedWeight lm)
open Subgroup (zpowers)
open MulAut (conj)

variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p}
theorem j2_cl {F : ℤ_[p] → MulAut Y.Q} (cf : Continuous fun a : ℤ_[p] × Y.Q => F a.1 a.2) : IsClosed {z | F z ∈ In Y} := by
  have e : {z | F z ∈ In Y} = Prod.fst '' (⋂ y, {w : ℤ_[p] × Y.Q | F w.1 y = w.2 * y * w.2⁻¹}) := by
    ext z
    constructor
    · rintro ⟨d, hd⟩
      exact ⟨(z, d), Set.mem_iInter.2 fun y => (DFunLike.congr_fun hd y).symm, rfl⟩
    · rintro ⟨⟨z', d⟩, h, rfl⟩
      exact ⟨d, MulEquiv.ext fun y => (Set.mem_iInter.1 h y).symm⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ (isClosed_iInter fun y => isClosed_eq (cf.comp (continuous_fst.prodMk continuous_const)) ((continuous_snd.mul continuous_const).mul continuous_snd.inv))
theorem innerAutomorphisms_normal : (In Y).Normal := ⟨by rintro _ ⟨y, rfl⟩ g; exact ⟨g y, by ext; simp⟩⟩
variable {s : MulAut Y.Q} {τ : Multiplicative ℤ_[p] →* MulAut Y.Q} {q u₀ : ℤ_[p]ˣ} (tp : IsInfiniteTwistedPairMultiplier τ s q u₀)
include tp
omit tp in
theorem j2_nat (z : ℤ_[p]) (j : ℕ) : τ (ofAdd (z * j)) = τ (ofAdd z) ^ j := by rw [mul_comm, ← nsmul_eq_mul, ofAdd_nsmul, map_pow]
theorem j2_inj {z : ℤ_[p]} (h : τ (ofAdd z) ∈ In Y) : z = 0 := by
  by_contra z0
  have cl : IsClosed {w : ℤ_[p] | τ (ofAdd (z * w)) ∈ In Y} := j2_cl (F := fun w => τ (ofAdd (z * w))) (tp.1.comp ((continuous_ofAdd.comp (continuous_const.mul continuous_fst)).prodMk continuous_snd))
  have all : ∀ w : ℤ_[p], τ (ofAdd (z * w)) ∈ In Y := fun w => PadicInt.denseRange_natCast.induction_on w cl fun j => by
    change τ (ofAdd (z * j)) ∈ In Y
    rw [j2_nat]
    exact pow_mem h j
  obtain ⟨v, a, hv⟩ : ∃ (v : ℤ_[p]ˣ) (a : ℕ), z = v * (p : ℤ_[p]) ^ a := ⟨_, _, PadicInt.unitCoeff_spec z0⟩
  have k := all (v⁻¹ : ℤ_[p]ˣ)
  have e : z * (v⁻¹ : ℤ_[p]ˣ) = (1 : ℤ_[p]) * ((p ^ a : ℕ) : ℤ_[p]) := by
    rw [hv, mul_right_comm, Units.mul_inv, Nat.cast_pow]
  rw [e, j2_nat] at k
  exact tp.2.2.2.2 _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) k
theorem j2_q (hs : Continuous s) {u : MulAut Y.Q} {n : ℕ} (n0 : n ≠ 0) {g : Y.Q} (hu : u = τ (ofAdd 1) ^ n * conj g) {m : ℕ} {η : Y.Q} {Q : ℤ_[p]ˣ} {υ : Multiplicative ℤ_[p] →* MulAut Y.Q}
    (cυ : Continuous fun z : Multiplicative ℤ_[p] × Y.Q => υ z.1 z.2) (υ1 : υ (ofAdd 1) = u) (rel : s ^ m * u = conj η * υ (ofAdd Q.1) * s ^ m) : Q = q ^ m := by
  have := innerAutomorphisms_normal (Y := Y)
  let P := QuotientGroup.mk' (In Y)
  have Pc : ∀ d, P (conj d) = 1 := fun d => (QuotientGroup.eq_one_iff _).2 ⟨d, rfl⟩
  have Pu : P u = P (τ (ofAdd 1)) ^ n := by rw [hu, map_mul, Pc, mul_one, map_pow]
  have a : ∀ z : ℤ_[p], P (υ (ofAdd z)) = P (τ (ofAdd (n * z))) := fun z => by
    have cl : IsClosed {w : ℤ_[p] | τ (ofAdd (-(n * w))) * υ (ofAdd w) ∈ In Y} := j2_cl (F := fun w : ℤ_[p] => τ (ofAdd (-((n : ℤ_[p]) * w))) * υ (ofAdd w))
      (tp.1.comp ((show Continuous fun a : ℤ_[p] × Y.Q => ofAdd (-((n : ℤ_[p]) * a.1)) from continuous_ofAdd.comp (continuous_const.mul continuous_fst).neg).prodMk (cυ.comp ((continuous_ofAdd.comp continuous_fst).prodMk continuous_snd))))
    have k : τ (ofAdd (-(n * z))) * υ (ofAdd z) ∈ In Y := PadicInt.denseRange_natCast.induction_on z cl fun j => by
      change τ (ofAdd (-((n : ℤ_[p]) * j))) * υ (ofAdd (j : ℤ_[p])) ∈ In Y
      refine (QuotientGroup.eq_one_iff _).1 ?_
      change P _ = 1
      have e1 : τ (ofAdd ((n : ℤ_[p]) * j)) = (τ (ofAdd 1) ^ n) ^ j := by rw [j2_nat, ← one_mul (n : ℤ_[p]), j2_nat]
      have e2 : υ (ofAdd (j : ℤ_[p])) = u ^ j := by rw [← nsmul_one j, ofAdd_nsmul, map_pow, υ1]
      rw [map_mul, ofAdd_neg, map_inv, map_inv, e1, e2, map_pow, map_pow, map_pow, Pu, inv_mul_cancel]
    have k' : P (τ (ofAdd (-(n * z))) * υ (ofAdd z)) = 1 := (QuotientGroup.eq_one_iff _).2 k
    rwa [map_mul, ofAdd_neg, map_inv, map_inv, inv_mul_eq_one, eq_comm] at k'
  have b1 : ∀ z : ℤ_[p], P s * P (τ (ofAdd z)) * (P s)⁻¹ = P (τ (ofAdd (q * z))) := fun z => by
    have k : P (s * τ (ofAdd z) * s⁻¹ * (τ (ofAdd (q * z)))⁻¹) = 1 := (QuotientGroup.eq_one_iff _).2 (conj_line_mul_inv_scaled_mem_inner τ tp.1 hs tp.2.2.2.1 z)
    rwa [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one] at k
  have b2 : ∀ (m : ℕ) (z : ℤ_[p]), P (s ^ m) * P (τ (ofAdd z)) * (P (s ^ m))⁻¹ = P (τ (ofAdd ((q : ℤ_[p]) ^ m * z))) := fun m => by
    induction m with
    | zero => intro z; simp
    | succ m ih =>
      intro z
      rw [pow_succ', map_mul, mul_inv_rev, pow_succ', mul_assoc (q : ℤ_[p]), ← b1, ← ih]
      simp only [mul_assoc]
  have b := b2 m (n : ℤ_[p])
  have c := congrArg P rel
  have u' : P u = P (τ (ofAdd (n : ℤ_[p]))) := by rw [← υ1, a, mul_one]
  rw [map_mul, map_mul, map_mul, Pc, one_mul, a, u'] at c
  rw [c, mul_inv_cancel_right] at b
  have e : τ (ofAdd ((n : ℤ_[p]) * Q - (q : ℤ_[p]) ^ m * n)) ∈ In Y := by
    refine (QuotientGroup.eq_one_iff _).1 ?_
    change P _ = 1
    rw [sub_eq_add_neg, ofAdd_add, map_mul, map_mul, ofAdd_neg, map_inv, map_inv, b, mul_inv_cancel]
  have f := j2_inj tp e
  refine Units.ext ?_
  have n1 : (n : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 n0
  rw [Units.val_pow_eq_pow_val]
  exact mul_left_cancel₀ n1 (by linear_combination f)
omit tp in
theorem j2_lq {q : ℤ_[p]ˣ} (h : ‖(q : ℤ_[p]) - 1‖ < 1) : ∃ c : ℚ_[p], MarkedExtensions₂.B.laL p ((q : ℤ_[p]) : ℚ_[p]) c ∧ lm p (zC p q) = algebraMap _ _ c := by
  obtain ⟨y, e⟩ := (PadicInt.norm_lt_one_iff_dvd _).1 h
  have n1 : ‖((q : ℤ_[p]) : ℚ_[p]) - 1‖ ≤ (p : ℝ)⁻¹ := by
    have := congrArg (fun x : ℤ_[p] => ‖x‖) e
    simp only [norm_mul, PadicInt.norm_p] at this
    rw [show ((q : ℤ_[p]) : ℚ_[p]) - 1 = (((q : ℤ_[p]) - 1 : ℤ_[p]) : ℚ_[p]) by push_cast; rfl, ← PadicInt.norm_def, this]
    exact mul_le_of_le_one_right (MarkedExtensions₂.B.inv_prime_pos_and_le_half (p := p)).1.le y.norm_le_one
  obtain ⟨c, a⟩ := VirtuallySolubleAction.exists_log_of_tendsto_pow_one (p := p) (u := ((q : ℤ_[p]) : ℚ_[p])) (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => by simpa using MarkedExtensions₂.B.norm_pow_prime_pow_sub_le₃ n1 (v := 1) (by simp [(MarkedExtensions₂.B.inv_prime_pos_and_le_half (p := p)).1.le]) le_rfl n)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (MarkedExtensions₂.B.inv_prime_pos_and_le_half (p := p)).1.le (by linarith [(MarkedExtensions₂.B.inv_prime_pos_and_le_half (p := p)).2.1] : (p : ℝ)⁻¹ < 1)).mul_const ‖((q : ℤ_[p]) : ℚ_[p]) - 1‖)))
  exact ⟨c, a, Tendsto.limUnder_eq ((((continuous_algebraMap ℚ_[p] ℂ_[p]).tendsto _).comp a).congr fun k => by simp; exact .inl rfl)⟩
end ProPGrothendieck.SO.A.B
