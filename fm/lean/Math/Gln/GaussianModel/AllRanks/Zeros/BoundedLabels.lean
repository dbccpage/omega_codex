import Gln.GaussianModel.AllRanks.Zeros.ExactCuts
import Gln.GaussianModel.AllRanks.LabelsAndSlopes.LatticesOverField
import Gln.GaussianModel.AllRanks.Zeta.Defs

noncomputable section
namespace Grand.Jet
open scoped ComplexConjugate
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {r : ℕ}

theorem mulConj_le (f g : Jet r V) (j) (l : j ≤ r) (x) : ‖iteratedFDeriv ℝ j (fun x => f x * (Complex.conjLIE ∘ g) x) x‖ ≤ 2 ^ r * ‖f‖ * ‖g‖ := by
  grw [norm_iteratedFDeriv_mul_le f.contDiff (Complex.conjLIE.contDiff.comp g.contDiff) x (mod_cast l)]
  calc _ ≤ ∑ i ∈ Finset.range (j + 1), j.choose i * ‖f‖ * ‖g‖ := Finset.sum_le_sum fun i m => by
        have := Finset.mem_range.1 m
        grw [Complex.conjLIE.norm_iteratedFDeriv_comp_left, f.le_norm (by omega), g.le_norm (by omega)]
    _ ≤ _ := by simp only [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; gcongr; norm_num

def mulConj (f g : Jet r V) : Jet r V := mk _ (f.contDiff.mul (Complex.conjLIE.contDiff.comp g.contDiff)) (mulConj_le f g)

@[simp] theorem mulConj_apply (f g : Jet r V) (x) : mulConj f g x = f x * conj (g x) := rfl

end Grand.Jet

namespace Grand.Zero
open Matrix Filter Topology 𝔸 Zeta Tube Limit
open scoped ComplexConjugate SchwartzMap ContDiff
variable {n k r M o : ℕ} {s : ℂ} {ℓ : Fin 2 → ℕ} {ι : Type}

def sharp (g : Mat n) : Coord n := .mk (of g) 0 0

theorem proper_sharp {g : Mat n} (h : covol g ≠ 0) : (sharp g).Proper := Label.proper_mk (abs_ne_zero.1 h)

theorem _root_.Grand.Chart.Shows.absDet_eq_covol {N} {U : Chart n N} {G g} (h : U.Shows G g) : absDet G = covol (of.symm g) := by
  obtain ⟨δ, l, rfl, e, -⟩ := h
  exact .trans (by rw [joinGL_parts]; simp) (absDet_joinGL (realGL (G * ratGL δ)) (k := finiteGL (G * ratGL δ)) ⟨l, e.symm⟩)

variable [NeZero n]

omit [NeZero n] in
theorem isNear_sharp {b : Box n} {g : Mat n} (m : sharp g ∈ b) : IsNear k (anchor b) (of g) := (HasSharp.isNear (k := k) ⟨_, m, rfl, rfl⟩ m :)

theorem anchor_le (b : Box n) : (∀ t, (anchor b *ᵥ t) ⬝ᵥ (anchor b *ᵥ t) ≤ 2 * b.height * (t ⬝ᵥ t)) ∧
    ∀ t, ((anchor b)⁻¹ *ᵥ t) ⬝ᵥ ((anchor b)⁻¹ *ᵥ t) ≤ 2 * b.height * (t ⬝ᵥ t) := by
  by_cases h : HasSharp b
  · obtain ⟨y, m, q, q', e⟩ := h.spec
    exact e ▸ (sharp_bounds (Box.heightLE m).1 q q').2
  · simp [anchor, h, b.height_pos, dot_nonneg]

theorem abs_anchor_le (b : Box n) (i j) : |anchor b i j| ≤ 2 * b.height := abs_le_of_gram (Box.heightLE b.center_mem).one_le (anchor_le b).1 i j

theorem mulRight_anchor_le (b : Box n) : ‖mulRight (anchor b)⁻¹‖ ≤ n * (2 * b.height) :=
  norm_mulRight_le (Box.heightLE b.center_mem).pos.le (abs_le_of_gram (Box.heightLE b.center_mem).one_le (anchor_le b).2)

theorem bounded_near (Φ : 𝓢(Euc (Fin n × Fin k), ℂ)) (K) : Bounded Box.height fun b => Schwartz.size K (near r (anchor b) Φ) := by
  have R : Bounded Box.height fun b : Box n => n * (2 * b.height) := (Bounded.const _).mul ((Bounded.const _).mul .self)
  refine ((R.pow r).mul (((R.mul R).pow K).mul (.const (Schwartz.size K (nearOne r Φ))))).of_nonneg (fun _ => Schwartz.size_nonneg ..) fun b => ?_
  have h := Box.heightLE b.center_mem
  have l : 2 * b.height ≤ n * (2 * b.height) := le_mul_of_one_le_left h.pos.le (Nat.one_le_cast.2 NeZero.one_le)
  have o := h.one_le.trans l
  have a {g : Matrix (Fin n) (Fin n) ℝ} (u : ∀ t, (g *ᵥ t) ⬝ᵥ (g *ᵥ t) ≤ 2 * b.height * (t ⬝ᵥ t)) : ‖act k g‖ ≤ n * (2 * b.height) :=
    norm_act_le (by linarith) fun t => (u t).trans (mul_le_mul_of_nonneg_right (l.trans (le_self_pow₀ o two_ne_zero)) (dot_nonneg t))
  exact size_near_le Φ o (a (anchor_le b).1) (a (anchor_le b).2) (mulRight_anchor_le b) K

theorem exists_power_one (c : ℝ) : ∃ J : Jet 2 (Mat n), ∀ h, ‖act n (of h) - 1‖ ≤ 1 / 2 → J h = (covol h ^ c : ℝ) := by
  let A := LinearMap.toContinuousLinearMap ((act (n := n) n).toLinearMap ∘ₗ (ofLinearEquiv ℝ).toLinearMap)
  let β := Jet.bump (Euc (Fin n × Fin n))
  have s : ContDiff ℝ ∞ fun h => β (A h) * covol h ^ c := contDiff_iff_contDiffAt.2 fun h => by
    rcases lt_or_ge (dist (A h) 1) 1 with l | l
    · have z : (of h).det ≠ 0 := ((isUnit_pow_iff (NeZero.ne n)).1 (det_act (k := n) (of h) ▸ isUnit_det_of_near l)).ne_zero
      have : ContDiff ℝ ∞ fun h : Mat n => (of h).det := by simp only [det_apply', of_apply]; fun_prop
      exact (β.contDiff.comp A.contDiff).contDiffAt.mul ((this.contDiffAt.abs z).rpow_const_of_ne (abs_ne_zero.2 z))
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [((A.continuous.dist continuous_const).tendsto h).eventually_const_le (lt_of_lt_of_le (a := 2 / 3) (by norm_num) l)] with g l
      rw [β.zero_of_le_dist l, zero_mul]
  let f := (((β.hasCompactSupport.comp_isClosedEmbedding (A.toLinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.2 ((act (n := n) n).toRingHom.injective.comp of.injective)))).mul_right).toSchwartzMap s).postcompCLM Complex.ofRealCLM
  exact ⟨.mk f (f.smooth 2) (Schwartz.decays f 2).bound.le, fun h l =>
    congrArg Complex.ofReal ((congrArg (· * _) (β.one_of_mem_closedBall (x := A h) (mem_closedBall_iff_norm.2 l))).trans (one_mul _))⟩

theorem exists_power (n) [NeZero n] (c : ℝ) : ∃ J : Box n → Jet 2 (Mat n), Bounded Box.height J ∧ ∀ b g, sharp g ∈ b → J b g = (covol g ^ c : ℝ) := by
  obtain ⟨J, j⟩ := exists_power_one (n := n) c
  have R : Bounded Box.height fun b : Box n => 2 * b.height := (Bounded.const _).mul .self
  have D {g : Box n → Matrix (Fin n) (Fin n) ℝ} (l : ∀ b t, (g b *ᵥ t) ⬝ᵥ (g b *ᵥ t) ≤ 2 * b.height * (t ⬝ᵥ t)) : Bounded Box.height fun b => |(g b).det| :=
    ((Bounded.const (n.factorial : ℝ)).mul (R.pow n)).of_le fun b => by
      simpa using Matrix.det_le (abv := AbsoluteValue.abs) (abs_le_of_gram (Box.heightLE b.center_mem).one_le (l b))
  refine ⟨fun b => |(anchor b).det| ^ c • Jet.comp (mulRight (anchor b)⁻¹) J, .smul ?_ ?_, fun b g m => ?_⟩
  · rcases le_total 0 c with p | p
    · exact (D (anchor_le · |>.1)).rpow p
    · exact ((D (anchor_le · |>.2)).rpow (neg_nonneg.2 p)).congr (by simp [Real.inv_rpow, Real.rpow_neg])
  · exact ((((Bounded.const 1).max ((Bounded.const (n : ℝ)).mul R)).pow 2).mul (.const ‖J‖)).of_le fun b => by
      grw [ContinuousLinearMap.le_opNorm, Jet.norm_comp_le, mulRight_anchor_le]
  · have h := HasSharp.isNear (k := n) ⟨_, m, rfl, rfl⟩ m
    rw [Jet.coe_real_smul, Pi.smul_apply, Jet.comp_apply, j (mulRight (anchor b)⁻¹ g) h.2, Complex.real_smul, ← Complex.ofReal_mul, ← Real.mul_rpow (abs_nonneg _) (covol_nonneg _)]
    congr 2
    exact (mul_comm ..).trans ((abs_mul ..).symm.trans (congrArg abs ((det_mul ..).symm.trans (congrArg det (nonsing_inv_mul_cancel_right _ _ h.1.isUnit)))))

omit [NeZero n]
variable [HasField n] [NeZero M] (d : Zeta.Datum n s o M ℓ)

def farLabel (U : Chart n (.sym M)) : Jet 2 (Mat n) := (-(fdeg n : ℂ)⁻¹) • d.lead (theta (chartTest U d.test).mat)

theorem bounded_farLabel : Bounded Chart.height (farLabel d) := by
  have := HasField.neZero n
  obtain ⟨R, r, dist⟩ := distorts_frame n (frank n) (.sym M)
  obtain ⟨K, C, p, l⟩ := d.exists_lead_le (Jet 2 (Mat n))
  have := Fintype.ofFinite (Tube.Datum n (.sym M))
  obtain ⟨A, b, a⟩ : ∃ A : Box n → ℝ, Bounded Box.height A ∧ ∀ b (c : Tube.Datum n (.sym M)) t, Schwartz.size K (near 2 (anchor b) (cellSum c d.test t)) ≤ A b :=
    ⟨_, Bounded.sum (s := .univ) fun (a : Tube.Datum n (.sym M) × _) _ => bounded_near (r := 2) (cellSum a.1 d.test a.2) K, fun b c t =>
      (Finset.single_le_sum (f := fun a : Tube.Datum n (.sym M) × _ => Schwartz.size K (near 2 (anchor b) (cellSum a.1 d.test a.2)))
        (fun _ _ => Schwartz.size_nonneg ..) (Finset.mem_univ (c, t)) :)⟩
  refine (Bounded.const _).smul (Bounded.of_le (b := fun U => C * (fieldLevel n * R U) ^ K * (M ^ K * A U.box))
    (((Bounded.const _).mul (((Bounded.const _).mul r).pow K)).mul ((Bounded.const _).mul (b.comp Chart.box))) fun U => ?_)
  have := (dist U).pos
  grw [l, chartTest, (dist U).gauge_le (straight_apply U _), labelTest, ← mul_assoc]
  refine mul_le_mul_of_nonneg_left (Test.gauge_le ((level_mapSlices _ _).trans (level_pullTest _ _)) (NeZero.ne M) (Test.seminorm_le_iff.2 fun y => ?_)) (by positivity)
  rw [slice_mapSlices, nearMap_apply]
  obtain e | ⟨t, e⟩ := slice_pullTest_cases U.datum d.test y <;> rw [e]
  · rw [near_zero, Schwartz.size_zero]; exact (a U.box U.datum 0).trans' (Schwartz.size_nonneg _ _)
  · exact a ..

variable {U : Chart n (.sym M)} {c : Chain n} {G : GL (Fin n) 𝔸} (v : fieldLevel n ∣ M) (f : c.IsFixed) (h : U.IsSharp c) (m : G ∈ linearGL n) (sh : U.Shows G (U.g c))
include v f h m sh

theorem theta_chartTest {Ψ : Test (Fin n × Fin k) ℂ} (l : Ψ.level ∣ M) (γ) :
    theta (chartTest U Ψ).mat γ (of.symm (U.g c)) = theta (fun X : Matrix (Fin n) (Fin k) 𝔸 => Ψ.mat (G.1 * X)) γ := by
  obtain ⟨δ, u, re, fi, e⟩ := sh
  have lin : realGL (ratGL (δ * U.frame)) ∈ linearIn n ℝ := by
    rw [← mul_mem_cancel_left (mem_linearGL_parts.1 m).1, ← map_mul, map_mul ratGL, ← mul_assoc, map_mul, mem_linearIn, Units.val_mul, re]
    exact Chart.commute_g v f h.1
  rw [← theta_ratGL_mul (fun X : Matrix (Fin n) (Fin k) 𝔸 => Ψ.mat (G.1 * X)) (δ := δ * U.frame) <| mem_linearIn.2 fun a => Matrix.map_injective (algebraMap ℚ ℝ).injective <|
    by simp only [Matrix.map_mul, map_multIn]; exact mem_linearIn.1 lin a]
  refine (congrFun (theta_map (Jet.eval (of.symm (U.g c))) (chartTest U Ψ)) γ).symm.trans (congrArg (theta · γ) (funext fun X => ?_))
  rw [Jet.eval_apply, chartTest, mat_straight, map_mul, Units.val_mul, Matrix.mul_assoc, ← Matrix.mul_assoc G.1,
    show G.1 * (ratGL δ).1 = adelic (of.symm (U.g c)) u from Matrix.ext fun i j => Prod.ext (congrFun₂ re i j) congr(($fi).1 i j)]
  generalize (ratGL U.frame).1 * X = Y
  rw [Test.mat, labelTest, mapSlices_apply, nearMap_apply, near_apply _ (isNear_sharp (g := of.symm (U.g c)) h.point_mem), e, pullTest_clean l, slice_slide]
  refine congrArg Ψ (funext fun p => ?_)
  rw [adelic_mul_apply]
  exact Prod.ext (act_apply (U.g c) (real fun p => Y p.1 p.2) p) rfl

theorem lead_chartTest : d.lead (theta (chartTest U d.test).mat) (of.symm (U.g c)) = d.label d.test G :=
  (Root.lead_map (d.vanishes_theta _).entire (Jet.eval _)).symm.trans (congrArg d.lead (funext (theta_chartTest v f h m sh d.level)))

theorem farLabel_apply : farLabel d U (of.symm (U.g c)) = -(fdeg n : ℂ)⁻¹ * d.label d.test G := by
  rw [farLabel, Jet.coe_smul, Pi.smul_apply, lead_chartTest d v f h m sh, smul_eq_mul]

end Grand.Zero
