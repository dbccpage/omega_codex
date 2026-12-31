import Gln.ArtinConjecture.GaloisFields.LFunctions.NonsplitZetaConvergence.IntegrandBound
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a5y_conv
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL

variable {x : LocalCorrespondence.LF} {r : ℕ}
local instance instBorelSpaceK_artinConjecture_2 : BorelSpace x.K := ⟨rfl⟩

theorem weight_le (a : Fin r → ℤ) :
    ‖∏ i, (x.q : ℂ) ^ (((r : ℤ) - 1 - 2 * i.val) * a i)‖ ≤ ((x.q : ℝ) ^ r) ^ AbsExponentSum a := by
  rw [norm_prod, AbsExponentSum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
  rw [norm_zpow, Complex.norm_natCast, ← pow_mul, ← zpow_natCast]
  refine zpow_le_zpow_right₀ (q1 x).le ?_
  have h1 := i.isLt
  have h2 : |(r : ℤ) - 1 - 2 * i.val| ≤ r := abs_le.2 ⟨by omega, by omega⟩
  calc _ ≤ |((r : ℤ) - 1 - 2 * i.val) * a i| := le_abs_self _
    _ = |(r : ℤ) - 1 - 2 * i.val| * |a i| := abs_mul _ _
    _ ≤ (r : ℤ) * |a i| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    _ = _ := by rw [Nat.cast_mul, Int.natCast_natAbs]

theorem intNAbs_of_summable_bound (D : LocalCorrespondence.Ms x) (f : x.G r → ℂ) (M : (Fin r → ℤ) → ℝ) (hM : Summable M)
    (h : ∀ a (k : RamanujanSelberg.KO x.v r), ((x.q : ℝ) ^ r) ^ AbsExponentSum a * ‖f (ArtinGaloisProofs.a5x_one.tA D a * k.1)‖ ≤ M a) :
    IntNAbs D f := by
  have : CompactSpace (RamanujanSelberg.KO x.v r) := ArtinGaloisProofs.a5x_one.compactSpace_maximalCompact₂ x r
  have := D.haarK r
  refine Summable.of_nonneg_of_le (fun a => mul_nonneg (norm_nonneg _) (integral_nonneg fun k => norm_nonneg _))
    (fun a => ?_) (hM.mul_left ((D.dk r).real Set.univ))
  simp only [ArtinGaloisProofs.a5x_one.ev_t]
  refine (mul_le_mul_of_nonneg_right (weight_le a) (integral_nonneg fun k => norm_nonneg _)).trans ?_
  rw [← integral_const_mul]
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun k => mul_nonneg (by positivity) (norm_nonneg _))
    (integrable_const (M a)) (Filter.Eventually.of_forall fun k => h a k)).trans (le_of_eq ?_)
  rw [integral_const, smul_eq_mul]

theorem intNAbs_of_support_bound (D : LocalCorrespondence.Ms x) (f : x.G r → ℂ) {B η σ C0 : ℝ} (hB : 1 ≤ B) (h0 : 0 < η)
    (hser : ∀ σ : ℝ, C0 < σ → ∀ (n D : ℕ), Summable fun a : Fin n → ℤ =>
      if ∀ i, -(D : ℤ) ≤ a i then (B * (x.q : ℝ) ^ r) ^ AbsExponentSum a * (η ^ σ) ^ (∑ i, a i) else 0)
    (C : ℝ) (d : ℕ)
    (h : ∀ a (k : RamanujanSelberg.KO x.v r), ‖f (ArtinGaloisProofs.a5x_one.tA D a * k.1)‖ ≤ C * B ^ AbsExponentSum a * (η ^ σ) ^ (∑ i, a i))
    (hs : (C0 < σ ∧ ∀ a (k : RamanujanSelberg.KO x.v r), f (ArtinGaloisProofs.a5x_one.tA D a * k.1) ≠ 0 → ∀ i, -(d : ℤ) ≤ a i) ∨
      (σ < -C0 ∧ ∀ a (k : RamanujanSelberg.KO x.v r), f (ArtinGaloisProofs.a5x_one.tA D a * k.1) ≠ 0 → ∀ i, a i ≤ d)) :
    IntNAbs D f := by
  have key : ∀ (P : (Fin r → ℤ) → Prop),
      Summable (fun a => if P a then (B * (x.q : ℝ) ^ r) ^ AbsExponentSum a * (η ^ σ) ^ (∑ i, a i) else 0) →
      (∀ a (k : RamanujanSelberg.KO x.v r), f (ArtinGaloisProofs.a5x_one.tA D a * k.1) ≠ 0 → P a) → IntNAbs D f := fun P hP hv => by
    refine intNAbs_of_summable_bound D f _ (hP.mul_left (max C 0)) fun a k => ?_
    by_cases hf : f (ArtinGaloisProofs.a5x_one.tA D a * k.1) = 0
    · rw [hf, norm_zero, mul_zero]
      split_ifs <;> positivity
    · rw [if_pos (hv a k hf)]
      refine (mul_le_mul_of_nonneg_left ((h a k).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)) (by positivity))) (by positivity)).trans (le_of_eq ?_)
      rw [mul_pow]; ring
  rcases hs with ⟨hσ, hv⟩ | ⟨hσ, hv⟩
  · exact key (fun a => ∀ i, -(d : ℤ) ≤ a i) (by convert hser σ hσ r d) hv
  · refine key (fun a => ∀ i, a i ≤ d) ?_ hv
    rw [← (Equiv.neg (Fin r → ℤ)).summable_iff]
    refine (hser (-σ) (by linarith) r d).congr fun a => ?_
    have hT : AbsExponentSum (-a) = AbsExponentSum a := Finset.sum_congr rfl fun i _ => Int.natAbs_neg _
    have hp : (∀ i, -(d : ℤ) ≤ a i) ↔ ∀ i, (-a) i ≤ d := forall_congr' fun i => neg_le
    simp only [Function.comp, Equiv.neg_apply, hT, Real.rpow_neg h0.le, Pi.neg_apply, Finset.sum_neg_distrib,
      _root_.inv_zpow']
    exact if_congr hp rfl rfl

theorem norm_vecMul_integral_unit (k : RamanujanSelberg.KO x.v r) (w : Fin r → x.K) : ‖w ᵥ* k.1.val‖ = ‖w‖ := by
  have hle : ∀ (M : Matrix (Fin r) (Fin r) x.K), (∀ i j, ‖M i j‖ ≤ 1) → ∀ w, ‖w ᵥ* M‖ ≤ ‖w‖ := fun M hM w =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j =>
      show ‖∑ i, w i * M i j‖ ≤ ‖w‖ from
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => by
        rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hM i j)).trans (norm_le_pi_norm w i)
  refine le_antisymm (hle _ (ArtinGaloisProofs.a5x_one.integral_and_inv_integral_of_maximalCompact k).1 w) ?_
  have := hle _ (ArtinGaloisProofs.a5x_one.integral_and_inv_integral_of_maximalCompact k).2 (w ᵥ* k.1.val)
  rwa [vecMul_vecMul, Units.mul_inv, vecMul_one] at this

theorem comp_le (D : LocalCorrespondence.Ms x) (a : Fin r → ℤ) (k : RamanujanSelberg.KO x.v r) (v : Fin r → x.K) (i : Fin r) :
    ‖v i‖ * (x.q : ℝ) ^ (-a i) ≤ ‖v ᵥ* (ArtinGaloisProofs.a5x_one.tA D a * k.1).val‖ := by
  rw [Units.val_mul, ← vecMul_vecMul, norm_vecMul_integral_unit]
  refine le_trans (le_of_eq ?_) (norm_le_pi_norm _ i)
  show _ = ‖(v ᵥ* diagonal fun i => (D.ϖ ^ a i).val) i‖
  rw [vecMul_diagonal, norm_mul, ArtinGaloisProofs.a5x_one.norm_uniformizer_zpow_eq_inv_zpow, ArtinGaloisProofs.a5x_one.residueCard_real_eq_natCast, _root_.inv_zpow']

theorem hT_le (D : LocalCorrespondence.Ms x) (a : Fin r → ℤ) (k : RamanujanSelberg.KO x.v r) (v : Fin r → x.K) :
    ‖v‖ ≤ (x.q : ℝ) ^ AbsExponentSum a * ‖v ᵥ* (ArtinGaloisProofs.a5x_one.tA D a * k.1).val‖ := by
  have hq := q1 x
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have h1 : (x.q : ℝ) ^ (a i) ≤ (x.q : ℝ) ^ AbsExponentSum a := by
    rw [← zpow_natCast]
    refine zpow_le_zpow_right₀ hq.le (Int.le_natAbs.trans ?_)
    exact_mod_cast Finset.single_le_sum (f := fun i => (a i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  calc ‖v i‖ = (x.q : ℝ) ^ (a i) * (‖v i‖ * (x.q : ℝ) ^ (-a i)) := by
        rw [mul_comm ‖v i‖, ← mul_assoc, ← zpow_add₀ (by positivity), add_neg_cancel, zpow_zero, one_mul]
    _ ≤ _ := mul_le_mul h1 (comp_le D a k v i) (by positivity) (by positivity)

theorem det_eq (D : LocalCorrespondence.Ms x) (a : Fin r → ℤ) (k : RamanujanSelberg.KO x.v r) :
    ‖(ArtinGaloisProofs.a5x_one.tA D a * k.1).val.det‖ = (x.q : ℝ)⁻¹ ^ ∑ i, a i := by
  rw [Units.val_mul, det_mul, norm_mul, ArtinGaloisProofs.a5x_one.norm_det_tA, ArtinGaloisProofs.a5x_one.norm_det_eq_one_of_integral, mul_one, ArtinGaloisProofs.a5x_one.residueCard_real_eq_natCast]

theorem det_le (D : LocalCorrespondence.Ms x) (a : Fin r → ℤ) (k : RamanujanSelberg.KO x.v r) :
    ‖(ArtinGaloisProofs.a5x_one.tA D a * k.1).val.det‖ ≤ (x.q : ℝ) ^ AbsExponentSum a := by
  rw [det_eq, _root_.inv_zpow', ← zpow_natCast]
  refine zpow_le_zpow_right₀ (q1 x).le ?_
  rw [← Finset.sum_neg_distrib, AbsExponentSum, Nat.cast_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  omega

end ArtinGaloisProofs.a5y_conv
