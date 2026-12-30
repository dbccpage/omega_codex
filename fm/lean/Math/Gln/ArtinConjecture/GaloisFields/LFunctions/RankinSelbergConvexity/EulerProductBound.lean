import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergConvexity.WeightsTensorDual
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.SmallParameters.FinitePlace
import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.GlobalAnalytic
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_ht
open LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.SmallParameterLocalFactorBounds
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem norm_Linv_exp_bounds {U : WD x n} {Φ : x.W} {θ : ℝ} (hG : Gd Φ θ U) (s : ℂ) {y : ℝ}
    (hy : (x.q : ℝ) ^ (θ - s.re) ≤ y) (hy2 : y ≤ 1 / 2) :
    Real.exp (-(2 * n * y)) ≤ ‖U.WeilDeligneLFactorInv Φ s‖ ∧ ‖U.WeilDeligneLFactorInv Φ s‖ ≤ Real.exp (2 * n * y) := by
  have hq : (0 : ℝ) < x.q := by linarith [qR_one_lt x]
  have hy0 : 0 ≤ y := (Real.rpow_nonneg hq.le _).trans hy
  have hst : ∀ a ∈ U.inertiaInvariantsKerMonodromy, (1 - (x.q : ℂ) ^ (-s) • U.ρ Φ).mulVecLin a ∈ U.inertiaInvariantsKerMonodromy := fun a ha => by
    rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    exact sub_mem ha (Submodule.smul_mem _ _ (mulVec_mem_invN U Φ a ha))
  rw [WD.WeilDeligneLFactorInv, detOn, dif_pos hst]
  set f := (1 - (x.q : ℂ) ^ (-s) • U.ρ Φ).mulVecLin.restrict hst with hf
  rw [Module.End.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  have hroot : ∀ z ∈ f.charpoly.roots, Real.exp (-(2 * y)) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp (2 * y) := fun z hz => by
    obtain ⟨a, ha⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly f z).2
      (Polynomial.isRoot_of_mem_roots hz)).exists_hasEigenvector
    have hc : (x.q : ℂ) ^ (-s) ≠ 0 := fun e => by
      have := norm_cpow_eq_rpow_re_of_pos hq (-s)
      rw [ofReal_natCast, e, norm_zero] at this
      linarith [Real.rpow_pos_of_pos hq (-s).re]
    have e : (a : Fin n → ℂ) - (x.q : ℂ) ^ (-s) • (U.ρ Φ *ᵥ (a : Fin n → ℂ)) = z • (a : Fin n → ℂ) := by
      have := congrArg Subtype.val ha.apply_eq_smul
      simpa [hf, Matrix.sub_mulVec, Matrix.smul_mulVec] using this
    have e2 : U.ρ Φ *ᵥ (a : Fin n → ℂ) = ((1 - z) / (x.q : ℂ) ^ (-s)) • (a : Fin n → ℂ) := by
      rw [div_eq_inv_mul, mul_smul, sub_smul, one_smul, ← e, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hc, one_smul]
    have hN : U.N *ᵥ (a : Fin n → ℂ) = 0 := (Submodule.mem_inf.1 a.2).2
    have hμ := norm_frobenius_eigenvalue_ker_monodromy_le hG (fun e => ha.2 (Subtype.ext e)) hN e2
    rw [norm_div, ← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hq, div_le_iff₀ (Real.rpow_pos_of_pos hq _),
      ← Real.rpow_add hq, neg_re, ← sub_eq_add_neg] at hμ
    have h1 : ‖1 - z‖ ≤ y := hμ.trans hy
    have h2 := norm_sub_norm_le (1 : ℂ) z
    have h3 := norm_sub_norm_le z 1
    rw [norm_one, norm_sub_rev] at h3
    rw [norm_one] at h2
    constructor
    · have h4 : 0 < 1 + 2 * y := by linarith
      rw [Real.exp_neg]
      refine (inv_anti₀ h4 (by linarith [Real.add_one_le_exp (2 * y)])).trans ?_
      rw [inv_le_iff_one_le_mul₀ h4]
      nlinarith
    · linarith [Real.add_one_le_exp (2 * y)]
  have hcard : (f.charpoly.roots.card : ℝ) ≤ n := by
    have h := f.charpoly.card_roots'
    rw [LinearMap.charpoly_natDegree] at h
    exact_mod_cast h.trans ((Submodule.finrank_le _).trans (le_of_eq (by simp)))
  have key : ∀ m : Multiset ℂ, (∀ z ∈ m, Real.exp (-(2 * y)) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp (2 * y)) →
      Real.exp (-(2 * m.card * y)) ≤ ‖m.prod‖ ∧ ‖m.prod‖ ≤ Real.exp (2 * m.card * y) := fun m => by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons z m ih =>
      intro h
      obtain ⟨i1, i2⟩ := ih fun w hw => h w (Multiset.mem_cons_of_mem hw)
      obtain ⟨z1, z2⟩ := h z (Multiset.mem_cons_self z m)
      rw [Multiset.prod_cons, norm_mul, Multiset.card_cons]
      push_cast
      rw [show 2 * ((m.card : ℝ) + 1) * y = 2 * y + 2 * m.card * y by ring, neg_add, Real.exp_add, Real.exp_add]
      exact ⟨mul_le_mul z1 i1 (Real.exp_nonneg _) (norm_nonneg _), mul_le_mul z2 i2 (norm_nonneg _) (Real.exp_nonneg _)⟩
  obtain ⟨k1, k2⟩ := key _ hroot
  exact ⟨le_trans (Real.exp_le_exp.2 (by nlinarith)) k1, k2.trans (Real.exp_le_exp.2 (by nlinarith))⟩

section number_field
variable {F : Type} [Field F] [NumberField F]

theorem q_summable {a : ℝ} (ha : 1 < a) : Summable fun v : RamanujanSelberg.Pl F => RamanujanSelberg.q v ^ (-a) := by
  let d := Module.finrank ℤ (𝓞 F)
  let N : RamanujanSelberg.Pl F → ℕ := fun v => Ideal.absNorm v.asIdeal
  have hN : ∀ v : RamanujanSelberg.Pl F, 1 < N v := fun v => NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hs : Summable fun m : ℕ => (m : ℝ) ^ (-a) := Real.summable_nat_rpow.2 (by linarith)
  have hcard : ∀ (u : Finset (RamanujanSelberg.Pl F)) (m : ℕ), 1 < m → (∀ v ∈ u, N v = m) → u.card ≤ d := fun u m hm hu => by
    have h1 : ∏ v ∈ u, v.asIdeal ∣ Ideal.span {(m : 𝓞 F)} := by
      refine Finset.prod_dvd_of_isRelPrime (fun v _ w _ hvw => ?_) fun v hv => ?_
      · refine Ideal.isCoprime_iff_sup_eq.2 ?_ |>.isRelPrime
        exact v.isMaximal.coprime_of_ne w.isMaximal fun e => hvw (HeightOneSpectrum.ext e)
      · rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, ← hu v hv]
        exact Ideal.absNorm_mem _
    have h2 := map_dvd Ideal.absNorm h1
    rw [map_prod, Ideal.absNorm_span_natCast, Finset.prod_congr rfl hu, Finset.prod_const] at h2
    exact (Nat.pow_le_pow_iff_right hm).1 (Nat.le_of_dvd (pow_pos (by omega) _) h2)
  refine summable_of_sum_le (c := d * ∑' m : ℕ, (m : ℝ) ^ (-a)) (fun v => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    fun u => ?_
  rw [← Finset.sum_fiberwise_of_maps_to (t := u.image N) (fun v hv => Finset.mem_image_of_mem N hv)]
  refine (Finset.sum_le_sum fun m hm => ?_).trans
    ((Finset.mul_sum (u.image N) (fun m : ℕ => (m : ℝ) ^ (-a)) (d : ℝ)).symm.le.trans
      (mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ fun _ _ => by positivity) (Nat.cast_nonneg d)))
  rw [Finset.sum_congr rfl fun v hv => show RamanujanSelberg.q v ^ (-a) = (m : ℝ) ^ (-a) by
    rw [← (Finset.mem_filter.1 hv).2]; rfl, Finset.sum_const, nsmul_eq_mul]
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hm
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast hcard _ _ (hN v) fun w hw => (Finset.mem_filter.1 hw).2

open ArtinGalois.Par in
theorem euler {θ : ℝ} (hθ : θ < 1) (d : ℕ) : ∃ M : ℝ, 1 ≤ M ∧ ∀ (η : Fam F) (Φ : ∀ v : RamanujanSelberg.Pl F, (lf v).W),
    η.n ≤ d → (∀ v, Gd (Φ v) θ (η.fin v)) → ∀ (s : ℂ) (x : ℂ), 2 ≤ s.re →
    HasProd (fun v => ((η.fin v).WeilDeligneLFactorInv (Φ v) s)⁻¹) x → ‖x‖ ≤ M ∧ M⁻¹ ≤ ‖x‖ := by
  have hsum : Summable fun v : RamanujanSelberg.Pl F => RamanujanSelberg.q v ^ (-(2 - θ)) := q_summable (by linarith)
  let Y := ∑' v : RamanujanSelberg.Pl F, RamanujanSelberg.q v ^ (-(2 - θ))
  have hq2 : ∀ v : RamanujanSelberg.Pl F, (2 : ℝ) ≤ RamanujanSelberg.q v := fun v => by
    show ((2 : ℕ) : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ)
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hY : 0 ≤ Y := tsum_nonneg fun v => Real.rpow_nonneg (zero_le_two.trans (hq2 v)) _
  refine ⟨Real.exp (2 * d * Y), Real.one_le_exp (by positivity), fun η Φ hn hG s x hs hx => ?_⟩
  have hloc : ∀ v, Real.exp (-(2 * η.n * RamanujanSelberg.q v ^ (-(2 - θ)))) ≤ ‖((η.fin v).WeilDeligneLFactorInv (Φ v) s)⁻¹‖ ∧
      ‖((η.fin v).WeilDeligneLFactorInv (Φ v) s)⁻¹‖ ≤ Real.exp (2 * η.n * RamanujanSelberg.q v ^ (-(2 - θ))) := fun v => by
    have hy : RamanujanSelberg.q v ^ (-(2 - θ)) ≤ 1 / 2 := by
      refine (Real.rpow_le_rpow_of_exponent_le (by linarith [hq2 v]) (by linarith : -(2 - θ) ≤ -1)).trans ?_
      rw [Real.rpow_neg_one, one_div]
      exact inv_anti₀ two_pos (hq2 v)
    have hle : ((lf v).q : ℝ) ^ (θ - s.re) ≤ RamanujanSelberg.q v ^ (-(2 - θ)) :=
      Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ RamanujanSelberg.q v by linarith [hq2 v]) (by linarith)
    obtain ⟨l1, l2⟩ := norm_Linv_exp_bounds (hG v) s hle hy
    rw [norm_inv]
    constructor
    · rw [Real.exp_neg]
      exact inv_anti₀ ((Real.exp_pos _).trans_le l1) l2
    · rw [← neg_neg (2 * (η.n : ℝ) * RamanujanSelberg.q v ^ (-(2 - θ))), Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) l1
  have hbd : ∀ u : Finset (RamanujanSelberg.Pl F), 2 * (η.n : ℝ) * ∑ v ∈ u, RamanujanSelberg.q v ^ (-(2 - θ)) ≤ 2 * d * Y := fun u =>
    mul_le_mul (by exact_mod_cast Nat.mul_le_mul_left 2 hn)
      (hsum.sum_le_tsum _ fun v _ => Real.rpow_nonneg (zero_le_two.trans (hq2 v)) _)
      (Finset.sum_nonneg fun v _ => Real.rpow_nonneg (zero_le_two.trans (hq2 v)) _) (by positivity)
  have ht := hx.norm
  constructor
  · refine le_of_tendsto' ht fun u => ?_
    refine (Finset.prod_le_prod₀ (fun v _ => norm_nonneg _) fun v _ => (hloc v).2).trans ?_
    rw [← Real.exp_sum, ← Finset.mul_sum]
    exact Real.exp_le_exp.2 (hbd u)
  · refine ge_of_tendsto' ht fun u => ?_
    refine le_trans ?_ (Finset.prod_le_prod₀ (fun v _ => (Real.exp_pos _).le) fun v _ => (hloc v).1)
    rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Real.exp_neg]
    exact Real.exp_le_exp.2 (neg_le_neg (hbd u))

end number_field
end ArtinGaloisProofs.a12_ht
