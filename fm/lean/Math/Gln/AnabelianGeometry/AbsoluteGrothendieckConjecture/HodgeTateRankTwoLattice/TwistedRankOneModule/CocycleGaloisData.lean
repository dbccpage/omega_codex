import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateRankTwoLattice.TwistedRankOneModule.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.KummerModule.Cocycle
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.GammaModules.Action
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.GaloisData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.NonCyclotomicExample.Module

noncomputable section

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt MvPowerSeries Filter Topology

namespace AbsoluteGrothendieck.HodgeTateRankTwoLattice.Kx

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

theorem continuous_binomial_derivative_series (x : ℂ_[p]) (hx : ‖x‖ < 1) :
    Continuous fun c : ℤ_[p] =>
      ∑' j : ℕ, (rankOneBaseCp p).ι (Ring.choose c (j + 1) * ((j : ℤ_[p]) + 1)) * x ^ j := by
  refine continuous_tsum (u := fun j => ‖x‖ ^ j) (fun j => ?_)
    (summable_geometric_of_lt_one (norm_nonneg _) hx) (fun j c => ?_)
  · have he : (fun c : ℤ_[p] => (rankOneBaseCp p).ι (Ring.choose c (j + 1) * ((j : ℤ_[p]) + 1)) * x ^ j) =
        fun c => (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Comp.binomialPolynomial ℂ_[p] (j + 1)).eval ((rankOneBaseCp p).ι c) *
          (rankOneBaseCp p).ι ((j : ℤ_[p]) + 1) * x ^ j :=
      funext fun c => by rw [map_mul, AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Comp.map_choose_eq_eval_binomialPolynomial]
    rw [he]
    exact (((Polynomial.continuous _).comp (rankOneBaseCp p).ι_cont).mul continuous_const).mul
      continuous_const
  · rw [norm_mul, norm_pow, AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe]
    exact mul_le_of_le_one_left (by positivity) (PadicInt.norm_le_one _)

theorem Fd_nat (x : ℂ_[p]) (N : ℕ) :
    ∑' j : ℕ, (rankOneBaseCp p).ι (Ring.choose (N : ℤ_[p]) (j + 1) * ((j : ℤ_[p]) + 1)) * x ^ j =
      (N : ℂ_[p]) * (1 + x) ^ (N - 1) := by
  rw [tsum_eq_sum (s := Finset.range N) (fun j hj => ?_)]
  · rcases N with _ | M
    · simp
    · rw [Nat.add_sub_cancel, add_comm (1 : ℂ_[p]) x, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Ring.choose_natCast, one_pow, mul_one]
      have h := Nat.add_one_mul_choose_eq M j
      have h' : (((M + 1).choose (j + 1) : ℕ) : ℤ_[p]) * ((j : ℤ_[p]) + 1) =
          (((M + 1) * M.choose j : ℕ) : ℤ_[p]) := by
        rw [h]; push_cast; ring
      rw [h', map_natCast]
      push_cast
      ring
  · rw [Finset.mem_range, not_lt] at hj
    rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul,
      map_zero, zero_mul]

theorem Fd_root (n : ℕ) (ζ : ℂ_[p]) (hζ : ζ ^ (p ^ n) = 1) (c : ℤ_[p])
    (hc : (p : ℤ_[p]) ^ n ∣ c) :
    ∑' j : ℕ, (rankOneBaseCp p).ι (Ring.choose c (j + 1) * ((j : ℤ_[p]) + 1)) * (ζ - 1) ^ j =
      (rankOneBaseCp p).ι c * ζ⁻¹ := by
  obtain ⟨t, rfl⟩ := hc
  have hx := AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_sub_one_lt_one_of_pow_prime_pow_eq_one₂ n ζ hζ
  have hG : (fun t : ℤ_[p] => ∑' j : ℕ, (rankOneBaseCp p).ι (Ring.choose ((p : ℤ_[p]) ^ n * t) (j + 1) *
      ((j : ℤ_[p]) + 1)) * (ζ - 1) ^ j) = fun t => (rankOneBaseCp p).ι ((p : ℤ_[p]) ^ n * t) * ζ⁻¹ := by
    refine PadicInt.denseRange_natCast.equalizer
      ((continuous_binomial_derivative_series (ζ - 1) hx).comp (continuous_const.mul continuous_id))
      (((rankOneBaseCp p).ι_cont.comp (continuous_const.mul continuous_id)).mul continuous_const) ?_
    funext m
    simp only [Function.comp_apply]
    have hm : (p : ℤ_[p]) ^ n * (m : ℤ_[p]) = ((p ^ n * m : ℕ) : ℤ_[p]) := by push_cast; ring
    rw [hm, Fd_nat, add_sub_cancel, map_natCast]
    rcases Nat.eq_zero_or_pos (p ^ n * m) with h0 | hpos
    · rw [h0]; simp
    · have h1 : ζ ^ (p ^ n * m - 1) * ζ = 1 := by
        rw [← pow_succ, Nat.sub_add_cancel hpos, pow_mul, hζ, one_pow]
      rw [eq_inv_of_mul_eq_one_left h1]
  exact congrFun hG t

theorem smul_rootOfUnity_eq_of_isOneModPow (n : ℕ) (ζ : ℂ_[p]) (hζ : ζ ^ (p ^ n) = 1) (σ : padicInertiaSubgroup p)
    (hσ : isOneModPow p n (inertiaCyclotomicCharVal p σ)) : σ • ζ = ζ := by
  rw [inertiaCyclotomicChar_cyc n ζ hζ σ]
  have h1 : PadicInt.toZModPow n (inertiaCyclotomicChar p σ : ℤ_[p]) = 1 := by
    have hk : (inertiaCyclotomicChar p σ : ℤ_[p]) - 1 ∈ RingHom.ker (PadicInt.toZModPow (p := p) n) := by
      rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
      exact hσ
    rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hk
    exact hk
  rw [h1]
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    rw [pow_zero, pow_one] at hζ
    rw [hζ, one_pow]
  · have : Fact (1 < p ^ n) := ⟨Nat.one_lt_pow hpos.ne' hp.out.one_lt⟩
    rw [ZMod.val_one, pow_one]

variable {H0 : Subgroup (padicInertiaSubgroup p)} {e : padicInertiaSubgroup p → ℤ_[p]}

theorem twisted_cocycle_apply_one_eq_zero (hcoc : ∀ σ ∈ H0, ∀ τ ∈ H0, e (σ * τ) = e σ + inertiaCyclotomicCharVal p σ * e τ) :
    e 1 = 0 := by
  have h := hcoc 1 (one_mem _) 1 (one_mem _)
  rw [mul_one, AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.inertiaCyclotomicCharVal_one, one_mul] at h
  linear_combination -h

variable (H0 e) in
def cocycleCongruenceSubgroup (hcoc : ∀ σ ∈ H0, ∀ τ ∈ H0, e (σ * τ) = e σ + inertiaCyclotomicCharVal p σ * e τ) (n : ℕ) :
    Subgroup (padicInertiaSubgroup p) where
  carrier := {σ | σ ∈ H0 ∧ (p : ℤ_[p]) ^ n ∣ e σ ∧ isOneModPow p n (inertiaCyclotomicCharVal p σ)}
  one_mem' := ⟨one_mem _, by rw [twisted_cocycle_apply_one_eq_zero hcoc]; exact dvd_zero _,
    by simp [isOneModPow, inertiaCyclotomicCharVal]⟩
  mul_mem' := by
    rintro a b ⟨ha0, hae, hag⟩ ⟨hb0, hbe, hbg⟩
    refine ⟨mul_mem ha0 hb0, ?_, ?_⟩
    · rw [hcoc a ha0 b hb0]
      exact dvd_add hae (Dvd.dvd.mul_left hbe _)
    · exact (AbsoluteGrothendieck.SenOperatorRankOne.A.chiCongruenceSubgroup p n).mul_mem hag hbg
  inv_mem' := by
    rintro a ⟨ha0, hae, hag⟩
    refine ⟨inv_mem ha0, ?_, (AbsoluteGrothendieck.SenOperatorRankOne.A.chiCongruenceSubgroup p n).inv_mem hag⟩
    have h := hcoc a ha0 a⁻¹ (inv_mem ha0)
    rw [mul_inv_cancel, twisted_cocycle_apply_one_eq_zero hcoc] at h
    have hprod : inertiaCyclotomicCharVal p a * e a⁻¹ = -e a := by linear_combination -h
    have e1 : e a⁻¹ = (((inertiaCyclotomicChar p a)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (inertiaCyclotomicCharVal p a * e a⁻¹) := by
      rw [← mul_assoc, inertiaCyclotomicCharVal, Units.inv_mul, one_mul]
    rw [e1, hprod]
    exact (dvd_neg.2 hae).mul_left _

variable (p) in
def binomialSeriesMatrix (c : ℤ_[p]) : Matrix (Fin 1) (Fin 1) (padicIntSeries p) :=
  Matrix.of fun _ _ => padicBinomialSeries₂ (RingHom.id ℤ_[p]) c

theorem binomial_fibre_eq_one_of_pow_dvd (n : ℕ) (ζ : ℂ_[p]) (hζ : ζ ^ (p ^ n) = 1) (c : ℤ_[p])
    (hc : (p : ℤ_[p]) ^ n ∣ c) (a : ℤ_[p]) :
    cocycleFibre p (fun _ => binomialSeriesMatrix p c) ζ a = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  simp only [cocycleFibre, Matrix.map_apply, Matrix.one_apply_eq, binomialSeriesMatrix, Matrix.of_apply]
  unfold padicSeriesEval
  simp only [coeff_single_padicBinomialSeries, RingHom.id_apply]
  exact AbsoluteGrothendieck.SenOperatorRankOne.Inst.binomial_tsum_rootOfUnity_eq_one n ζ hζ _ hc

theorem deriv_binomialSeriesMatrix_at_rootOfUnity (n : ℕ) (ζ : ℂ_[p]) (hζ : ζ ^ (p ^ n) = 1) (c : ℤ_[p])
    (hc : (p : ℤ_[p]) ^ n ∣ c) (a : ℤ_[p]) :
    cocycleDerivFibre p (fun _ => binomialSeriesMatrix p c) ζ a = Matrix.of fun _ _ => (rankOneBaseCp p).ι c * ζ⁻¹ := by
  ext i j
  fin_cases i
  fin_cases j
  simp only [cocycleDerivFibre, Matrix.map_apply, binomialSeriesMatrix, Matrix.of_apply]
  unfold padicSeriesEval
  rw [← Fd_root n ζ hζ c hc]
  congr 1
  funext k
  rw [coeff_pderiv, ← Finsupp.single_add, coeff_single_padicBinomialSeries, Finsupp.single_eq_same]
  push_cast
  rfl

def lowerUnipotentBlock (y : ℂ_[p]) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ_[p] :=
  Matrix.fromBlocks 1 0 (Matrix.of fun _ _ => y) 1

theorem lowerUnipotentBlock_unit (y : ℂ_[p]) : IsUnit (lowerUnipotentBlock y) := by
  rw [Matrix.isUnit_iff_isUnit_det, lowerUnipotentBlock, Matrix.det_fromBlocks_zero₁₂]
  simp

theorem lowerUnipotentBlock_map (σ : padicInertiaSubgroup p) (y : ℂ_[p]) :
    (lowerUnipotentBlock y).map (fun x => σ • x) = lowerUnipotentBlock (σ • y) := by
  rw [lowerUnipotentBlock, lowerUnipotentBlock, Matrix.fromBlocks_map]
  congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.padicInertiaSubgroup_smul_zero, AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.padicInertiaSubgroup_smul_one]

theorem smul_neg_mul_inv_of_fixed (σ : padicInertiaSubgroup p) (lam ζ : ℂ_[p]) (hfix : σ • ζ = ζ) :
    σ • (-(lam * ζ⁻¹)) = -((σ • lam) * ζ⁻¹) := by
  have h1 : σ • ζ = galoisExtendCompletion (σ : padicAbsGaloisGroup p) ζ := rfl
  show galoisExtendCompletion (σ : padicAbsGaloisGroup p) (-(lam * ζ⁻¹)) = -(galoisExtendCompletion (σ : padicAbsGaloisGroup p) lam * ζ⁻¹)
  rw [map_neg, map_mul, map_inv₀, ← h1, hfix]

theorem galoisData_binomialSeriesMatrix (p : ℕ) [Fact p.Prime] (H0 : Subgroup (padicInertiaSubgroup p))
    (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) (e : padicInertiaSubgroup p → ℤ_[p])
    (hcoc : ∀ σ ∈ H0, ∀ τ ∈ H0, e (σ * τ) = e σ + inertiaCyclotomicCharVal p σ * e τ)
    (hcont : ∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H0 → (p : ℤ_[p]) ^ k ∣ e σ)
    (lam : ℂ_[p])
    (hlam : ∀ σ ∈ H0, (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * σ • lam - lam = (rankOneBaseCp p).ι (e σ)) :
    isSenGaloisData p 1 H0 (fun σ => binomialSeriesMatrix p (e σ)) := by
  refine ⟨hH0, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i
    fin_cases j
    simp [binomialSeriesMatrix, twisted_cocycle_apply_one_eq_zero hcoc, padicBinomialSeries_zero]
  · intro σ hσ τ hτ
    ext i j
    fin_cases i
    fin_cases j
    simp only [Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_one, binomialSeriesMatrix, Matrix.of_apply]
    rw [AbsoluteGrothendieck.SenOperatorRankOne.Inst.sub_bin, ← padicBinomialSeries_add, hcoc σ hσ τ hτ, mul_comm (e τ)]
  · intro k
    filter_upwards [hcont k] with σ h hσ i j
    fin_cases i
    fin_cases j
    rw [Matrix.one_apply_eq]
    simp only [binomialSeriesMatrix, Matrix.of_apply]
    exact AbsoluteGrothendieck.SenOperatorRankOne.Inst.binomialSeries_sub_one_mem_padicSeriesMaxIdeal_pow k _ (h hσ)
  · intro n ζ hζ
    have hHz : IsOpen (cocycleCongruenceSubgroup H0 e hcoc n : Set (padicInertiaSubgroup p)) := by
      apply Subgroup.isOpen_of_mem_nhds (g := 1)
      have h1 : (1 : padicInertiaSubgroup p) ∈ {σ : padicInertiaSubgroup p | isOneModPow p n (cyclotomicCharPadicInt p σ)} := by
        simp [isOneModPow, cyclotomicCharPadicInt]
      filter_upwards [hH0.mem_nhds (one_mem H0), hcont n,
        (AbsoluteGrothendieck.SenOperatorRankOne.A.gam_open p n).mem_nhds h1] with σ h0 he hg
      exact ⟨h0, he h0, hg⟩
    refine ⟨cocycleCongruenceSubgroup H0 e hcoc n, hHz, fun σ hσ => hσ.1, fun σ hσ => hσ.2.2,
      ⟨1, fun _ => 0, isUnit_one, fun _ => zero_le_one, ?_⟩,
      lowerUnipotentBlock (-(lam * ζ⁻¹)), Sum.elim (fun _ => 0) (fun _ => 1), lowerUnipotentBlock_unit _, ?_⟩
    · intro σ hσ
      have hV := binomial_fibre_eq_one_of_pow_dvd n ζ hζ (e σ) hσ.2.1 (inertiaCyclotomicCharVal p σ)
      show cocycleFibre p (fun _ => binomialSeriesMatrix p (e σ)) ζ (inertiaCyclotomicCharVal p σ) * _ = _
      rw [hV, AbsoluteGrothendieck.SenDataFromTilt.Inst.matrix_one_map_inertia_smul]
      simp
    · intro σ hσ
      have hV := binomial_fibre_eq_one_of_pow_dvd n ζ hζ (e σ) hσ.2.1 (inertiaCyclotomicCharVal p σ)
      have hV' := deriv_binomialSeriesMatrix_at_rootOfUnity n ζ hζ (e σ) hσ.2.1 (inertiaCyclotomicCharVal p σ)
      have hfix := smul_rootOfUnity_eq_of_isOneModPow n ζ hζ σ hσ.2.2
      have hl := hlam σ hσ.1
      show cocycleFirstJetAction p (fun _ => binomialSeriesMatrix p (e σ)) ζ (inertiaCyclotomicCharVal p σ) * _ = _
      unfold cocycleFirstJetAction
      rw [hV, hV', lowerUnipotentBlock_map, smul_neg_mul_inv_of_fixed σ lam ζ hfix, lowerUnipotentBlock, lowerUnipotentBlock]
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.diagonal_apply,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.one_apply] <;>
        first | ring1 | linear_combination (-ζ⁻¹) * hl

end AbsoluteGrothendieck.HodgeTateRankTwoLattice.Kx
