import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaEmbedding.ConjugateIdeal
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaFrames.ThetaDifferentiable

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.H
open B
variable {g : ℕ} {Ω : Mat ℂ g}

def nu (Ω : Mat ℂ g) (v : Fin g → ℂ) (β : CharacteristicVector₂ (g + g)) : ℂ := AH.hth Ω (ch β) v
def fac (Ω : Mat ℂ g) (x : Vr g) : ℂ := exp (Real.pi * I * (rc (fs x) ⬝ᵥ NormalizedPeriodMatrix Ω *ᵥ rc x))
theorem fac_ne (x) : fac Ω x ≠ 0 := exp_ne_zero _
theorem thetaChar_eq_factor_mul (s : Sieg Ω) (β x) : X0 Ω β x = fac Ω x * nu Ω (NormalizedPeriodMatrix Ω *ᵥ rc x) β := by
  simpa [AH.sec, X0, fac, nu] using (AH.sec_eq s (1, ch β)).2 x
theorem thetaVector_eq_factor_smul (s : Sieg Ω) (x) : Xv Ω x = fac Ω x • nu Ω (NormalizedPeriodMatrix Ω *ᵥ rc x) := funext fun β => thetaChar_eq_factor_mul s β x
theorem eq_inv_factor_smul_thetaVector (s : Sieg Ω) (x) : nu Ω (NormalizedPeriodMatrix Ω *ᵥ rc x) = (fac Ω x)⁻¹ • Xv Ω x := by rw [thetaVector_eq_factor_smul s, inv_smul_smul₀ (fac_ne x)]
theorem nu_diff (s : Sieg Ω) : Differentiable ℂ (nu Ω) := differentiable_pi.2 fun _ => AH.holomorphicTheta_differentiable s _
theorem nu_ne (hF : Facts g) (s : Sieg Ω) (v) : ∃ β, nu Ω v β ≠ 0 := by
  obtain ⟨x, rfl⟩ := AH.periodMatrix_mulVec_ofReal_surjective s v
  exact (exists_thetaChar_ne_zero hF s x).imp fun β h => right_ne_zero_of_mul (thetaChar_eq_factor_mul s β x ▸ h)
theorem rc_add {n} (x y : Fin n → ℝ) : rc (x + y) = rc x + rc y := by funext i; simp [rc]
theorem rc_sub {n} (x y : Fin n → ℝ) : rc (x - y) = rc x - rc y := by funext i; simp [rc]
theorem rc_smul {n} (c : ℝ) (x : Fin n → ℝ) : rc (c • x) = (c : ℂ) • rc x := by funext i; simp [rc]
theorem fac_par (x y) : fac Ω (x + y) * fac Ω (x - y) = fac Ω x ^ 2 * fac Ω y ^ 2 := by
  simp only [fac, pow_two, ← exp_add, show fs (x + y) = fs x + fs y from rfl, show fs (x - y) = fs x - fs y from rfl, rc_add, rc_sub,
    mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub]
  congr 1; ring

theorem nu_add (hF : Facts g) (hR : RieRow) (hP : SupRow) (s : Sieg Ω) (i j) : ∃ (κ : (Fin (g + g) → Fin 2) → ℂ) (μ : _ → Fin 4 → CharacteristicVector₂ (g + g)), ∀ z w,
    nu Ω (z + w) i * nu Ω (z - w) j = ∑ h, κ h * nu Ω w (μ h 2) * nu Ω w (μ h 3) * (nu Ω z (μ h 0) * nu Ω z (μ h 1)) := by
  obtain ⟨δ, h1⟩ := (hP g Ω s 0).1 i
  obtain ⟨ε, h2⟩ := (hP g Ω s 0).1 j
  rw [thetaVector_zero] at h1 h2
  obtain ⟨κ, μ, R⟩ := rieCh hF hR ![i, j, i + δ + δ, j + ε + ε] ⟨i + j + δ + ε, by simp; abel⟩
  refine ⟨fun h => κ h / (nul Ω (i + δ + δ) * nul Ω (j + ε + ε)), μ, fun z w => ?_⟩
  obtain ⟨x, rfl⟩ := AH.periodMatrix_mulVec_ofReal_surjective s z
  obtain ⟨y, rfl⟩ := AH.periodMatrix_mulVec_ofReal_surjective s w
  have hh : hd ![x + y, x - y, 0, 0] = ![x, x, y, y] := by
    funext k; fin_cases k <;> simp [hd] <;> module
  have R1 := R Ω s ![x + y, x - y, 0, 0]
  simp only [hh, Fin.prod_univ_four, cons_val, X0_zero] at R1
  simp only [thetaChar_eq_factor_mul s, rc_add, rc_sub, mulVec_add, mulVec_sub] at R1
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (fac_ne (Ω := Ω) (x + y)) (fac_ne (Ω := Ω) (x - y))) (mul_ne_zero h1 h2))
  refine Eq.trans (by ring) (R1.trans ?_)
  rw [fac_par, Finset.mul_sum]
  exact Finset.sum_congr rfl fun h _ => by field_simp

theorem nu_imm (hF : AH.Facts2 g) (hR : RieRow) (hP : SupRow) (s : Sieg Ω) (z v) (c : ℂ)
    (h : ∀ β, fderiv ℂ (AH.hth Ω (ch β)) z v = c * nu Ω z β) : v = 0 := by
  have d : ∀ β w w', w' = z + w → HasDerivAt (fun t : ℂ => nu Ω (z + t • v + w) β) (fderiv ℂ (AH.hth Ω (ch β)) w' v) 0 := fun β w w' e => by
    have := (AH.holomorphicTheta_differentiable s (ch β) w').hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ)
      ((((hasDerivAt_id (0 : ℂ)).smul_const v).const_add z).add_const w) (by simp [e])
    simpa [Function.comp_def, nu] using this
  have d0 : ∀ β, HasDerivAt (fun t : ℂ => nu Ω (z + t • v) β) (c * nu Ω z β) 0 := fun β => by simpa [h] using d β 0 z (by simp)
  obtain ⟨j, hj⟩ := nu_ne hF.toFacts s (z + z)
  obtain ⟨c', k⟩ : ∃ c', ∀ i, fderiv ℂ (AH.hth Ω (ch i)) 0 v = c' * nu Ω 0 i := by
    refine ⟨2 * c - fderiv ℂ (AH.hth Ω (ch j)) (z + z) v / nu Ω (z + z) j, fun i => ?_⟩
    obtain ⟨κ, μ, R⟩ := nu_add hF.toFacts hR hP s j i
    have a := (d j z _ rfl).fun_mul (d i (-z) 0 (by simp))
    have b := HasDerivAt.fun_sum (u := Finset.univ) fun h _ => ((d0 (μ h 0)).fun_mul (d0 (μ h 1))).const_mul (κ h * nu Ω z (μ h 2) * nu Ω z (μ h 3))
    simp only [← R, sub_eq_add_neg] at b
    have e := a.unique b
    have e' := congrArg (2 * c * ·) (R z z)
    simp only [zero_smul, add_zero, add_neg_cancel, sub_self, Finset.mul_sum] at e e'
    have t := e.trans ((Finset.sum_congr rfl fun h _ => by ring).trans e'.symm)
    field_simp
    linear_combination t
  obtain ⟨y, -, -, hy⟩ := hF.serve Ω s
  have p : ∀ i, ∑ l, pd l (AH.hth Ω (ch i)) 0 * v l = c' * nu Ω 0 i := fun i => by
    rw [← k]
    conv_rhs => rw [pi_eq_sum_univ' v]
    simp [pd, mul_comm]
  refine eq_zero_of_mulVec_eq_zero hy (funext fun l => ?_)
  simp only [AH.ThetaFrameMatrixD, mulVec, dotProduct, of_apply, div_mul_eq_mul_div, sub_mul, mul_assoc, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, p, nu]
  rw [Pi.zero_apply]; ring

theorem ev_diff {σ E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → σ → ℂ} (hf : ∀ i, Differentiable ℂ (f · i)) (P : MP σ ℂ) :
    Differentiable ℂ fun z => MvPolynomial.eval (f z) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | mul_X p i hp => simpa only [map_mul, MvPolynomial.eval_X] using hp.fun_mul (hf i)

theorem form_mem (hF : AH.Facts2 g) (s : Sieg Ω) {r : ℕ} (hr : r ≠ 0) {P : MP (CharacteristicVector₂ (g + g)) ℂ} (hP : P.IsHomogeneous (r ^ 2)) :
    (fun x => MvPolynomial.eval (Xv Ω ((r : ℝ)⁻¹ • x)) P) ∈
      Submodule.span ℂ (Set.range fun a : Fin (g + g) → Fin (4 * r) => tr (rr (4 * r) (iz a)) (thetaConstantWithChar Ω)) := by
  have r0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr
  have r1 : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  obtain ⟨S, c, e⟩ := hF.span Ω (fun x => MvPolynomial.eval (Xv Ω ((r : ℝ)⁻¹ • x)) P) (4 * r) s ⟨2 * r, by ring⟩ (by omega)
    ⟨fun z => MvPolynomial.eval (nu Ω ((r : ℂ)⁻¹ • z)) P, ev_diff (fun i => (AH.holomorphicTheta_differentiable s _).comp (by fun_prop)) P, fun x => by
      beta_reduce
      rw [thetaVector_eq_factor_smul s, hom_smul hP, fac, ← exp_nat_mul, show fs ((r : ℝ)⁻¹ • x) = (r : ℝ)⁻¹ • fs x from rfl]
      simp only [rc_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      push_cast
      congr 2; field_simp⟩
    fun l => funext fun x => by
      have z : zr ((4 * r) • l) = (r : ℝ) • zr (4 • l) := by funext i; simp [zr]; ring
      have : Xv Ω ((r : ℝ)⁻¹ • x + zr (4 • l)) = ee (RealAlternatingForm ((r : ℝ)⁻¹ • x) (zr (4 • l)) / 2) • Xv Ω ((r : ℝ)⁻¹ • x) := funext fun β => per4 hF.toFacts s β _ l
      rw [tr, z, smul_add, inv_smul_smul₀ r0, this, hom_smul hP, ← expTwoPiI_natCast_mul, ← mul_assoc, ← expTwoPiI_add₂, symplecticForm_antisymm₃]
      simp only [RealAlternatingForm, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [expTwoPiI_congr (y := 0) 0 (by push_cast; field_simp; ring), expTwoPiI_zero, one_mul]
  rw [e]
  refine sum_mem fun m _ => Submodule.smul_mem _ _ ?_
  obtain ⟨a, l, h⟩ := exists_divVec_eq_residue_add (M := 4 * r) (by omega) m
  rw [h, tr_int hF.toFacts s]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

theorem dep_one (hF : AH.Facts2 g) (s : Sieg Ω) (t : Fin (g + 2) → CharacteristicVector₂ (g + g)) : ∃ Q ≠ 0, MvPolynomial.rename t Q ∈ It Ω := by
  obtain ⟨N, hN⟩ : ∃ N, (16 * (g + 1)) ^ g < N := ⟨_, Nat.lt_succ_self _⟩
  have N0 : 0 < N := by omega
  obtain ⟨k, hk⟩ : ∃ k, k = (g + 1) * N ^ 2 := ⟨_, rfl⟩
  have r0 : (g + 1) * N ≠ 0 := by positivity
  let E : (Fin (g + 1) → Fin k) → Fin (g + 2) →₀ ℕ := fun a =>
    Finsupp.equivFunOnFinite.symm (Fin.cons ((g + 1) * k - ∑ i, (a i : ℕ)) fun i => (a i : ℕ))
  have Ei : Function.Injective E := fun a b h => funext fun i => Fin.ext (by
    simpa [E] using DFunLike.congr_fun h i.succ)
  have Ed : ∀ a, (E a).degree = ((g + 1) * N) ^ 2 := fun a => by
    have : ∑ i, (a i : ℕ) ≤ (g + 1) * k := by
      simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => (a i).2.le
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ, show ((g + 1) * N) ^ 2 = (g + 1) * k by rw [hk]; ring]
    simp only [E, Finsupp.equivFunOnFinite_symm_apply_apply, Fin.cons_zero, Fin.cons_succ]
    omega
  let J := Fintype.linearCombination ℂ fun a => (MvPolynomial.monomial (E a) (1 : ℂ))
  have hJ : ∀ a, (MvPolynomial.rename t (J a)).IsHomogeneous (((g + 1) * N) ^ 2) := fun a => by
    refine MvPolynomial.IsHomogeneous.rename_isHomogeneous ?_
    simp only [J, Fintype.linearCombination_apply, MvPolynomial.smul_monomial]
    exact MvPolynomial.IsHomogeneous.sum _ _ _ fun b _ => MvPolynomial.isHomogeneous_monomial _ (Ed b)
  let L := LinearMap.codRestrict _ (LinearMap.pi fun x : Vr g => (MvPolynomial.aeval (Xv Ω ((((g + 1) * N : ℕ) : ℝ)⁻¹ • x))).toLinearMap ∘ₗ
    (MvPolynomial.rename t).toLinearMap ∘ₗ J) fun a => form_mem hF s r0 (hJ a)
  have := Module.Finite.span_of_finite ℂ (Set.finite_range fun a : Fin (g + g) → Fin (4 * ((g + 1) * N)) => tr (rr (4 * ((g + 1) * N)) (iz a)) (thetaConstantWithChar Ω))
  have lt : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (lt_of_le_of_lt (finrank_range_le_card _) (by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_fin]
    rw [pow_add, ← mul_pow, show 4 * ((g + 1) * N) * (4 * ((g + 1) * N)) = 16 * (g + 1) * k by rw [hk]; ring, mul_pow, pow_succ' k]
    exact Nat.mul_lt_mul_of_pos_right (hN.trans_le (by nlinarith)) (by subst hk; positivity)))
  obtain ⟨a, ha, a0⟩ := (Submodule.ne_bot_iff _).mp lt
  refine ⟨J a, fun h => a0 (funext fun b => ?_), ⟨_, hJ a⟩, fun x => ?_⟩
  · have : (J a).coeff (E b) = 0 := by simp [h]
    simpa [J, Fintype.linearCombination_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Ei.eq_iff] using this
  · rw [← inv_smul_smul₀ (Nat.cast_ne_zero (R := ℝ).2 r0) x]
    exact congrFun (congrArg Subtype.val (LinearMap.mem_ker.mp ha)) _

end MumfordTateTateForms.LG.LevelRing.H
