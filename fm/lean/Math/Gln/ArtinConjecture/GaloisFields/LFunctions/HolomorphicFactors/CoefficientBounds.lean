import Gln.ArtinConjecture.GaloisFields.LFunctions.HolomorphicFactors.PrimeSeries
set_option autoImplicit false
open Filter Complex
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.FactorsWithoutClearing
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.A9 ArtinGalois.HankelTransformContinuation ArtinGalois.BadPairingLineShift

theorem eta_norm (ν : ℝ) : ‖(η₀ ν : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, η₀, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

section cut
variable {B : Base}

theorem cutE_eq_finite_sum (hfin : ∀ Y : ℝ, {μ : B.P →₀ ℕ | (len μ : ℝ) ≤ Y}.Finite) (Y : ℝ) (hY : 1 ≤ Y)
    (l : B.P → ℂ) : lengthTruncatedExponential l Y =
      ∑ μ ∈ (hfin (Real.exp 1 * Y)).toFinset, (η₀ (Real.log (len μ / Y)) : ℂ) * mono l μ / fact μ := by
  refine finsum_eq_sum_of_support_subset _ fun μ hμ => ?_
  rw [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  by_contra hne
  push Not at hne
  refine hμ ?_
  have h : 1 ≤ Real.log (len μ / Y) := by
    rw [← Real.log_exp 1]
    refine Real.log_le_log (Real.exp_pos 1) ?_
    rw [le_div_iff₀ (by linarith)]; exact hne.le
  simp [η₀, Real.smoothTransition.zero_of_nonpos (show 1 - Real.log (len μ / Y) ≤ 0 by linarith)]

theorem numReg_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hfin : ∀ Y : ℝ, {μ : B.P →₀ ℕ | (len μ : ℝ) ≤ Y}.Finite) {Y : ℝ} (hY : 1 ≤ Y)
    {a a' : E → B.P → ℂ} (ha : ∀ p, Differentiable ℂ fun e => a e p)
    (ha' : ∀ p, Differentiable ℂ fun e => a' e p) :
    Differentiable ℂ fun e => numReg (a e) (a' e) Y := by
  simp only [numReg, cutE_eq_finite_sum hfin Y hY, pw, mono, Finsupp.prod]
  simp only [div_eq_mul_inv]
  refine Differentiable.fun_sum fun μ _ => ((differentiable_const _).mul ?_).mul_const _
  generalize μ.support = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert q s hq ih =>
    simp only [Finset.prod_insert hq]
    exact (((ha q).mul (ha' (bar q))).pow _).mul ih

theorem numReg_bd (hB : B.toPlaces.HasBoundedNormMultiplicity) (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hTr : ArtinGalois.MeanValueSeriesProperties.Triv) (M : ℝ) :
    ∃ K : ℝ, ∀ (a a' : B.P → ℂ) (Y : ℝ), 1 ≤ Y → (∀ p, ‖a p‖ ≤ M) → (∀ p, ‖a' p‖ ≤ M) →
      ‖numReg a a' Y‖ ≤ K * Y ^ 2 := by
  obtain ⟨K, hK⟩ := hTr B.toPlaces hB (max M (M * M)) 0 1 le_rfl one_pos
  refine ⟨K * Real.exp 1 ^ 2, fun a a' Y hY ha ha' => ?_⟩
  have hfin := fun Y => ((hM B.toPlaces hB).2.1 Y).2
  have hl : ∀ p, ‖(0 : B.P → ℂ) p‖ ≤ max M (M * M) ∧
      ‖pw a a' p‖ ≤ max M (M * M) * (nm p : ℝ) ^ (0 : ℝ) := fun p => by
    have h0 : 0 ≤ M := (norm_nonneg _).trans (ha p)
    refine ⟨by simp [h0], ?_⟩
    rw [Real.rpow_zero, mul_one, pw, norm_mul]
    exact (mul_le_mul (ha p) (ha' _) (norm_nonneg _) h0).trans (le_max_right _ _)
  have hY' : 1 ≤ Real.exp 1 * Y := one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) hY
  have h := (hK 0 (pw a a') (Real.exp 1 * Y) (hfin (Real.exp 1 * Y)).toFinset hY' hl
    (fun μ hμ => by simpa using hμ)).2
  rw [numReg, cutE_eq_finite_sum hfin Y hY]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ => ?_)).trans (h.trans_eq ?_)
  · rw [norm_div, norm_mul, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (eta_norm _)) (Nat.cast_nonneg _)
  · rw [show (1 + 0 + 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring

end cut

section entries
variable {B : Base} (W : TowerWithFamilies B) {h : ℕ} (ψ : Fin h → Option B.Form)

def kap (v α : ℂ) (p : B.P) : ℂ := (nm p : ℂ) ^ v * (1 - (nm p : ℂ) ^ (-α))

def ent (v α : ℂ) (z : Fin h → ℂ) (p : B.P) : ℂ := az W ψ z p * kap v α p

def ent' (v α : ℂ) (z : Fin h → ℂ) (p : B.P) : ℂ :=
  (∑ a, dd W ψ a p * (nm p : ℂ) ^ (-z a)) * conj (kap v α (bar p))

theorem psi_eq (i : W.Fam) (y' : ℝ) (u : ℂ) (t : ArtinGalois.A9.LineParameters h) :
    ArtinGalois.CoefficientwiseIntegralClaims.Θψ W i ψ y' u t =
      ent W ψ (u + ArtinGalois.CoefficientwiseIntegralClaims.lυ W i y' u t) (ArtinGalois.CoefficientwiseIntegralClaims.lα W i y' t) (ArtinGalois.CoefficientwiseIntegralClaims.lz W i y' t) := by
  funext p
  simp only [ArtinGalois.CoefficientwiseIntegralClaims.Θψ, ent, kap, Pi.sub_apply, sh, neg_neg]
  ring

theorem st_ent (hbar : ∀ p : B.P, bar (bar p) = p ∧ nm (bar p) = nm p) (v α : ℂ) (z : Fin h → ℂ) :
    st (ent W ψ v α fun a => conj (z a)) = ent' W ψ v α z := by
  funext p
  simp only [st, ent, ent', az_apply_eq_sum_conj_dd, (hbar _).1, (hbar _).2, map_mul, map_sum, conj_nat,
    Complex.conj_conj, map_neg]

theorem ent_diff (hn : ∀ p : B.P, 2 ≤ nm p) (v α : ℂ) (p : B.P) :
    Differentiable ℂ (fun z => ent W ψ v α z p) ∧ Differentiable ℂ (fun z => ent' W ψ v α z p) := by
  have h0 : (nm p : ℂ) ≠ 0 := by have := hn p; exact Nat.cast_ne_zero.2 (by omega)
  have hc : ∀ a : Fin h, Differentiable ℂ fun z : Fin h → ℂ => (nm p : ℂ) ^ (-z a) := fun a =>
    Differentiable.const_cpow (by fun_prop) (Or.inl h0)
  simp only [ent, ent', az_apply_eq_sum_conj_dd]
  constructor <;> fun_prop

theorem kap_le {n : ℕ} (hn : 2 ≤ n) (p : B.P) (hp : nm p = n) {v α : ℂ} (hα : 0 ≤ α.re) :
    ‖kap v α p‖ ≤ 2 * (n : ℝ) ^ v.re := by
  rw [kap, norm_mul, hp, ArtinGaloisProofs.A6Triv.norm_nat_cpow _ hn, mul_comm]
  refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (by positivity)
  rw [norm_one, ArtinGaloisProofs.A6Triv.norm_nat_cpow _ hn]
  have : (n : ℝ) ^ (-α).re ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ n)) (by simpa using hα)
  linarith

theorem sum_le {K ϑ x : ℝ} {p : B.P} (hn : 2 ≤ nm p) (d : Fin h → ℂ)
    (hd : ∀ a, ‖d a‖ ≤ K * (nm p : ℝ) ^ (-ϑ)) (z : Fin h → ℂ) (hz : ∀ a, x ≤ (z a).re) :
    ‖∑ a, d a * (nm p : ℂ) ^ (-z a)‖ ≤ h * K * (nm p : ℝ) ^ (-ϑ - x) := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (K * (nm p : ℝ) ^ (-ϑ - x)) fun a _ => ?_).trans ?_)
  · have h1 : (1 : ℝ) ≤ nm p := by exact_mod_cast le_trans one_le_two hn
    rw [norm_mul, ArtinGaloisProofs.A6Triv.norm_nat_cpow _ hn, sub_eq_add_neg, Real.rpow_add (by linarith), ← mul_assoc]
    exact mul_le_mul (hd a) (Real.rpow_le_rpow_of_exponent_le h1 (by simpa using hz a)) (by positivity)
      ((norm_nonneg _).trans (hd a))
  · simp [mul_assoc]

theorem ent_bd (hbar : ∀ p : B.P, bar (bar p) = p ∧ nm (bar p) = nm p) (hn : ∀ p : B.P, 2 ≤ nm p)
    {K ϑ x : ℝ} (hK : 0 ≤ K) (hd : ∀ a p, ‖dd W ψ a p‖ ≤ K * (nm p : ℝ) ^ (-ϑ))
    {v α : ℂ} (hα : 0 ≤ α.re) (hv : v.re ≤ ϑ + x) {z : Fin h → ℂ} (hz : ∀ a, x ≤ (z a).re) (p : B.P) :
    ‖ent W ψ v α z p‖ ≤ 2 * h * K ∧ ‖ent' W ψ v α z p‖ ≤ 2 * h * K := by
  have h1 : (1 : ℝ) ≤ nm p := by exact_mod_cast le_trans one_le_two (hn p)
  have key : ∀ s k : ℂ, ‖s‖ ≤ h * K * (nm p : ℝ) ^ (-ϑ - x) → ‖k‖ ≤ 2 * (nm p : ℝ) ^ v.re →
      ‖s * k‖ ≤ 2 * h * K := fun s k hs hk => by
    rw [norm_mul]
    refine (mul_le_mul hs hk (norm_nonneg _) ((norm_nonneg _).trans hs)).trans ?_
    calc _ = 2 * h * K * (nm p : ℝ) ^ (-ϑ - x + v.re) := by rw [Real.rpow_add (by linarith)]; ring
      _ ≤ 2 * h * K * 1 := by
          gcongr
          exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
      _ = _ := mul_one _
  refine ⟨key _ _ ?_ (kap_le (hn p) p rfl hα), key _ _ (sum_le (hn p) _ (fun a => hd a p) z hz) ?_⟩
  · rw [az_apply_eq_sum_conj_dd]
    refine sum_le (hn p) _ (fun a => ?_) z hz
    rw [Complex.norm_conj]; simpa [(hbar p).2] using hd a (bar p)
  · rw [Complex.norm_conj]; exact kap_le (hn p) (bar p) (hbar p).2 hα

theorem phi_bd {i : W.Fam} {y' K ϑ : ℝ} (hn : ∀ p : B.P, 2 ≤ nm p) (hK : 0 ≤ K) (hϑ : 0 ≤ ϑ)
    (hd : ∀ p, ‖W.φ p‖ ≤ K * (nm p : ℝ) ^ (-ϑ)) (hy : 0 ≤ y') (hι : 0 ≤ W.ι i) (u : ℂ) (t : ArtinGalois.A9.LineParameters h)
    (p : B.P) : ‖ArtinGalois.CoefficientwiseIntegralClaims.Θφ W i y' u t p‖ ≤ 2 * K ∧ ‖st (ArtinGalois.CoefficientwiseIntegralClaims.Θφ W i y' u t) p‖ ≤ 2 * K := by
  have h : ∀ p : B.P, ‖ArtinGalois.CoefficientwiseIntegralClaims.Θφ W i y' u t p‖ ≤ 2 * K := fun p => by
    have h1 : (1 : ℝ) ≤ nm p := by exact_mod_cast le_trans one_le_two (hn p)
    have e : ArtinGalois.CoefficientwiseIntegralClaims.Θφ W i y' u t p =
        W.φ p * kap (-(u + ArtinGalois.CoefficientwiseIntegralClaims.lυ W i y' u t)) (ArtinGalois.CoefficientwiseIntegralClaims.lα W i y' t) p := by
      simp only [ArtinGalois.CoefficientwiseIntegralClaims.Θφ, kap, Pi.sub_apply, sh]; ring
    rw [e, norm_mul, mul_comm 2 K]
    refine mul_le_mul ((hd p).trans ?_) ((kap_le (hn p) p rfl ?_).trans ?_) (norm_nonneg _) hK
    · exact mul_le_of_le_one_right hK (Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith))
    · simp [ArtinGalois.CoefficientwiseIntegralClaims.lα]; linarith
    · refine mul_le_of_le_one_right two_pos.le (Real.rpow_le_one_of_one_le_of_nonpos h1 ?_)
      simp [ArtinGalois.CoefficientwiseIntegralClaims.lυ]; linarith
  exact ⟨h p, by simpa [st] using h (bar p)⟩

end entries
end ArtinGaloisProofs.FactorsWithoutClearing
