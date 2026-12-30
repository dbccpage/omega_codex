import Gln.Functoriality.SmallRank.AutomorphicForms.ThetaSeries.WeilRepresentation
import Gln.Functoriality.SmallRank.LFunctions.Unfolding.ContragredientInvolution
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.AdelicThetaCover
open AdelicSymplecticBasics GlobalWeilRepresentation
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n}
theorem exists_real_place_one_le_abs_of_integral {x : F} (hx : x ≠ 0) (h : ∀ v : Pl F, ‖toV v x‖ ≤ 1) : ∃ w, 1 ≤ |re w x| := by
  by_contra! hw
  have h0 := prod_formula (S0 := ∅) hx
  have h1 : ∏ w, |re w x| < ∏ _w : InfinitePlace F, (1 : ℝ) :=
    Finset.prod_lt_prod_of_nonempty₀ (fun w _ => abs_pos.2 ((map_ne_zero _).2 hx)) (fun w _ => hw w)
      Finset.univ_nonempty
  have h2 : finiteAdelicAbs F ∅ (toFiniteAdelesAway F ∅ x) ≤ 1 := (finprod_induction (fun r : ℝ => 0 ≤ r ∧ r ≤ 1) ⟨zero_le_one, le_rfl⟩
    (fun a b ha hb => ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩)
    fun v => ⟨norm_nonneg _, h v.1⟩).2
  have h3 : semilocalAbs F ∅ (toSemilocalRing F ∅ x) = ∏ w, |re w x| := by simp [semilocalAbs]; rfl
  have h4 : 0 ≤ ∏ w, |re w x| := by positivity
  rw [h3] at h0; rw [Finset.prod_const_one] at h1; nlinarith
theorem exists_bump (n : ℕ) : ∃ Φ : SchwartzMap (Fin n → ℝ) ℂ, Φ 0 = 1 ∧ ∀ x, Φ x ≠ 0 → ‖x‖ < 1 := by
  let b : ContDiffBump (0 : Fin n → ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have h : HasCompactSupport (Complex.ofRealCLM ∘ b) := b.hasCompactSupport.comp_left rfl
  refine ⟨h.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff), ?_, fun x hx => ?_⟩
  · change ((b 0 : ℝ) : ℂ) = 1
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))]; rfl
  · have : x ∈ Function.support b := fun e => hx (by change ((b x : ℝ) : ℂ) = 0; rw [e]; rfl)
    rw [b.support_eq] at this
    simpa using this
theorem norm_le_one_of_integerIndicator_ne_zero {v : Pl F} {x} (h : integralVectorIndicator n v x ≠ 0) (i) : ‖x i‖ ≤ 1 := by
  unfold integralVectorIndicator at h
  split_ifs at h with h'
  · exact (norm_le_pi_norm x i).trans h'
  · exact absurd rfl h
variable (C M) in
theorem theta_ne : ∃ ΦR Φ, IsPureSchwartzTensor Φ ∧ theta C M ΦR Φ 1 = 1 := by
  obtain ⟨b, b0, hb⟩ := exists_bump n
  have hp : IsPureSchwartzTensor (S0 := S0) fun v => integralIndicatorSchwartz n v.1 := .of_forall fun _ => rfl
  refine ⟨(fun _ => b, fun v => integralIndicatorSchwartz n v.1), fun v => integralIndicatorSchwartz n v.1, hp, ?_⟩
  have e : ∀ r, ωH C M (fun _ => b, fun v => integralIndicatorSchwartz n v.1) (fun v => integralIndicatorSchwartz n v.1) 1 r =
      ((∏ w, b fun i => re w (r i)) * ∏ v : S0, integralVectorIndicator n v.1 fun i => toV v.1 (r i)) *
        ∏ᶠ v : Pf F S0, integralVectorIndicator n v.1 fun i => toV v.1 (r i) := fun r => by
    simp [ωH, ωR, integralIndicatorSchwartz]
  rw [theta, tsum_eq_single 0 fun r hr => ?_, e]
  · simp [integralVectorIndicator, show (fun _ => (0 : ℝ)) = (0 : Fin n → ℝ) from rfl, b0, pi_norm_le_iff_of_nonneg]
  · by_contra h
    rw [e] at h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hr
    obtain ⟨w, hw⟩ := exists_real_place_one_le_abs_of_integral hi fun v => by
      by_cases hv : v ∈ S0
      · exact norm_le_one_of_integerIndicator_ne_zero (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul (left_ne_zero_of_mul h)) ⟨v, hv⟩
          (Finset.mem_univ _)) i
      · refine norm_le_one_of_integerIndicator_ne_zero (x := fun i => toV v (r i)) (fun h0 => right_ne_zero_of_mul h ?_) i
        refine finprod_eq_zero _ ⟨v, hv⟩ h0 ((ae_vec r).mono fun v h => ?_)
        exact if_pos h
    have := hb _ (Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul (left_ne_zero_of_mul h)) w (Finset.mem_univ _))
    exact absurd ((norm_le_pi_norm _ i).trans_lt this) (not_lt.2 hw)
variable {ΦR : C.S} {Φ : ∀ v : Pf F S0, SchwartzBruhatSpace n v.1}
theorem theta_Z (hΦ : IsPureSchwartzTensor Φ) {z : AdelicMetaplecticGroup C M} {e} (h : IsKernelSign C M z e) (x : AdelicMetaplecticGroup C M) :
    theta C M ΦR Φ (z * x) = e * theta C M ΦR Φ x := by
  simp only [theta, ωH_Z hΦ h, tsum_mul_left]
theorem theta_n (hΦ : IsPureSchwartzTensor Φ) (b : Sym n F) (x : AdelicMetaplecticGroup C M) :
    theta C M ΦR Φ (nH C M (ιG S0 (nS b)) * x) = theta C M ΦR Φ x := by simp only [theta, ωH_n hΦ]
def vmE (a : GL (Fin n) F) : (Fin n → F) ≃ (Fin n → F) where
  toFun r := r ᵥ* a.val
  invFun r := r ᵥ* (a⁻¹).val
  left_inv r := by simp
  right_inv r := by simp
theorem theta_m (hΦ : IsPureSchwartzTensor Φ) (a : GL (Fin n) F) (x : AdelicMetaplecticGroup C M) :
    theta C M ΦR Φ (mH C M (rationalToAdelicGL₃ a) * x) = (γH C M (rationalToAdelicGL₃ a))⁻¹ * theta C M ΦR Φ x := by
  simp only [theta, ωH_m hΦ, tsum_mul_left]
  exact congrArg _ ((vmE a).tsum_eq (ωH C M ΦR Φ x))
theorem isKernelSign_leviLift_one : IsKernelSign C M (mH C M 1) (γH C M 1) ∧ γH C M 1 * γH C M 1 = 1 := by
  obtain ⟨e, he⟩ := exists_isKernelSign (z := mH C M 1) (by rw [metaplecticProjection_leviLift, adelicSiegelLevi_one])
  obtain ⟨ΦR, Φ, hΦ, h⟩ := theta_ne C M
  have := theta_m (ΦR := ΦR) hΦ 1 (1 : AdelicMetaplecticGroup C M)
  rw [rationalGL_one, theta_Z hΦ he, h, mul_one, mul_one] at this
  have h2 := isKernelSign_mul_self he
  have : γH C M 1 = e := by rw [← inv_inv (γH C M 1), ← this]; exact inv_eq_of_mul_eq_one_left h2
  rw [this]; exact ⟨he, h2⟩
variable {ε : AdelicMetaplecticGroup C M → ℂ}
theorem eps_eq (hε : IsEps C M ε) {γ : AdelicMetaplecticGroup C M} (hγ : prH C M γ ∈ ΓG S0 n) {c : ℂ}
    (h : ∀ ΦR Φ, IsPureSchwartzTensor Φ → theta C M ΦR Φ γ = c * theta C M ΦR Φ 1) : ε γ = c := by
  obtain ⟨ΦR, Φ, hΦ, h1⟩ := theta_ne C M
  have := (hε γ hγ).2 ΦR Φ 1 hΦ
  rw [mul_one, h _ _ hΦ, h1] at this; simpa using this.symm
theorem eps_sq (hε : IsEps C M ε) {γ : AdelicMetaplecticGroup C M} (hγ : prH C M γ ∈ ΓG S0 n) : ε γ * ε γ = 1 := by
  rcases (hε γ hγ).1 with h | h <;> simp [h]
theorem eps_mul (hε : IsEps C M ε) {γ γ' : AdelicMetaplecticGroup C M} (hγ : prH C M γ ∈ ΓG S0 n) (hγ' : prH C M γ' ∈ ΓG S0 n) :
    ε (γ * γ') = ε γ * ε γ' := eps_eq hε (by rw [metaplecticProjection_mul]; exact mul_mem hγ hγ') fun ΦR Φ hΦ => by
  rw [(hε γ hγ).2 _ _ _ hΦ, mul_assoc, ← (hε γ' hγ').2 _ _ _ hΦ, mul_one]
theorem eps_Z (hε : IsEps C M ε) {z e} (h : IsKernelSign C M z e) : ε z = e :=
  eps_eq hε (by rw [h.1]; exact one_mem _) fun ΦR Φ hΦ => by rw [← theta_Z hΦ h, mul_one]
theorem eps_n (hε : IsEps C M ε) (b : Sym n F) : ε (nH C M (ιG S0 (nS b))) = 1 :=
  eps_eq hε (by rw [metaplecticProjection_unipotentLift (rationalEmbedding_mem_adelicUnipotentRadicalSp.2 (mem_siegelRadical_iff.2 ⟨b, rfl⟩))]; exact mem_ΓG.2 ⟨_, rfl⟩) fun ΦR Φ hΦ => by
    rw [one_mul, ← theta_n hΦ b 1, mul_one]
theorem eps_m (hε : IsEps C M ε) (a : GL (Fin n) F) : ε (mH C M (rationalToAdelicGL₃ a)) = γH C M (rationalToAdelicGL₃ a) := by
  have hm : prH C M (mH C M (rationalToAdelicGL₃ a)) ∈ ΓG S0 n := by rw [metaplecticProjection_leviLift, mA_ratGL_eq_siegelLevi]; exact mem_ΓG.2 ⟨_, rfl⟩
  have : ε (mH C M (rationalToAdelicGL₃ a)) = (γH C M (rationalToAdelicGL₃ a))⁻¹ := eps_eq hε hm fun ΦR Φ hΦ => by
    rw [← theta_m hΦ, mul_one]
  have h2 := eps_sq hε hm
  rw [← inv_inv (γH _ _ _), ← this]; exact eq_inv_of_mul_eq_one_left h2
variable {l : LeviMeasureData F S0 n}
theorem sec_rat (hn : 1 ≤ n) (hε : IsEps C M ε) {ρ du f} (hρ : l.Cusp ρ) (hf : Sec C M ρ du f) {γ : AdelicMetaplecticGroup C M}
    {a b} (hγ : prH C M γ = ιG S0 (mS a * nS b)) (x) : f (γ * x) = ε γ * f x := by
  have hu : ιG S0 (nS b) ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n) := rationalEmbedding_mem_adelicUnipotentRadicalSp.2 (mem_siegelRadical_iff.2 ⟨b, rfl⟩)
  have hm : prH C M (mH C M (rationalToAdelicGL₃ a)) ∈ ΓG S0 n := by rw [metaplecticProjection_leviLift, mA_ratGL_eq_siegelLevi]; exact mem_ΓG.2 ⟨_, rfl⟩
  have hu' : prH C M (nH C M (ιG S0 (nS b))) ∈ ΓG S0 n := by rw [metaplecticProjection_unipotentLift hu]; exact mem_ΓG.2 ⟨_, rfl⟩
  obtain ⟨z, e, hz, rfl⟩ := lift_eq (x := γ) (y := mH C M (rationalToAdelicGL₃ a) * nH C M (ιG S0 (nS b)))
    (by rw [hγ, metaplecticProjection_mul, metaplecticProjection_leviLift, metaplecticProjection_unipotentLift hu, mA_ratGL_eq_siegelLevi, ιG_mul])
  rw [eps_mul hε (by rw [hz.1]; exact one_mem _) (by rw [metaplecticProjection_mul]; exact mul_mem hm hu'), eps_mul hε hm hu',
    eps_Z hε hz, eps_n hε, eps_m hε, mul_one, mul_assoc, hf.1.1 _ _ _ hz, mul_assoc, mul_assoc,
    ← hf.2.2.1 _ hu x]
  obtain ⟨φ, hφ, h⟩ := hf.2.2.2 (nH C M (ιG S0 (nS b)) * x)
  have h1 := h 1
  have h3 : ∀ c : GL (Fin n) F, ex φ (if du then (starGL (rationalToAdelicGL₃ c : AdelicGL F S0 _).1, starGL (rationalToAdelicGL₃ c : AdelicGL F S0 _).2)
      else rationalToAdelicGL₃ c) = ex φ 1 := fun c => by
    split_ifs
    · exact (congrArg (ex φ) (E6.adelicContragredient_rational c)).trans
        ((congrArg _ (mul_one _).symm).trans (E6.ex_rat hn hρ hφ (starGL c) 1))
    · simpa using E6.ex_rat hn hρ hφ c 1
  rw [hf.1.1 _ _ _ isKernelSign_leviLift_one.1, ← rationalGL_one, h3, adelicAbsDet_rationalGL, Real.one_rpow, Complex.ofReal_one, mul_one] at h1
  rw [h, h3, adelicAbsDet_rationalGL, Real.one_rpow, Complex.ofReal_one, mul_one, mul_left_cancel₀ (γH_ne _) h1]
theorem stCov (hn : 1 ≤ n) (hε : IsEps C M ε) : StCov ψ M C l ε := by
  refine ⟨metaplecticProjection_lift, metaplecticProjection_leviLift, fun _ => metaplecticProjection_unipotentLift, fun a _ hu => adelicHeight_siegelParabolic_mul a hu, fun g _ => adelicHeight_mul_of_mem_KA g, adelicHeight_eq_semilocal_mul_finprod, continuous_adelicHeight,
    fun _ => exists_isKernelSign, fun ρ du f s γ x hρ hf ⟨a, b, h⟩ => ?_⟩
  rw [fl, fl, sec_rat hn hε hρ hf h, metaplecticProjection_mul, h, ιG_mul, ← mA_ratGL_eq_siegelLevi,
    adelicHeight_siegelParabolic_mul _ (rationalEmbedding_mem_adelicUnipotentRadicalSp.2 (mem_siegelRadical_iff.2 ⟨b, rfl⟩)), adelicAbsDet_rationalGL, one_mul]; ring
end SymplecticTransfer.AdelicThetaCover
