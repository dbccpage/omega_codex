import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaSeries.DescentOfRelations
import Gln.AbelianVarieties.MumfordTate.TateForms.ModuliSpaces.SiegelHodgeLocus.SubexponentialGrowth

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.D
variable {g : ℕ} {σ : Type}

theorem count {ι M : Type} [Fintype ι] [DecidableEq ι] [Finite M] (n c : ℕ) (hn : Fintype.card ι = n)
    (θ : M → Fin (n + 2) → MvPowerSeries ι ℂ) : ∃ (e : ℕ) (Q : MP (Fin (n + 2)) ℂ), e ≠ 0 ∧ Q ≠ 0 ∧ Q.IsHomogeneous e ∧
      ∀ μ d, dg d < c * e → MvPowerSeries.coeff d (MvPolynomial.aeval (θ μ) Q) = 0 := by
  classical
  have := Fintype.ofFinite M
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card M * (c * (n + 1)) ^ n < k := ⟨_, Nat.lt_succ_self _⟩
  have k0 : 0 < k := by omega
  let E : (Fin (n + 1) → Fin k) → Fin (n + 2) →₀ ℕ := fun a =>
    Finsupp.equivFunOnFinite.symm (Fin.cons ((n + 1) * k - ∑ i, (a i : ℕ)) fun i => (a i : ℕ))
  have Ei : Function.Injective E := fun a b h => funext fun i => Fin.ext (by
    simpa [E] using DFunLike.congr_fun h i.succ)
  have Ed : ∀ a, (E a).degree = (n + 1) * k := fun a => by
    have : ∑ i, (a i : ℕ) ≤ (n + 1) * k := by
      simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => (a i).2.le
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ]
    simp only [E, Finsupp.equivFunOnFinite_symm_apply_apply, Fin.cons_zero, Fin.cons_succ]
    omega
  let J := Fintype.linearCombination ℂ fun a => (MvPolynomial.monomial (E a) (1 : ℂ))
  let L : ((Fin (n + 1) → Fin k) → ℂ) →ₗ[ℂ] (M × (ι → Fin (c * ((n + 1) * k))) → ℂ) := LinearMap.pi fun x =>
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun p => (x.2 p : ℕ)) ∘ₗ (MvPolynomial.aeval (θ x.1)).toLinearMap ∘ₗ J
  have lt : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hn]
    rw [← mul_assoc c, mul_pow, ← mul_assoc, pow_succ' k]
    exact Nat.mul_lt_mul_of_pos_right hk (by positivity))
  obtain ⟨a, ha, a0⟩ := (Submodule.ne_bot_iff _).mp lt
  refine ⟨(n + 1) * k, J a, by positivity, fun h => a0 (funext fun b => ?_), ?_, fun μ d hd => ?_⟩
  · have : (J a).coeff (E b) = 0 := by simp [h]
    simpa [J, Fintype.linearCombination_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Ei.eq_iff] using this
  · simp only [J, Fintype.linearCombination_apply, MvPolynomial.smul_monomial]
    exact MvPolynomial.IsHomogeneous.sum _ _ _ fun b _ => MvPolynomial.isHomogeneous_monomial _ (Ed b)
  · have := congrFun (LinearMap.mem_ker.mp ha) (μ, fun p => ⟨d p,
      (Finset.single_le_sum (f := fun p => d p) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)).trans_lt hd⟩)
    simpa [L] using this

theorem eval_smul [Fintype σ] {Q : MP σ ℂ} {e} (h : Q.IsHomogeneous e) (κ : ℂ) (x : σ → ℂ) :
    MvPolynomial.eval (κ • x) Q = κ ^ e * MvPolynomial.eval x Q := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i, d i = e := by
    rw [← h (MvPolynomial.mem_support_iff.mp hd), ← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]; rfl
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring

theorem strip (g : ℕ) (C : ℝ) : ∃ H y : ℝ, 1 ≤ H ∧ 0 < y ∧ ∀ u : Mat ℂ g, AH.Red C u → ∀ t : ℝ,
    Sieg (u + MatrixOfPairWeights fun _ => t - y * I) ∧ Reg H (u + MatrixOfPairWeights fun _ => t - y * I) := by
  set K := nm (MatrixOfPairWeights fun _ : UnorderedIndexPair g => I) with hK
  have K0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have c1 : 1 ≤ C ^ 2 + 1 := by nlinarith [sq_nonneg C]
  obtain ⟨y, y0, hy⟩ : ∃ y : ℝ, 0 < y ∧ 2 * (C ^ 2 + 1) * y * K ≤ 1 := by
    refine ⟨1 / (2 * (C ^ 2 + 1) * K + 1), by positivity, ?_⟩
    rw [mul_right_comm, mul_one_div, div_le_one (by positivity)]; linarith
  refine ⟨2 * (C ^ 2 + 1), y, by linarith, y0, fun u hu t => ?_⟩
  have r : Reg (2 * (C ^ 2 + 1)) (u + MatrixOfPairWeights fun _ => t - y * I) := fun v => by
    have h1 := reg_mono_of_le (sq_nonneg C) (le_add_of_nonneg_right zero_le_one) hu.reg v
    have h2 := (abs_le.mp (abs_im_quadratic_form_le (MatrixOfPairWeights fun _ : UnorderedIndexPair g => I) v)).2
    rw [Matrix.map_add _ (by simp), add_mulVec, dotProduct_add, symmMatrixOfPairs_im, hasCoordinates_symmetricMatrix, ← Finset.mul_sum]
    rw [symmMatrixOfPairs_im, hasCoordinates_symmetricMatrix, ← Finset.mul_sum, ← hK, I_im, one_mul] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * (C ^ 2 + 1) * y)
    have h4 := mul_le_mul_of_nonneg_right hy (real_dotProduct_self_nonneg v)
    have : ((t : ℂ) - y * I).im = -y := by simp
    rw [this]
    nlinarith
  refine ⟨sieg_of (hu.1.1.add (symmMatrixOfPairs_isSymm _)) fun v hv => ?_, r⟩
  have : 0 < v ⬝ᵥ v := (real_dotProduct_self_nonneg v).lt_of_ne' (mt dotProduct_self_eq_zero.mp hv)
  exact pos_of_mul_pos_left (b := 2 * (C ^ 2 + 1)) (by linarith [r v]) (by linarith)

theorem one_le_sup (hS : Stk) {u : Mat ℂ g} (h : Sieg u) : 1 ≤ AH.sup u := by
  obtain ⟨x, hx⟩ := (hS.facts g).big u h
  obtain ⟨H, hH, hr⟩ := h.exists_reg
  obtain ⟨C, -, hC⟩ := norm_thetaSeries_le_mul_pow g
  exact le_ciSup_of_le ⟨C * H ^ g, by rintro _ ⟨x, rfl⟩; exact hC H u x hH hr⟩ x hx

theorem expCoordinates_add_const (w : UnorderedIndexPair g → ℂ) (τ : ℂ) : expCoordinates (w + fun _ => τ) = exp (Real.pi * I * τ / 16) • expCoordinates w := by
  funext p
  simp only [expCoordinates, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← exp_add]
  congr 1; ring

abbrev NullValueDependenceAux := {z : ℂ // z ^ 32 = 1}
instance : Finite NullValueDependenceAux := by
  refine Set.Finite.to_subtype (s := {z : ℂ | z ^ 32 = 1}) ?_
  refine (Polynomial.nthRootsFinset 32 (1 : ℂ)).finite_toSet.subset fun z hz => ?_
  exact (Polynomial.mem_nthRootsFinset (by norm_num) 1).mpr hz

def pt (μ : σ → CharacteristicVector₂ (g + g) × NullValueDependenceAux) (Ω : Mat ℂ g) : σ → ℂ := fun s => (μ s).2 * nul Ω (μ s).1
def ser (μ : σ → CharacteristicVector₂ (g + g) × NullValueDependenceAux) (s : σ) : MvPowerSeries (UnorderedIndexPair g) ℂ := algebraMap ℂ _ (μ s).2 * th (μ s).1

theorem rep_pt (μ : σ → CharacteristicVector₂ (g + g) × NullValueDependenceAux) (Q : MP σ ℂ) {Ω : Mat ℂ g} {w} (h : Sieg Ω) (c : Co Ω w) :
    Rep (MvPolynomial.aeval (ser μ) Q) (expCoordinates w) (MvPolynomial.eval (pt μ Ω) Q) :=
  rep_aeval (fun s => (rep_C _ _).mul (rep_th _ h c)) Q

theorem gain (μ : σ → CharacteristicVector₂ (g + g) × NullValueDependenceAux) (Q : MP σ ℂ) {u : Mat ℂ g} {y G : ℝ} {m : ℕ} (y0 : 0 < y) (hu : Sieg u)
    (h0 : ∀ d, dg d < m → MvPowerSeries.coeff d (MvPolynomial.aeval (ser μ) Q) = 0)
    (h : ∀ t : ℝ, Sieg (u + MatrixOfPairWeights fun _ => t - y * I) ∧ ‖MvPolynomial.eval (pt μ (u + MatrixOfPairWeights fun _ => t - y * I)) Q‖ ≤ G) :
    ‖MvPolynomial.eval (pt μ u) Q‖ ≤ Real.exp (-(Real.pi * y / 16)) ^ m * G := by
  obtain ⟨w, c⟩ := exists_co u
  have pi0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have n0 : ‖exp (Real.pi * I * (y * I) / 16)‖ = Real.exp (-(Real.pi * y / 16)) := by
    rw [norm_exp]; congr 1; simp [neg_div]
  rw [← n0]
  refine schwarz (z := expCoordinates (w + fun _ => -(y * I))) h0 (fun q hq => ?_) ?_ ?_
  · obtain ⟨a, rfl⟩ := (norm_eq_one_iff q).mp hq
    refine ⟨_, ?_, (h (16 * a / Real.pi)).2⟩
    convert rep_pt μ Q (h (16 * a / Real.pi)).1 (c.add (hasCoordinates_symmetricMatrix _)) using 1
    rw [expCoordinates_add_const, expCoordinates_add_const, smul_smul, ← exp_add]
    congr 2; push_cast; field_simp; ring
  · rw [n0, Real.exp_le_one_iff, neg_nonpos]; positivity
  · convert rep_pt μ Q hu c using 1
    rw [expCoordinates_add_const, smul_smul, ← exp_add]
    simp [neg_div]

theorem move (hS : Stk) (hT : TrnRow) {C : ℝ} (hC : AH.HasRed g C) (μ : σ → CharacteristicVector₂ (g + g) × NullValueDependenceAux) {Ω : Mat ℂ g} (h : Sieg Ω) :
    ∃ (u : Mat ℂ g) (μ' : _) (κ : ℂ), AH.Red C u ∧ ‖κ‖ ≤ AH.sup Ω ∧ pt μ Ω = κ • pt μ' u := by
  obtain ⟨U, u, A, hU, hu, hA⟩ := hC Ω h
  obtain ⟨π, ζ, h1, h2⟩ := hT g U hU
  obtain ⟨κ, h3, h4⟩ := h2 Ω u A hA
  refine ⟨u, fun s => (π (μ s).1, ⟨(μ s).2 * ζ (μ s).1, by rw [mul_pow, (μ s).2.2, (h1 _).1, one_mul]⟩), κ, hu, ?_, ?_⟩
  · rw [h3]; exact le_mul_of_one_le_right (norm_nonneg _) (one_le_sup hS hu.1)
  · funext s
    simp only [pt, h4, Pi.smul_apply, smul_eq_mul]; ring

theorem dep_C (hS : Stk) (hT : TrnRow) (g : ℕ) : ∃ (e : ℕ) (Q : MP (Fin (dm g + 2)) ℂ), Q ≠ 0 ∧ Q.IsHomogeneous e ∧
    ∀ μ (Ω : Mat ℂ g), Sieg Ω → MvPolynomial.eval (pt μ Ω) Q = 0 := by
  obtain ⟨C, hC⟩ := hS.red g
  obtain ⟨H, y, hH, y0, hy⟩ := strip g C
  obtain ⟨B, B0, hB⟩ : ∃ B : ℝ, 0 < B ∧ ∀ (Ω : Mat ℂ g) x, Reg H Ω → ‖thetaConstantWithChar Ω x‖ ≤ B := by
    obtain ⟨C, c1, hC⟩ := norm_thetaSeries_le_mul_pow g
    exact ⟨C * H ^ g, by positivity, fun Ω x => hC H Ω x hH⟩
  set ρ := Real.exp (-(Real.pi * y / 16)) with hρ
  have ρ0 : 0 < ρ := Real.exp_pos _
  have ρ1 : ρ < 1 := by rw [hρ, Real.exp_lt_one_iff, neg_lt_zero]; positivity
  obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < 1 / B) ρ1
  rw [lt_div_iff₀ B0] at hc
  obtain ⟨e, Q, e0, Q0, hQ, h0⟩ := count (ι := UnorderedIndexPair g) (dm g) c
    (by rw [Sym2.card, Nat.choose_two_right, Fintype.card_fin, Nat.add_sub_cancel, mul_comm]) ser
  let Cl : ℝ → Prop := fun G => ∀ μ (Ω : Mat ℂ g), Sieg Ω → Reg H Ω → ‖MvPolynomial.eval (pt μ Ω) Q‖ ≤ G
  have st : ∀ G, Cl G → ∀ μ (Ω : Mat ℂ g), Sieg Ω → ‖MvPolynomial.eval (pt μ Ω) Q‖ ≤ AH.sup Ω ^ e * (ρ ^ (c * e) * G) := by
    intro G hG μ Ω h
    obtain ⟨u, μ', κ, hu, hκ, k⟩ := move hS hT hC μ h
    rw [k, eval_smul hQ, norm_mul, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hκ _)
      (gain μ' Q y0 hu.1 (h0 μ') fun t => ⟨(hy u hu t).1, hG _ _ (hy u hu t).1 (hy u hu t).2⟩)
      (norm_nonneg _) (pow_nonneg ((norm_nonneg _).trans hκ) _)
  obtain ⟨G, hG⟩ := (isCompact_closedBall (0 : Fin (dm g + 2) → ℂ) B).exists_bound_of_continuousOn
    (MvPolynomial.continuous_eval Q).continuousOn
  have G0 : 0 ≤ G := (norm_nonneg _).trans (hG 0 (Metric.mem_closedBall_self B0.le))
  have it : ∀ k : ℕ, Cl (((ρ ^ c * B) ^ e) ^ k * G) := by
    intro k
    induction k with
    | zero =>
      intro μ Ω _ hr
      rw [pow_zero, one_mul]
      refine hG _ (mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg B0.le).mpr fun s => ?_))
      rw [pt, norm_mul, norm_eq_one_of_pow_eq_one (μ s).2.2 (by norm_num), one_mul]
      exact hB Ω _ hr
    | succ k ih =>
      intro μ Ω h hr
      refine (st _ ih μ Ω h).trans ?_
      have : AH.sup Ω ^ e ≤ B ^ e :=
        pow_le_pow_left₀ (zero_le_one.trans (one_le_sup hS h)) (ciSup_le fun x => hB Ω x hr) _
      refine (mul_le_mul_of_nonneg_right this (by positivity)).trans_eq ?_
      rw [pow_succ, pow_mul, mul_pow (ρ ^ c) B e]; ring
  have z : Cl 0 := fun μ Ω h hr => by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ (ρ ^ c * B) ^ e)
      (pow_lt_one₀ (by positivity) hc e0)).mul_const G
    rw [zero_mul] at this
    exact ge_of_tendsto' this fun k => it k μ Ω h hr
  exact ⟨e, Q, Q0, hQ, fun μ Ω h => by simpa using st 0 z μ Ω h⟩

end D
open D
theorem depRow_of (hS : Stk) (hT : TrnRow) : DepRow := by
  intro g t
  obtain ⟨e, Q, Q0, hQ, h⟩ := dep_C hS hT g
  obtain ⟨φ, hφ⟩ := cut_ne Q0
  refine ⟨cut φ Q, hφ, ⟨e, (cut_hom φ hQ).rename_isHomogeneous⟩, fun Ω s => ?_⟩
  rw [MvPolynomial.aeval_rename]
  refine cut_van t φ (fun Ω s => ?_) Ω s
  rw [← h (fun i => (t i, ⟨1, one_pow _⟩)) Ω s]
  congr 2
  funext i; simp [D.pt]

end MumfordTateTateForms.LG.LevelRing
