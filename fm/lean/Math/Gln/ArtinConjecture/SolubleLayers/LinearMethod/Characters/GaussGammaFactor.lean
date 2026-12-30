import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.StationaryPhase
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.LogDeterminant
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.FarTwists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Properties
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.DeepCyclotomicTwists.GaussIntegral
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.FourierTransform.BoxVolume
noncomputable section
namespace ArtinSoluble.L.CharacterCase.PluckerOverconvergence
open L.Loc Filter Topology C.Rec
variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]

section
variable {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [IsUltrametricDist K]

theorem haar_avg (b : Module.Basis I ℚ_[p] K) (hb : ∀ x : K, ‖x‖ ≤ 1 ↔ ∀ t, ‖b.repr x t‖ ≤ 1) {f : K → ℂ_[p]} (hf : IsLocallyConstant f) :
    ∀ᶠ M : ℕ in atTop, haar p K (f * LF.ind p 0 1) = Vec.avg (p ^ M) fun k => f (∑ i, k i • b i) := by
  have := FiniteDimensional.proper ℚ_[p] K
  obtain ⟨δ, δ0, hδ⟩ := lebesgue_number_lemma_of_metric (isCompact_closedBall (0 : K) 1) hf.isOpen_fiber fun x _ => Set.mem_iUnion.2 ⟨_, rfl⟩
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := p))).eventually_lt_const δ0] with M hM
  have : f * LF.ind p 0 1 = ∑ k : I → Fin (p ^ M), f (∑ i, (k i).1 • b i) •
      fun x => (FT.box b fun _ => M).indicator (1 : K → ℂ_[p]) (x + -∑ i, (k i).1 • b i) := by
    ext x
    have mem (k : I → ℕ) : x + -∑ i, k i • b i ∈ FT.box b (fun _ => M) ↔ ∀ t, ‖b.repr x t - k t‖ ≤ ‖(p : ℚ_[p]) ^ M‖ := by
      simp only [FT.box, Set.mem_setOf_eq, ← sub_eq_add_neg, map_sub, Finsupp.sub_apply, ← Nat.cast_smul_eq_nsmul ℚ_[p], b.repr_sum_self]
    simp only [Finset.sum_apply, Pi.mul_apply, LF.ind_apply, sub_zero, Pi.smul_apply, smul_eq_mul]
    split_ifs with h
    · choose k hk un using fun t => Vec.MatrixStationaryPhase.digit M ((hb x).1 h t)
      rw [Fintype.sum_eq_single k fun l ne => by
        rw [Set.indicator_of_notMem fun m => ne (funext fun t => un t _ ((mem _).1 m t)), mul_zero], Set.indicator_of_mem ((mem _).2 hk)]
      obtain ⟨c, hc⟩ := hδ x (mem_closedBall_zero_iff.2 h)
      refine congrArg (· * 1) ((hc (Metric.mem_ball_self δ0)).trans (hc (mem_ball_iff_norm'.2 (lt_of_le_of_lt ?_ hM))).symm)
      have p0 := norm_pos_iff.2 (pow_ne_zero M (LF.p_ne p ℚ_[p]))
      rw [← norm_pow, ← inv_mul_le_one₀ p0, ← norm_inv, ← norm_smul, hb, sub_eq_add_neg]
      intro t
      rw [map_smul, Finsupp.smul_apply, norm_smul, norm_inv, inv_mul_le_one₀ p0]; exact (mem _).2 hk t
    · rw [mul_zero, Finset.sum_eq_zero fun k _ => by
        rw [Set.indicator_of_notMem fun m => h ((hb x).2 fun t => Vec.MatrixStationaryPhase.norm_le_one_of_near_digit ((mem _).1 m t)), mul_zero]]
  simp only [this, map_sum, map_smul, LF.haar_add (FT.isSchwartz_box_indicator b _), FT.haar_box b hb, Vec.avg, div_eq_mul_inv, Finset.sum_mul,
    Finset.prod_const, Finset.card_univ, Nat.cast_pow, smul_eq_mul]

open C.Deep.GaussIntegralPhase₂ in
theorem fourier_avg (b : Module.Basis I ℚ_[p] K) (hb : ∀ x : K, ‖x‖ ≤ 1 ↔ ∀ t, ‖b.repr x t‖ ≤ 1) {c : K} (c0 : c ≠ 0) (c1 : ‖c‖ < 1) :
    ∃ w : ℚ, ‖(w : ℂ_[p])‖ = ‖c‖ ^ Fintype.card I ∧ ∀ {z r κ} {θ : K →*₀ ℂ_[p]}, Has z r ‖c‖ κ θ → r ≤ ‖c‖ → ∀ᶠ M : ℕ in atTop,
      w * C.Rec.fourier z (un θ) κ = Vec.avg (p ^ M) fun k => θ (c * ∑ i, k i • b i + 1) * psi z (-((c * ∑ i, k i • b i + 1) * κ)) := by
  obtain ⟨U⟩ := LF.nonempty_unif p K
  obtain ⟨j, hj⟩ := U.exists_zpow c0
  have c0 := norm_pos_iff.2 c0
  refine ⟨(p ^ U.f) ^ j, ?_, fun {z r κ θ} h le => ?_⟩
  · rw [hj, ← Module.finrank_eq_card_basis b, ← zpow_natCast (_ ^ j), zpow_comm, zpow_natCast, eq_inv_of_mul_eq_one_left U.norm_pow]
    simp [LF.norm_p]
  have si := LF.isSchwartz_indicator_ball (p := p) (1 : K) c0
  have sw : IsSchwartz (un θ * LF.ind p 1 ‖c‖) := ⟨h.isSchwartz_characterFunction.1.mul si.1, h.isSchwartz_characterFunction.2.mul_right⟩
  have v := h.vanish (F := un θ - un θ * LF.ind p 1 ‖c‖) (y := κ) ((FT.schwartzFunctions p K).sub_mem h.isSchwartz_characterFunction sw) (fun u t l => by
    have : ‖u + t - 1‖ ≤ ‖c‖ ↔ ‖u - 1‖ ≤ ‖c‖ := by
      rw [add_sub_right_comm]; exact ⟨fun h => by simpa using Vec.MatrixStationaryPhase.usub h (l.trans le), fun h => Vec.MatrixStationaryPhase.ule h (l.trans le)⟩
    simp only [Pi.sub_apply, Pi.mul_apply, LF.ind_apply, this, h.add u t l]; ring) fun u ne => by
      have u1 : ‖u‖ = 1 := by_contra fun h => ne (by simp [un, h])
      rw [div_sub' (norm_ne_zero_iff.1 (ne_zero_of_eq_one u1)), ← one_sub_mul, norm_div, u1, div_one, norm_mul, norm_sub_rev]
      gcongr; exact le_of_not_ge fun h => ne (by simp [LF.ind_apply, h])
  rw [← sub_add_cancel (un θ) (un θ * LF.ind p 1 ‖c‖), LF.fourier_add, Pi.add_apply, v, zero_add]
  filter_upwards [haar_avg b hb ((h.isSchwartz_characterFunction.1.mul (lc_psi (z := z) κ)).comp_continuous (f := (c * · + 1)) (by fun_prop))] with M hM
  push_cast
  refine (LF.haar_affine U ⟨sw.1.mul (lc_psi (z := z) κ), sw.2.mul_right⟩ hj 1).symm.trans
    ((congrArg _ (funext fun x => ?_)).trans (hM.trans (congrArg _ (funext fun k => ?_))))
  · simp [LF.ind_apply, mul_le_iff_le_one_right c0]
  · rw [Function.comp_apply, Pi.mul_apply, un, if_pos]
    have : ‖∑ i, k i • b i‖ ≤ 1 := by
      simp only [hb, ← Nat.cast_smul_eq_nsmul ℚ_[p], b.repr_sum_self]; exact fun _ => IsUltrametricDist.norm_natCast_le_one _ _
    have := (Vec.MatrixStationaryPhase.rmul (le_refl ‖c‖) this).trans_lt c1
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact this.ne), norm_one, max_eq_right this.le]

theorem log_near (hp : 7 ≤ p) {r : ℝ} (r0 : 0 < r) (r1 : p ^ 3 * r ≤ 1) {x : K} (h : ‖x‖ ≤ r) :
    ‖P.padicLogarithm (Algebra.norm ℚ_[p] (1 + x)) - Algebra.trace ℚ_[p] K x‖ ≤ r ^ 2 := by
  have two : ‖(2 : ℚ_[p])‖ = 1 := (Padic.norm_natCast_eq_one_iff (n := 2)).2 ((Nat.coprime_primes Fact.out Nat.prime_two).2 (by omega))
  have p1 : (1 : ℝ) ≤ p := by norm_cast; omega
  have tr (x : K) : ‖Algebra.trace ℚ_[p] K x‖ ≤ ‖x‖ := by
    rw [← norm_algebraMap' ℂ_[p], trace_eq_sum_embeddings]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun τ _ => (norm_emb τ x).le
  have := Vec.MatrixStationaryPhase.second two tr (Algebra.norm ℚ_[p]) (fun c z _ c1 h => by
    rw [← norm_algebraMap' ℂ_[p], map_sub, map_sub, trace_eq_sum_embeddings, Algebra.norm_eq_prod_embeddings, sq]
    simp only [map_add, map_one]
    exact C.Deep.GaussIntegralPhase₂.norm_prod_sub _ c1 fun τ => (norm_emb τ z).trans_le h) (z := x) (r := p * r) (by positivity)
    (le_trans (by gcongr; exact le_self_pow₀ p1 three_ne_zero) r1) (by gcongr)
  rw [← sub_add_cancel (_ - _) (-2⁻¹ * Algebra.trace ℚ_[p] K (x * x)), sub_sub]
  refine Vec.MatrixStationaryPhase.ule (this.trans (by nlinarith [sq_nonneg r])) (Vec.MatrixStationaryPhase.lmul (by simp [two]) ((tr _).trans ?_))
  rw [norm_mul, sq]; gcongr

theorem has_phase (hp : 7 ≤ p) (𝔈 : Curve p) {ε : ℝ} (e0 : 0 < ε) (e1 : ε ≤ 1) : ∀ᶠ t in 𝓝 (0 : ℚ_[p]), t ≠ 0 → ∀ (θ : K →*₀ ℂ_[p]) (η : ℚ_[p]),
    ‖η‖ = 1 → (∀ x, ‖x‖ ≤ ‖t‖ → θ (1 + x) = Vec.ex 𝔈 (η * P.padicLogarithm (Algebra.norm ℚ_[p] (1 + x)) / t ^ 2)) →
      C.Deep.GaussIntegralPhase₂.Has 𝔈.toRoots ‖t‖ ε (algebraMap _ K (η / t ^ 2)) θ := by
  obtain ⟨y, hy⟩ := (Algebra.trace_surjective ℚ_[p] K).exists.1 (NormedField.exists_one_lt_norm ℚ_[p])
  have ev (a : ℝ) {b : ℝ} (h : 0 < b) : ∀ᶠ t in 𝓝 (0 : ℚ_[p]), a * ‖t‖ < b := (tendsto_norm_zero.const_mul a).eventually_lt_const (by simpa)
  filter_upwards [ev 1 one_pos, ev (p ^ 3) one_pos, ev ‖y‖ e0] with t h1 h2 h3 t0 θ η hη H
  have t0 := norm_pos_iff.2 t0
  refine ⟨t0, by simpa using h1, e1, fun w hw => ?_, fun x hx => ?_⟩
  · rw [norm_algebraMap', norm_div, hη, norm_pow] at hw
    have w0 : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) hw
    refine ⟨y / w, ?_, by rw [mul_div_cancel₀ _ (norm_pos_iff.1 w0)]; exact mt Vec.FarTwistSite.ex_eq_one.1 hy.not_ge⟩
    rw [mul_one_div, div_le_iff₀ (by positivity)] at hw
    rw [norm_div, div_le_iff₀ w0]; nlinarith
  have (a b : ℚ_[p]) (h : ‖a - b‖ ≤ 1) : Vec.ex 𝔈 a = Vec.ex 𝔈 b := by
    rw [← one_mul (Vec.ex 𝔈 b), ← (Vec.FarTwistSite.ex_eq_one (𝔈 := 𝔈)).2 h]
    simp only [Vec.ex, ← UniformSpace.Completion.coe_mul, ← Units.val_mul, ← map_mul, ← ofAdd_add, sub_add_cancel]
  refine (H x hx).trans (this _ _ ?_)
  rw [← Algebra.smul_def, map_smul, smul_eq_mul, div_mul_eq_mul_div, ← sub_div, ← mul_sub, norm_div, norm_mul, hη, one_mul, norm_pow]
  exact div_le_one_of_le₀ (log_near hp t0 h2.le hx) (sq_nonneg _)

theorem ext0_eq {f : Kˣ → ℂ_[p]} {θ : K →*₀ ℂ_[p]} (h : ∀ u, f u = θ u) : ext0 f = θ := funext fun x => by
  rcases eq_or_ne x 0 with rfl | x0
  · rw [ext0, Function.extend_apply'] <;> simp
  · exact (Units.val_injective.extend_apply _ _ (.mk0 x x0)).trans (h _)
end

variable {K : PField p} [FiniteDimensional ℚ_[p] K] {𝔈 : Curve p}

open LF (emb_mem_Wf) in
theorem far_gamma (hp : 7 ≤ p) (F : Model 𝔈 K) (U : Unif p K) : ∃ J ∈ CompletedUnramifiedField p K, ‖J‖ = rootDisc p K ∧ ∀ᶠ x in Vec.far 𝔈 K,
    ∀ θ : K →*₀ ℂ_[p], (∀ u, (sm x.χ u : ℂ_[p]) = θ u) →
      invGamma 𝔈.toRoots U θ = J * Vec.gauss F x / (p : ℂ_[p]) ^ (x.n / 2 * Module.finrank ℚ_[p] K) / θ p ^ x.n := by
  have := LF.ultra p K
  obtain ⟨b, hb, hD⟩ := exists_intBasis p K
  let e : C.Rec.Emb p K ≃ _ × Fin 1 × Fin 1 := ((@Equiv.prodUnique _ _ (uniqueOfSubsingleton 0)).trans (.ofBijective _ cEmb_bijective)).symm
  obtain ⟨j, ⟨c, H⟩, j0⟩ := ((Vec.phase hp F e (b₀ := fun i => .of fun _ _ => b i)
    (.of_comp (Matrix.entryLinearMap ℚ_[p] K 0 0) b.linearIndependent)).and (eventually_ne_atTop 0)).exists
  have p0 := LF.p_ne p ℚ_[p]
  have s0 := pow_ne_zero (2 * j) p0
  have s1 : ‖(p : ℚ_[p]) ^ (2 * j)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) Padic.norm_p_lt_one (by omega)
  generalize (p : ℚ_[p]) ^ (2 * j) = s at H s0 s1
  obtain ⟨w, nw, hw⟩ := fourier_avg b hb (c := algebraMap _ K s) ((map_ne_zero _).2 s0) (by rwa [norm_algebraMap'])
  rw [norm_algebraMap'] at nw hw
  have w0 : (w : ℂ_[p]) ≠ 0 := norm_ne_zero_iff.1 (by rw [nw]; positivity)
  have jac : (Vec.jacobian e fun i => s • .of fun _ _ => b i) = .of fun i τ : C.Rec.Emb p K => τ (s • b i) :=
    Matrix.ext fun i τ => DFunLike.congr_fun (e.symm_apply_apply τ) (s • b i)
  rw [jac] at H
  refine ⟨(w : ℂ_[p])⁻¹ * (Vec.inc c.1 * (Matrix.of fun i τ : C.Rec.Emb p K => τ (s • b i)).det), ?_, ?_, Vec.eventually_far.2 fun l => ?_⟩
  · rw [Matrix.det_apply']
    exact mul_mem (inv_mem_Wf (map_ratCast (cEmb K.val) w ▸ emb_mem_Wf _ _)) (mul_mem (emb_mem_Wf (cEmb K.val) (Vec.ofUnramifiedQuadraticIntegers F c))
      (sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun _ _ => emb_mem_Wf _ _)))
  · rw [show (Matrix.of fun i τ : C.Rec.Emb p K => τ (s • b i)) = algebraMap _ ℂ_[p] s • (Matrix.of fun σ τ : C.Rec.Emb p K => σ (b τ)).transpose from
      Matrix.ext fun i τ => (τ.toLinearMap.map_smul s _).trans (Algebra.smul_def _ _), Matrix.det_smul, Matrix.det_transpose]
    have : ‖Vec.inc c.1‖ = 1 := (norm_emb (cEmb K.val) (Vec.ofUnramifiedQuadraticIntegers F c)).trans (Vec.FarTwistSite.norm_ofUnramifiedQuadraticIntegers F c)
    simp only [norm_mul, norm_inv, norm_pow, norm_algebraMap', this, nw, hD]; field_simp
  obtain ⟨n₀, H⟩ := Vec.eventually_far.1 H l
  obtain ⟨m₀, hm⟩ := eventually_atTop.1 ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one).eventually
    ((has_phase (K := K) hp 𝔈 (norm_pos_iff.2 s0) s1.le).and (tendsto_norm_zero.eventually_le_const (u := min ‖s‖ ((p : ℝ)⁻¹ ^ (l + 1))) (by positivity))))
  refine ⟨n₀ + 2 * m₀, fun x le far θ hθ => ?_⟩
  obtain ⟨has, sm⟩ := hm (x.n / 2) (by omega)
  rw [le_min_iff] at sm
  have en : ((p : ℚ_[p]) ^ (x.n / 2)) ^ 2 = p ^ x.n := by rw [← pow_mul, Nat.div_two_mul_two_of_even far.even]
  have η1 : ‖((x.η : ℤ_[p]) : ℚ_[p])‖ = 1 := PadicInt.norm_units _
  have η0 := norm_ne_zero_iff.1 (ne_zero_of_eq_one η1)
  rw [en] at has
  replace has := has (pow_ne_zero _ p0) θ _ η1 fun y h => (hθ (.mk0 (1 + y) fun e => ((h.trans sm.1).trans_lt s1).ne
    (by rw [eq_neg_of_add_eq_zero_right e, norm_neg, norm_one]))).symm.trans
      (far.sm_eq _ (by rw [Units.val_mk0, add_sub_cancel_left]; exact h.trans sm.2))
  obtain ⟨M, h1, h2⟩ := ((H x (by omega) far).and (hw has sm.1)).exists
  generalize ((x.η : ℤ_[p]) : ℚ_[p]) = η at η1 η0 has h1 h2
  specialize h1 (η • 1) fun r c => by rw [Subsingleton.elim r c, Matrix.smul_apply, Matrix.one_apply_eq, norm_smul, η1, norm_one, mul_one]
  have e0 : (η • 1 : Matrix (Fin 1) (Fin 1) K).det = algebraMap _ K η := (Matrix.det_fin_one _).trans (Algebra.algebraMap_eq_smul_one η).symm
  rw [if_pos ⟨0, by simp [η0]⟩, ext0_eq hθ, e0, card_emb] at h1
  replace h2 := h2.trans (Eq.trans (congrArg _ (funext fun k => by
    have : Vec.latPt (fun i => (s • .of fun _ _ => b i : Matrix (Fin 1) (Fin 1) K)) k 0 0 = algebraMap _ K s * ∑ i, k i • b i + 1 := by
      rw [Vec.latPt, Matrix.add_apply, Matrix.sum_apply, add_comm, ← Algebra.smul_def, Finset.smul_sum]
      exact congrArg₂ _ (Fintype.sum_congr _ _ fun i => smul_comm (k i) s (b i)) rfl
    rw [Matrix.det_fin_one, Matrix.trace_fin_one, mul_smul_one, Matrix.smul_apply, this]
    refine congrArg (_ * Vec.ex 𝔈 ·) ?_
    rw [mul_comm (_ + _), ← Algebra.smul_def, LinearMap.map_neg, LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul, smul_eq_mul, div_mul_eq_mul_div])) h1)
  rw [has.invGamma (by
    rw [norm_algebraMap', norm_div, η1, ← en, norm_pow]
    exact one_lt_one_div (pow_pos has.pos 2) (pow_lt_one₀ has.pos.le has.lt two_ne_zero)), (eq_inv_mul_iff_mul_eq₀ w0).2 h2]
  have := (map_ne_zero θ).2 ((map_ne_zero (algebraMap _ K)).2 η0)
  simp only [map_div₀, map_pow, map_natCast]; field_simp

end ArtinSoluble.L.CharacterCase.PluckerOverconvergence
