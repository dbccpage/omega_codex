import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.MultiplicativeGroup.Logarithm
import Gln.ForMathlib.Compatibility.Lemmas
noncomputable section
open Filter Topology PowerSeries
open scoped Matrix
namespace ArtinSoluble.Z.K.ResidueDiscCover.FT
variable {p : ℕ} [hp : Fact p.Prime] {f g : ℂ_[p]⟦X⟧} {u v s : ℂ_[p]} {ρ ρ' B B' : ℝ}

def Has (f : ℂ_[p]⟦X⟧) (v : ℂ_[p]) : Prop := HasSum (coeff · f) v
def HasGeometricBound (ρ B : ℝ) (f : ℂ_[p]⟦X⟧) : Prop := ∀ m, ‖coeff m f‖ ≤ B * ρ ^ m
def es (s : ℂ_[p]) : ℂ_[p]⟦X⟧ := rescale s (exp _)

theorem Has.add (h : Has f u) (k : Has g v) : Has (f + g) (u + v) := HasSum.add h k
theorem Has.uniq (h : Has f u) (k : Has f v) : u = v := HasSum.unique h k
theorem has_C (u : ℂ_[p]) : Has (.C u) u := by simpa only [Has, coeff_C] using hasSum_ite_eq 0 u
theorem Has.mul (h : Has f u) (k : Has g v) : Has (f * g) (u * v) := by
  have : NonarchimedeanRing ℂ_[p] := ⟨NonarchimedeanAddGroup.is_nonarchimedean⟩
  have s := (HasSum.mul_of_nonarchimedean h k).summable
  rw [← HasSum.tsum_eq h, ← HasSum.tsum_eq k, (HasSum.summable h).tsum_mul_tsum_eq_tsum_sum_antidiagonal (HasSum.summable k) s]
  simpa only [Has, coeff_mul] using (summable_sum_mul_antidiagonal_of_summable_mul (f := (coeff · f)) (g := (coeff · g)) s).hasSum

theorem HasGeometricBound.nonneg (h : HasGeometricBound ρ B f) : 0 ≤ B := by simpa using (norm_nonneg _).trans (h 0)
theorem HasGeometricBound.mono (h : HasGeometricBound ρ B f) (h0 : 0 ≤ ρ) (le : ρ ≤ ρ') : HasGeometricBound ρ' B f := fun m => (h m).trans (by have := h.nonneg; gcongr)
theorem HasGeometricBound.add (h : HasGeometricBound ρ B f) (k : HasGeometricBound ρ B' g) : HasGeometricBound ρ (B + B') (f + g) := fun m => (norm_add_le_of_le (h m) (k m)).trans_eq (add_mul ..).symm
theorem HasGeometricBound.mul (h : HasGeometricBound ρ B f) (k : HasGeometricBound ρ B' g) : HasGeometricBound ρ (B * B') (f * g) := fun m => by
  rw [coeff_mul]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty ⟨(m, 0), by simp⟩ fun i e =>
    (norm_mul_le_of_le (h _) (k _)).trans_eq (by rw [← show i.1 + i.2 = m by simpa using e]; ring)
theorem HasGeometricBound.has (h : HasGeometricBound 2⁻¹ B f) : ∃ v, Has f v :=
  ((summable_geometric_of_lt_one (r := 2⁻¹) (by norm_num) (by norm_num)).mul_left B).of_norm_bounded h
theorem HasGeometricBound.tail (h : HasGeometricBound ρ B f) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (k : Has f v) (r) : ‖v - ∑ m ∈ .range r, coeff m f‖ ≤ B * ρ ^ r :=
  C.Rec.Ser.hasSum_norm_le ((hasSum_nat_add_iff' r).2 k) ((norm_nonneg _).trans (h r)) fun _ =>
    (h _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0 h1 (by omega)) h.nonneg)

theorem coeff_succ (f : ℂ_[p]⟦X⟧) (m : ℕ) : coeff (m + 1) f = (m + 1 : ℂ_[p])⁻¹ * coeff m (CompatibilityTheory.PowerSeries.derivative _ f) := by
  rw [coeff_derivative, mul_comm (coeff _ f), inv_mul_cancel_left₀ (Nat.cast_add_one_ne_zero m)]

theorem coeffBound_of_norm_factorial_mul_coeff_le (h : ∀ m : ℕ, ‖m.factorial * coeff m f‖ ≤ ρ ^ m) : HasGeometricBound (p * ρ) 1 f := fun m => by
  rw [one_mul, mul_pow, ← inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 m.factorial_ne_zero) (coeff m f)]
  refine norm_mul_le_of_le ?_ (h m)
  rw [norm_inv, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 m.factorial_ne_zero)]
  simpa using pow_le_pow_right₀ (Nat.one_le_cast (α := ℝ).2 hp.out.one_le) (padicValNat_factorial_le p m)

theorem coeff_expSeries₃ (m) : coeff m (es s) = (m.factorial : ℂ_[p])⁻¹ * s ^ m := by simp [es, mul_comm]
theorem expSeries_add₄ : es (u + v) = es u * es v := (exp_mul_exp_eq_exp_add u v).symm
@[simp] theorem expSeries_zero₄ : es (0 : ℂ_[p]) = 1 := by simp [es]
theorem sm_prime_mul_norm_es (s : ℂ_[p]) : HasGeometricBound (p * ‖s‖) 1 (es s) := coeffBound_of_norm_factorial_mul_coeff_le fun m => by simp [coeff_expSeries₃, m.factorial_ne_zero]
theorem derivative_expSeries₃ : CompatibilityTheory.PowerSeries.derivative _ (es s) = .C s * es s := by
  ext m
  have := Nat.cast_add_one_ne_zero (R := ℂ_[p]) m
  rw [coeff_derivative, coeff_C_mul, coeff_expSeries₃, coeff_expSeries₃, Nat.factorial_succ]; push_cast; field_simp; ring

open C.Rec in
theorem eventually_has_es_padicLog : ∀ᶠ u : ℂ_[p] in 𝓝 1, Has (es (P.padicLogarithm u)) u := by
  have t := (tendsto_norm_sub_self (1 : ℂ_[p])).const_mul (p : ℝ)
  filter_upwards [t.eventually (ge_mem_nhds (show _ < 1 / 3 by simp))] with u l
  have u3 := (le_mul_of_one_le_left (norm_nonneg _) (Nat.one_le_cast.2 hp.out.one_le)).trans l
  rw [← MultiplicativeGroup.norm_padicLog_eq u3] at l
  generalize e : P.padicLogarithm u = s at l
  obtain ⟨v, hv⟩ := ((sm_prime_mul_norm_es s).mono (by positivity) (l.trans (by norm_num))).has
  have pow (n : ℕ) : Has (es (n * s : ℂ_[p])) (v ^ n) := by
    induction n with
    | zero => simpa using has_C (1 : ℂ_[p])
    | succ n ih => simpa [add_mul, expSeries_add₄, pow_succ] using ih.mul hv
  have tail (n : ℕ) := (sm_prime_mul_norm_es (n * s : ℂ_[p])).tail (by positivity)
    (by rw [norm_mul, mul_left_comm]; exact mul_le_one₀ (IsUltrametricDist.norm_natCast_le_one _ n) (by positivity) (by linarith)) (pow n)
  have v3 : ‖v - 1‖ ≤ 1 / 3 := le_trans (by simpa [coeff_expSeries₃] using tail 1 1) l
  have v1 : ‖v - 1‖ < 1 := by linarith
  have ev : P.padicLogarithm v = s := (MultiplicativeGroup.padicLog_eq_tail_mul v1).trans (tendsto_nhds_unique (MultiplicativeGroup.tendsto_tail v1) (tendsto_sub_nhds_zero_iff.1 <| by
    have t := (MultiplicativeGroup.tendsto_factorial (p := p)).norm.const_mul ((p * ‖s‖) ^ 2)
    rw [norm_zero, mul_zero] at t
    refine squeeze_zero_norm (fun n => ?_) t
    have n0 := (Nat.cast_ne_zero (R := ℂ_[p])).2 n.factorial_ne_zero
    rw [div_sub' n0, norm_div, div_le_iff₀ (norm_pos_iff.2 n0), sub_sub]
    exact le_of_eq_of_le (by simp [coeff_expSeries₃, Finset.sum_range_succ]) ((tail n.factorial 2).trans_eq (by rw [norm_mul]; ring))))
  have nv : ‖v‖ = 1 := by simpa using MultiplicativeGroup.norm_one_add v1
  obtain ⟨w, rfl⟩ : v ∣ u := (norm_pos_iff.1 (nv ▸ one_pos)).isUnit.dvd
  have w3 := Ser.sub_le' u3 v3
  rw [sub_sub_sub_cancel_right, ← mul_sub_one, norm_mul, nv, one_mul] at w3
  rw [MultiplicativeGroup.padicLog_mul_of_norm_sub_one_lt v1 (by linarith), ev, add_eq_left, ← norm_eq_zero, MultiplicativeGroup.norm_padicLog_eq w3, norm_sub_eq_zero_iff] at e
  rwa [e, mul_one]

variable {J J' : Type} [Fintype J] [Fintype J'] (ι : ℂ →+* ℂ_[p]) (ζ : J → ℂ_[p]) {F G : (J → ℂ) → ℂ}

def pd (b : J) (G : (J → ℂ) → ℂ) (z : J → ℂ) : ℂ := fderiv ℂ G z (Pi.basisFun ℂ J b)

def jet : ℕ → ((J → ℂ) → ℂ) → ℂ_[p]
  | 0, G => ι (G 0)
  | m + 1, G => (m + 1 : ℂ_[p])⁻¹ * ∑ b, ζ b * jet m (pd b G)

def ser (G : (J → ℂ) → ℂ) : ℂ_[p]⟦X⟧ := .mk (jet ι ζ · G)

variable {ι ζ}

@[simp] theorem ser_zero : constantCoeff (ser ι ζ G) = ι (G 0) := by simp [ser, jet]
theorem ser_succ (m : ℕ) : coeff (m + 1) (ser ι ζ G) = (m + 1 : ℂ_[p])⁻¹ * ∑ b, ζ b * coeff m (ser ι ζ (pd b G)) := by simp [ser, jet]
theorem der_ser : CompatibilityTheory.PowerSeries.derivative _ (ser ι ζ G) = ∑ b, .C (ζ b) * ser ι ζ (pd b G) := by
  ext m; rw [coeff_derivative, ser_succ, mul_comm, mul_inv_cancel_left₀ (Nat.cast_add_one_ne_zero m)]; simp

theorem analyticAt_pd (h : AnalyticAt ℂ G 0) (b) : AnalyticAt ℂ (pd b G) 0 :=
  ((ContinuousLinearMap.apply ℂ ℂ (Pi.basisFun ℂ J b)).analyticAt _).comp h.fderiv

theorem ser_congr (h : F =ᶠ[𝓝 0] G) : ser ι ζ F = ser ι ζ G := by
  ext m
  induction m generalizing F G with
  | zero => simp [h.eq_of_nhds]
  | succ m ih => simp only [ser_succ, fun b => @ih (pd b F) (pd b G) ((h.fderiv (𝕜 := ℂ)).mono fun z e => DFunLike.congr_fun e _)]

theorem ser_const (a : ℂ) : ser ι ζ (fun _ => a) = .C (ι a) := by
  ext m
  induction m generalizing a with
  | zero => simp
  | succ m ih => rw [ser_succ]; unfold pd; simp [ih]

theorem ser_add (h : AnalyticAt ℂ F 0) (k : AnalyticAt ℂ G 0) : ser ι ζ (F + G) = ser ι ζ F + ser ι ζ G := by
  ext m
  induction m generalizing F G with
  | zero => simp
  | succ m ih =>
    have e (b) : pd b (F + G) =ᶠ[𝓝 0] pd b F + pd b G := (h.eventually_analyticAt.and k.eventually_analyticAt).mono fun z a => by
      simp [pd, fderiv_add a.1.differentiableAt a.2.differentiableAt]
    simp only [map_add, ser_succ, ser_congr (e _), ih (analyticAt_pd h _) (analyticAt_pd k _), mul_add, Finset.sum_add_distrib]

theorem ser_mul (h : AnalyticAt ℂ F 0) (k : AnalyticAt ℂ G 0) : ser ι ζ (F * G) = ser ι ζ F * ser ι ζ G := by
  ext m
  induction m generalizing F G with
  | zero => simp
  | succ m ih =>
    have e (b) : pd b (F * G) =ᶠ[𝓝 0] F * pd b G + G * pd b F := (h.eventually_analyticAt.and k.eventually_analyticAt).mono fun z a => by
      simp [pd, fderiv_mul a.1.differentiableAt a.2.differentiableAt]
    rw [ser_succ, coeff_succ, Derivation.leibniz, der_ser, der_ser]
    simp only [ser_congr (e _), ser_add (h.mul (analyticAt_pd k _)) (k.mul (analyticAt_pd h _)), map_add, ih h (analyticAt_pd k _), ih k (analyticAt_pd h _), smul_eq_mul,
      Finset.mul_sum, map_sum, mul_left_comm (ser ι ζ _) (PowerSeries.C _), coeff_C_mul, mul_add, Finset.sum_add_distrib]

theorem ser_smul (h : AnalyticAt ℂ G 0) (a : ℂ) : ser ι ζ (a • G) = .C (ι a) * ser ι ζ G := by
  rw [← ser_const (ζ := ζ), ← ser_mul analyticAt_const h]; rfl

theorem ser_sum {I : Type} {g : I → (J → ℂ) → ℂ} (h : ∀ i, AnalyticAt ℂ (g i) 0) (c : I → ℂ) (s : Finset I) :
    ser ι ζ (∑ i ∈ s, c i • g i) = ∑ i ∈ s, .C (ι (c i)) * ser ι ζ (g i) := by
  induction s using Finset.cons_induction with
  | empty => exact (ser_const 0).trans (by simp)
  | cons i s _ ih => rw [Finset.sum_cons, Finset.sum_cons, ser_add (h i).const_smul (s.analyticAt_sum fun i _ => (h i).const_smul), ih, ser_smul (h i)]

theorem ser_coord (a : J) : ser ι ζ (· a) = monomial 1 (ζ a) := by
  classical
  ext (_ | m)
  · simp [coeff_monomial]
  rw [ser_succ]; unfold pd
  simp only [(hasFDerivAt_apply (𝕜 := ℂ) (F' := fun _ => ℂ) a _).fderiv, ser_const]
  cases m <;> simp [coeff_monomial, Pi.single_apply, apply_ite]

theorem ser_comp (A : Matrix J J' ℂ) (ζ : J' → ℂ_[p]) (h : AnalyticAt ℂ G 0) : ser ι ζ (fun z => G (A *ᵥ z)) = ser ι (A.map ι *ᵥ ζ) G := by
  classical
  let l := A.mulVecLin.toContinuousLinearMap
  change ser ι ζ (G ∘ l) = _
  ext m
  induction m generalizing G with
  | zero => simp
  | succ m ih =>
    have e (b) : pd b (G ∘ l) =ᶠ[𝓝 0] ∑ a, A a b • (pd a G ∘ l) :=
      ((l.continuous.tendsto' 0 0 l.map_zero).eventually h.eventually_analyticAt).mono fun z a => by
        rw [pd, fderiv_comp _ a.differentiableAt l.differentiableAt, l.fderiv, ContinuousLinearMap.comp_apply, pi_eq_sum_univ' (l (Pi.basisFun _ _ _))]
        simp [pd, l]
    rw [ser_succ, ser_succ]
    refine congrArg _ ?_
    simp only [ser_congr (e _), ser_sum fun a => (analyticAt_pd h a).comp_of_eq (l.analyticAt 0) l.map_zero, map_sum, coeff_C_mul, ih (analyticAt_pd h _)]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, Matrix.map_apply, mul_assoc, mul_left_comm (ζ _)]
    exact Finset.sum_comm

theorem sm_taylorSeries_mul_es {S : Set ((J → ℂ) → ℂ)} (ω : J → ℂ_[p]) {d : ℝ} (d0 : 0 ≤ d) (an : ∀ G ∈ S, AnalyticAt ℂ G 0 ∧ ‖ι (G 0)‖ ≤ 1)
    (st : ∀ G ∈ S, ∀ b, ∃ w δ, ‖ι w - ω b‖ ≤ d ∧ ‖ι δ‖ ≤ d ∧ ∃ F ∈ S, pd b G = w • G + δ • F) (h : G ∈ S) :
    HasGeometricBound (p * (‖ζ‖ * d)) 1 (ser ι ζ G * es (-(ζ ⬝ᵥ ω))) := coeffBound_of_norm_factorial_mul_coeff_le fun m => by
  have dE := derivative_expSeries₃ (s := -(ζ ⬝ᵥ ω))
  induction m generalizing G with
  | zero => rw [coeff_mul]; simpa [coeff_expSeries₃] using (an G h).2
  | succ m ih =>
    generalize es (p := p) _ = E at ih dE ⊢
    choose w δ hw hδ F hF e using st G h
    have d : CompatibilityTheory.PowerSeries.derivative _ (ser ι ζ G * E) = ∑ b, .C (ζ b) * (.C (ι (w b) - ω b) * (ser ι ζ G * E) + .C (ι (δ b)) * (ser ι ζ (F b) * E)) := by
      rw [Derivation.leibniz, dE, der_ser, dotProduct, ← Finset.sum_neg_distrib, map_sum, Finset.sum_mul, Finset.smul_sum, Finset.smul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [e, ser_add (an G h).1.const_smul (an _ (hF b)).1.const_smul, ser_smul (an G h).1, ser_smul (an _ (hF b)).1]
      simp only [smul_eq_mul, map_neg, map_mul, map_sub]; ring
    rw [Nat.factorial_succ, Nat.cast_mul, mul_rotate, mul_assoc, Nat.cast_succ, ← coeff_derivative, d, map_sum, Finset.mul_sum, pow_succ', mul_assoc]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun b _ => le_of_eq_of_le (congrArg _ ?_)
      (norm_mul_le_of_le (norm_le_pi_norm ζ b) (C.Rec.Ser.add_le' (norm_mul_le_of_le (hw b) (ih h)) (norm_mul_le_of_le (hδ b) (ih (hF b)))))
    simp only [coeff_C_mul, map_add]; ring

theorem coeff_eq_zero (an : AnalyticAt ℂ G 0) {r m : ℕ} (h : G =O[𝓝 0] (‖·‖ ^ r)) (l : m < r) : coeff m (ser ι ζ G) = 0 := by
  have ball {P : (J → ℂ) → Prop} (h : ∀ᶠ z in 𝓝 0, P z) : ∀ᶠ R in 𝓝 0, ∀ z, ‖z‖ ≤ R → P z :=
    (eventually_closedBall_subset h).mono fun R k z l => k (mem_closedBall_zero_iff.2 l)
  obtain ⟨C, k⟩ : ∃ C, ∀ᶠ R in 𝓝 (0 : ℝ), 0 < R → ∀ z, ‖z‖ ≤ R → ‖G z‖ ≤ C * R ^ r :=
    let ⟨C, _, k⟩ := h.exists_pos; ⟨C, (ball k.bound).mono fun R k _ z l => (k z l).trans (by rw [norm_pow, norm_norm]; gcongr)⟩
  clear h
  induction m generalizing G r C with
  | zero =>
    simpa [l.ne'] using ge_of_tendsto (((by fun_prop : Continuous fun R : ℝ => C * R ^ r).tendsto 0).mono_left (nhdsWithin_le_nhds (s := .Ioi 0)))
      (eventually_nhdsWithin_iff.2 (k.mono fun R k (l : 0 < R) => k l 0 (by simpa using l.le)))
  | succ m ih =>
    obtain _ | r := r
    · omega
    rw [ser_succ, Finset.sum_eq_zero fun b _ => mul_eq_zero_of_right _ (ih (analyticAt_pd an b) (r := r) (by omega) (C * 2 ^ (r + 1)) ?_), mul_zero]
    filter_upwards [((by fun_prop : Continuous fun R : ℝ => R + R).tendsto' 0 0 (by simp)).eventually (k.and (ball an.eventually_analyticAt))]
      with R ⟨k, a⟩ R0 z hz
    have le {t : ℂ} (h : ‖t‖ ≤ R) : ‖z + t • Pi.basisFun ℂ J b‖ ≤ R + R := norm_add_le_of_le hz (by classical simpa [norm_smul, Pi.norm_single])
    rw [pd, ← (a z (by linarith)).differentiableAt.lineDeriv_eq_fderiv]
    exact (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (f := G ∘ fun t : ℂ => z + t • Pi.basisFun ℂ J b) R0
      (DifferentiableOn.diffContOnCl_ball (fun t h => ((a _ (le (mem_closedBall_zero_iff.1 h))).differentiableAt.comp t
        (by fun_prop)).differentiableWithinAt) subset_rfl) fun t h => k (by linarith) _ (le (mem_sphere_zero_iff_norm.1 h).le)).trans_eq
      (by rw [div_eq_iff R0.ne']; ring)

end ArtinSoluble.Z.K.ResidueDiscCover.FT
