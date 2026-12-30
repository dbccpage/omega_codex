import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.LinearForm

noncomputable section
namespace ProPGrothendieck.SO.P
open PowerSeries ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] {U : Subgroup Q} {x : Q → ℂ_[p]} {A : Q → Polynomial ℂ_[p]} {t : U →* ℂ_[p]} {α β : ℂ_[p]}
abbrev lm (a : ℂ_[p] × Polynomial ℂ_[p]) : PolynomialPowerSeries ℂ_[p]⟦X⟧ := mp Polynomial.coeToPowerSeries.ringHom (lf a)
theorem lm_apply₂ (ξ : ℂ_[p]) (η) : lm (ξ, η) = C (Polynomial.C (C ξ * X)) + X * C (η.map C) := by
  change mp _ (_ + _) = _
  simp only [mp, map_add, map_mul, map_C, map_X, Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.map_map, ← Polynomial.C_mul_X_eq_monomial, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
  congr 4; ext1; simp
theorem dw_Ex (y) : dw (PlaneCharacter x A t y) = C (Polynomial.C (C (x y))) * PlaneCharacter x A t y := polynomialPowerSeries_coeff_ext fun i n j => by
  rw [cf_dw_eq_succ_mul, cf, cf, coeff_C_mul, Polynomial.coeff_C_mul, coeff_C_mul, ← cf, ← cf, cf_planeCharacter, cf_planeCharacter, Nat.factorial_succ]
  have := i.cast_add_one_ne_zero (R := ℂ_[p])
  push_cast; field_simp; ring
theorem derivations_planeCharacter (y) : a0 α β (PlaneCharacter x A t y) = lm (α * x y, β • A y + (A y).derivative) * PlaneCharacter x A t y ∧ aw (PlaneCharacter x A t y) = lm (0, .C (x y)) * PlaneCharacter x A t y := by
  refine ⟨?_, by rw [aw_eq_X_mul_dw, dw_Ex, lm_apply₂]; simp [mul_assoc]⟩
  rw [a0_eq_D0, D0, dw_Ex, lm_apply₂, add_mul, add_comm]
  refine congrArg₂ (· + ·) (by simp only [map_mul]; ring) ?_
  ext1 j
  rw [mul_assoc, WeightedDerivative, coeff_mk]
  cases j with
  | zero => simp [PlaneCharacter]
  | succ j =>
    have e : t y / j.factorial = (j + 1) * (t y / (j + 1).factorial) := by have := j.cast_add_one_ne_zero (R := ℂ_[p]); rw [Nat.factorial_succ]; push_cast; field_simp
    simp only [coeff_succ_X_mul, coeff_C_mul, PlaneCharacter, coeff_mk, e, Polynomial.derivative_smul, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_map, Polynomial.derivative_pow_succ]
    simp [Algebra.smul_def, PowerSeries.algebraMap_apply]; ring
theorem tendsto_inv_smul_Ex_sub_one {u : ℕ → U} {r : ℕ → ℂ_[p]} {ξ η} (T : Tendsto r atTop (𝓝 0)) (r0 : ∀ N, r N ≠ 0) (o : ∀ᶠ N in atTop, t (u N) = 1) (hx : Tendsto (fun N => (r N)⁻¹ * x (u N)) atTop (𝓝 ξ))
    (hA : ∀ n, Tendsto (fun N => (r N)⁻¹ * (A (u N)).coeff n) atTop (𝓝 (η.coeff n))) : Tendsto (fun N => (r N)⁻¹ • (PlaneCharacter x A t (u N) - 1)) atTop (𝓝 (lm (ξ, η))) := tendsto_iff_tendsto_cf.2 fun i n j => by
  have P (j) : ∀ n, Tendsto (fun N => (((r N)⁻¹ • A (u N)) ^ j).coeff n) atTop (𝓝 ((η ^ j).coeff n)) := by
    induction j with
    | zero => simp
    | succ j I => exact fun n => by simp only [pow_succ, Polynomial.coeff_mul]; exact tendsto_finset_sum _ fun _ _ => (I _).mul (hA _)
  have := ((T.pow (i + j - 1)).mul (((hx.pow i).mul (P j n)).const_mul (if i + j = 0 then 0 else 1 / i.factorial / j.factorial : ℂ_[p])))
  convert this.congr' (o.mono fun N w => ?_) using 2
  · rw [cf_linearForm]
    rcases j with _ | _ | j <;> rcases i with _ | _ | i <;> rcases n with _ | n <;> simp [Polynomial.coeff_one]
  rw [polynomialPowerSeries_coeff_smul, polynomialPowerSeries_coeff_sub, cf_planeCharacter, w, smul_pow, Polynomial.coeff_smul, eq_inv_mul_iff_mul_eq₀ (r0 N)]
  split_ifs with q
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 q
    simp [cf, Polynomial.coeff_one, apply_ite constantCoeff]
  · rw [← mul_assoc, mul_pow_sub_one q, show cf i n j (1 : PolynomialPowerSeries ℂ_[p]⟦X⟧) = 0 by
      rcases j with _ | j <;> rcases i with _ | i <;> simp [cf, Polynomial.coeff_one, coeff_one, apply_ite (coeff _)] at q ⊢]
    have := r0 N
    simp only [smul_eq_mul, mul_pow, inv_pow, pow_add]; field_simp; simp
variable [TopologicalSpace Q] [IsTopologicalGroup Q] {G : Subgroup (MulAut Q)} (H : AdK p G) (o : IsOpen (U : Set Q)) (ht : t ∈ FiniteOrderCharacters₂ p U) (hx : IsZeroExtendedHom U x) (hA : ∀ n, IsZeroExtendedHom U fun y => (A y).coeff n)
  (mu : ∀ y z, PlaneCharacter x A t (y * z) = PlaneCharacter x A t y * PlaneCharacter x A t z) {c c' : U → PolynomialPowerSeries ℂ_[p]⟦X⟧} (m : c ∈ PlaneCocycles (PlaneCharacter x A t)) (q : ∀ i n j, IsPolynomialAlongLayer (xt i n j c))
include H o
theorem pq_of_ho {l : Q → ℂ_[p]} (h : IsZeroExtendedHom U l) : IsPolynomialAlongLayer l := indexOperator_aux_le_of_finiteOrder H o (ψ := 1) (IsLocallyConstant.const 1) (by
  convert ad_ex (ψ := (1 : U →* ℂ_[p])) o (c := l ∘ Subtype.val) (Submodule.subset_span ⟨h.1.comp continuous_subtype_val, fun u v => by simpa using h.2.2 _ u.2 _ v.2⟩) using 1
  exact funext fun y => (em (y ∈ U)).elim (fun w => (ad_e1 (l ∘ Subtype.val) ⟨y, w⟩).symm) fun w => (h.2.1 y w).trans (ad_e0 _ w).symm)
include ht hx hA mu m q
theorem cocycle_log_mul {k} (s : k ∈ G) (a : ActsOnCoefficients (lg k) c c') (y z : U) {η : Polynomial ℂ_[p]} (e : ∀ n, η.coeff n = lg k (fun y => (A y).coeff n) y) : c' (y * z) = c' y + PlaneCharacter x A t y * c' z + lm (lg k x y, η) * PlaneCharacter x A t y * c z := by
  have p0 (N : ℕ) : (p : ℂ_[p]) ^ N ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have T : Tendsto (fun N : ℕ => (p : ℂ_[p]) ^ N) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one)
  have F (y : U) : ∃ f : ℕ → U, ∀ᶠ N in atTop, (k ^ p ^ N) y = f N * y ∧ t (f N) = 1 := ⟨fun N => if h : (k ^ p ^ N) y * y.1⁻¹ ∈ U then ⟨_, h⟩ else 1, (ad_ev H s (isOpen_map_ker_of_finiteOrderCharacter o ht) y).mono fun N ⟨w, w1, w2⟩ => by
    beta_reduce; rw [dif_pos (w2 ▸ w.2)]; exact ⟨by simp, (congrArg t (Subtype.ext w2.symm)).trans w1⟩⟩
  choose f hf using F
  have K (y : U) (g : ℕ → U) (h : ∀ᶠ N in atTop, (k ^ p ^ N) y = g N) : Tendsto (fun N : ℕ => ((p : ℂ_[p]) ^ N)⁻¹ • (c (g N) - c y)) atTop (𝓝 (c' y)) := tendsto_iff_tendsto_cf.2 fun i n j => by
    simp only [a i n j y, polynomialPowerSeries_coeff_smul, polynomialPowerSeries_coeff_sub, ← extendByZero_apply_coe₂]; exact (ad_tend H s (q i n j) y).congr' (h.mono fun N w => by simp only [w])
  have L {l : Q → ℂ_[p]} (h : IsZeroExtendedHom U l) : Tendsto (fun N : ℕ => ((p : ℂ_[p]) ^ N)⁻¹ * l (f y N)) atTop (𝓝 (lg k l y)) := (ad_tend H s (pq_of_ho H o h) y).congr' ((hf y).mono fun N w => by simp only [w.1, h.2.2 _ (f y N).2 _ y.2, add_sub_cancel_right])
  have Z := K z (fun N => f z N * z) ((hf z).mono fun _ w => w.1)
  have W : Tendsto (fun N => c (f z N * z)) atTop (𝓝 (c z)) := tendsto_iff_tendsto_cf.2 fun i n j => by simpa [p0] using (T.mul (tendsto_iff_tendsto_cf.1 Z i n j)).add_const (cf i n j (c z))
  refine tendsto_nhds_unique (K _ (fun N => f y N * y * (f z N * z)) (((hf y).and (hf z)).mono fun N w => by simp [w.1.1, w.2.1])) ((((K y (fun N => f y N * y) ((hf y).mono fun _ w => w.1)).add (Z.const_mul _)).add
    (((tendsto_inv_smul_Ex_sub_one T p0 ((hf y).mono fun _ w => w.2) (L hx) fun n => e n ▸ L (hA n)).mul_const _).mul W)).congr fun N => ?_)
  rw [(mem_planeCocycles_iff.1 m).2 y z, (mem_planeCocycles_iff.1 m).2 (f y N * y), mu]
  simp only [Algebra.smul_def]; ring
theorem cocycle_weightedLog_mul {N} (dN : ∀ y, (A y).natDegree ≤ N) (ea : ∀ k ∈ G, ∃ c', ActsOnCoefficients (lg k) c c') {θ : MulAut Q →₀ ℂ_[p]} (s : ∀ k ∈ θ.support, k ∈ G) (a : ActsOnCoefficients (lw θ) c c') (y z : U) {η : Polynomial ℂ_[p]}
    (e : ∀ n, η.coeff n = lw θ (fun y => (A y).coeff n) y) : c' (y * z) = c' y + PlaneCharacter x A t y * c' z + lm (lw θ x y, η) * PlaneCharacter x A t y * c z := by
  choose! g hg using ea
  have P (k) : ∃ η : Polynomial ℂ_[p], ∀ n, η.coeff n = lg k (fun y => (A y).coeff n) y := ⟨∑ n ∈ Finset.range (N + 1), .monomial n (lg k (fun y => (A y).coeff n) y), fun n => by
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with w
    exacts [rfl, by simp [lg, fun y => Polynomial.coeff_eq_zero_of_natDegree_lt ((dN y).trans_lt (not_lt.1 w)), tendsto_const_nhds.limUnder_eq]]⟩
  choose P hP using P
  have u (y) : c' y = ∑ k ∈ θ.support, θ k • g k y := polynomialPowerSeries_coeff_ext fun i n j => by
    simp only [a i n j y, lw, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, polynomialPowerSeries_coeff_sum, polynomialPowerSeries_coeff_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun k w => congrArg _ (hg k (s k w) i n j y).symm
  have v : lm (lw θ x y, η) = ∑ k ∈ θ.support, θ k • lm (lg k x y, P k) := polynomialPowerSeries_coeff_ext fun i n j => by
    simp only [polynomialPowerSeries_coeff_sum, polynomialPowerSeries_coeff_smul, cf_linearForm, e, hP]; split_ifs <;> simp [lw, Finsupp.sum]
  simp only [u, v, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k w => ?_
  rw [cocycle_log_mul H o ht hx hA mu m q (s k w) (hg k (s k w)) y z (hP k)]
  simp only [Algebra.smul_def]; ring
end ProPGrothendieck.SO.P
