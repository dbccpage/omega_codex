import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.FormalLine.Frame
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.FormalLine.ExponentialEigenvalue

noncomputable section
namespace ProPGrothendieck.SO.F
open PowerSeries Matrix Filter Topology ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions (IteratedDifference₂)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p}
theorem coords_sub_smul_one_pow_eq_mulVec {R Z ι : Type} [CommRing R] [AddCommGroup Z] [Module R Z] [Fintype ι] [DecidableEq ι] (κ : Z →ₗ[R] ι → R) {A : Module.End R Z} {a : Matrix ι ι R} (h : ∀ c, κ (A c) = a *ᵥ κ c) (l : R) (m : ℕ) (c) :
    κ (((A - l • 1) ^ m) c) = (a - l • 1) ^ m *ᵥ κ c := by
  induction m with
  | zero => simp
  | succ m i => simp [pow_succ', h, i, ← mulVec_mulVec, sub_mulVec, smul_mulVec]
theorem sm_top_conj (q : Y.Q) : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (MulAut.conj q) := ⟨show Continuous fun y => q * y * q⁻¹ by fun_prop, fun _ => .rfl, fun u _ => ⟨1, trivial, fun l z => by
  have a : ∀ a b, l (a * b) = l a + l b := fun a b => by simpa using (z.2.2.2 a trivial b trivial).2
  have b : l 1 = 0 := by simpa using a 1 1
  have c := a q q⁻¹
  rw [mul_inv_cancel, b] at c
  rw [MulAut.conj_apply, a, a, b]
  linear_combination -c⟩⟩
section
variable {U : Subgroup Y.Q} (cU : IsOpenCharacteristicSubgroup U) {x : Y.Q → ℂ_[p]} (hx : IsZeroExtendedHom U x) {Ψ : U →* ℂ_[p]⟦X⟧} (hΨ : ∀ t, Ψ t = (1 : U →* ℂ_[p]) t • rescale (x t) (exp ℂ_[p]))
  {I ι : Type} [Fintype I] {z : I → U} {q : Matrix ι I ℂ_[p]⟦X⟧}
include cU hΨ
theorem tendsto_ulk_sub_ulk {g : MulAut Y.Q} (G : leG p g) {c c' : ContinuousTwistedCocycles Ψ} (h : ∀ d, lec c'.1 d = lg g (lec c.1 d)) (a : ℕ → ContinuousTwistedCocycles Ψ) (e : ∀ n (y : U), (a n).1 y = lex c.1 ((g ^ p ^ n) y)) (i) :
    Tendsto (fun n : ℕ => ((p : ℂ_[p]) ^ n)⁻¹ • (cocycleCoordinates z q (a n) i - cocycleCoordinates z q c i)) atTop (𝓝 (cocycleCoordinates z q c' i)) :=
  (tendsto_ulk_of_tendsto (z := z) (q := q) (c := fun n => ((p : ℂ_[p]) ^ n)⁻¹ • (a n - c)) (fun y => by
    rw [eq_mk_of_lec_eq h y]
    exact (le_t1 cU.1 exists_le_cr_of_isOpen_subgroup (.const 1) (le_c0 hΨ) c.2 G y).congr fun n => by rw [← e, lex_in]; rfl) i).congr fun n => by rw [LinearMap.map_smul_of_tower, map_sub]; rfl
variable {η : ContinuousTwistedCocycles Ψ} (k0 : cocycleCoordinates z q η = 0) {θ : ℂ_[p]⟦X⟧} (hη : ∀ y, θ * η.1 y = Ψ y - 1)
include hx k0 hη
theorem exists_inner_log_acts_as_scalar (t : U) : ∃ E : ContinuousTwistedCocycles Ψ → ContinuousTwistedCocycles Ψ, ∀ c, (∀ d, lec (E c).1 d = lg (MulAut.conj t.1) (lec c.1 d)) ∧ cocycleCoordinates z q (E c) = (x t • X : ℂ_[p]⟦X⟧) • cocycleCoordinates z q c := by
  have x1 : x 1 = 0 := by simpa using hx.2.2 1 U.one_mem 1 U.one_mem
  have xc : ∀ a ∈ U, ∀ y, x (a * y * a⁻¹) = x y := fun a m y => by
    by_cases v : y ∈ U
    · have := hx.2.2 a m _ (inv_mem m)
      rw [mul_inv_cancel, x1] at this
      rw [hx.2.2 _ (mul_mem m v) _ (inv_mem m), hx.2.2 a m y v]
      linear_combination -this
    · rw [hx.2.1 y v, hx.2.1 _ (by rwa [U.mul_mem_cancel_right (inv_mem m), U.mul_mem_cancel_left m])]
  have xp : ∀ n : ℕ, x (t ^ n : U) = n * x t := fun n => by
    induction n with
    | zero => simpa using x1
    | succ n i => rw [pow_succ, Subgroup.coe_mul, hx.2.2 _ (t ^ n).2 _ t.2, i]; push_cast; ring
  have G := logarithm_exists_on_polynomial_functions (sm_top_conj (p := p) t.1)
  obtain ⟨E, hE⟩ := exists_end_coeff_eq_log_coeff cU hx hΨ G (lg_eq_zero_of_pow_invariant fun n y => by rw [← map_pow]; exact xc _ (pow_mem t.2 n) y)
  refine ⟨E, fun c => ⟨hE c, funext fun i => tendsto_nhds_unique (tendsto_ulk_sub_ulk cU hΨ G (hE c) (fun n => Ψ (t ^ p ^ n) • c - (c.1 (t ^ p ^ n) * θ) • η) (fun n y => ?_) i)
    (((tendsto_rescale_exp_sub_one (a := fun n => x (t ^ p ^ n : U)) (α := x t) (tendsto_const_nhds.congr fun n => ?_)).mul_const (cocycleCoordinates z q c i)).congr fun n => ?_)⟩⟩
  · generalize ha : t ^ p ^ n = a
    have c2 := (mem_Zc_iff_continuous_cocycle.1 c.2).2
    have c1 : c.1 1 = 0 := by simpa using c2 1 1
    have := c2 a a⁻¹
    rw [mul_inv_cancel, c1] at this
    rw [← map_pow, show MulAut.conj (t.1 ^ p ^ n) y = ↑(a * y * a⁻¹) by rw [← ha]; rfl, lex_in, c2, c2, map_mul]
    show Ψ a * c.1 y - c.1 a * θ * η.1 y = _
    linear_combination (-c.1 a) * hη y + Ψ y * this
  · have : (p : ℂ_[p]) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    rw [xp]; push_cast; field_simp
  · rw [map_sub, map_smul, map_smul, k0, smul_zero, sub_zero, hΨ, smul_mul_assoc, sub_mul, one_mul]; simp
theorem ulk_semilinear_boundary_eq_zero (θ0 : θ ≠ 0) {s : MulAut Y.Q} (ss : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s) {e : ℂ_[p]} (es : lg s x = -e • x) {T : Module.End ℂ_[p] (ContinuousTwistedCocycles Ψ)} (t1 : ∀ c d, lec (T c).1 d = lg s (lec c.1 d) + ((d : ℂ_[p]) * e) • lec c.1 d)
    (t2 : ∀ (r : ℂ_[p]⟦X⟧) c, T (r • c) = ulD e r • c + r • T c) : cocycleCoordinates z q (T η) = 0 := by
  have G := logarithm_exists_on_polynomial_functions ss
  have cs : ∀ n : ℕ, Continuous ⇑(s ^ n) := fun n => by
    induction n with
    | zero => exact continuous_id
    | succ n i => rw [pow_succ]; exact i.comp ss.1
  have hΨ' : ∀ t, Ψ t = rescale (x t) (exp ℂ_[p]) := fun t => by simpa using hΨ t
  have : T (θ • η) = 0 := Subtype.ext (funext fun y => by
    have a := tendsto_nhds_unique (le_t1 cU.1 exists_le_cr_of_isOpen_subgroup (.const 1) (le_c0 hΨ) (θ • η).2 G y) (((tendsto_rescale_exp_sub_one ((G x (le_ho cU.1 exists_le_cr_of_isOpen_subgroup hx)).2 y)).mul_const (Ψ y)).congr fun n => by
      rw [show (s ^ p ^ n) y = (⟨_, cU.2 _ (cs (p ^ n)) y y.2⟩ : U) from rfl, lex_in, lex_in, smul_mul_assoc]
      congr 1
      show _ = θ * η.1 _ - θ * η.1 y
      rw [hη, hη, hΨ', hΨ', sub_mul, exp_mul_exp_eq_exp_add]
      simp)
    have b : ulD e (θ * η.1 y) = (e * x y) • (X * Ψ y) := by rw [hη, eulerOperator_sub, ← map_one C, eulerOperator_C, sub_zero, hΨ', eulerOperator_rescale_exp]
    rw [eq_mk_of_lec_eq (t1 _) y]
    refine PowerSeries.ext fun d => ?_
    have a := congrArg (coeff d) a
    have b := congrArg (coeff d) b
    rw [coeff_mk, es, smul_mul_assoc, map_smul] at a
    rw [coeff_eulerOperator₂, map_smul] at b
    rw [coeff_mk, Pi.add_apply, a, Pi.smul_apply, Pi.smul_apply, lec, lex_in]
    show _ + _ * coeff d (θ * η.1 y) = 0
    rw [b]; simp)
  rw [t2] at this
  have := congrArg (cocycleCoordinates z q) this
  rw [map_add, map_smul, map_smul, k0, smul_zero, zero_add, map_zero] at this
  exact (smul_eq_zero.1 this).resolve_left θ0
omit k0 in
theorem formalLine_single_root (θ0 : θ ≠ 0) [Fintype ι] [DecidableEq ι] {b : ι → ContinuousTwistedCocycles Ψ} (B : ulB (cocycleCoordinates z q) b η) {s k : MulAut Y.Q} (ss : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s) (sk : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k) {e : ℂ_[p]} (es : lg s x = -e • x) {φ : ℂ_[p] →+ ℂ_[p]} (he : φ e = 1)
    {D} (ps : Pos s φ U D) (kD : k ∈ D) (kx : x ∘ k = x) {N} (lk : IsUnipotentLogarithm U k N) {K : Module.End ℂ_[p]⟦X⟧ (ContinuousTwistedCocycles Ψ)} (hK : ∀ c, lex (K c).1 = lex c.1 ∘ k) {u} (hu : ∀ c, cocycleCoordinates z q (K c) = u *ᵥ cocycleCoordinates z q c) :
    ∃ (c : ℂ_[p]) (M : ℕ), (u - rescale c (exp ℂ_[p]) • (1 : Matrix ι ι ℂ_[p]⟦X⟧)) ^ M = 0 := by
  have k0 := B.2.1
  have c0 : ∀ t, constantCoeff (Ψ t) = 1 := le_c0 hΨ
  have G := logarithm_exists_on_polynomial_functions sk
  obtain ⟨T, t1, t2⟩ := exists_semilinear_operator_cocycles cU hx hΨ (logarithm_exists_on_polynomial_functions ss) es
  obtain ⟨E, hE⟩ := exists_end_coeff_eq_log_coeff cU hx hΨ G (lg_eq_zero_of_pow_invariant fun n y => by
    induction n with
    | zero => rfl
    | succ n i => rw [pow_succ']; exact (congrFun kx _).trans i)
  choose F f1 f2 using exists_inner_log_acts_as_scalar cU hx hΨ k0 hη
  have kp : ∀ (m : ℕ) c, lex ((K ^ m) c).1 = lex c.1 ∘ ⇑(k ^ m) := fun m => by
    induction m with
    | zero => exact fun _ => rfl
    | succ m i => exact fun c => by rw [pow_succ, Module.End.mul_apply, i, hK, pow_succ']; rfl
  have up : ∀ (m : ℕ) c, cocycleCoordinates z q ((K ^ m) c) = u ^ m *ᵥ cocycleCoordinates z q c := fun m c => by simpa using coords_sub_smul_one_pow_eq_mulVec _ hu 0 m c
  have lm := fun c => tendsto_ulk_sub_ulk (z := z) (q := q) cU hΨ G (hE c) (fun n => (K ^ p ^ n) c) fun n y => (lex_in _ y).symm.trans (congrFun (kp _ c) y)
  have e0 : cocycleCoordinates z q (E η) = 0 := funext fun i => tendsto_nhds_unique (lm η i) (tendsto_const_nhds.congr fun n => by simp [up, k0])
  have ct : ∀ (c : ContinuousTwistedCocycles Ψ) d, Continuous (lec c.1 d) := fun c d => continuous_extension_by_zero cU.1 ((le_cc d).comp (mem_Zc_iff_continuous_cocycle.1 c.2).1)
  have sg : ∀ (a : Matrix ι ι ℂ_[p]⟦X⟧) i j, (a *ᵥ cocycleCoordinates z q (b j)) i = a i j := fun a i j => by rw [B.1]; simp
  obtain ⟨m, hm, -⟩ := lk
  refine exists_sub_rescale_exp_smul_one_pow_eq_zero e φ he (of fun i j => cocycleCoordinates z q (T (b j)) i) (of fun i j => cocycleCoordinates z q (E (b j)) i) u (m := m) (fun r => ?_) ?_ fun i j d => ?_
  · obtain ⟨L, l1, l2⟩ := ps (r + 1)
    obtain ⟨a, l2⟩ := l2 k kD
    refine ⟨L, ∑ t ∈ a.support, a t * x t, l1, fun i j => ?_⟩
    have := X_pow_dvd_ulk (z := z) (q := q) (r := r) (c := L.foldr (fun κ a => a * T - T * a - κ • a) (E.restrictScalars ℂ_[p]) (b j) - ∑ t ∈ a.support, a t • F t (b j)) (fun d l => by
      have := l2 _ (ct (b j) d) (fun y v => lex_out _ v) fun w o v => Dl_lec_eq_zero_of_le_length c0 (b j) d w (by omega) v
      rw [foldr_bracket_lec_eq_lec_foldr_bracket t1 (A := E.restrictScalars ℂ_[p]) fun c d => (hE c d).symm] at this
      rw [lec_eq_ulc, Submodule.coe_sub, map_sub, ← lec_eq_ulc, this, Submodule.coe_sum, map_sum, sub_eq_zero]
      exact Finset.sum_congr rfl fun t _ => by rw [Submodule.coe_smul_of_tower, map_smul, ← lec_eq_ulc, f1]) i
    rw [map_sub, ulk_foldr_bracket (coord_semilinear_eq_mulVec_add_eulerOperator B T t2 (ulk_semilinear_boundary_eq_zero cU hx hΨ k0 hη θ0 ss es t1 t2)) (A := E.restrictScalars ℂ_[p]) (coord_end_eq_mulVec_coord B E e0), map_sum, Pi.sub_apply, sg] at this
    convert this using 2
    simp only [Matrix.sub_apply, LinearMap.map_smul_of_tower, f2, B.1, Finset.sum_apply, Pi.smul_apply, Matrix.smul_apply, one_apply, Pi.single_apply, smul_eq_mul, smul_eq_C_mul, map_sum, map_mul, Finset.sum_mul, mul_assoc]
  · have h : ∀ (m : ℕ) (c : ContinuousTwistedCocycles Ψ), lec (((K - (1 : ℂ_[p]⟦X⟧) • 1) ^ m) c).1 0 = ((pb k - 1) ^ m) (lec c.1 0) := fun m => by
      induction m with
      | zero => exact fun _ => rfl
      | succ m i =>
        intro c
        rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, i, one_smul, LinearMap.sub_apply, lec_eq_ulc, Submodule.coe_sub, map_sub, ← lec_eq_ulc, ← lec_eq_ulc, lec_eq_coeff_lex, hK, lec_eq_coeff_lex, lec_eq_coeff_lex c.1]
        rfl
    rw [show u.map constantCoeff - 1 = (constantCoeff (R := ℂ_[p])).mapMatrix (u - (1 : ℂ_[p]⟦X⟧) • 1) by rw [one_smul, map_sub, map_one]; rfl, ← map_pow]
    refine Matrix.ext fun i j => X_dvd_iff.1 ?_
    show X ∣ ((u - (1 : ℂ_[p]⟦X⟧) • 1) ^ m) i j
    rw [← sg (_ ^ m) i j, ← coords_sub_smul_one_pow_eq_mulVec _ hu, ← pow_one X]
    refine X_pow_dvd_ulk (fun d l => ?_) i
    obtain rfl : d = 0 := by omega
    refine (h m _).trans (hm _ ⟨ct _ _, fun y v => lex_out _ v, fun v a w c => ?_⟩)
    lift v to U using a
    lift w to U using c
    rw [← Subgroup.coe_mul, lec, lex_in, lex_in, lex_in, (mem_Zc_iff_continuous_cocycle.1 (b j).2).2]
    simp [c0]
  · refine (((le_cc d).tendsto _).comp (lm (b j) i)).congr fun n => ?_
    rw [Function.comp, up, ← sg (u ^ p ^ n - 1) i j, sub_mulVec, one_mulVec, map_smul]
    rfl
end
end ProPGrothendieck.SO.F
