import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Averages
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.CocyclesWithGivenValues

noncomputable section
namespace ProPGrothendieck.SO.C
open Filter Polynomial ProPGrothendieck.IR
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
open MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [hp : Fact p.Prime]
theorem exists_pow_dvd_of_isUnit_difference (F : ℕ → ℤ_[p]) (u : IsUnit (F 1 - F 0)) (h : ∀ i m : ℕ, (p : ℤ_[p]) ^ 2 * m ∣ F (i + m + 1) - F (i + m) - (F (i + 1) - F i)) (N : ℕ) : ∃ n, (p : ℤ_[p]) ^ N ∣ F n := by
  have a : ∀ i m L : ℕ, (p : ℤ_[p]) ^ 2 * m ∣ F (i + m + L) - F (i + m) - (F (i + L) - F i) := fun i m L => L.rec (by simp) fun L q => by
    convert q.add (h (i + L) m) using 1
    rw [add_right_comm i L m, Nat.add_succ, Nat.add_succ]; ring
  have b : ∀ N i q : ℕ, (p : ℤ_[p]) ^ (N + 2) ∣ F (i + q * p ^ N) - F i - q * (F (i + p ^ N) - F i) := fun N i q => q.rec (by simp) fun q w => by
    convert w.add ((show (p : ℤ_[p]) ^ (N + 2) ∣ _ from ⟨q, by push_cast; ring⟩).trans (a i (q * p ^ N) (p ^ N))) using 1
    rw [Nat.succ_mul, ← add_assoc]; push_cast; ring
  have c : ∀ N i : ℕ, (p : ℤ_[p]) ^ (N + 1) ∣ F (i + p ^ N) - F i - p ^ N * (F 1 - F 0) := fun N i => N.rec (by simpa using (show (p : ℤ_[p]) ∣ _ from ⟨p * i, by ring⟩).trans (h 0 i)) fun N q => by
    convert (b N i p).add (pow_succ' (p : ℤ_[p]) (N + 1) ▸ mul_dvd_mul_left (p : ℤ_[p]) q) using 1
    rw [Nat.pow_succ, mul_comm p, Nat.succ_eq_add_one, pow_succ]; ring
  induction N with
  | zero => simp
  | succ N q =>
    obtain ⟨n, e, w⟩ := q
    obtain ⟨v, o⟩ := u.exists_left_inv
    obtain ⟨r, t⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec 1 (-e * v))
    refine ⟨n + (-e * v).appr 1 * p ^ N, ?_⟩
    convert ((((pow_dvd_pow _ (Nat.le_succ _)).trans (b N n ((-e * v).appr 1))).add ((c N n).mul_left ((-e * v).appr 1))).sub (Dvd.intro (r * (F 1 - F 0)) rfl)) using 1
    linear_combination w - p ^ N * (F 1 - F 0) * t - p ^ N * e * o
theorem padicInt_dvd_of_norm_le {a b : ℤ_[p]} (h : ‖b‖ ≤ ‖a‖) : a ∣ b := (eq_or_ne a 0).elim (fun o => by rw [o, norm_zero, norm_le_zero_iff] at h; simp [h]) fun o =>
  ⟨⟨b / a, (norm_div _ _).trans_le (div_le_one_of_le₀ h (norm_nonneg _))⟩, Subtype.ext (mul_div_cancel₀ b.1 (PadicInt.coe_ne_zero.2 o)).symm⟩
theorem norm_coeff_mul_le_of_degree_lt {J : Type} {c : ℕ} {ε : ℝ} (e : 0 ≤ ε) (G : MvPowerSeries J ℤ_[p]) {F : MvPowerSeries J ℤ_[p]} (h : ∀ I : J →₀ ℕ, I.degree < c → ‖MvPowerSeries.coeff I F‖ ≤ ε) (I : J →₀ ℕ) (o : I.degree < c) : ‖MvPowerSeries.coeff I (G * F)‖ ≤ ε := by
  classical
  rw [MvPowerSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg e fun z m => (norm_mul _ _).trans_le ((mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans (h _ (lt_of_le_of_lt ?_ o)))
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 m, map_add]; exact le_add_self
theorem mem_closed_subgroup_of_generators_mem₃ {Y : ClosedProPSurfaceGroup p} {U : Subgroup Y.Q} (o : IsOpen (U : Set Y.Q)) {h : ℕ} {x : Fin h ⊕ Fin h → U} (s : IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr)) (D : Subgroup U) (c : IsClosed (D : Set U)) (m : ∀ i, x i ∈ D) (y) : y ∈ D := by
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen o).isCompact
  refine SurfaceGroupOuterActions.M.mk_dense (fun N n _ => ?_) s D c (by rwa [Sum.elim_comp_inl_inr]) y
  obtain ⟨j, w⟩ := Y.pro ⟨N.map U.subtype, o.isOpenMap_subtype_val _ n⟩
  exact ((Nat.dvd_prime_pow hp.1).1 (Dvd.intro _ ((Subgroup.index_map_subtype N).symm.trans w))).imp fun _ => And.right
theorem basis_of_Uv_of_Bs {Y : ClosedProPSurfaceGroup p} {U : Subgroup Y.Q} {h : ℕ} {x : Fin h ⊕ Fin h → U} {χ : U →* SurfacePowerSeriesRing p h} (u : IsUniversalSurfaceCharacter x χ) {l} (B : IsDualBasisOfForms (p := p) U l (Subtype.val ∘ x)) :
    (∀ y, MvPowerSeries.constantCoeff (χ y) = 1) ∧ ∀ i (y : U), MvPowerSeries.coeff (.single i 1) (χ y) = l i y := by
  classical
  have a : ∀ y, MvPowerSeries.constantCoeff (χ y) = 1 := mem_closed_subgroup_of_generators_mem₃ u.1 u.2.1 ((MvPowerSeries.constantCoeff.toMonoidHom.comp χ).eqLocus 1) (isClosed_eq ((WithPiTopology.continuous_constantCoeff _).comp u.2.2.1) continuous_const)
    fun i => show MvPowerSeries.constantCoeff (χ _) = 1 by simp [u.2.2.2]
  refine ⟨a, fun i => (exists_monoidHom_eq_form (B.1 i).1).elim fun f e y => (congrArg Multiplicative.toAdd (mem_closed_subgroup_of_generators_mem₃ u.1 u.2.1 ((MonoidHom.mk' (fun y => Multiplicative.ofAdd (MvPowerSeries.coeff (.single i 1) (χ y))) fun v w => congrArg Multiplicative.ofAdd (by
    simp [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single, Finset.Nat.antidiagonal_succ, a, add_comm]; rfl)).eqLocus f) (isClosed_eq (f := fun y => MvPowerSeries.coeff (.single i 1) (χ y)) (g := fun y => (f y).toAdd)
      ((WithPiTopology.continuous_coeff _ _).comp u.2.2.1) (((B.1 i).1.1.comp continuous_subtype_val).congr e)) (fun j => ?_) y)).trans (e y).symm⟩
  exact congrArg Multiplicative.ofAdd (Eq.trans (by simp [u.2.2.2, MvPowerSeries.coeff_one, MvPowerSeries.coeff_X, Finsupp.single_left_inj]) (((B.1 i).2.2 j).symm.trans (e _)))
theorem independentMotionEstimate_of_iterateSizeBound (ad : PrimitiveBracketLosesDegree) (ak : IterateSizeBound) : IndependentMotionEstimate := by
  intro p hp Y s t q hs _ ht cm ps pt U f x sU tU hf xu ⟨C₀, id⟩
  classical
  obtain ⟨h, x₀, χ, uv⟩ := universalStatement_holds p Y.Q Y.g Y.a Y.b _ Y.odd (proP_surfaceGroup Y) Y.sf le_rfl (by rintro _ ⟨y, rfl⟩; simpa [HasMultiplier₂] using hasMultiplier_conj_one y) U sU.1
  obtain ⟨l₀, B⟩ := exists_dual_basis_of_isProPSurfaceGroup Y sU.1 uv.2.1
  have mo : ∀ {c ε ε' y z}, ε ≤ ε' → NearOnCocycleJets χ c ε y z → NearOnCocycleJets χ c ε' y z := fun e a d m I o => (a d m I o).trans e
  have tv : ∀ c y z, NearOnCocycleJets χ c 1 y z := fun _ _ _ _ _ _ _ => PadicInt.norm_le_one _
  have n0 : ∀ n : ℕ, 0 ≤ ‖(n : ℤ_[p])‖ := fun _ => norm_nonneg _
  have ab : ∀ {ε y z}, NearOnCocycleJets χ 2 ε y z → ∀ l : Y.Q → ℤ_[p], IsZeroExtendedHom U l → ‖l y - l z‖ ≤ ε := fun {ε y z} a l o => by
    have e0 := (norm_nonneg _).trans (a 0 (zero_mem _) 0 (by simp))
    rw [B.z o y, B.z o z, ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg e0 fun i _ => ?_
    rw [← sub_mul, norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)).trans (le_of_eq_of_le ?_ (a (χ · - 1) (Submodule.subset_span ⟨uv.2.2.1.sub continuous_const, fun a b => by simp only [map_mul]; ring⟩) (.single i 1) (by simp)))
    simp [(basis_of_Uv_of_Bs uv B).2]
  choose K hK using fun c => ak p Y U h x₀ χ c uv
  let a : ∀ {k}, IsOpenInvariant k U → ℕ → U → U := fun e n y => ⟨_, ((e.pow n).2 y).2 y.2⟩
  replace hK : ∀ c {k} (e : IsOpenInvariant k U) (n : ℕ) y ε, IsFrattiniTrivial p k → 0 ≤ ε → NearOnCocycleJets χ c ε y 1 → NearOnCocycleJets χ c (|K c| * ‖(n : ℤ_[p])‖ * ε) (a e n y) y := fun c k e n y ε u e0 w =>
    mo (by gcongr; exact le_abs_self _) (hK c k n y _ ε u e rfl w)
  have am : ∀ {k}, IsOpenInvariant k U → IsFrattiniTrivial p k → ∀ (n : ℕ) (l : Y.Q → ℤ_[p]) y ε, IsZeroExtendedHom U l → 0 ≤ ε → (∀ i, ‖l₀ i y‖ ≤ ε) → ‖l ((k ^ n) y) - l y‖ ≤ |K 2| * ‖(n : ℤ_[p])‖ * ε := fun e u n l y ε o e0 w => by
    rw [show l _ = _ from B.z (isForm_comp_of_isOpenInvariant o (continuous_coe_pow u.1 n) (e.pow n)) y, B.z o y, ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
    rw [← mul_sub, norm_mul, mul_comm]
    exact mul_le_mul ((ab (hK 2 e n (x₀ i) 1 u zero_le_one (tv _ _ _)) l o).trans_eq (mul_one _)) (w i) (norm_nonneg _) (by positivity)
  have it : ∀ i c : ℕ, ∃ L ≥ 0, ∀ (m η n : ℕ) (x y : U) ρ, IsUnit (f x) → ‖f y‖ ≤ ρ → ‖(η : ℤ_[p])‖ ≤ ρ → ‖(n : ℤ_[p])‖ ≤ ρ → x * a tU m y = y * a sU η (a tU n x) → NearOnCocycleJets χ (c + 2) (L * (ρ + ‖(m : ℤ_[p])‖ ^ i)) y 1 := fun i => by
    induction i with
    | zero => exact fun c => ⟨1, zero_le_one, fun m η n x y ρ _ r _ _ _ => mo (by simpa using (norm_nonneg _).trans r) (tv _ _ _)⟩
    | succ i ih =>
      intro c
      obtain ⟨L, l0, hL⟩ := ih (c + 1)
      obtain ⟨D, hD⟩ := ad p Y U h x₀ χ c uv
      refine ⟨|D| * (|K (c + 3)| * (L + 2) + 1), by positivity, fun m η n x y ρ u r r1 r2 e => ?_⟩
      have r0 := (norm_nonneg _).trans r
      have m1 := PadicInt.norm_le_one (m : ℤ_[p])
      have m0 := n0 m
      have m2 := pow_nonneg m0 (i + 1)
      have k0 := abs_nonneg (K (c + 3))
      refine mo (by rw [mul_assoc]; gcongr; exact le_abs_self _) (hD f x y _ hf u (r.trans (by nlinarith [mul_nonneg k0 l0])) fun d o I w => ?_)
      have z := (continuous_and_cocycle_of_mem_Zc₂ o).2
      have e' := congrArg d e
      rw [show d (x * y) - d (y * x) = -χ x * (d (a tU m y) - d y) + (χ y * (d (a sU η (a tU n x)) - d (a tU n x)) + χ y * (d (a tU n x) - d x)) by rw [z, z] at e' ⊢; linear_combination e', map_add, map_add]
      refine (norm_add_le_of_le (norm_coeff_mul_le_of_degree_lt (by positivity) _ (hK _ tU m y _ pt (by positivity) (hL m η n x y ρ u r r1 r2 e) d o) I w) (norm_add_le_of_le
        (norm_coeff_mul_le_of_degree_lt (by positivity) _ (hK _ sU η _ 1 ps zero_le_one (tv _ _ _) d o) I w) (norm_coeff_mul_le_of_degree_lt (by positivity) _ (hK _ tU n _ 1 pt zero_le_one (tv _ _ _) d o) I w))).trans ?_
      rw [pow_succ] at m2 ⊢
      nlinarith [mul_le_mul_of_nonneg_left r1 k0, mul_le_mul_of_nonneg_left r2 k0, mul_nonneg k0 m2, mul_nonneg (mul_nonneg (mul_nonneg k0 l0) r0) (sub_nonneg.2 m1)]
  obtain ⟨δ, d0, d1, d2⟩ : ∃ δ > (0 : ℝ), δ < 1 ∧ 4 * (|C₀| * |K 2|) * δ ≤ 1 := ⟨(4 * (|C₀| * |K 2|) + 2)⁻¹, by positivity, inv_lt_one_of_one_lt₀ (by linarith [mul_nonneg (abs_nonneg C₀) (abs_nonneg (K 2))]), mul_inv_le_one_of_le₀ (by linarith) (by positivity)⟩
  have z1 : ∀ l : Y.Q → ℤ_[p], IsZeroExtendedHom U l → l 1 = 0 := fun l o => (exists_monoidHom_eq_form o).elim fun f e => (e 1).trans (by simp)
  obtain ⟨O, cr, hO⟩ := exists_Cr_subset_of_isOpen Y (sU.1.inter (isOpen_iInter_of_finite fun i => isOpen_lt (B.1 i).1.1.norm continuous_const)) ⟨U.one_mem, Set.mem_iInter.2 fun i => (norm_eq_zero.2 (z1 _ (B.1 i).1)).trans_lt d0⟩
  refine ⟨⟨O, cr.1⟩, fun j => ?_⟩
  obtain ⟨L, l0, hL⟩ := it j 0
  have ev : ∀ M ε : ℝ, 0 < ε → ∀ᶠ k in atTop, M * ‖((p ^ k : ℕ) : ℤ_[p])‖ < ε := fun M ε e => by
    simpa only [Nat.cast_pow, norm_pow] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (n0 p) ((PadicInt.norm_lt_one_iff_dvd _).2 dvd_rfl)).const_mul M).eventually_lt_const (by simpa using e)
  have pp : ∀ k, 0 < ‖((p ^ k : ℕ) : ℤ_[p])‖ := fun k => norm_pos_iff.2 (Nat.cast_ne_zero.2 (pow_ne_zero k hp.1.ne_zero))
  filter_upwards [ev (4 * |C₀| * |K 2| * L) 1 one_pos, ev |K 2| _ (pp 2)] with k k1 k2 o oO y yU c
  have oU := (hO oO).1
  have xU : x ∈ U := by_contra fun n => xu.ne_zero (hf.2.1 x n)
  have so : ∀ o ∈ O, ∀ i, ‖l₀ i o‖ ≤ δ := fun o m i => le_of_lt (Set.mem_iInter.1 (hO m).2 i)
  have key : ∀ (a b : ℕ) z (l : Y.Q → ℤ_[p]) ρ, z ∈ U → IsZeroExtendedHom U l → Commute (conj (x * o) * t ^ p ^ k) (conj z * (s ^ a * t ^ b)) → ‖(a : ℤ_[p])‖ ≤ ρ → ‖(b : ℤ_[p])‖ ≤ ρ →
      x * o * (t ^ p ^ k) z = z * (s ^ a * t ^ b) (x * o) ∧ (ρ ≤ C₀ * ‖l ((s ^ a * t ^ b) x) - l x‖ → ρ ≤ 2 * |C₀| * ‖l ((t ^ p ^ k) z) - l z‖) := fun a b z l ρ zU hl c r1 r2 => by
    have kw := (sU.pow a).mul (tU.pow b)
    have c0 : Commute (s ^ a * t ^ b) (t ^ p ^ k) := (cm.pow_pow _ _).mul_left (.pow_pow_self _ _ _)
    have w1 := am sU ps a l ((t ^ b) o) δ hl d0.le (so _ (cr.2 _ (continuous_coe_pow pt.1 b) o oO))
    have w2 := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add w1 (am tU pt b l o δ hl d0.le (so o oO)))
    change ‖l ((s ^ a * t ^ b) o) - _‖ ≤ _ at w2
    generalize s ^ a * t ^ b = w at *
    have e : x * o * (t ^ p ^ k) z = z * w (x * o) := eq_of_conj_eq_conj (mul_right_cancel (b := t ^ p ^ k * w) (by
      rw [show conj (x * o * (t ^ p ^ k) z) * (t ^ p ^ k * w) = conj (x * o) * t ^ p ^ k * (conj z * w) from MulEquiv.ext fun _ => by simp [mul_assoc], c.eq, ← c0.eq]; exact MulEquiv.ext fun _ => by simp [mul_assoc]))
    refine ⟨e, fun r => ?_⟩
    have := congrArg l e
    rw [map_mul, hl.2.2 _ (U.mul_mem xU oU) _ (((tU.pow _).2 z).2 zU), hl.2.2 x xU o oU, hl.2.2 z zU _ (U.mul_mem ((kw.2 x).2 xU) ((kw.2 o).2 oU)), hl.2.2 _ ((kw.2 x).2 xU) _ ((kw.2 o).2 oU)] at this
    rw [show l (w x) - l x = l ((t ^ p ^ k) z) - l z - (l (w o) - l o) by linear_combination -this] at r
    have r3 := r.trans (mul_le_mul (le_abs_self C₀) (norm_sub_le_of_le le_rfl w2) (norm_nonneg _) (abs_nonneg _))
    have r4 : 0 ≤ |C₀| * |K 2| * δ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left r1 r4, mul_le_mul_of_nonneg_left r2 r4, mul_le_mul_of_nonneg_left d2 ((n0 a).trans r1)]
  rcases id with id | ⟨l, hl, lt, id⟩
  swap
  · have := (key (p ^ (j * k)) 0 y l _ yU hl (by simpa using c) le_rfl (by simp)).2 (by rw [pow_zero, mul_one]; exact id _)
    rw [show l _ = l y from congrFun (comp_pow_eq_of_comp_eq lt _) y, sub_self, norm_zero, mul_zero] at this
    exact (pp _).not_ge this
  let z : ℕ → U := fun n => n.rec ⟨y, yU⟩ fun n w => w * a sU (p ^ (j * k)) (a tU (p ^ k * n) ⟨_, U.mul_mem xU oU⟩)
  have cz : ∀ n, Commute (conj (x * o) * t ^ p ^ k) (conj (z n).1 * (s ^ p ^ (j * k) * t ^ (p ^ k * n))) := fun n => n.rec (by simpa [z] using c) fun n w =>
    (congrArg _ (MulEquiv.ext fun _ => by simp [z, a, Nat.mul_succ, pow_add, mul_assoc])).mp (w.mul_right (.refl _))
  have fz : ∀ n : ℕ, f (z (n + 1)).1 - f (z n).1 = f ((s ^ p ^ (j * k)) ((t ^ (p ^ k * n)) (x * o))) := fun n => by
    exact sub_eq_iff_eq_add'.2 (hf.2.2 _ (z n).2 _ (a sU (p ^ (j * k)) (a tU (p ^ k * n) ⟨_, U.mul_mem xU oU⟩)).2)
  have un : ∀ v w : ℤ_[p], IsUnit v → ‖w - v‖ < 1 → IsUnit w := fun v w a b => PadicInt.isUnit_iff.2 ((PadicInt.norm_eq_of_norm_add_lt_right (z1 := w) (z2 := -v) (by rwa [norm_neg, PadicInt.isUnit_iff.1 a, ← sub_eq_add_neg])).trans (by rw [norm_neg, PadicInt.isUnit_iff.1 a]))
  have u1 : IsUnit (f (x * o)) := un _ _ xu (by
    rw [hf.2.2 x xU o oU, add_sub_cancel_left, B.z hf]
    exact (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg d0.le fun i _ => (norm_mul _ _).trans_le ((mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)).trans (so o oO i))).trans_lt d1)
  have b1 : ∀ v i, ‖l₀ i v‖ ≤ 1 := fun _ _ => PadicInt.norm_le_one _
  obtain ⟨n, hn⟩ := exists_pow_dvd_of_isUnit_difference (fun n : ℕ => f (z n).1) (by
    have := congrArg f (key _ _ _ f 1 yU hf (cz 0) (PadicInt.norm_le_one _) (PadicInt.norm_le_one _)).1
    rw [hf.2.2 _ (U.mul_mem xU oU) _ (((tU.pow _).2 y).2 yU)] at this
    refine un _ _ u1 (lt_of_eq_of_lt (congrArg _ ?_) ((am tU pt (p ^ k) f y 1 hf zero_le_one (b1 y)).trans_lt ((mul_one _).trans_lt (k2.trans_le (PadicInt.norm_le_one _)))))
    exact (congrArg (· - f y - f (x * o)) this.symm).trans (by ring)) (fun i m => by
    have := am tU pt (p ^ k * m) _ ((t ^ (p ^ k * i)) (x * o)) 1 (isForm_comp_of_isOpenInvariant hf (continuous_coe_pow ps.1 (p ^ (j * k))) (sU.pow _)) zero_le_one (b1 _)
    rw [Nat.cast_mul, norm_mul, mul_one, ← mul_assoc] at this
    rw [fz, fz, mul_add, add_comm, pow_add]
    exact padicInt_dvd_of_norm_le (this.trans ((mul_le_mul_of_nonneg_right k2.le (n0 m)).trans_eq (by rw [norm_mul, Nat.cast_pow])))) (j * k)
  obtain ⟨l, hl, r⟩ := id (p ^ (j * k)) (p ^ k * n)
  obtain ⟨e, r'⟩ := key _ _ _ l _ (z n).2 hl (cz n) (le_max_left _ _) (le_max_right _ _)
  replace r := r' r
  have r1 := le_max_left ‖((p ^ (j * k) : ℕ) : ℤ_[p])‖ ‖((p ^ k * n : ℕ) : ℤ_[p])‖
  have w := ab (hK 2 tU (p ^ k) _ _ pt (by positivity) (hL (p ^ k) _ _ ⟨_, U.mul_mem xU oU⟩ (z n) _ u1 (le_trans (hn.elim fun v e => by
    rw [e, norm_mul, Nat.cast_pow]; exact mul_le_of_le_one_right (norm_nonneg _) v.2) r1) r1 (le_max_right _ _) (Subtype.ext e))) l hl
  rw [← norm_pow, ← Nat.cast_pow, ← pow_mul'] at w
  generalize max ‖((p ^ (j * k) : ℕ) : ℤ_[p])‖ _ = ρ at *
  have r4 : 0 ≤ 2 * |C₀| * |K 2| * L * ‖((p ^ k : ℕ) : ℤ_[p])‖ := by positivity
  nlinarith [r.trans (mul_le_mul_of_nonneg_left w (by positivity)), mul_le_mul_of_nonneg_left r1 r4, mul_lt_mul_of_pos_left k1 ((pp _).trans_le r1)]
end ProPGrothendieck.SO.C
