import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part07

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
open IntermediateField PowerSeries Finset ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.O ProPGrothendieck.SurfaceActionWeightCriterion Filter Topology
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
theorem norm_natCast_prime_eq_inv₂ : ‖(p : Qb p)‖ = (p : ℝ)⁻¹ := by
  have h := PadicAlgCl.norm_extends p (p : ℚ_[p])
  rw [map_natCast] at h
  rw [h, Padic.norm_p]
theorem norm_prime_eq_norm_primitiveRoot_sub_one_pow {ζ : Qb p} (z : IsPrimitiveRoot ζ p) : ‖(p : Qb p)‖ = ‖ζ - 1‖ ^ (p - 1) := by
  obtain ⟨κ, k1, k2, -⟩ := exists_smul_p_eq_pow_smul_abv_eq_one (v := NormedField.toAbsoluteValue (Qb p)) (PadicAlgCl.isNonarchimedean p) (fun _ => rfl) z
  have := congrArg norm k1
  rw [smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, show ‖κ‖ = 1 from k2, mul_one, norm_pow, ← mul_pow_sub_one hp.out.ne_zero] at this
  exact mul_left_cancel₀ (norm_sub_one_pos_and_lt_one z).1.ne' this
def discRadiusOfRootOfUnity (ζ : Qb p) (e : ℕ) : ℝ := ‖ζ - 1‖ * (p : ℝ) ^ ((p : ℝ)⁻¹ ^ e)
theorem discRadiusOfRootOfUnity_spec {ζ : Qb p} (z : IsPrimitiveRoot ζ p) : 1 ≤ discRadiusOfRootOfUnity ζ 0 ^ p ∧ (∀ e, 0 < discRadiusOfRootOfUnity ζ e ∧ ‖(p : Qb p)‖ * discRadiusOfRootOfUnity ζ e = discRadiusOfRootOfUnity ζ (e + 1) ^ p ∧ discRadiusOfRootOfUnity ζ (e + 1) ^ p = ‖ζ - 1‖ ^ p * (p : ℝ) ^ ((p : ℝ)⁻¹ ^ e) ∧
    ‖ζ - 1‖ * (p : ℝ) ^ ((p : ℝ)⁻¹ ^ (e + 1)) < 1) ∧ ∀ η, ‖ζ - 1‖ < η → ∃ e, discRadiusOfRootOfUnity ζ e < η := by
  have pp := hp.out
  have p1 : (1 : ℝ) < p := by exact_mod_cast pp.one_lt
  have p0 : (0 : ℝ) < p := by positivity
  have i1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ p1
  obtain ⟨l0, l1⟩ := norm_sub_one_pos_and_lt_one z
  have a := norm_prime_eq_norm_primitiveRoot_sub_one_pow z
  have b : ∀ e, discRadiusOfRootOfUnity ζ (e + 1) ^ p = ‖ζ - 1‖ ^ p * (p : ℝ) ^ ((p : ℝ)⁻¹ ^ e) := fun e => by
    rw [discRadiusOfRootOfUnity, mul_pow, ← Real.rpow_mul_natCast p0.le, pow_succ, inv_mul_cancel_right₀ p0.ne']
  have c : ∀ e, ‖(p : Qb p)‖ * discRadiusOfRootOfUnity ζ e = discRadiusOfRootOfUnity ζ (e + 1) ^ p := fun e => by rw [b, a, discRadiusOfRootOfUnity, ← mul_assoc, pow_sub_one_mul pp.ne_zero]
  refine ⟨one_le_pow₀ ?_, fun e => ⟨by unfold discRadiusOfRootOfUnity; positivity, c e, b e, (pow_lt_one_iff_of_nonneg (by positivity) pp.ne_zero).1 ((c e).symm.trans_lt ?_)⟩, fun η h => ?_⟩
  · rw [discRadiusOfRootOfUnity, pow_zero, Real.rpow_one, ← div_le_iff₀ p0, one_div, ← norm_natCast_prime_eq_inv₂, a]
    exact pow_le_of_le_one l0.le l1.le (by have := pp.two_le; omega)
  · rw [norm_natCast_prime_eq_inv₂, inv_mul_lt_one₀ p0]
    exact (mul_lt_of_lt_one_left (by positivity) l1).trans_le ((Real.rpow_le_rpow_of_exponent_le p1.le (pow_le_one₀ (by positivity) i1.le)).trans_eq (Real.rpow_one _))
  · have := ((Real.continuous_const_rpow p0.ne').continuousAt.tendsto.comp (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) i1)).const_mul ‖ζ - 1‖
    exact (this.eventually_lt_const (by simpa using h)).exists
section
variable {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖)
include na in
omit [Algebra (Qb p) F] in
theorem val_one_add_sum_pow_sub_le {I : Type} (s : Finset I) {a : I → F} {ρ : ℝ} (r0 : 0 ≤ ρ) (r1 : ρ ≤ 1) (h : ∀ i, v (a i) ≤ ρ) : v (1 + ∑ i ∈ s, a i) ≤ 1 ∧ v ((1 + ∑ i ∈ s, a i) ^ p - (1 + ∑ i ∈ s, a i ^ p)) ≤ v p * ρ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; positivity
  | insert i s n ih =>
    rw [sum_insert n, sum_insert n, add_left_comm, add_left_comm 1]
    refine ⟨abv_add_le_of_le_of_le na ((h i).trans r1) ih.1, ?_⟩
    obtain ⟨c, e⟩ := exists_add_pow_prime_eq hp.out (⟨_, (h i).trans r1⟩ : integralElementsSubring₂ na) ⟨_, ih.1⟩
    rw [show (a i + _) ^ p = a i ^ p + (1 + ∑ i ∈ s, a i) ^ p + p * a i * (1 + ∑ i ∈ s, a i) * c from congrArg Subtype.val e, add_sub_right_comm, add_sub_add_left_eq_sub, mul_assoc]
    refine abv_add_le_of_le_of_le na ih.2 ?_
    rw [map_mul, map_mul]
    exact (mul_le_of_le_one_right (by positivity) ((integralElementsSubring₂ na).mul_mem ih.1 c.2)).trans (mul_le_mul_of_nonneg_left (h i) (v.nonneg _))
include na vc in
theorem exists_one_add_eq_pow_mul_one_add_level_succ (s0 : S0) (p2 : p ≠ 2) {L' : IntermediateField (Qb p) F} (le : L ≤ L') {w Z : F} (sm : IsSmoothWithCoordinate v D L (w ^ p)) (m : w ∈ L') (w1 : v w = 1) (mZ : Z ∈ L) (z1 : v (1 + Z) = 1) {ρ : ℝ} (r0 : 0 ≤ ρ)
    (h : v Z ≤ ρ ^ p) : ∃ g ∈ L', ∃ Z' ∈ L', 1 + Z = g ^ p * (1 + Z') ∧ v g = 1 ∧ v Z' ≤ ‖(p : Qb p)‖ * ρ := by
  have pp := hp.out
  have vp : v p = ‖(p : Qb p)‖ := by rw [← vc, map_natCast (algebraMap (Qb p) F)]
  have p1 : v p < 1 := vp ▸ AbsoluteGenusZero.padicAlgCl_norm_prime_lt_one₂
  obtain ⟨μ, m0, m1, m2, m3⟩ : ∃ μ, 0 ≤ μ ∧ μ ≤ 1 ∧ μ ≤ ρ ∧ v Z ≤ μ ^ p := (le_total ρ 1).elim (fun o => ⟨ρ, r0, o, le_rfl, h⟩) fun o => ⟨1, zero_le_one, le_rfl, o, by simpa using abv_sub_le_of_le_of_le na z1.le v.map_one.le⟩
  obtain ⟨s1, s2⟩ := s0 p F v D L p2 na vc _ sm
  obtain ⟨b, hb⟩ := (s2 Z mZ).1
  obtain ⟨f1, f2⟩ := val_one_add_sum_pow_sub_le (p := p) na univ (a := fun i : Fin p => w ^ i.1 * b i) m0 m1 fun i => by
    rw [map_mul, map_pow, w1, one_pow, one_mul]
    refine (pow_le_pow_iff_left₀ (v.nonneg _) m0 pp.ne_zero).1 ((s1 b i).trans (le_trans ?_ m3))
    simpa using abv_sub_le_of_le_of_le na le_rfl (hb.trans (mul_le_of_le_one_right (v.nonneg Z) p1.le))
  have mg : 1 + ∑ i : Fin p, w ^ i.1 * b i ∈ L' := add_mem (one_mem _) (sum_mem fun i _ => mul_mem (pow_mem m _) (le (b i).2))
  generalize 1 + ∑ i : Fin p, w ^ i.1 * b i = g at *
  have e := abv_sub_le_of_le_of_le na (hb.trans ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left (m3.trans (pow_le_of_le_one m0 m1 pp.ne_zero)) (v.nonneg _)))) f2
  simp only [mul_pow, ← pow_mul, mul_comm p] at e
  rw [show ∀ a b c : F, a - b - (c - (1 + b)) = 1 + a - c from fun _ _ _ => by ring] at e
  have g1 : v g = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg _) pp.ne_zero).1 (by
    rw [← map_pow, ← z1]; exact abv_eq_of_abv_sub_lt₂ na (by rw [v.map_sub, z1]; exact e.trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (v.nonneg _) p1 m1)))
  have g0 : g ≠ 0 := v.ne_zero_iff.1 (g1 ▸ one_ne_zero)
  refine ⟨g, mg, _, div_mem (sub_mem (add_mem (one_mem _) (le mZ)) (pow_mem mg p)) (pow_mem mg p), by field_simp; ring, g1, ?_⟩
  rw [map_div₀, map_pow, g1, one_pow, div_one, ← vp]
  exact e.trans (mul_le_mul_of_nonneg_left m2 (v.nonneg _))
variable (v D L) in
structure c7H (A : Subring F) (u : F) (Z : (F → ℂ_[p]) → Prop) : Prop where
  ad : ∀ z, Z z → z 1 = 1 ∧ ∀ a ∈ A, ∀ b ∈ A, z (a + b) = z a + z b ∧ z (a * b) = z a * z b
  cv : ∀ c : ℂ_[p], ‖c - 1‖ < 1 ↔ ∃ z, Z z ∧ z u = c
  se : ∀ a ∈ A, a ∈ L → ∃ c : ℕ → Qb p, FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range c)) ∧ IsGreatest (Set.range fun n => ‖c n‖) (v a) ∧
    ∀ z, Z z → HasSum (fun n => c n * (z u - 1) ^ n) (z a) ∧ HasSum (fun n => (n + 1 : ℕ) * c (n + 1) * (z u - 1) ^ n) (z (D a / D u))
  de : ∀ a ∈ A, a ∈ L → D a / D u ∈ A ∧ D a / D u ∈ L
  fr : ∀ e ∈ L, ∃ β ∈ A, β ∈ L ∧ v β = 1 ∧ β * e ∈ A
variable {A : Subring F} {u : F} {Z : (F → ℂ_[p]) → Prop} (h : c7H v D L A u Z)
include h
theorem c7H.uq {a b : ℕ → ℂ_[p]} (k : ∀ z, Z z → ∃ S, HasSum (fun n => a n * (z u - 1) ^ n) S ∧ HasSum (fun n => b n * (z u - 1) ^ n) S) (n : ℕ) : a n = b n := coeff_eq_of_hasSum_eq_on_unit_disc (fun w o => by
  obtain ⟨z, z1, z2⟩ := (h.cv (w + 1)).1 (by simpa using o)
  simpa [z2] using k z z1) n
theorem c7H.d0 {a : F} (m : a ∈ A) (m' : a ∈ L) : v (D a / D u) ≤ v a := by
  obtain ⟨c, -, c1, c2⟩ := h.se a m m'
  obtain ⟨c', -, ⟨⟨n, d1⟩, -⟩, d2⟩ := h.se _ (h.de a m m').1 (h.de a m m').2
  have := congrArg norm (h.uq (fun z o => ⟨_, (d2 z o).1, (c2 z o).2⟩) n)
  rw [norm_mul, PadicComplex.norm_extends, PadicComplex.norm_extends] at this
  exact (d1.symm.trans this).trans_le ((mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)).trans (c1.2 ⟨_, rfl⟩))
include na
theorem c7H.d1 {a : F} (m : a ∈ L) : v (D a / D u) ≤ v a := by
  obtain ⟨β, b1, b2, b3, b4⟩ := h.fr a m
  have := abv_sub_le_of_le_of_le na ((h.d0 b4 (mul_mem b2 m)).trans_eq (by rw [map_mul, b3, one_mul])) (b := a * (D β / D u)) (by
    rw [map_mul]; exact mul_le_of_le_one_right (v.nonneg _) ((h.d0 b1 b2).trans_eq b3))
  rwa [D.leibniz, smul_eq_mul, smul_eq_mul, add_div, mul_div_assoc a, add_sub_cancel_right, mul_div_assoc, map_mul, b3, one_mul] at this
theorem c7H.ph : ∃ φ : ↥(A ⊓ L.toSubring ⊓ integralElementsSubring₂ na) →+* integralSeriesOverFiniteExtensions p, ∀ a, integralSeriesGaussNorm p (φ a) = v a ∧ (∀ z, Z z → ∀ o : ‖z u - 1‖ < 1, integralSeriesEval o (φ a) = z a) ∧ ∃ a', a'.1 = D a / D u ∧ φ a' = integralSeriesDerivation p (φ a) := by
  choose c c1 c2 c3 using fun a : ↥(A ⊓ L.toSubring ⊓ integralElementsSubring₂ na) => h.se a a.2.1.1 a.2.1.2
  let φ : ↥(A ⊓ L.toSubring ⊓ integralElementsSubring₂ na) → integralSeriesOverFiniteExtensions p := fun a => ⟨.mk (c a), ⟨_, c1 a, fun n => by rw [coeff_mk]; exact subset_adjoin _ _ ⟨n, rfl⟩⟩, fun n => by rw [coeff_mk]; exact ((c2 a).2 ⟨n, rfl⟩).trans a.2.2⟩
  have e : ∀ a z, Z z → ∀ o : ‖z u - 1‖ < 1, integralSeriesEval o (φ a) = z a := fun a z m o => (hasSum_integralSeriesEval o _).unique (by simpa only [φ, coeff_mk] using (c3 a z m).1)
  have q : ∀ G G' : integralSeriesOverFiniteExtensions p, (∀ z, Z z → ∀ o : ‖z u - 1‖ < 1, integralSeriesEval o G = integralSeriesEval o G') → G = G' := fun G G' k => Subtype.ext (PowerSeries.ext fun n => (algebraMap _ ℂ_[p]).injective
    (h.uq (a := fun n => (coeff n G.1 : Qb p)) (b := fun n => (coeff n G'.1 : Qb p)) (fun z m => have o := (h.cv _).2 ⟨z, m, rfl⟩; ⟨_, hasSum_integralSeriesEval o G, k z m o ▸ hasSum_integralSeriesEval o G'⟩) n))
  refine ⟨.mk' ⟨⟨φ, q _ _ fun z m o => by rw [e _ z m, map_one]; exact (h.ad z m).1⟩, fun a b => q _ _ fun z m o => ?_⟩ fun a b => q _ _ fun z m o => ?_, fun a => ⟨?_, e a,
    ⟨_, h.de _ a.2.1.1 a.2.1.2, (h.d0 a.2.1.1 a.2.1.2).trans a.2.2⟩, rfl, q _ _ fun z m o => (e _ z m o).trans ((c3 a z m).2.unique ?_)⟩⟩
  · rw [map_mul, e _ z m, e _ z m, e _ z m]; exact ((h.ad z m).2 _ a.2.1.1 _ b.2.1.1).2
  · change integralSeriesEval o (φ (a + b)) = integralSeriesEval o (φ a + φ b)
    rw [map_add, e _ z m, e _ z m, e _ z m]; exact ((h.ad z m).2 _ a.2.1.1 _ b.2.1.1).1
  · obtain ⟨n, hn⟩ := (c2 a).1
    change integralSeriesGaussNorm p (φ a) = _
    exact le_antisymm (integralSeriesGaussNorm_le_of_norm_coeff_le fun n => by rw [coeff_mk]; exact (c2 a).2 ⟨n, rfl⟩) (by have := norm_coeff_le_integralSeriesGaussNorm (φ a) n; rwa [coeff_mk, show ‖c a n‖ = _ from hn] at this)
  · change HasSum _ (integralSeriesEval o (integralSeriesDerivation p (φ a)))
    convert hasSum_integralSeriesEval o (integralSeriesDerivation p (φ a)) using 3 with n
    rw [show coeff n (integralSeriesDerivation p (φ a)).1 = c a (n + 1) * (n + 1) from (coeff_derivative _ n).trans (by rw [coeff_mk])]
    simp [PadicComplex.coe_eq, mul_comm]
theorem c7H.nf {ζ : Qb p} (hz : IsPrimitiveRoot ζ p) {y g₀ G₀ g₁ G₁ : F} {C η : ℝ} (m : y ∈ A) (m' : y ^ p ∈ L) (y1 : v y = 1) (y2 : ∀ z, Z z → ‖z y‖ = 1) (C2 : ‖ζ - 1‖ * C < 1)
    (a0 : g₀ ∈ L ∧ G₀ ∈ L ∧ v g₀ = 1 ∧ y ^ p = g₀ ^ p * (1 + G₀)) (a1 : g₁ ∈ L ∧ G₁ ∈ L ∧ v g₁ = 1 ∧ y ^ p = g₁ ^ p * (1 + G₁)) (b0 : v G₀ ≤ ‖ζ - 1‖ ^ p * C) (e0 : ‖ζ - 1‖ < η)
    (b1 : v G₁ ≤ η ^ p) (b2 : η ^ p ≤ v (D G₁ / D u)) : ∃ (g a : ℕ → Qb p) (n : ℕ), (1 < ‖a n‖ ∧ (∀ i, ‖a i‖ ≤ ‖a n‖ ∧ ‖g i‖ ≤ 1) ∧ ‖g 0‖ = 1 ∧ FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range g ∪ Set.range a)) ∧
      ∀ z (B : ℂ_[p]), Z z → z y = (∑' n, g n * (z u - 1) ^ n) * (1 + (ζ - 1) * B) → ‖B ^ p - B - ∑' n, a n * (z u - 1) ^ n‖ < 1) ∧ ¬ p ∣ n ∧ ‖a n‖ ≤ C := by
  have pp := hp.out
  obtain ⟨φ, hφ⟩ := h.ph na
  obtain ⟨l0, l1⟩ := norm_sub_one_pos_and_lt_one hz
  obtain ⟨r0, r1, r2⟩ := discRadiusOfRootOfUnity_spec hz
  let f : ↥(A ⊓ L.toSubring ⊓ integralElementsSubring₂ na) := ⟨y ^ p, ⟨pow_mem m p, m'⟩, (integralElementsSubring₂ na).pow_mem y1.le p⟩
  have zp : ∀ z, Z z → ∀ n, z (y ^ n) = z y ^ n := fun z o n => by
    induction n with
    | zero => simpa using (h.ad z o).1
    | succ n ih => rw [pow_succ, pow_succ, ((h.ad z o).2 _ (pow_mem m n) _ m).2, ih]
  have uf : IsUnit (φ f) := integralSeries_isUnit_of_norm_coeff_zero _ (by
    obtain ⟨z, z1, z2⟩ := (h.cv 1).1 (by simp)
    have o := (h.cv _).2 ⟨z, z1, rfl⟩
    have := (hasSum_integralSeriesEval o (φ f)).unique (hasSum_single 0 fun n o => by simp [z2, o])
    rw [(hφ f).2.1 z z1, pow_zero, mul_one] at this
    rw [← PadicComplex.norm_extends, ← this, zp z z1, norm_pow, y2 z z1, one_pow])
  have it : ∀ e, ∃ g W : integralSeriesOverFiniteExtensions p, φ f = g ^ p * (1 + W) ∧ ∀ n, ‖coeff (p * n) W.1‖ ≤ discRadiusOfRootOfUnity ζ e ^ p := fun e => by
    induction e with
    | zero => exact ⟨1, φ f - 1, by simp, fun n => ((φ f - 1).2.2 _).trans r0⟩
    | succ e ih =>
      obtain ⟨g, W, u1, u2⟩ := ih
      obtain ⟨g', W', u3, u4⟩ := integralSeries_one_add_eq_pow_mul_one_add (isUnit_of_mul_isUnit_right (u1 ▸ uf)) (r1 e).1 u2
      exact ⟨g * g', W', by rw [u1, u3, mul_pow, mul_assoc], (r1 e).2.1 ▸ u4⟩
  obtain ⟨e, he⟩ := r2 η e0
  obtain ⟨g, W, u1, u2⟩ := it e
  have uW := norm_coeff_zero_of_integralSeries_isUnit (isUnit_of_mul_isUnit_right (u1 ▸ uf))
  have ug := (isUnit_pow_iff pp.ne_zero).1 (isUnit_of_mul_isUnit_left (u1 ▸ uf))
  have cm : ∀ g₀ G₀ R, g₀ ∈ L ∧ G₀ ∈ L ∧ v g₀ = 1 ∧ y ^ p = g₀ ^ p * (1 + G₀) → ‖ζ - 1‖ ^ p < R → v G₀ ≤ R → integralSeriesGaussNorm p W ≤ R →
      (integralSeriesGaussNorm p W < R → v (D G₀ / D u) < R) ∧ (v G₀ < R → R ≤ 1 → integralSeriesGaussNorm p (integralSeriesDerivation p W) < R) := fun g₀ G₀ R ⟨k1, k2, k3, k4⟩ lR k5 k6 => by
    obtain ⟨b, b1, b2, b3, b4⟩ := h.fr _ k1
    obtain ⟨β, c1, c2, c3, c4⟩ := h.fr _ k2
    have G1 : v (1 + G₀) = 1 := by simpa [y1, k3] using (congrArg v k4).symm
    have G2 : v (β * G₀) = v G₀ := by rw [map_mul, c3, one_mul]
    have G3 : v (b * g₀) = 1 := by rw [map_mul, b3, k3, one_mul]
    let x1 : ↥(A ⊓ L.toSubring ⊓ integralElementsSubring₂ na) := ⟨b, ⟨b1, b2⟩, b3.le⟩
    let x2 : ↥(A ⊓ L.toSubring ⊓ integralElementsSubring₂ na) := ⟨b * g₀, ⟨b4, mul_mem b2 k1⟩, G3.le⟩
    let x3 : ↥(A ⊓ L.toSubring ⊓ integralElementsSubring₂ na) := ⟨β, ⟨c1, c2⟩, c3.le⟩
    let x4 : ↥(A ⊓ L.toSubring ⊓ integralElementsSubring₂ na) := ⟨β * G₀, ⟨c4, mul_mem c2 k2⟩, G2.trans_le (by simpa using abv_sub_le_of_le_of_le na G1.le v.map_one.le)⟩
    have e1 : x1 ^ p * x3 * f = x2 ^ p * (x3 + x4) := Subtype.ext (show b ^ p * β * y ^ p = (b * g₀) ^ p * (β + β * G₀) by rw [k4]; ring)
    have := normalForms_deriv_lt pp (integralSeriesGaussNorm p) isNonarchimedean_integralSeriesGaussNorm integralSeriesGaussNorm_le_one (integralSeriesDerivation p) integralSeriesGaussNorm_derivation_le l0.le (integralSeriesGaussNorm_prime.trans (norm_prime_eq_norm_primitiveRoot_sub_one_pow hz)) lR (h := g * φ x1) ((hφ x2).1.trans G3) ((hφ x3).1.trans c3)
      (le_antisymm (integralSeriesGaussNorm_le_one _) (uW.symm.trans_le (norm_coeff_le_integralSeriesGaussNorm _ 0))) (((hφ x4).1.trans G2).trans_le k5) k6 (by rw [← map_add, ← map_pow, ← map_mul, ← e1, map_mul, map_mul, map_pow, u1]; ring)
    obtain ⟨x5, d1, d2⟩ := (hφ x3).2.2
    obtain ⟨x6, d3, d4⟩ := (hφ x4).2.2
    rwa [← d2, ← d4, ← map_mul, ← map_mul, ← map_sub, (hφ _).1, (hφ _).1, G2, show (x3 * x6 - x4 * x5).1 = β * β * (D G₀ / D u) from
      (show β * x6.1 - β * G₀ * x5.1 = _ by rw [d1, d3, D.leibniz, smul_eq_mul, smul_eq_mul]; ring), map_mul, map_mul, c3, one_mul, one_mul] at this
  have e1 := pow_lt_pow_left₀ e0 l0.le pp.ne_zero
  have lo : η ^ p ≤ integralSeriesGaussNorm p W := not_lt.1 fun o => ((cm _ _ _ a1 e1 b1 o.le).1 o).not_ge b2
  obtain ⟨n, hn, -⟩ := exists_first_norm_coeff_eq_iSup W
  replace hn : ‖coeff n W.1‖ = integralSeriesGaussNorm p W := hn
  have pn : ¬ p ∣ n := by
    rintro ⟨n, rfl⟩
    exact ((u2 n).trans_lt (pow_lt_pow_left₀ he (r1 e).1.le pp.ne_zero)).not_ge (hn ▸ lo)
  have up : integralSeriesGaussNorm p W ≤ ‖ζ - 1‖ ^ p * C := not_lt.1 fun o => by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show n ≠ 0 by rintro rfl; simp at pn)
    have := (norm_coeff_le_integralSeriesGaussNorm _ i).trans_lt ((cm _ _ _ a0 (e1.trans_le lo) (b0.trans o.le) le_rfl).2 (b0.trans_lt o) (integralSeriesGaussNorm_le_one _))
    rw [show coeff i (integralSeriesDerivation p W).1 = _ from coeff_derivative _ i, norm_mul, hn, ← Nat.cast_succ, AbsoluteGenusZero.padicAlgCl_norm_natCast_eq_one pn, mul_one] at this
    exact this.false
  have lp : 0 < ‖ζ - 1‖ ^ p := by positivity
  refine ⟨fun i => coeff i g.1, fun i => coeff i W.1 / (ζ - 1) ^ p, n, ⟨?_, fun i => ⟨?_, g.2.2 i⟩, norm_coeff_zero_of_integralSeries_isUnit ug, ?_, fun z B m e => ?_⟩, pn, ?_⟩
  · rw [norm_div, norm_pow, one_lt_div lp, hn]; exact e1.trans_le lo
  · rw [norm_div, norm_div, hn]; exact div_le_div_of_nonneg_right (norm_coeff_le_integralSeriesGaussNorm W i) (norm_nonneg _)
  · obtain ⟨K, _, k1⟩ := g.2.1
    obtain ⟨K', _, k2⟩ := W.2.1
    have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) ((ζ - 1) ^ p))
    refine (fun l : _ ≤ K ⊔ (K' ⊔ ℚ_[p]⟮(ζ - 1) ^ p⟯) => FiniteDimensional.of_injective (inclusion l).toLinearMap (inclusion_injective l)) (adjoin_le_iff.2 ?_)
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact le_sup_left (a := K) (k1 i)
    · exact le_sup_right (a := K) (div_mem (le_sup_left (a := K') (k2 i)) (le_sup_right (a := K') (mem_adjoin_simple_self _ _)))
  · have o := (h.cv _).2 ⟨z, m, rfl⟩
    have vc : ∀ c : Qb p, NormedField.toAbsoluteValue ℂ_[p] (algebraMap _ _ c) = ‖c‖ := PadicComplex.norm_extends p
    have e2 : (ζ - 1) ^ p • ∑' n, ((coeff n W.1 / (ζ - 1) ^ p : Qb p) : ℂ_[p]) * (z u - 1) ^ n = integralSeriesEval o W := by
      rw [Algebra.smul_def, ← tsum_mul_left]
      refine tsum_congr fun i => ?_
      rw [PadicComplex.coe_eq, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ (pow_ne_zero _ (norm_pos_iff.1 l0))]
      rfl
    refine val_artinSchreier_lt_one_of_kummer (PadicComplex.isNonarchimedean p) vc hz (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left ?_ lp) l0.le) C2) ?_
    · rw [← norm_pow, ← abv_smul_eq_norm_mul vc, e2, norm_pow]; exact (norm_integralSeriesEval_le_gaussNorm o W).trans up
    · have := (hφ f).2.1 z m o
      rw [u1, map_mul, map_pow, map_add, map_one, zp z m, e, mul_pow] at this
      rw [e2, Algebra.smul_def, map_sub, map_one]
      exact (mul_left_cancel₀ ((ug.map (integralSeriesEval o)).pow p).ne_zero this).symm
  · rwa [norm_div, norm_pow, div_le_iff₀' lp, hn]
end
variable {Y : ClosedProPSurfaceGroup p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {O : Subgroup Y.Q} {P : ValuationSubring T.KK → Prop} {t : T.KK} (h : mxH T v O P t)
include h
theorem exists_mul_mem_regularAtPlacesSubring₂ (M : Submonoid T.KK) (le : ∀ a ∈ M, a ∈ regularAtPlacesSubring P) (e : T.KK) (k : ∀ V, P V → e ∉ V → ∃ a ∈ M, V.valuation a < 1) : ∃ a ∈ M, a * e ∈ regularAtPlacesSubring P := by
  classical
  by_cases e0 : e = 0
  · exact ⟨1, one_mem _, by simp [e0]⟩
  have l1 : ∀ V, P V → ∃ a ∈ M, a * e ∈ V := fun V m => by
    by_cases o : e ∈ V
    · exact ⟨1, one_mem _, by simpa⟩
    obtain ⟨a, a1, a2⟩ := k V m o
    obtain ⟨c, c1, c2⟩ := h.t2 m
    obtain ⟨n, hn⟩ := h.dv m c2 e0
    have t0 : V.valuation (t - algebraMap _ _ c) ≠ 0 := (map_ne_zero _).2 (v.ne_zero_iff.1 (h.t1 c c1 ▸ one_ne_zero))
    refine ⟨_, pow_mem a1 n.natAbs, (V.valuation_le_one_iff _).1 ?_⟩
    rw [map_mul, map_pow, hn]
    refine (mul_le_mul_left (pow_le_pow_left' (h.ur m c2 a a2) _) _).trans ?_
    rw [← zpow_natCast, ← zpow_add₀ t0]
    exact zpow_le_one₀ (zero_lt_iff.2 t0) c2.le (by omega)
  have l2 : ∀ c : Qb p, ∃ a ∈ M, ∀ V, P V → mxE V t c → a * e ∈ V := fun c => by
    by_cases o : ∃ V, P V ∧ mxE V t c
    swap
    · exact ⟨1, one_mem _, fun V a b => absurd ⟨V, a, b⟩ o⟩
    obtain ⟨U, m, o⟩ := o
    have q : ∀ d, ∀ a ∈ M, T.af d a ∈ U := fun d a n => let ⟨V, b, c⟩ := h.mv m d; (c a).2 (le a n V b)
    obtain ⟨a, a1, a2⟩ := isCompact_univ.induction_on (p := fun s : Set Y.Q => ∃ a ∈ M, ∀ d ∈ s, T.af d (a * e) ∈ U) ⟨1, one_mem _, by simp⟩ (fun _ _ i ⟨a, b, c⟩ => ⟨a, b, fun d n => c d (i n)⟩)
      (fun _ _ ⟨a, b, c⟩ ⟨a', b', c'⟩ => ⟨a * a', mul_mem b b', fun d n => n.elim (fun n => by rw [mul_right_comm, map_mul]; exact mul_mem (c d n) (q d _ b'))
        fun n => by rw [mul_assoc, map_mul]; exact mul_mem (q d _ b) (c' d n)⟩) fun d _ => by
      obtain ⟨V, b, c⟩ := h.mv m d
      obtain ⟨a, a1, a2⟩ := l1 V b
      refine ⟨_, mem_nhdsWithin_of_mem_nhds (((T.lin.2 (a * e)).preimage (continuous_const_mul d⁻¹)).mem_nhds (by simp)), a, a1, fun d' n => ?_⟩
      rw [← mul_inv_cancel_left d d', map_mul T.af, RingAut.mul_apply, show T.af (d⁻¹ * d') (a * e) = a * e from n]
      exact (c _).2 a2
    exact ⟨a, a1, fun V b c => let ⟨d, k⟩ := h.cj m b o c; (k _).1 (a2 d trivial)⟩
  choose a a1 a2 using l2
  refine ⟨∏ c ∈ (h.fn e0).toFinset, a c, prod_mem fun c _ => a1 c, fun V m => ?_⟩
  obtain ⟨c, -, c2⟩ := h.t2 m
  by_cases o : V.valuation e = 1
  · exact mul_mem (prod_mem fun c _ => le _ (a1 c) V m) ((V.valuation_le_one_iff _).1 o.le)
  · rw [← prod_erase_mul _ _ ((h.fn e0).mem_toFinset.2 ⟨V, m, c2, o⟩), mul_assoc]
    exact mul_mem (prod_mem fun c _ => le _ (a1 c) V m) (a2 c V m c2)
theorem exists_invariant_mul_mem_regularAtPlacesSubring₂ (e : T.KK) : ∃ β ∈ regularAtPlacesSubring P, (∀ d, T.af d β = β) ∧ v β = 1 ∧ β * e ∈ regularAtPlacesSubring P := by
  obtain ⟨β, ⟨a, b, c⟩, d⟩ := exists_mul_mem_regularAtPlacesSubring₂ h ⟨⟨{β | β ∈ regularAtPlacesSubring P ∧ (∀ d, T.af d β = β) ∧ v β = 1}, fun a b => ⟨mul_mem a.1 b.1, fun d => by rw [map_mul, a.2.1, b.2.1], by rw [map_mul, a.2.2, b.2.2, mul_one]⟩⟩,
    one_mem _, fun d => map_one _, map_one _⟩ (fun a m => m.1) e fun V m _ => by
      obtain ⟨c, c1, c2⟩ := h.t2 m
      refine ⟨_, ⟨fun U n => sub_mem ?_ (SurfaceActionLimitTower.A.place_algebraMap_mem (h.pl n) c), fun d => by rw [map_sub, h.tM, T.lin.1], h.t1 c c1⟩, c2⟩
      exact (h.t2 n).elim fun _ k => SurfaceActionLimitTower.A.mem_place_of_valuation_sub_lt_one₃ (h.pl n) k.2
  exact ⟨β, a, b, c, d⟩
end ProPGrothendieck.CurveTowers.C
