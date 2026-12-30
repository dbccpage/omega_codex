import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.GradedFrames.HomogeneousEigenvectors
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.WeightParts

noncomputable section
namespace ProPGrothendieck.SO.F
open PowerSeries Matrix ProPGrothendieck.SO.P
open scoped Classical
section
variable {k R I J L : Type} [Field k] [CommRing R] [Algebra k R] [Fintype I] [Fintype J] [Fintype L] [DecidableEq J] (d : R →ₗ[k] R) (hd : ∀ f g, d (f * g) = d f * g + f * d g)
include hd
omit [Fintype I] [Fintype L] [DecidableEq J] in
theorem matrix_mul_map_derivation (p : Matrix I J R) (g : Matrix J L R) : (p * g).map d = p.map d * g + p * g.map d := Matrix.ext fun a b => by simp [mul_apply, hd, Finset.sum_add_distrib]
theorem gt_op (A : Matrix I I R) {p : Matrix I J R} {q : Matrix J I R} {ξ : I → R} (e : q * p = 1) (o : q *ᵥ ξ = 0) (t : d ∘ ξ - A *ᵥ ξ = 0) (y : J → R) (f : R) :
    q *ᵥ (d ∘ (p *ᵥ y + f • ξ) - A *ᵥ (p *ᵥ y + f • ξ)) = (q * (p.map d - A * p)) *ᵥ y + d ∘ y := by
  have : d ∘ (p *ᵥ y + f • ξ) = p.map d *ᵥ y + p *ᵥ (d ∘ y) + (d f • ξ + f • d ∘ ξ) := funext fun a => by simp [mulVec, dotProduct, hd, Finset.sum_add_distrib]
  rw [this, sub_eq_zero.1 t]
  simp only [mulVec_add, mulVec_sub, mulVec_smul, mulVec_mulVec, o, e, Matrix.mul_sub, sub_mulVec, one_mulVec, smul_zero]
  abel
end
theorem exists_split_unimodular_isotropic {R I : Type} [CommRing R] [Fintype I] [DecidableEq I] (S : Subring R) {ξ η : I → R} {i i' : I} {c c' : R} (n : i ≠ i') (e : ξ i * c = 1) (e' : η i' * c' = 1) (o : η ⬝ᵥ ξ = 0) (m : ∀ a, ξ a ∈ S ∧ η a ∈ S) (mc : c ∈ S) (mc' : c' ∈ S) :
    ∃ r ≤ Fintype.card I, ∃ (p : Matrix I (Fin r) R) (q : Matrix (Fin r) I R), (∀ a b, p a b ∈ S ∧ q b a ∈ S) ∧ q * p = 1 ∧ q *ᵥ ξ = 0 ∧ η ᵥ* p = 0 ∧ ∀ z, η ⬝ᵥ z = 0 → ∃ f : R, z = p *ᵥ (q *ᵥ z) + f • ξ := by
  let ε := (Fintype.equivFin {a // a ≠ i ∧ a ≠ i'}).symm
  let p : Matrix I (Fin _) R := of fun a b => (Pi.single (ε b).1 1 - Pi.single i' (c' * η (ε b)) : I → R) a
  let q : Matrix (Fin _) I R := of fun b => Pi.single (ε b).1 1 - Pi.single i (c * ξ (ε b))
  have hq : ∀ z b, (q *ᵥ z) b = z (ε b) - c * ξ (ε b) * z i := fun z b => show (Pi.single (ε b).1 1 - Pi.single i (c * ξ (ε b)) : I → R) ⬝ᵥ z = _ by simp
  have p1 : ∀ b b', p (ε b) b' = (1 : Matrix _ _ R) b b' := fun b b' => by simp [p, Pi.single_apply, (ε b).2.2, one_apply, Subtype.val_inj]
  have p2 : ∀ b, p i b = 0 := fun b => by simp [p, n, (ε b).2.1.symm]
  have p3 : η ᵥ* p = 0 := funext fun b => show η ⬝ᵥ (Pi.single (ε b).1 1 - Pi.single i' (c' * η (ε b))) = 0 by simp [← mul_assoc, e']
  have s : ∀ (a b : I) x, x ∈ S → (Pi.single a x : I → R) b ∈ S := fun a b x o => by rw [Pi.single_apply]; split_ifs; exacts [o, zero_mem _]
  refine ⟨_, Fintype.card_subtype_le _, p, q, fun a b => ⟨sub_mem (s _ _ _ (one_mem _)) (s _ _ _ (mul_mem mc' (m _).2)), sub_mem (s _ _ _ (one_mem _)) (s _ _ _ (mul_mem mc (m _).1))⟩,
    Matrix.ext fun b b' => (hq (p · b') b).trans (by rw [p1, p2, mul_zero, sub_zero]), funext fun b => (hq ξ b).trans (by rw [Pi.zero_apply]; linear_combination (-ξ (ε b)) * e), p3, fun z h => ⟨c * z i, ?_⟩⟩
  generalize hw : p *ᵥ (q *ᵥ z) + (c * z i) • ξ = w
  have w1 : ∀ a ≠ i', z a = w a := fun a u => by
    rw [← hw, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases v : a = i
    · rw [v, mulVec, show p i = 0 from funext p2, zero_dotProduct]; linear_combination (-z i) * e
    obtain ⟨b, rfl⟩ : ∃ b, (ε b).1 = a := ⟨ε.symm ⟨a, v, u⟩, by simp⟩
    rw [mulVec, show p (ε b) = (1 : Matrix _ _ R) b from funext (p1 b), ← mulVec, one_mulVec, hq]; ring
  have w2 : η ⬝ᵥ (z - w) = 0 := by rw [← hw, dotProduct_sub, dotProduct_add, dotProduct_mulVec, p3, dotProduct_smul, o, h]; simp
  rw [dotProduct, Finset.sum_eq_single i' (fun a _ u => by simp [w1 a u]) (by simp)] at w2
  exact funext fun a => (em (a = i')).elim (fun u => u ▸ sub_eq_zero.1 (show (z - w) i' = 0 by linear_combination c' * w2 - (z - w) i' * e')) (w1 a)
variable {k : Type} [Field k] {β c : k} {f : PolynomialPowerSeries k⟦X⟧}
theorem gt_S : f ∈ (Polynomial.C (R := k⟦X⟧)).range.comap constantCoeff ↔ ∀ i n, cf i (n + 1) 0 f = 0 :=
  ⟨fun ⟨a, e⟩ i n => by simp [cf, ← e], fun h => ⟨_, Polynomial.ext fun n => by
    cases n
    · exact Polynomial.coeff_C_zero
    · exact PowerSeries.ext fun i => by simpa [cf] using (h i _).symm⟩⟩
theorem gt_in {i j : ℕ} (n : i * (-1) + j * β + c ≠ 0) (m : ℕ) (h : ∀ l, cf i l j ((fun f => a0 (-1) β f + c • f)^[m] f) = 0) : ∀ l, cf i l j f = 0 := by
  induction m generalizing f with
  | zero => exact h
  | succ m ih =>
    obtain ⟨D, hD⟩ := exists_bound_cf_eq_zero f (j + 1)
    refine fun l => Nat.decreasingInduction' (P := fun l => cf i l j f = 0) (n := l + D) (fun l _ _ z => ?_) le_self_add (hD _ le_add_self i j j.lt_succ_self)
    have := ih h l
    rw [polynomialPowerSeries_coeff_add, polynomialPowerSeries_coeff_smul, a0_eq_D0, cf_D0_eq_weight_mul_add, z] at this
    exact (mul_eq_zero.1 (by linear_combination this)).resolve_left n
def gw (x : k) : PolynomialPowerSeries k⟦X⟧ →ₗ[k] PolynomialPowerSeries k⟦X⟧ := x • aw
theorem gt_th {h : ℕ} (P : GeneratorValueData k h) (z) : P.th β z = a0 (-1) β ∘ z - P.A *ᵥ z := rfl
theorem gradedFrame_difference_eq {h : ℕ} (P : GeneratorValueData k h) (z) : P.de β z = gw (1 - β) ∘ z - P.B *ᵥ z := rfl
theorem gt_st {r : ℕ} (μ : Fin r → k) (M : Matrix (Fin r) (Fin r) (PolynomialPowerSeries k⟦X⟧)) (y : Fin r → PolynomialPowerSeries k⟦X⟧) (x : k) : (fun a => a0 (-1) β ((M *ᵥ y + gw x ∘ y : Fin r → _) a) + μ a • (M *ᵥ y + gw x ∘ y : Fin r → _) a) -
    (M *ᵥ (fun a => a0 (-1) β (y a) + μ a • y a) + gw x ∘ fun a => a0 (-1) β (y a) + μ a • y a) - (M *ᵥ y + gw x ∘ y) = Tm (-1) β 1 μ μ M *ᵥ y + gw (x * β) ∘ y := funext fun a => by
  simp only [gw, Pi.sub_apply, Pi.add_apply, Function.comp_apply, LinearMap.smul_apply, mulVec, dotProduct, map_add, map_sum, map_smul, a0_mul₂, a0_aw_comm, Tm_apply₂, smul_add, mul_add, add_mul, Finset.sum_add_distrib,
    sub_smul, sub_mul, Finset.sum_sub_distrib, smul_mul_assoc, mul_smul_comm, one_smul, ← Finset.smul_sum]
  module
theorem gradedFrame_iterate_bracket {I : Type} [Fintype I] {r : ℕ} {μ : Fin r → k} {B : Matrix (Fin r) (Fin r) (PolynomialPowerSeries k⟦X⟧)} {q : Matrix (Fin r) I (PolynomialPowerSeries k⟦X⟧)} {η : I → PolynomialPowerSeries k⟦X⟧} {θ δ : (I → PolynomialPowerSeries k⟦X⟧) → I → PolynomialPowerSeries k⟦X⟧} (t : ∀ z, η ⬝ᵥ z = 0 → η ⬝ᵥ θ z = 0 ∧ η ⬝ᵥ δ z = 0)
    (fa : ∀ z, η ⬝ᵥ z = 0 → q *ᵥ θ z = fun a => a0 (-1) β ((q *ᵥ z) a) + μ a • (q *ᵥ z) a) (fb : ∀ z, η ⬝ᵥ z = 0 → q *ᵥ δ z = B *ᵥ (q *ᵥ z) + gw c ∘ (q *ᵥ z)) (j : ℕ) :
    ∀ z, η ⬝ᵥ z = 0 → η ⬝ᵥ (fun T => θ ∘ T - T ∘ θ - T)^[j] δ z = 0 ∧ q *ᵥ (fun T => θ ∘ T - T ∘ θ - T)^[j] δ z = (Tm (-1) β 1 μ μ)^[j] B *ᵥ (q *ᵥ z) + gw (c * β ^ j) ∘ (q *ᵥ z) := by
  induction j with
  | zero => exact fun z o => ⟨(t z o).2, by rw [pow_zero, mul_one]; exact fb z o⟩
  | succ j ih =>
    intro z o
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    generalize (fun T => θ ∘ T - T ∘ θ - T)^[j] δ = T at ih
    generalize (Tm (-1) β 1 μ μ)^[j] B = M at ih
    change η ⬝ᵥ (θ (T z) - T (θ z) - T z) = 0 ∧ q *ᵥ (θ (T z) - T (θ z) - T z) = _
    refine ⟨by rw [dotProduct_sub, dotProduct_sub, (t _ (ih z o).1).1, (ih _ (t z o).1).1, (ih z o).1, sub_zero, sub_zero], ?_⟩
    rw [mulVec_sub, mulVec_sub, fa _ (ih z o).1, (ih _ (t z o).1).2, (ih z o).2, fa z o, gt_st, pow_succ, mul_assoc]
theorem gt_wt {n m : ℕ} (h : X ^ n ∣ (fun f => a0 (-1) β f + c • f)^[m] f) : X ^ n ∣ f - P.mu (fun i j => if i * (-1) + j * β + c = 0 then 1 else 0) f :=
  X_pow_dvd_iff.2 fun j u => Polynomial.ext fun l => PowerSeries.ext fun i => show cf i l j _ = 0 by
    rw [polynomialPowerSeries_coeff_sub, cf_mu_eq_mul]
    split_ifs with w
    · simp
    rw [zero_mul, sub_zero]
    exact gt_in w m (fun l => by rw [cf, X_pow_dvd_iff.1 h j u]; simp) l
theorem gt_fr (gb : ExistsEigenbasis) [CharZero k] [IsAlgClosed k] {h : ℕ} (P : GeneratorValueData k h) (s : ∀ a b i m, cf i (m + 1) 0 (P.A a b) = 0 ∧ cf i (m + 1) 0 (P.B a b) = 0 ∧ cf i (m + 1) 0 (P.ξ a) = 0) {i c} (e : P.ξ i * c = 1) :
    ∃ r ≤ 2 * h, ∃ (μ : Fin r → k) (p : Matrix _ (Fin r) _) (q : Matrix (Fin r) _ _), q * p = 1 ∧ q *ᵥ P.ξ = 0 ∧ (∀ b, SurfaceGroupOuterActions.mu P.ξ (p · b) = 0) ∧ (∀ z, SurfaceGroupOuterActions.mu P.ξ z = 0 → ∃ f : PolynomialPowerSeries k⟦X⟧, z = p *ᵥ (q *ᵥ z) + f • P.ξ) ∧
      q * (p.map (a0 (-1) β) - P.A * p) = diagonal fun b => algebraMap k _ (μ b) := by
  have mξ := fun a => gt_S.2 (s a a · · |>.2.2)
  have mc : c ∈ (Polynomial.C (R := k⟦X⟧)).range.comap constantCoeff := (Polynomial.isUnit_iff.1 ((IsUnit.of_mul_eq_one_right _ e).map constantCoeff)).imp fun _ => And.right
  obtain ⟨c', e', mc'⟩ : ∃ c', mv P.ξ i.swap * c' = 1 ∧ c' ∈ (Polynomial.C (R := k⟦X⟧)).range.comap constantCoeff := by
    cases i
    exacts [⟨c, e, mc⟩, ⟨-c, (neg_mul_neg _ _).trans e, neg_mem mc⟩]
  obtain ⟨r, l, p, q, m0, e0, q0, p0, sp⟩ := exists_split_unimodular_isotropic _ (by cases i <;> simp) e e' ((mu_eq_dotProduct ..).symm.trans (by simp [SurfaceGroupOuterActions.mu, mul_comm])) (fun a => ⟨mξ a, by cases a; exacts [neg_mem (mξ _), mξ _]⟩) mc mc'
  obtain ⟨μ, g, ⟨g, rfl⟩, hg, -⟩ := gb k (-1) β r (by simp) (q * (p.map (a0 (-1) β) - P.A * p)) fun a b => gt_S.1 (by
    rw [mul_apply]
    refine sum_mem fun x _ => mul_mem (m0 x a).2 ?_
    rw [Matrix.sub_apply, mul_apply, map_apply]
    exact sub_mem (gt_S.2 fun i n => by rw [a0_eq_D0, cf_D0_eq_weight_mul_add, gt_S.1 (m0 x b).1, gt_S.1 (m0 x b).1]; simp) (sum_mem fun y _ => mul_mem (gt_S.2 (s x y · · |>.1)) (m0 y b).1))
  have e1 : g.inv * q * (p * g.1) = 1 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc q, e0, Matrix.one_mul, g.inv_val]
  have q1 : (g.inv * q) *ᵥ P.ξ = 0 := by rw [← mulVec_mulVec, q0, mulVec_zero]
  have p1 : ∀ b, SurfaceGroupOuterActions.mu P.ξ ((p * g.1) · b) = 0 := fun b => (mu_eq_dotProduct ..).trans (congrFun (show mv P.ξ ᵥ* (p * g.1) = 0 by rw [← vecMul_vecMul, p0, zero_vecMul]) b)
  have s1 : ∀ z, SurfaceGroupOuterActions.mu P.ξ z = 0 → ∃ f : PolynomialPowerSeries k⟦X⟧, z = (p * g.1) *ᵥ ((g.inv * q) *ᵥ z) + f • P.ξ := fun z o => by
    rw [mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mul_assoc g.1, g.val_inv, Matrix.one_mul, ← mulVec_mulVec]
    exact sp z ((mu_eq_dotProduct ..).symm.trans o)
  have d1 : g.inv * q * ((p * g.1).map (a0 (-1) β) - P.A * (p * g.1)) = diagonal fun b => algebraMap k _ (μ b) := by
    have : g.1.map (a0 (-1) β) + q * (p.map (a0 (-1) β) - P.A * p) * g.1 = g.1 * diagonal fun b => algebraMap k _ (μ b) := Matrix.ext fun a b => by
      have := congrFun₂ hg a b
      rw [Matrix.add_apply, Tm_apply₂, Pi.zero_apply, Matrix.zero_apply, Algebra.smul_def] at this
      rw [Matrix.add_apply, mul_diagonal, map_apply]
      simp only [map_sub, map_zero] at this
      linear_combination this
    rw [matrix_mul_map_derivation _ a0_mul₂, Matrix.mul_assoc, ← Matrix.one_mul (diagonal _), ← g.inv_val, Matrix.mul_assoc, ← this, add_sub_right_comm, Matrix.mul_add q, ← Matrix.mul_assoc q p, e0, Matrix.one_mul,
      ← Matrix.mul_assoc P.A, ← Matrix.sub_mul, ← Matrix.mul_assoc q, add_comm]
  exact ⟨r, by simpa [two_mul] using l, μ, _, _, e1, q1, p1, s1, d1⟩
theorem gradedFrame_iterate_entry {r : ℕ} (μ : Fin r → k) (B : Matrix (Fin r) (Fin r) (PolynomialPowerSeries k⟦X⟧)) (a b j) : (Tm (-1) β 1 μ μ)^[j] B a b = (fun f => a0 (-1) β f + (μ a - μ b - 1) • f)^[j] (B a b) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Tm_apply₂, ih]
theorem gt_d0 : a0 (-1) β 1 = 0 ∧ aw (1 : PolynomialPowerSeries k⟦X⟧) = 0 := ⟨by simpa using a0_mul₂ (α := -1) (β := β) 1 1, by simpa using aw_mul (1 : PolynomialPowerSeries k⟦X⟧) 1⟩
theorem gt_a1 {r : ℕ} (b : Fin r) : gw c ∘ (Pi.single b 1 : Fin r → PolynomialPowerSeries k⟦X⟧) = 0 := funext fun a => by by_cases o : a = b <;> simp [gw, o, (gt_d0 (β := c)).2]
theorem exists_isMatrixOfWeight_congr_X_pow {I : Type} [Fintype I] {r n m : ℕ} {μ : Fin r → k} {B : Matrix (Fin r) (Fin r) (PolynomialPowerSeries k⟦X⟧)} {p : Matrix I (Fin r) (PolynomialPowerSeries k⟦X⟧)} {q : Matrix (Fin r) I (PolynomialPowerSeries k⟦X⟧)} {ξ η : I → PolynomialPowerSeries k⟦X⟧} {θ δ : (I → PolynomialPowerSeries k⟦X⟧) → I → PolynomialPowerSeries k⟦X⟧}
    (t : ∀ z, η ⬝ᵥ z = 0 → η ⬝ᵥ θ z = 0 ∧ η ⬝ᵥ δ z = 0 ∧ ∀ a b z', z' = (fun T => θ ∘ T - T ∘ θ - T)^[m] δ z → X ^ n ∣ z' a * ξ b - z' b * ξ a) {i} (u : IsUnit (ξ i)) (e1 : q * p = 1) (q1 : q *ᵥ ξ = 0) (p1 : ∀ b, η ⬝ᵥ (p · b) = 0)
    (fa : ∀ z, η ⬝ᵥ z = 0 → q *ᵥ θ z = fun a => a0 (-1) β ((q *ᵥ z) a) + μ a • (q *ᵥ z) a) (fb : ∀ z, η ⬝ᵥ z = 0 → q *ᵥ δ z = B *ᵥ (q *ᵥ z) + gw c ∘ (q *ᵥ z)) :
    ∃ B, IsMatrixOfWeight β 1 μ μ B ∧ ∀ b, q *ᵥ θ (p · b) = Pi.single b (algebraMap k _ (μ b)) ∧ ∀ a, X ^ n ∣ (q *ᵥ δ (p · b)) a - B a b := by
  have qp : ∀ b, q *ᵥ (p · b) = Pi.single b 1 := fun b => funext fun a => (congrFun₂ e1 a b).trans (by simp [one_apply, Pi.single_apply])
  refine ⟨of fun a b => P.mu (fun i j => if i * (-1) + j * β + (μ a - μ b - 1) = 0 then 1 else 0) (B a b), fun a b i n j o => by_contra fun u => o ?_, fun b => ⟨(fa _ (p1 b)).trans (funext fun a => ?_), fun a => ?_⟩⟩
  · rw [of_apply, cf_mu_eq_mul, if_neg fun w => u (by linear_combination w), zero_mul]
  · by_cases o : a = b <;> simp [qp, o, gt_d0.1, Algebra.smul_def]
  rw [fb _ (p1 b), qp, gt_a1, add_zero, mulVec_single_one, col_apply, of_apply]
  have w := fun a => (t _ (p1 b)).2.2 a i _ rfl
  have v := (gradedFrame_iterate_bracket (fun z o => ⟨(t z o).1, (t z o).2.1⟩) fa fb m _ (p1 b)).2
  generalize (fun T => θ ∘ T - T ∘ θ - T)^[m] δ (p · b) = z at v w
  obtain ⟨x, o⟩ := mulVec_mem_Nx q (mem_multiplesModulo_of_dvd_minors (e := z) u w)
  have := o a
  rw [v, qp, gt_a1, add_zero, mulVec_single_one, col_apply, q1, Pi.zero_apply, mul_zero, sub_zero, gradedFrame_iterate_entry] at this
  exact gt_wt this
theorem gt_of (gb : ExistsEigenbasis) (_ : ST) : GradedCohomologyBasis := by
  intro k _ _ _ h P β n _ ⟨s, t1, t2, m, t⟩ n0
  obtain ⟨i, n0⟩ := Function.ne_iff.1 n0
  have u := isUnit_of_cf_ne_zero_of_cf_succ_eq_zero (f := P.ξ i) n0 fun a b => (s i i a b).2.2
  obtain ⟨c, e⟩ := u.exists_right_inv
  obtain ⟨r, l, μ, p, q, e1, q1, p1, s1, d1⟩ := gt_fr (β := β) gb P s e
  obtain ⟨B, b1, b2⟩ := exists_isMatrixOfWeight_congr_X_pow (β := β) (c := 1 - β) (μ := μ) (B := q * (p.map (gw (1 - β)) - P.B * p)) (η := mv P.ξ) (by simpa only [mu_eq_dotProduct] using t) u e1 q1 (fun b => (mu_eq_dotProduct ..).symm.trans (p1 b)) (fun z o => by
    obtain ⟨f, u⟩ := s1 z ((mu_eq_dotProduct ..).trans o)
    generalize q *ᵥ z = y at u
    rw [u, gt_th, gt_op (a0 (-1) β) a0_mul₂ P.A e1 q1 ((gt_th ..).symm.trans t1), d1]
    exact funext fun a => by rw [Pi.add_apply, mulVec_diagonal, add_comm, Algebra.smul_def, Function.comp_apply]) fun z o => by
    obtain ⟨f, u⟩ := s1 z ((mu_eq_dotProduct ..).trans o)
    generalize q *ᵥ z = y at u
    rw [u, gradedFrame_difference_eq, gt_op (gw (1 - β)) (fun f g => by simp [gw, aw_mul]) P.B e1 q1 ((gradedFrame_difference_eq ..).symm.trans t2)]
  exact ⟨r, μ, p, q, B, l, e1, q1, s1, b1, fun b => ⟨p1 b, b2 b⟩⟩
end ProPGrothendieck.SO.F
