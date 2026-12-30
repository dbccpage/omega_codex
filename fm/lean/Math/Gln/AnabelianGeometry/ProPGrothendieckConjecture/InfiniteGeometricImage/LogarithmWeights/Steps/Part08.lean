import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LeafStatements

noncomputable section
namespace ProPGrothendieck.SO.P
open PowerSeries Matrix Finset
open scoped Classical
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {β : k} {r : ℕ} {μ μ' : Fin r → k} {φ : k →+ ℝ} {n n' u : Matrix (Fin r) (Fin r) (PolynomialPowerSeries Ω)}
theorem lc_z {γ : Ω} {y : Polynomial Ω} (g : γ ≠ 0) (h : γ • y + y.derivative = 0) : y = 0 := by
  have := congrArg (·.coeff y.natDegree) h
  simpa [Polynomial.coeff_derivative, Polynomial.coeff_natDegree_succ_eq_zero, g] using this
theorem weightedDerivative_leibniz (b : Ω) (f g : PolynomialPowerSeries Ω) : WeightedDerivative b (f * g) = WeightedDerivative b f * g + f * WeightedDerivative b g := by
  ext1 j
  simp only [WeightedDerivative, coeff_mk, map_add, coeff_mul, smul_sum, map_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x m => ?_
  rw [← mem_antidiagonal.1 m, Polynomial.derivative_mul]
  simp only [Algebra.smul_def, Nat.cast_add, map_mul, map_add]; ring
theorem lc_inv (h : IntertwinesResidues β μ μ' n n' u) : ∃ u', IntertwinesResidues β μ' μ n' n u' ∧ u * u' = 1 := by
  obtain ⟨⟨v, rfl⟩, h⟩ := h
  let d : Matrix (Fin r) (Fin r) (PolynomialPowerSeries Ω) → _ := fun a => a.map (WeightedDerivative (algebraMap k Ω β))
  let e : (Fin r → k) → Matrix (Fin r) (Fin r) (PolynomialPowerSeries Ω) := fun m => diagonal fun a => algebraMap k Ω (m a) • 1
  have q (m m' : Fin r → k) (w) (a b) : X * (WeightedDerivative (algebraMap k Ω β) (w a b) + algebraMap k Ω (m' a - m b) • w a b) = ((X : PolynomialPowerSeries Ω) • (d w + e m' * w - w * e m)) a b := by
    simp [d, e, sub_smul, add_sub_assoc]
  have s (f : Fin r → PolynomialPowerSeries Ω) : WeightedDerivative (algebraMap k Ω β) (∑ a, f a) = ∑ a, WeightedDerivative (algebraMap k Ω β) (f a) := by ext1; simp [WeightedDerivative, smul_sum, sum_add_distrib]
  have l (a b) : d (a * b) = d a * b + a * d b := by ext1; simp [d, mul_apply, s, weightedDerivative_leibniz, sum_add_distrib]
  have o : d 1 = 0 := by simpa using l 1 1
  have i := l v.inv v
  rw [v.inv_val, o] at i
  have j : (X : PolynomialPowerSeries Ω) • (d v + e μ' * v - v * e μ) = n' * v - v * n := ext fun a b => (q ..).symm.trans (h a b)
  refine ⟨v.inv, ⟨v⁻¹.isUnit, fun a b => (q ..).trans (congrFun₂ (v.isUnit.mul_right_cancel ?_) a b)⟩, v.val_inv⟩
  replace j := congrArg (v.inv * ·) j
  simp only [smul_mul_assoc, mul_smul_comm, mul_sub, mul_add, sub_mul, add_mul, mul_assoc, v.inv_val, mul_one, ← mul_assoc v.inv v.val, one_mul] at j ⊢
  rw [eq_neg_of_add_eq_zero_left i.symm, ← neg_inj, neg_sub, ← j, ← smul_neg]; congr 1; abel
theorem lc_up (g : Gd β μ φ n) (g' : Gd β μ' φ n') (h : IntertwinesResidues β μ μ' n n' u) (a b) (e : constantCoeff (u a b) ≠ 0) : φ (μ b) < φ (μ' a) ∨ μ' a = μ b := by
  obtain ⟨c, o, g⟩ := g
  obtain ⟨c', o', g'⟩ := g'
  let δ : Fin r → Fin r → ℕ → ℝ := fun a b j => φ (μ' a) + j * φ β - φ (μ b)
  have f (x : k) (j : ℕ) : φ (x + j * β) = φ x + j * φ β := by rw [map_add, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  have E (a b j) (H : ∀ a' b' i, δ a' b' i + φ β < δ a b j → (φ β ≤ 0 → c' a' = c' a ∧ c b' = c b ∧ o' a' + o b < o' a + o b') → coeff i (u a' b') = 0) :
      coeff j (X * (WeightedDerivative (algebraMap k Ω β) (u a b) + algebraMap k Ω (μ' a - μ b) • u a b)) = (c' a - c b) • coeff j (u a b) := by
    have : (n' * u - u * n) a b = (c' a - c b) • u a b + ∑ x, (n' a x - if a = x then c' a • 1 else 0) * u x b - ∑ x, u a x * (n x b - if x = b then c x • 1 else 0) := by
      simp [mul_apply, sub_mul, mul_sub, sub_smul]
    rw [h.2, this, map_sub, map_add, map_sum, map_sum, sum_eq_zero fun x _ => ?_, sum_eq_zero fun x _ => ?_, add_zero, sub_zero]
    · rfl
    all_goals rw [coeff_mul]; refine sum_eq_zero fun y m => by_contra fun z => ?_
    · obtain ⟨k1, k2⟩ := (g x b y.2).2 (right_ne_zero_of_mul z)
      refine left_ne_zero_of_mul z (H _ _ _ ?_ fun l => ⟨rfl, (k2 l).2, by have := (k2 l).1; omega⟩)
      rw [f, map_add] at k1; simp only [δ, ← mem_antidiagonal.1 m, Nat.cast_add]; linarith
    · obtain ⟨k1, k2⟩ := (g' a x y.1).2 (left_ne_zero_of_mul z)
      refine right_ne_zero_of_mul z (H _ _ _ ?_ fun l => ⟨(k2 l).2.symm, rfl, by have := (k2 l).1; omega⟩)
      rw [f, map_add] at k1; simp only [δ, ← mem_antidiagonal.1 m, Nat.cast_add]; linarith
  have S (a b) (j : ℕ) (e : c' a = c b) (z : μ' a + j * β ≠ μ b) (H : ∀ a' b' i, δ a' b' i < δ a b j → (φ β ≤ 0 → o' a' + o b < o' a + o b') → coeff i (u a' b') = 0) : coeff j (u a b) = 0 := by
    have := E a b (j + 1) fun a' b' i l w => H a' b' i (by simp only [δ, Nat.cast_succ] at l ⊢; linarith) fun q => (w q).2.2
    rw [coeff_succ_X_mul, e, sub_self, zero_smul, map_add, WeightedDerivative, coeff_mk, add_right_comm] at this
    refine lc_z (γ := algebraMap k Ω (μ' a + j * β - μ b)) ((map_ne_zero _).2 (sub_ne_zero.2 z)) (Eq.trans ?_ this)
    rw [show μ' a + j * β - μ b = j * β + (μ' a - μ b) by ring, map_add, add_smul, map_mul, map_natCast]; rfl
  have ne (a b j) (l : δ a b j < 0) : μ' a + j * β ≠ μ b := fun q => l.ne (by simp only [δ, ← q, f, sub_self])
  suffices ∀ a b j, δ a b j ≤ 0 → μ' a + j * β ≠ μ b → coeff j (u a b) = 0 by
    by_contra! w
    exact e (by simpa using this a b 0 (by simpa [δ] using w.1) (by simpa using w.2))
  rcases lt_or_ge 0 (φ β) with l | l
  · by_contra! w
    obtain ⟨a, b, j, w⟩ := w
    have F : {x : (Fin r × Fin r) × ℕ | δ x.1.1 x.1.2 x.2 ≤ 0 ∧ μ' x.1.1 + x.2 * β ≠ μ x.1.2 ∧ coeff x.2 (u x.1.1 x.1.2) ≠ 0}.Finite :=
      (Set.finite_univ.prod (Set.finite_Iic (univ.sup fun y : Fin r × Fin r => ⌈(φ (μ y.2) - φ (μ' y.1)) / φ β⌉₊))).subset fun x m =>
        ⟨trivial, le_sup_of_le (mem_univ x.1) (Nat.cast_le.1 (((le_div_iff₀ l).2 (by have := m.1; simp only [δ] at this; linarith)).trans (Nat.le_ceil _)))⟩
    obtain ⟨x, m, y⟩ := Set.exists_min_image _ (fun x => δ x.1.1 x.1.2 x.2) F ⟨((a, b), j), w⟩
    exact m.2.2 (S _ _ _ (by rw [(g' _ a 0).1 l, (g _ a 0).1 l]) m.2.1 fun a' b' i q _ => by_contra fun z => q.not_ge (y ((a', b'), i) ⟨(q.trans_le m.1).le, ne _ _ _ (q.trans_le m.1), z⟩))
  have b0 (b) : o b ≤ univ.sup o := le_sup (mem_univ b)
  suffices ∀ N a b, o' a + (univ.sup o - o b) = N → ∀ j, (c' a = c b → δ a b j ≤ 0 ∧ μ' a + j * β ≠ μ b) → coeff j (u a b) = 0 from fun a b j x y => this _ a b rfl j fun _ => ⟨x, y⟩
  intro N
  induction N using Nat.strong_induction_on with
  | _ N I =>
    intro a b q j w
    have I' (a' b' i) (z : o' a' + o b < o' a + o b') := I _ (by have := b0 b; have := b0 b'; omega) a' b' rfl i
    by_cases e : c' a = c b
    · exact S a b j e (w e).2 fun a' b' i x y => I' a' b' i (y l) fun _ => ⟨(x.trans_le (w e).1).le, ne _ _ _ (x.trans_le (w e).1)⟩
    clear w
    have T (j) := E a b j fun a' b' i _ y => I' a' b' i (y l).2.2 fun z => (e ((y l).1.symm.trans (z.trans (y l).2.1))).elim
    induction j with
    | zero => simpa [sub_eq_zero, e] using (T 0).symm
    | succ j i =>
      have := (T (j + 1)).symm
      rw [coeff_succ_X_mul, map_add, WeightedDerivative, coeff_mk, show coeff j (algebraMap k Ω (μ' a - μ b) • u a b) = algebraMap k Ω (μ' a - μ b) • coeff j (u a b) from rfl, i] at this
      simpa [sub_eq_zero, e] using this
theorem exists_perm_constantCoeff_ne_zero (h : IsUnit u) : ∃ π : Equiv.Perm (Fin r), ∀ b, constantCoeff (u (π b) b) ≠ 0 := by
  have := (((isUnit_iff_isUnit_det _).1 h).map constantCoeff).ne_zero
  rw [det_apply, map_sum] at this
  obtain ⟨π, -, q⟩ := exists_ne_zero_of_sum_ne_zero this
  exact ⟨π, fun b z => q (by rw [Units.smul_def, map_zsmul, map_prod, prod_eq_zero (mem_univ b) z, smul_zero])⟩
theorem lc_holds : LC := by
  intro k Ω _ _ _ β r μ μ' φ n n' u g g' h
  obtain ⟨u', h', -⟩ := lc_inv h
  obtain ⟨π, a⟩ := exists_perm_constantCoeff_ne_zero h.1
  obtain ⟨σ, b⟩ := exists_perm_constantCoeff_ne_zero h'.1
  have a1 (i) : φ (μ i) ≤ φ (μ' (π i)) := (lc_up g g' h _ _ (a i)).elim le_of_lt fun e => e ▸ le_rfl
  have b1 : ∑ i, φ (μ' i) ≤ ∑ i, φ (μ (σ i)) := sum_le_sum fun i _ => (lc_up g' g h' _ _ (b i)).elim le_of_lt fun e => e ▸ le_rfl
  rw [Equiv.sum_comp σ fun i => φ (μ i), ← Equiv.sum_comp π] at b1
  exact ⟨π, funext fun i => (lc_up g g' h _ _ (a i)).resolve_left fun l => (sum_lt_sum (fun i _ => a1 i) ⟨i, mem_univ i, l⟩).not_ge b1⟩
end ProPGrothendieck.SO.P
