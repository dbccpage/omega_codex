import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Derivations
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.WeightParts

noncomputable section
namespace ProPGrothendieck.SO.P
open PowerSeries Matrix
open scoped Classical
theorem trace_eq_sum_on_kernel_of_form (gb : ExistsEigenbasis) (sk : GradedSequenceCount) (st : ST) {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {α β : k} (a0' : α ≠ 0) {n : ℕ} (A : Matrix (Fin n) (Fin n) (PolynomialPowerSeries k⟦X⟧)) (ρ : Fin n → PolynomialPowerSeries k⟦X⟧) (r0 : ρ ≠ 0)
    (l : ∀ a b i m, cf i (m + 1) 0 (A a b) = 0) (l' : ∀ a, cf 0 1 0 (ρ a) = 0) (h : ∀ w, ρ ⬝ᵥ w = 0 → ρ ⬝ᵥ (a0 α β ∘ w + A *ᵥ w) = 0) (P : Prop) (u : P → ∃ a, IsUnit (ρ a))
    (v : ¬ P → cf 0 0 0 ∘ ρ = 0 ∧ ∀ (c : Fin n → k) (a b : k), cf 1 0 0 ∘ ρ = a • c → cf 0 0 1 ∘ ρ ≠ b • c) :
    ∃ (p : Matrix (Fin n) (Fin (n - 1)) (PolynomialPowerSeries k⟦X⟧)) (μ : _ → k) (e : k) (m : ℕ), Function.Injective p.mulVec ∧ (∀ w, ρ ⬝ᵥ w = 0 ↔ ∃ x, p *ᵥ x = w) ∧ (∀ i w, w = p *ᵥ Pi.single i 1 → a0 α β ∘ w + A *ᵥ w = μ i • w) ∧ (m = 0 ↔ P) ∧
      (∀ w, (cf 0 0 0 ∘ ρ) ⬝ᵥ (A.map (cf 0 0 0) *ᵥ w) = e * (cf 0 0 0 ∘ ρ) ⬝ᵥ w) ∧ (A.map (cf 0 0 0)).trace - e = ∑ i, μ i ∧ (A.map (cf 0 0 0) ^ 2).trace - e ^ 2 + 2 * α * β * m = ∑ i, μ i ^ 2 := by
  obtain ⟨ν, _, ⟨g, rfl⟩, g1, g2⟩ := gb k α β n a0' A l
  have T (x) : a0 α β ∘ (g.1 *ᵥ x) + A *ᵥ g.1 *ᵥ x = g.1 *ᵥ fun a => D0 α β (x a) + ν a • x a := by
    rw [mulVec_mulVec, eq_neg_of_add_eq_zero_right g1]
    ext1 a
    simp only [Pi.add_apply, Function.comp, mulVec, dotProduct, map_sum, a0_mul₂, Matrix.neg_apply, Tm_apply₂, ← a0_eq_D0, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by simp [Algebra.smul_def]; ring
  let f : (Fin n → PolynomialPowerSeries k⟦X⟧) →ₗ[PolynomialPowerSeries k⟦X⟧] PolynomialPowerSeries k⟦X⟧ := dotProductBilin (PolynomialPowerSeries k⟦X⟧) (PolynomialPowerSeries k⟦X⟧) ρ ∘ₗ g.1.mulVecLin
  have ff (x) : f x = ρ ⬝ᵥ g.1 *ᵥ x := rfl
  have fa (a) : f (g.inv *ᵥ Pi.single a 1) = ρ a := by rw [ff, mulVec_mulVec, g.val_inv, one_mulVec]; simp
  obtain ⟨s, t, M, μ, ω, p, q, h1, h2, h3, h4, h5, h6, -, h8⟩ := st k α β n a0' ν (LinearMap.ker f) fun x => ⟨fun c c0 o => by simpa [c0] using o, fun o => (ff _).trans (T x ▸ h _ o)⟩
  obtain ⟨m, c0, c1, c2, c3⟩ := sk k α β n a0' s t ν μ ω p q M h1 h2 h3 (h5.symm.trans h4) h6
  have kq {x} : q *ᵥ x = 0 ↔ f x = 0 := (SetLike.ext_iff.1 h5 x).symm
  obtain rfl : t = 1 := by
    choose y hy using fun a => h6 ((X ^ M : PolynomialPowerSeries k⟦X⟧) • Pi.single a 1) fun _ => (hasOrderAtLeast_X_pow_mul (n := 0)).2
    rcases t with _ | _ | t
    · exact (r0 (funext fun a => (fa a).symm.trans (kq.1 (Subsingleton.elim ..)))).elim
    · rfl
    have := congrFun (kq.2 (show f (f (y 1) • y 0 - f (y 0) • y 1) = 0 by simp [mul_comm])) 0
    rw [mulVec_sub, mulVec_smul, mulVec_smul, hy, hy] at this
    simpa [hy, X_ne_zero] using congrFun (kq.2 (show f (y 1) = 0 by simpa [X_ne_zero] using this)) 1
  obtain rfl : s = n - 1 := by omega
  have F (o : Function.Surjective q.mulVec) : ∃ y, ∀ x, f x = f y * (q *ᵥ x) 0 := (o 1).imp fun y e x => by
    simpa [sub_eq_zero, mul_comm] using kq.1 (show q *ᵥ (x - (q *ᵥ x) 0 • y) = 0 from funext fun a => by simp [mulVec_sub, mulVec_smul, e, Subsingleton.elim a 0])
  have S (o : P) : Function.Surjective q.mulVec := by
    obtain ⟨a, w, e⟩ := (u o).imp fun _ => IsUnit.exists_left_inv
    refine h8 ⟨PolynomialPowerSeries k⟦X⟧ ∙ g.inv *ᵥ Pi.single a 1, Submodule.disjoint_def.2 fun x o b => ?_, codisjoint_iff.2 (top_unique fun x _ => Submodule.mem_sup.2
      ⟨_, show f (x - (f x * w) • g.inv *ᵥ Pi.single a 1) = 0 by rw [map_sub, map_smul, fa, smul_eq_mul, mul_assoc, e, mul_one, sub_self], _, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), sub_add_cancel ..⟩)⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 b
    rw [LinearMap.mem_ker, map_smul, fa, smul_eq_mul] at o
    rw [← mul_one c, ← e, mul_left_comm, o, mul_zero, zero_smul]
  have z (a b : PolynomialPowerSeries k⟦X⟧) : cf 0 0 0 (a * b) = cf 0 0 0 a * cf 0 0 0 b ∧ cf 0 1 0 (a * b) = cf 0 0 0 a * cf 0 1 0 b + cf 0 1 0 a * cf 0 0 0 b ∧ cf 1 0 0 (a * b) = cf 0 0 0 a * cf 1 0 0 b + cf 1 0 0 a * cf 0 0 0 b ∧
      cf 0 0 1 (a * b) = cf 0 0 0 a * cf 0 0 1 b + cf 0 0 1 a * cf 0 0 0 b := by simp [polynomialPowerSeries_coeff_mul, Finset.Nat.antidiagonal_succ]
  refine ⟨g.1 * p, μ, ω 0, m, fun x y e => h3 (by simpa only [mulVec_mulVec, ← Matrix.mul_assoc, g.inv_val, Matrix.one_mul] using congrArg (g.inv *ᵥ ·) e), fun w => ⟨fun o => (h4.le (show f (g.inv *ᵥ w) = 0 by
    rwa [ff, mulVec_mulVec, g.val_inv, one_mulVec])).imp fun x (e : p *ᵥ x = _) => by rw [← mulVec_mulVec, e, mulVec_mulVec, g.val_inv, one_mulVec], by rintro ⟨x, rfl⟩; rw [← mulVec_mulVec]; exact h4.ge ⟨x, rfl⟩⟩, ?_,
    c3.trans ⟨fun o => by_contra fun e => ?_, S⟩, fun w => (em P).elim (fun o => ?_) fun o => by simp [(v o).1], by rw [← pow_one (A.map _), ← g2]; simp [c1], by rw [← g2]; simp only [Fin.sum_univ_one] at c2; linear_combination c2⟩
  · rintro i _ rfl
    rw [← mulVec_mulVec, T, IntertwinesOperatorPairs.th (Tm_eq_zero_of_isWeightZeroMatrix h1), ← mulVec_smul, ← mulVec_smul]
    congr 2; ext1 a
    have : a0 α β (1 : PolynomialPowerSeries k⟦X⟧) = 0 := by simpa using a0_mul₂ (α := α) (β := β) (1 : PolynomialPowerSeries k⟦X⟧) 1
    by_cases o : a = i <;> simp [o, ← a0_eq_D0, this]
  · obtain ⟨y, o⟩ := F o
    have y0 : cf 0 0 0 (f y) = 0 := by simp [ff, dotProduct, z, show ∀ a, cf 0 0 0 (ρ a) = 0 from congrFun (v e).1]
    refine (v e).2 (fun a => cf 0 0 0 ((q *ᵥ g.inv *ᵥ Pi.single a 1) 0)) (cf 1 0 0 (f y)) (cf 0 0 1 (f y)) ?_ ?_ <;> ext a <;> rw [Function.comp, ← fa, o] <;> simp only [z, y0, zero_mul, zero_add, Pi.smul_apply, smul_eq_mul]
  obtain ⟨y, e⟩ := F (S o)
  obtain ⟨a, b⟩ := u o
  have y1 : cf 0 1 0 (f y) = 0 := by
    obtain ⟨c, -, d⟩ := Polynomial.isUnit_iff.1 ((isUnit_of_mul_isUnit_left (e _ ▸ (fa a).symm ▸ b)).map constantCoeff)
    simp [cf, ← d]
  let W : Fin n → PolynomialPowerSeries k⟦X⟧ := fun a => algebraMap k _ (w a)
  have w0 (a) : cf 0 0 0 (W a) = w a ∧ cf 0 1 0 (W a) = 0 := by simp [W, cf, PowerSeries.algebraMap_apply]
  have e1 := e (g.inv *ᵥ W)
  have e2 := e fun a => D0 α β ((g.inv *ᵥ W) a) + ν a • (g.inv *ᵥ W) a
  rw [ff, ← T, ← IntertwinesOperatorPairs.th (Tm_eq_zero_of_isWeightZeroMatrix h2)] at e2
  rw [ff] at e1
  rw [mulVec_mulVec W, g.val_inv, one_mulVec] at e1 e2
  beta_reduce at e2
  generalize q *ᵥ g.inv *ᵥ W = j at e1 e2
  have k0 := congrArg (cf 0 0 0) e1
  have k1 := congrArg (cf 0 1 0) e1
  have k2 := congrArg (cf 0 0 0) e2
  simp only [dotProduct, mulVec, polynomialPowerSeries_coeff_sum, z, w0, l', y1, a0_eq_D0, Pi.add_apply, Function.comp, polynomialPowerSeries_coeff_add, cf_D0_eq_weight_mul_add, polynomialPowerSeries_coeff_smul, map_apply, Nat.cast_zero, zero_mul, mul_zero, zero_add, add_zero, Finset.sum_const_zero, one_mul] at k0 k1 k2 ⊢
  linear_combination k2 - ω 0 * k0 - k1
end ProPGrothendieck.SO.P
