import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.DeterminantMap

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.TwistsOfForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.TwistsAndConjugates

section ps
variable {A : Type} [CommRing A] {ψ : GL (Fin 1) A → ℂ}

theorem ps_one_ne (hc : ∀ z : Aˣ, ∃ c : ℂ, ∀ g, ψ (blockScalarDiagonal 1 z * g) = c * ψ g) (hne : ψ ≠ 0) :
    ψ 1 ≠ 0 := by
  intro h0; apply hne; funext x
  obtain ⟨c, hc⟩ := hc (Matrix.GeneralLinearGroup.det x)
  have := hc 1
  rw [mul_one, ← gl_one_eq_dia_det, h0, mul_zero] at this
  exact this

theorem ps_mul (hc : ∀ z : Aˣ, ∃ c : ℂ, ∀ g, ψ (blockScalarDiagonal 1 z * g) = c * ψ g) (x y : GL (Fin 1) A) :
    ψ (x * y) * ψ 1 = ψ x * ψ y := by
  obtain ⟨c, hc⟩ := hc (Matrix.GeneralLinearGroup.det x)
  have h1 := hc y
  have h2 := hc 1
  rw [← gl_one_eq_dia_det] at h1 h2
  rw [mul_one] at h2
  rw [h1, h2]; ring

theorem ps_ne (hc : ∀ z : Aˣ, ∃ c : ℂ, ∀ g, ψ (blockScalarDiagonal 1 z * g) = c * ψ g) (hne : ψ ≠ 0) (x : GL (Fin 1) A) :
    ψ x ≠ 0 := by
  intro h
  have := ps_mul hc x x⁻¹
  rw [mul_inv_cancel, h, zero_mul] at this
  exact ps_one_ne hc hne (mul_self_eq_zero.mp this)

end ps

section kk
variable {k : Type} [Field k] [NumberField k]

theorem dt_jFin_eq_jFin_dia_det (hp : UniformiserAndDetCompatibility) {n : ℕ} (v : Pl k) (h : GL (Fin n) (v.adicCompletion k)) :
    dt (finitePlaceEmbedding v h) = finitePlaceEmbedding v (blockScalarDiagonal 1 (Matrix.GeneralLinearGroup.det h)) := by
  rw [dt_eq_dia_one_det]; exact (hp k n v).2.1 h

theorem ps_step (hp : UniformiserAndDetCompatibility) (v : Pl k) {ψ : G k 1 → ℂ} {z : ℂ} (hz : Sat v ψ {z})
    {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (y : G k 1) :
    ψ (y * finitePlaceEmbedding v (blockScalarDiagonal 1 ϖ)) = z * ψ y := by
  have h1 := ((hp k 1 v).2.2.2.2.2 ψ ϖ hz.2.1 y).1
  have h2 := hz.2.2 ϖ hϖ 1 le_rfl y
  rw [← h1, h2]; simp [Multiset.esymm, Multiset.powersetCard_one]

theorem ps_pow (hp : UniformiserAndDetCompatibility) (v : Pl k) {ψ : G k 1 → ℂ} {z : ℂ} (hz : Sat v ψ {z})
    {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (i : ℕ) (y : G k 1) :
    ψ (y * finitePlaceEmbedding v (blockScalarDiagonal 1 ϖ) ^ i) = z ^ i * ψ y := by
  induction i generalizing y with
  | zero => simp
  | succ m ih => rw [pow_succ, ← mul_assoc, ps_step hp v hz hϖ, ih]; ring

theorem ps_coset (hp : UniformiserAndDetCompatibility) (v : Pl k) {n : ℕ} {ψ : G k 1 → ℂ} {z : ℂ} (hz : Sat v ψ {z})
    {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) {i : ℕ} (t : GL (Fin n) (v.adicCompletion k))
    (ht : Matrix.GeneralLinearGroup.det t = ϖ ^ i) (h : GL (Fin n) (v.adicCompletion k) ⧸ KO v n)
    (hh : h ∈ MulAction.orbit (KO v n) (t : GL (Fin n) (v.adicCompletion k) ⧸ KO v n)) (y : G k 1) :
    ψ (y * dt (finitePlaceEmbedding v h.out)) = z ^ i * ψ y := by
  obtain ⟨m, rfl⟩ := hh
  have hq : (QuotientGroup.mk (m • (t : GL (Fin n) (v.adicCompletion k) ⧸ KO v n)).out :
      GL (Fin n) (v.adicCompletion k) ⧸ KO v n) = QuotientGroup.mk ((m : GL (Fin n) (v.adicCompletion k)) * t) := by
    rw [QuotientGroup.out_eq']; rfl
  have hk := QuotientGroup.eq.mp hq.symm
  have ho : (m • (t : GL (Fin n) (v.adicCompletion k) ⧸ KO v n)).out = (m : GL (Fin n) (v.adicCompletion k)) * t *
      (((m : GL (Fin n) (v.adicCompletion k)) * t)⁻¹ * (m • (t : GL (Fin n) (v.adicCompletion k) ⧸ KO v n)).out) := by
    group
  rw [ho, map_mul, map_mul, map_mul, map_mul, dt_jFin_eq_jFin_dia_det hp, dt_jFin_eq_jFin_dia_det hp, dt_jFin_eq_jFin_dia_det hp]
  generalize hk' : ((m : GL (Fin n) (v.adicCompletion k)) * t)⁻¹ * (m • (t : GL (Fin n) (v.adicCompletion k) ⧸ KO v n)).out = c at hk
  rw [gl_one_mul_comm₇ (finitePlaceEmbedding v (blockScalarDiagonal 1 (Matrix.GeneralLinearGroup.det (m : GL (Fin n) (v.adicCompletion k)))))]
  simp only [← mul_assoc]
  rw [hz.2.1 _ ((hp k n v).2.2.2.1 c hk), hz.2.1 _ ((hp k n v).2.2.2.1 m m.2), ht, dia_one_eq_units_map, map_pow, ← dia_one_eq_units_map,
    map_pow, ps_pow hp v hz hϖ]

end kk
end GeneralLinearForms.Proofs₂.TwistsOfForms
