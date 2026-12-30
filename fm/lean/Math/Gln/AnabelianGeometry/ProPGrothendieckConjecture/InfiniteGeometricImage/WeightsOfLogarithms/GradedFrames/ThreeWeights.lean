import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.GradedFrames.StrictnessLemmas

noncomputable section
namespace ProPGrothendieck.SO.F
open PowerSeries Matrix ProPGrothendieck.SO.P
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
variable {k : Type} [Field k] {h r : ℕ} {Q : GeneratorValueData k h} {n : ℕ} {μ : Fin r → k} {p : Matrix (Fin h ⊕ Fin h) (Fin r) (PolynomialPowerSeries k⟦X⟧)} {q : Matrix (Fin r) (Fin h ⊕ Fin h) (PolynomialPowerSeries k⟦X⟧)} {B : Matrix (Fin r) (Fin r) (PolynomialPowerSeries k⟦X⟧)}
def doubleConstantCoeff (k : Type) [Field k] : PolynomialPowerSeries k⟦X⟧ →+* Polynomial k := (Polynomial.mapRingHom (constantCoeff (R := k))).comp (constantCoeff (R := Polynomial k⟦X⟧))
theorem sq_lc (m : ℕ) (f : PolynomialPowerSeries k⟦X⟧) : (doubleConstantCoeff k f).coeff m = cf 0 m 0 f := by simp [doubleConstantCoeff, cf, Polynomial.coeff_map]
theorem sq_cm {f : PolynomialPowerSeries k⟦X⟧} (H : ∀ m, cf 0 (m + 1) 0 f = 0) (g : PolynomialPowerSeries k⟦X⟧) (m : ℕ) : cf 0 m 0 (f * g) = cf 0 0 0 f * cf 0 m 0 g := by
  rw [← sq_lc, map_mul, show doubleConstantCoeff k f = Polynomial.C (cf 0 0 0 f) from Polynomial.ext fun i => by cases i <;> simp [sq_lc, H, Polynomial.coeff_C], Polynomial.coeff_C_mul, sq_lc]
theorem sq_th (ok : Q.IsCocycleOperatorPair 0 n) (z : Fin h ⊕ Fin h → PolynomialPowerSeries k⟦X⟧) (m : ℕ) : cf 0 m 0 ∘ Q.th 0 z = ((m : k) + 1) • (cf 0 (m + 1) 0 ∘ z) - c0 Q.A *ᵥ (cf 0 m 0 ∘ z) := funext fun a => by
  have A' : ∀ c g m, cf 0 m 0 (Q.A a c * g) = cf 0 0 0 (Q.A a c) * cf 0 m 0 g := fun c => sq_cm fun m => (ok.1 a c 0 m).1
  simp only [GeneratorValueData.th, Function.comp, Pi.sub_apply, cf_eq_cl, map_sub, mulVec, dotProduct, map_sum, Pi.smul_apply, smul_eq_mul, map_apply]
  simp only [← cf_eq_cl, cf_D0₂, A']
  simp
theorem sq_x1 (ok : Q.IsCocycleOperatorPair 0 n) (c : k) : (c0 Q.A - (-c) • 1) *ᵥ (cf 0 0 0 ∘ Q.ξ) = c • (cf 0 0 0 ∘ Q.ξ) := by
  have := sq_th ok Q.ξ 0
  rw [ok.2.1, show cf 0 (0 + 1) 0 ∘ Q.ξ = 0 from funext fun a => (ok.1 a a 0 0).2.2, smul_zero, zero_sub] at this
  have z : c0 Q.A *ᵥ (cf 0 0 0 ∘ Q.ξ) = 0 := by
    rw [← neg_eq_zero, ← this]
    exact funext fun a => by simp [cf]
  rw [sub_mulVec, z, smul_mulVec, one_mulVec, neg_smul, zero_sub, neg_neg]
theorem sq_xn (ok : Q.IsCocycleOperatorPair 0 n) (c : k) (N : ℕ) : (c0 Q.A - (-c) • 1) ^ N *ᵥ (cf 0 0 0 ∘ Q.ξ) = c ^ N • (cf 0 0 0 ∘ Q.ξ) := by
  induction N with
  | zero => simp
  | succ N ih => rw [pow_succ, ← mulVec_mulVec, sq_x1 ok, mulVec_smul, ih, smul_smul, pow_succ']
theorem sq_ge (ok : Q.IsCocycleOperatorPair 0 n) (gq : Q.IsGradedCohomologyBasis 0 n μ p q B) (b : Fin r) : ∃ (N : ℕ) (c : k), (c0 Q.A - (-μ b) • 1) ^ N *ᵥ (cf 0 0 0 ∘ (p · b)) = c • (cf 0 0 0 ∘ Q.ξ) := by
  obtain ⟨m0, hm⟩ := ok.2.2.2
  obtain ⟨g, e⟩ := gq.2.2.2.1 _ (hm _ (gq.2.2.2.2.2 b).1).1
  rw [(gq.2.2.2.2.2 b).2.1] at e
  have rc : ∀ m : ℕ, (c0 Q.A - (-μ b) • 1) *ᵥ (cf 0 m 0 ∘ (p · b)) = ((m : k) + 1) • (cf 0 (m + 1) 0 ∘ (p · b)) - cf 0 m 0 g • (cf 0 0 0 ∘ Q.ξ) := fun m => by
    have := sq_th ok (p · b) m
    have l : cf 0 m 0 ∘ (p *ᵥ Pi.single b (algebraMap k _ (μ b)) + g • Q.ξ) = μ b • (cf 0 m 0 ∘ (p · b)) + cf 0 m 0 g • (cf 0 0 0 ∘ Q.ξ) := funext fun a => by
      have t : cf 0 m 0 (g * Q.ξ a) = cf 0 m 0 g * cf 0 0 0 (Q.ξ a) := by rw [mul_comm, sq_cm fun m => (ok.1 a a 0 m).2.2, mul_comm]
      show cf 0 m 0 ((p *ᵥ Pi.single b (algebraMap k _ (μ b))) a + g * Q.ξ a) = μ b * cf 0 m 0 (p a b) + cf 0 m 0 g * cf 0 0 0 (Q.ξ a)
      simp only [mulVec, dotProduct_single]
      rw [cf_eq_cl, map_add, ← cf_eq_cl, ← cf_eq_cl, t, mul_comm (p a b), ← Algebra.smul_def, cf_eq_cl, map_smul, ← cf_eq_cl, smul_eq_mul]
    rw [e, l] at this
    rw [sub_mulVec, smul_mulVec, one_mulVec, neg_smul, sub_neg_eq_add]
    linear_combination (norm := module) this
  have hD : ∀ m, Finset.univ.sup (fun a => (doubleConstantCoeff k (p a b)).natDegree) < m → cf 0 m 0 ∘ (p · b) = 0 := fun m l => funext fun a => by
    rw [Function.comp, ← sq_lc]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((Finset.le_sup (f := fun a => (doubleConstantCoeff k (p a b)).natDegree) (Finset.mem_univ a)).trans_lt l)
  have ind : ∀ d m, Finset.univ.sup (fun a => (doubleConstantCoeff k (p a b)).natDegree) < m + d → ∃ (N : ℕ) (c : k), (c0 Q.A - (-μ b) • 1) ^ N *ᵥ (cf 0 m 0 ∘ (p · b)) = c • (cf 0 0 0 ∘ Q.ξ) := by
    intro d
    induction d with
    | zero => exact fun m l => ⟨0, 0, by rw [hD m l]; simp⟩
    | succ d ih =>
      intro m l
      obtain ⟨N, c, e⟩ := ih (m + 1) (by omega)
      exact ⟨N + 1, ((m : k) + 1) * c - cf 0 m 0 g * μ b ^ N, by rw [pow_succ, ← mulVec_mulVec, rc, mulVec_sub, mulVec_smul, mulVec_smul, e, sq_xn ok, smul_smul, smul_smul, sub_smul]⟩
  exact ind (Finset.univ.sup (fun a => (doubleConstantCoeff k (p a b)).natDegree) + 1) 0 (by omega)
theorem sq_f3 (ok : Q.IsCocycleOperatorPair 0 (n + 1)) (go : Q.IsGoodGeneratorPoint) (gq : Q.IsGradedCohomologyBasis 0 (n + 1) μ p q B) {a b} (nz : sqe k (B a b) ≠ 0) : μ b = 0 ∨ μ b = -1 ∨ μ b = -2 := by
  by_contra hh
  rw [not_or, not_or] at hh
  obtain ⟨N, c, e⟩ := sq_ge ok gq b
  have m0 : mu (cf 0 0 0 ∘ Q.ξ) (cf 0 0 0 ∘ (p · b) - (c / μ b ^ N) • (cf 0 0 0 ∘ Q.ξ)) = 0 := by rw [mu_sub_smul_self, sq_c0, ← sq_mu, (gq.2.2.2.2.2 b).1, map_zero]
  rcases (go.2 _ m0).1 (-μ b) N (by rw [mulVec_sub, mulVec_smul, e, sq_xn ok, smul_smul, div_mul_cancel₀ _ (pow_ne_zero N hh.1), sub_self]) with o | o | o | o
  · exact hh.1 (neg_eq_zero.1 o)
  · exact hh.2.1 (by linear_combination -o)
  · exact hh.2.2 (by linear_combination -o)
  obtain ⟨t, w⟩ := Submodule.mem_span_singleton.1 o
  have x := sq_xi (sqe k) ok gq sq_x0.2
  simp only [c0, sq_c0] at w
  have := congrArg (q.map (sqe k) *ᵥ ·) w
  simp only [mulVec_sub, mulVec_smul, x.1, x.2, smul_zero, sub_zero, map_mulVec_mulVec_column_eq_neg (sqe k) sq_x0.2 gq] at this
  exact nz (neg_eq_zero.1 (congrFun this a).symm)
end ProPGrothendieck.SO.F
