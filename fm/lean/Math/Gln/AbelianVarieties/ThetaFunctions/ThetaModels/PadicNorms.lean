import Gln.AbelianVarieties.ThetaFunctions.AlgebraicTheta.Part01
import Gln.AbelianVarieties.ThetaFunctions.AlgebraicTheta.AdditionLaw
import Gln.AbelianVarieties.ThetaFunctions.AlgebraicTheta.RiemannRelations
import Gln.AbelianVarieties.ThetaFunctions.Computability.Primes
import Gln.AbelianVarieties.ThetaFunctions.Exponential.EtaleChart

namespace ConjugateThetaModels

open Five ThetaAlgebraization AnalyticThetaSeries.K Matrix WLaw
set_option linter.unusedSectionVars false
section
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r l : ℕ} {E : ℚ → k} {θ : RationalVectorPair n → k}
  {L : AddSubgroup (RationalVectorPair n)} {R : Finset (RationalVectorPair n)}

theorem theta_exp_zero (h : ThetaRelations₂ r E θ) : E 0 = 1 := by simpa [h.add, h.one] using (h.add 1 0).symm

theorem theta_exp_nat_mul (h : ThetaRelations₂ r E θ) (m : ℕ) (t : ℚ) : E (m * t) = E t ^ m := by
  induction m with
  | zero => simpa using theta_exp_zero h
  | succ m ih => rw [Nat.cast_succ, add_one_mul, h.add, ih, pow_succ]

theorem theta_exp_two_mul_int (h : ThetaRelations₂ r E θ) (z : ℤ) : E (2 * z) = 1 := by
  have e : ∀ m : ℕ, E (2 * m) = 1 := fun m => by
    have := theta_exp_nat_mul h (2 * m) 1
    rw [h.one, pow_mul] at this
    simpa using this
  obtain ⟨m, rfl | rfl⟩ := z.eq_nat_or_neg
  · exact e m
  · have := h.add (2 * (-m : ℤ)) (2 * m)
    rw [e, mul_one] at this
    rw [← this, ← theta_exp_zero h]
    congr 1
    push_cast
    ring

theorem theta_relations_map_ringHom (h : ThetaRelations₂ r E θ) {k' : Type} [Field k'] (g : k →+* k') :
    ThetaRelations₂ r (fun t => g (E t)) fun a => g (θ a) :=
  ThetaRelations₂.of_map (f := RingHom.id k) (fun _ _ e => e) g one_ne_zero (by simpa using h)

theorem nsmul_fst_dotProduct_nsmul_snd (m : ℕ) (x : RationalVectorPair n) : (m • x).1 ⬝ᵥ (m • x).2 = m ^ 2 * (x.1 ⬝ᵥ x.2) := by
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  ring

theorem exists_eq_nsmul_ratVector {m : ℕ} (hm : m ≠ 0) (a : RationalVectorPair n) : ∃ b, a = m • b := ⟨(m : ℚ)⁻¹ • a, by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 hm)]⟩

theorem exists_lattice_shift_exp_eq_one (h : ThetaRelations₂ r E θ) {U : RationalVectorPair n →ₗ[ℚ] RationalVectorPair n} {m : ℕ} (hm : m ≠ 0)
    (hU : ∀ a, (2 * m ^ 2) • a ∈ IntegralVectors₂ n → U a - a ∈ IntegralVectors₂ n) {a : RationalVectorPair n} (ha : m • a ∈ IntegralVectors₂ n) :
    ∃ y ∈ IntegralVectors₂ n, U a = a + y ∧ E (y.1 ⬝ᵥ y.2 + sy a y) = 1 := by
  obtain ⟨b, rfl⟩ := exists_eq_nsmul_ratVector (m := 2 * m) (by positivity) a
  have hμ := hU b (by rwa [smul_smul, show m * (2 * m) = 2 * m ^ 2 by ring] at ha)
  obtain ⟨s, t, e1, e2⟩ := WAll.exists_int_sy_and_dotProduct ha hμ
  refine ⟨_, nsmul_mem hμ (2 * m), by rw [smul_sub, add_sub_cancel, map_nsmul], ?_⟩
  generalize (2 * m) • b = a at e1
  rw [← theta_exp_two_mul_int h (2 * m ^ 2 * t + s), nsmul_fst_dotProduct_nsmul_snd, e2]
  congr 1
  simp only [sy_eq_sL, map_nsmul, LinearMap.smul_apply] at e1 ⊢
  simp only [nsmul_eq_mul] at e1 ⊢
  push_cast
  linear_combination 2 * e1

end

theorem padicAlgCl_norm_natCast_eq_one_of_not_dvd {p D : ℕ} [Fact p.Prime] (h : ¬ p ∣ D) : ‖(D : PadicAlgCl p)‖ = 1 :=
  le_antisymm (IsUltrametricDist.norm_natCast_le_one _ D) (not_lt.1 fun l => h (ArithmeticLemmas.nat_lt_iff.1 l))

end ConjugateThetaModels
