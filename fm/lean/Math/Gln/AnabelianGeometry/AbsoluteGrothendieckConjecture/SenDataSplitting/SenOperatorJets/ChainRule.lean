import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.BinomialSeries.Main

namespace AbsoluteGrothendieck.W71.Sn
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules MvPowerSeries
noncomputable section

theorem senJet_chain_poly {K : Type*} [CommRing K] {h : ℕ} {τ : Type*} {a : Fin h → MvPowerSeries τ K}
    (ha : HasSubst a) (P : MvPolynomial (Fin h) K) (k : τ) :
    pderiv (R := K) k (subst a (P : MvPowerSeries (Fin h) K)) =
      ∑ i, subst a (pderiv (R := K) i (P : MvPowerSeries (Fin h) K)) * pderiv (R := K) k (a i) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C r =>
    rw [MvPolynomial.coe_C]
    have h0 : ∀ i, pderiv (R := K) i (C r : MvPowerSeries (Fin h) K) = 0 := fun i => pderiv_C
    simp only [h0]
    have hz : subst a (0 : MvPowerSeries (Fin h) K) = 0 := by
      rw [← substAlgHom_apply ha, map_zero]
    rw [show subst a (C r : MvPowerSeries (Fin h) K) = (C r : MvPowerSeries τ K) from subst_C r,
      pderiv_C, hz]
    simp only [zero_mul, Finset.sum_const_zero]
  | add P Q hP hQ =>
    rw [MvPolynomial.coe_add, subst_add ha, map_add, hP, hQ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, subst_add ha, add_mul]
  | mul_X P j hP =>
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, subst_mul ha, subst_X ha, Derivation.leibniz, hP]
    have e1 : ∀ i, pderiv (R := K) i ((P : MvPowerSeries (Fin h) K) * X j) =
        (P : MvPowerSeries (Fin h) K) * Pi.single (M := fun _ => MvPowerSeries (Fin h) K) i 1 j +
          X j * pderiv (R := K) i (P : MvPowerSeries (Fin h) K) := by
      intro i
      rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul]
    simp only [e1, subst_add ha, subst_mul ha, subst_X ha, smul_eq_mul]
    have e2 : ∀ i, subst a (Pi.single (M := fun _ => MvPowerSeries (Fin h) K) i 1 j) =
        Pi.single (M := fun _ => MvPowerSeries τ K) i 1 j := by
      intro i
      by_cases hij : i = j
      · subst hij
        simp only [Pi.single_eq_same]
        rw [← substAlgHom_apply ha, map_one]
      · simp only [Pi.single_eq_of_ne' hij]
        rw [← substAlgHom_apply ha, map_zero]
    simp only [e2, add_mul, Finset.sum_add_distrib, mul_assoc]
    have e3 : ∑ i, subst a (P : MvPowerSeries (Fin h) K) *
        (Pi.single (M := fun _ => MvPowerSeries τ K) i 1 j * pderiv (R := K) k (a i)) =
        subst a (P : MvPowerSeries (Fin h) K) * pderiv (R := K) k (a j) := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        rw [Pi.single_eq_of_ne' hb, zero_mul]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [e3, Finset.mul_sum]

open MvPowerSeries.WithPiTopology in
theorem pderiv_cont {K : Type*} [CommRing K] [TopologicalSpace K] [DiscreteTopology K] {ι : Type*}
    (i : ι) : Continuous (fun f : MvPowerSeries ι K => pderiv (R := K) i f) := by
  classical
  apply continuous_pi
  intro n
  have : (fun f : MvPowerSeries ι K => (pderiv (R := K) i f) n) =
      (fun x : K => x * ((n i : K) + 1)) ∘ (fun f => coeff (n + Finsupp.single i 1) f) := by
    funext f
    exact coeff_pderiv f n
  rw [this]
  exact continuous_of_discreteTopology.comp (continuous_coeff K _)

theorem pderiv_subst_chain_rule₂ {K : Type*} [CommRing K] {h : ℕ} {τ : Type*} {a : Fin h → MvPowerSeries τ K}
    (ha : HasSubst a) (f : MvPowerSeries (Fin h) K) (k : τ) :
    pderiv (R := K) k (subst a f) = ∑ i, subst a (pderiv (R := K) i f) * pderiv (R := K) k (a i) := by
  let _ : UniformSpace K := ⊥
  have _ : DiscreteUniformity K := ⟨rfl⟩
  have _ : DiscreteTopology K := ⟨rfl⟩
  have _ : IsTopologicalRing K := inferInstance
  open MvPowerSeries.WithPiTopology in
  have hL : Continuous (fun f : MvPowerSeries (Fin h) K => pderiv (R := K) k (subst a f)) :=
    (pderiv_cont k).comp (continuous_subst ha)
  open MvPowerSeries.WithPiTopology in
  have hR : Continuous (fun f : MvPowerSeries (Fin h) K =>
      ∑ i, subst a (pderiv (R := K) i f) * pderiv (R := K) k (a i)) :=
    continuous_finsetSum _ fun i _ => ((continuous_subst ha).comp (pderiv_cont i)).mul continuous_const
  open MvPowerSeries.WithPiTopology in
  have hEq := (denseRange_toMvPowerSeries (R := K) (σ := Fin h)).equalizer hL hR
    (funext fun P => senJet_chain_poly ha P k)
  exact congrFun hEq f

theorem deriv_subst {K : Type*} [CommRing K] {h : ℕ} {a : Fin h → PowerSeries K}
    (ha : HasSubst a) (f : MvPowerSeries (Fin h) K) :
    PowerSeries.derivative (R := K) (subst a f) = ∑ i, subst a (pderiv (R := K) i f) * PowerSeries.derivative (R := K) (a i) :=
  pderiv_subst_chain_rule₂ ha f ()

variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC]

theorem chainRule_derivative_es (y : CC) : PowerSeries.derivative (R := CC) (es y) = PowerSeries.C y * es y := by
  ext n
  simp only [es, PowerSeries.coeff_derivative, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    PowerSeries.coeff_C_mul, Nat.factorial_succ, one_div, map_inv₀, map_natCast, Nat.cast_mul]
  have h1 : ((n : CC) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  have h2 : ((n.factorial : ℕ) : CC) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  push_cast
  field_simp
  ring

theorem chainRule_constantCoeff_es (y : CC) : PowerSeries.constantCoeff (es y) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [es, PowerSeries.coeff_rescale]

theorem constantCoeff_es_sub_one (y : CC) : PowerSeries.constantCoeff (es y - 1) = 0 := by
  rw [map_sub, chainRule_constantCoeff_es, map_one, sub_self]

theorem hasSubst_es_single_sub_one {p : ℕ} [Fact p.Prime] {h : ℕ} (β : (Fin h → ℤ_[p]) → CC) :
    HasSubst (fun i : Fin h => es (β (Pi.single i 1)) - 1) :=
  hasSubst_of_constantCoeff_zero fun _ => constantCoeff_es_sub_one _

end
end AbsoluteGrothendieck.W71.Sn
