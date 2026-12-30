import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspGroups.FoxDerivative.Approximation

namespace AbsoluteGrothendieck.TowerFormsPoints.CU
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {V : Subgroup F} {h N : ℕ}
  {ab : F → Fin h → ℤ_[p]} {D : F → Fin N → padicIntMvPowerSeries p h}

theorem foxDerivative_padicPow (hV : IsOpen (V : Set F)) (hab : ∀ i, IsHom p V (fun y => ab y i))
    (hcr : ∀ v ∈ V, ∀ y ∈ V, D (v * y) = D v + th p (ab v) • D y)
    (hlc : ∀ (k : ℕ) (i : Fin N), IsLocallyConstant fun y : V => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (D (y : F) i))
    (E : Multiplicative ℤ_[p] →* F) (hE : Continuous E) (h1 : E (Multiplicative.ofAdd 1) ∈ V)
    (h0 : ab (E (Multiplicative.ofAdd 1)) = 0) (a : ℤ_[p]) :
    D (E (Multiplicative.ofAdd a)) = (C a : padicIntMvPowerSeries p h) • D (E (Multiplicative.ofAdd 1)) := by
  have hEa := padicPow_mem_and_ab_eq_zero hV hab E hE h1 h0
  let f : ℤ_[p] →+ (Fin N → padicIntMvPowerSeries p h) :=
    { toFun := fun a => D (E (Multiplicative.ofAdd a))
      map_zero' := by simp only [ofAdd_zero, map_one]; exact foxDerivative_one₂ hab hcr
      map_add' := fun a b => by
        simp only [ofAdd_add, map_mul]
        rw [hcr _ (hEa _).1 _ (hEa _).1, (hEa _).2, AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus.binomialMonomial_zero, one_smul] }
  have hf : ∀ a, D (E (Multiplicative.ofAdd a)) = f a := fun _ => rfl
  have hnat : ∀ n : ℕ, f n = (C (n : ℤ_[p]) : padicIntMvPowerSeries p h) • f 1 := by
    intro n
    rw [show (C (n : ℤ_[p]) : padicIntMvPowerSeries p h) = (n : padicIntMvPowerSeries p h) from map_natCast _ n,
      Nat.cast_smul_eq_nsmul, ← map_nsmul, nsmul_one]
  funext i
  apply AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices.eq_of_forall_sub_mem_maximalIdeal_pow p
  intro k
  have hO := (hlc k i).isOpen_fiber (Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (D ((1 : V) : F) i))
  let φ : ℤ_[p] → V := fun a => ⟨E (Multiplicative.ofAdd a), (hEa _).1⟩
  have hφ : Continuous φ := (hE.comp continuous_ofAdd).subtype_mk _
  have hφ0 : φ 0 = 1 := Subtype.ext (by simp [φ])
  have hopen := hO.preimage hφ
  have h0mem : (0 : ℤ_[p]) ∈ φ ⁻¹' {y : V | Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (D (y : F) i) =
      Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (D ((1 : V) : F) i)} := by
    simp only [Set.mem_preimage, Set.mem_setOf_eq, hφ0]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen 0 h0mem
  obtain ⟨K0, hK0⟩ := exists_norm_prime_pow_mul_lt (p := p) ε hε
  obtain ⟨n, b, hab'⟩ := exists_nat_add_prime_pow_mul (p := p) (K0 + k) a
  have hin : (p : ℤ_[p]) ^ (K0 + k) * b ∈ Metric.ball (0 : ℤ_[p]) ε := by
    rw [Metric.mem_ball, dist_zero_right, pow_add, mul_assoc]
    exact hK0 _
  have hD := hball hin
  simp only [Set.mem_preimage, Set.mem_setOf_eq, OneMemClass.coe_one, foxDerivative_one₂ hab hcr,
    Pi.zero_apply, map_zero] at hD
  have hD' : D (E (Multiplicative.ofAdd ((p : ℤ_[p]) ^ (K0 + k) * b))) i ∈ padicSeriesMaximalIdeal p h ^ k :=
    Ideal.Quotient.eq_zero_iff_mem.1 hD
  have hC : (C ((p : ℤ_[p]) ^ (K0 + k) * b) : padicIntMvPowerSeries p h) ∈ padicSeriesMaximalIdeal p h ^ k := by
    rw [show (p : ℤ_[p]) ^ (K0 + k) * b = (p : ℤ_[p]) ^ k * ((p : ℤ_[p]) ^ K0 * b) by ring]
    exact C_prime_pow_mul_mem_mm_pow k _
  have e : D (E (Multiplicative.ofAdd a)) i - ((C a : padicIntMvPowerSeries p h) • D (E (Multiplicative.ofAdd 1))) i =
      D (E (Multiplicative.ofAdd ((p : ℤ_[p]) ^ (K0 + k) * b))) i -
        C ((p : ℤ_[p]) ^ (K0 + k) * b) * D (E (Multiplicative.ofAdd 1)) i := by
    rw [hf, hf, hf, hab', map_add, hnat n, map_add]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul]
    ring
  rw [e]
  exact Ideal.sub_mem _ hD' (Ideal.mul_mem_right _ _ hC)

theorem foxDerivative_conj_padicPow (hV : IsOpen (V : Set F)) (hab : ∀ i, IsHom p V (fun y => ab y i))
    (hcr : ∀ v ∈ V, ∀ y ∈ V, D (v * y) = D v + th p (ab v) • D y)
    (hlc : ∀ (k : ℕ) (i : Fin N), IsLocallyConstant fun y : V => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (D (y : F) i))
    (E : Multiplicative ℤ_[p] →* F) (hE : Continuous E) (h1 : E (Multiplicative.ofAdd 1) ∈ V)
    (h0 : ab (E (Multiplicative.ofAdd 1)) = 0) (a : ℤ_[p]) {c : F} (hc : c ∈ V) :
    D (c * E (Multiplicative.ofAdd a) * c⁻¹) = (C a * th p (ab c)) • D (E (Multiplicative.ofAdd 1)) := by
  have hEa := padicPow_mem_and_ab_eq_zero hV hab E hE h1 h0 (Multiplicative.ofAdd a)
  rw [mul_assoc, hcr c hc _ (V.mul_mem hEa.1 (V.inv_mem hc)), hcr _ hEa.1 _ (V.inv_mem hc), hEa.2,
    AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus.binomialMonomial_zero, one_smul, smul_add, foxDerivative_padicPow hV hab hcr hlc E hE h1 h0 a, smul_smul]
  have := foxDerivative_add_smul_inv hab hcr hc
  rw [mul_comm (th p (ab c))]
  calc D c + ((C a * th p (ab c)) • D (E (Multiplicative.ofAdd 1)) + th p (ab c) • D c⁻¹)
      = (D c + th p (ab c) • D c⁻¹) + (C a * th p (ab c)) • D (E (Multiplicative.ofAdd 1)) := by abel
    _ = _ := by rw [this, zero_add]

end
end
end AbsoluteGrothendieck.TowerFormsPoints.CU
