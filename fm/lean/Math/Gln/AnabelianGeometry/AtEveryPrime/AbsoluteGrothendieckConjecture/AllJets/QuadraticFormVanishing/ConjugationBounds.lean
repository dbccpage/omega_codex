import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.QuadraticFormVanishing.ConjugationBounds

namespace AbsoluteGrothendieck.DepthThreeToAllJets.QuadraticFormVanishing
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy xt)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps WeightHomSpan IsSurfaceGroupQuotient Bas cj)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.InductionSteps (st_M)

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)}
  {ρ : H0 →* MulAut F} {V : Subgroup F}
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {ψ : F → ℂ_[p]} {Φ : ℕ → F → ℂ_[p]}

theorem norm_108_mul_le_pow_six_atEveryPrime (hV : IsOpenNormalOverN V) (hA : TlA p ρ T V) (h : kl_Fam ρ V ψ Φ) {x k : ℂ_[p]} (e : kl_E T V Φ x k) {A : ℝ}
    (hA1 : 1 ≤ A) (hN : ∀ f ∈ Pol p V 5, ∀ C : ℝ, (∀ y, ‖f y‖ ≤ C) → ∀ y, ‖T f y‖ ≤ A * C)
    (hb : ∀ n y, ‖Φ n y‖ ≤ 1) {z : F} (hz : z ∈ AbelianisationKernel p V) (h0 : ‖Φ 2 z‖ = ‖(2 : ℂ_[p])‖) : ‖108 * k‖ ≤ A ^ 6 := by
  have hT : ∀ f ∈ kl_S ρ V, ∀ i : ℕ, (∀ y, ‖f y‖ ≤ A ^ i) → ∀ y, ‖T f y‖ ≤ A ^ (i + 1) := fun f hf i hi y => by
    rw [pow_succ']
    exact hN f (hA.st 4 1 f hf).2.1 _ hi y
  have up : ∀ {u : ℂ_[p]} (i j : ℕ), i ≤ j → ‖u‖ ≤ A ^ i → ‖u‖ ≤ A ^ j := fun i j hij hu =>
    hu.trans (pow_le_pow_right₀ hA1 hij)
  have t0 : ∀ n y, ‖Φ n y‖ ≤ A ^ 0 := by simpa using hb
  have t1 := fun n (hn : n ≤ 4) => hT _ (kl_mem h hn) 0 (t0 n)
  have t2 := fun n (hn : n ≤ 4) => hT _ (kl_T hA (kl_mem h hn)) 1 (t1 n hn)
  have t3 := fun n (hn : n ≤ 4) => hT _ (kl_T hA (kl_T hA (kl_mem h hn))) 2 (t2 n hn)
  have m2 := kl_mem h (n := 2) (by omega)
  have m3 := kl_T hA (kl_mem h (n := 3) (by omega))
  have b := operator_congr_on_abelianisationKernel hV hA (Submodule.sub_mem _ (kl_T hA m3) m3)
    (Submodule.smul_mem _ (3 * x) (Submodule.sub_mem _ (Submodule.smul_mem _ 2 (kl_T hA m2)) m2))
    (fun y hy => (e y hy).2.1) z hz
  simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at b
  obtain ⟨e2, e3, e4⟩ := e z hz
  have hy : ‖3 * x * Φ 2 z‖ ≤ A ^ 3 := by
    have : 3 * x * Φ 2 z = (2 : ℤ) * T (T (T (Φ 3))) z + ((-3 : ℤ) * T (T (Φ 3)) z + T (Φ 3) z) := by
      rw [e2] at b
      push_cast
      linear_combination e3 - 2 * b
    rw [this]
    exact padicComplex_norm_add_le (padicComplex_norm_intCast_mul_le _ (t3 3 (by omega) z)) (padicComplex_norm_add_le (padicComplex_norm_intCast_mul_le _ (up 2 3 (by omega) (t2 3 (by omega) z)))
      (up 1 3 (by omega) (t1 3 (by omega) z)))
  have hx : ‖6 * x‖ ≤ A ^ 3 := by
    rwa [norm_mul (3 * x), h0, ← norm_mul, show 3 * x * 2 = 6 * x by ring] at hy
  have hm : ∀ {u : ℂ_[p]} (i : ℕ), ‖u‖ ≤ A ^ i → ‖6 * x * u‖ ≤ A ^ (3 + i) := fun i hu => by
    rw [norm_mul, pow_add]
    exact mul_le_mul hx hu (norm_nonneg _) (by positivity)
  have : 54 * k * Φ 2 z = (9 : ℤ) * T (T (Φ 4)) z + ((-9 : ℤ) * T (Φ 4) z + ((-12 : ℤ) * (6 * x * T (Φ 3) z) +
      ((6 : ℤ) * (6 * x * Φ 3 z) + (6 : ℤ) * (6 * x * (3 * x * Φ 2 z))))) := by
    push_cast
    linear_combination -9 * e4
  rw [show (108 : ℂ_[p]) * k = 54 * k * 2 by ring, norm_mul (54 * k), ← h0, ← norm_mul, this]
  exact padicComplex_norm_add_le (padicComplex_norm_intCast_mul_le _ (up 2 6 (by omega) (t2 4 le_rfl z))) (padicComplex_norm_add_le (padicComplex_norm_intCast_mul_le _ (up 1 6 (by omega) (t1 4 le_rfl z)))
    (padicComplex_norm_add_le (padicComplex_norm_intCast_mul_le _ (up 4 6 (by omega) (hm 1 (t1 3 (by omega) z))))
      (padicComplex_norm_add_le (padicComplex_norm_intCast_mul_le _ (up 3 6 (by omega) (hm 0 (t0 3 z)))) (padicComplex_norm_intCast_mul_le _ (hm 3 hy)))))

end

end AbsoluteGrothendieck.DepthThreeToAllJets.QuadraticFormVanishing
