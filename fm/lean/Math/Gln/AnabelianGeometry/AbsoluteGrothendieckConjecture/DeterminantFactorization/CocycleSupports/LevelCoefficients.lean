import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.GroupRingStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Shapiro.FiniteLevel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.TorsionPointEvaluation
namespace AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅ MvPowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem pow_mod_of_pow_eq_one₂ {ξ : ℂ_[p]} {N : ℕ} (hξ : ξ ^ N = 1) (m : ℕ) : ξ ^ (m % N) = ξ ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m N, pow_add, pow_mul, hξ, one_pow, one_mul]

theorem padicIntToComplexPadic_injective : Function.Injective (padicIntToComplexPadic p) :=
  (AddMonoidHomClass.isometry_of_norm (rankOneBaseCp p).ι AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe).injective

theorem prod_rootOfUnityChar_pow_eq_dotProduct {h n : ℕ} {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ n))
    (k b : Fin h → ZMod (p ^ n)) :
    ∏ i, rootOfUnityChar ζ (k i) ^ (b i).val = rootOfUnityChar ζ (b ⬝ᵥ k) := by
  rw [dotProduct, rootOfUnityChar_sum hζ]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [rootOfUnityChar_pow_val hζ, mul_comm]

theorem ev_rootOfUnityChar_eq_levelTorsionValues {h n : ℕ} {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ n))
    (k : Fin h → ZMod (p ^ n)) (f : padicIntMvPowerSeries p h) :
    ev p (fun i => rootOfUnityChar ζ (k i)) f = levelTorsionValues n ζ f k := by
  show evalPadicIntSeries p (levelTorsionPoint ζ k) f = _
  rw [evalPadicIntSeries_eq_torsionEvalRingHom (isTorsionPointOfLevel_levelTorsionPoint hζ k) f, torsionPointEvalRingHom_apply]
  rfl

theorem exists_eq_rootOfUnityChar_of_pow_eq_one {h n : ℕ} {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ n)) {ξ : Fin h → ℂ_[p]}
    (hξ : ∀ i, ξ i ^ p ^ n = 1) : ∃ k : Fin h → ZMod (p ^ n), ξ = fun i => rootOfUnityChar ζ (k i) := by
  obtain ⟨k, hk⟩ := tors_eq_pt hζ (z := fun i => ξ i - 1) (fun i => by
    simp only [add_sub_cancel]; exact hξ i)
  refine ⟨k, funext fun i => ?_⟩
  have e := congrFun hk i
  simp only [levelTorsionPoint] at e
  exact sub_left_inj.mp e

theorem ev_eq_sum_torsionValueCoeff {h n : ℕ} {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ n)) (f : padicIntMvPowerSeries p h)
    {ξ : Fin h → ℂ_[p]} (hξ : ∀ i, ξ i ^ p ^ n = 1) :
    ev p ξ f = ∑ b, padicIntToComplexPadic p (torsionValueCoeff hζ f b) * ∏ i, ξ i ^ (b i).val := by
  obtain ⟨k, rfl⟩ := exists_eq_rootOfUnityChar_of_pow_eq_one hζ hξ
  rw [ev_rootOfUnityChar_eq_levelTorsionValues hζ, discreteFourierCoeff_inv hζ (levelTorsionValues n ζ f) k]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [prod_rootOfUnityChar_pow_eq_dotProduct hζ, ← torsionValueCoeff_spec hζ f b]

theorem torsion_expansion_coeff_unique {h n : ℕ} (c c' : (Fin h → ZMod (p ^ n)) → ℤ_[p])
    (hc : ∀ ξ : Fin h → ℂ_[p], (∀ i, ξ i ^ p ^ n = 1) →
      ∑ b, padicIntToComplexPadic p (c b) * ∏ i, ξ i ^ (b i).val = ∑ b, padicIntToComplexPadic p (c' b) * ∏ i, ξ i ^ (b i).val) :
    c = c' := by
  obtain ⟨ζ, hζ⟩ := AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.exists_isPrimitiveRoot_prime_pow₃ (p := p) n
  have key : ∀ (d : (Fin h → ZMod (p ^ n)) → ℤ_[p]) (a : Fin h → ZMod (p ^ n)),
      discreteFourierCoeff ζ (fun k => ∑ b, padicIntToComplexPadic p (d b) * ∏ i, rootOfUnityChar ζ (k i) ^ (b i).val) a =
        padicIntToComplexPadic p (d a) := by
    intro d a
    simp only [prod_rootOfUnityChar_pow_eq_dotProduct hζ]
    exact discreteFourierCoeff_of hζ (fun b => padicIntToComplexPadic p (d b)) a
  funext a
  have e1 : (fun k : Fin h → ZMod (p ^ n) => ∑ b, padicIntToComplexPadic p (c b) * ∏ i, rootOfUnityChar ζ (k i) ^ (b i).val) =
      fun k => ∑ b, padicIntToComplexPadic p (c' b) * ∏ i, rootOfUnityChar ζ (k i) ^ (b i).val :=
    funext fun k => hc _ fun i => rootOfUnityChar_pow_N hζ (k i)
  have e2 := key c a
  rw [e1, key c' a] at e2
  exact padicIntToComplexPadic_injective e2.symm

end
end AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
