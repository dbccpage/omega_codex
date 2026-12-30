import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleSupports.CoefficientHomomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.RelatorFixed
namespace AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
  MvPowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def vectorModPow {h n : ℕ} (m : ℕ) (x : Fin n → Fin h → ℤ_[p]) (c : Fin n) : Fin h → ZMod (p ^ m) :=
  fun i => PadicInt.toZModPow m (x c i)

def liesOnVectorLines {h n : ℕ} (m : ℕ) (x : Fin n → Fin h → ℤ_[p]) (b : Fin h → ZMod (p ^ m)) : Prop :=
  ∃ (c : Fin n) (j : ZMod (p ^ m)), b = j • vectorModPow m x c

theorem levelCharacter_pow_prime_pow_eq_one {h m : ℕ} {ξ : Fin h → ℂ_[p]} (hξ : ∀ i, ξ i ^ p ^ m = 1)
    (y : Fin h → ZMod (p ^ m)) : levelMonomial ξ y ^ p ^ m = 1 := by
  unfold levelMonomial
  rw [← Finset.prod_pow]
  exact Finset.prod_eq_one fun i _ => by rw [← pow_mul, mul_comm, pow_mul, hξ i, one_pow]

theorem levelCharacter_pow_val_eq_smul {h m : ℕ} {ξ : Fin h → ℂ_[p]} (hξ : ∀ i, ξ i ^ p ^ m = 1)
    (y : Fin h → ZMod (p ^ m)) (j : ZMod (p ^ m)) : levelMonomial ξ y ^ j.val = levelMonomial ξ (j • y) := by
  unfold levelMonomial
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, ZMod.val_mul, pow_mod_of_pow_eq_one₂ (hξ i), ← pow_mul, Nat.mul_comm]

theorem pow_p_pow_pow_eq_one {h m : ℕ} {ξ : Fin h → ℂ_[p]} (hξ : ∀ i, ξ i ^ p ^ m = 1) :
    ∀ i, (ξ ^ p) i ^ p ^ m = 1 := fun i => by
  rw [Pi.pow_apply, ← pow_mul, mul_comm, pow_mul, hξ i, one_pow]

theorem levelCharacter_pow_prime {h m : ℕ} (ξ : Fin h → ℂ_[p]) (y : Fin h → ZMod (p ^ m)) :
    levelMonomial (ξ ^ p) y = levelMonomial ξ y ^ p := by
  unfold levelMonomial
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.pow_apply, ← pow_mul, ← pow_mul, mul_comm]

theorem ev_grp (hEV : GroupRingEvaluationRules p) {h m : ℕ} {ξ : Fin h → ℂ_[p]} (hξ : ∀ i, ξ i ^ p ^ m = 1)
    (z : Fin h → ℤ_[p]) : ev p ξ (grp p z) = levelMonomial ξ (fun i => PadicInt.toZModPow m (z i)) :=
  ((hEV h).2.2 m ξ hξ).2.1 z

theorem cuspWeightSum_lev (hEV : GroupRingEvaluationRules p) {h n m : ℕ} (x : Fin n → Fin h → ℤ_[p])
    (φ : Fin n → ℂ_[p] → ℂ_[p]) {ξ : Fin h → ℂ_[p]} (hξ : ∀ i, ξ i ^ p ^ m = 1) :
    cuspWeightSum p x φ ξ = ∑ c, φ c (levelMonomial ξ (vectorModPow m x c)) := by
  unfold cuspWeightSum
  simp only [ev_grp hEV hξ]
  rfl

theorem exists_polynomial_on_rootsOfUnity (F : ℂ_[p] → ℂ_[p]) (m : ℕ) : ∃ d : (Fin 1 → ZMod (p ^ m)) → ℂ_[p],
    ∀ z : ℂ_[p], z ^ p ^ m = 1 → F z = ∑ a, d a * z ^ (a 0).val := by
  have hζ := z_prim (p := p) m
  refine ⟨discreteFourierCoeff (primePowPrimitiveRoot p m) (fun k => F (rootOfUnityChar (primePowPrimitiveRoot p m) (k 0))), fun z hz => ?_⟩
  obtain ⟨k, hk⟩ := exists_eq_rootOfUnityChar_of_pow_eq_one hζ (ξ := fun _ : Fin 1 => z) (fun _ => hz)
  have hz' : z = rootOfUnityChar (primePowPrimitiveRoot p m) (k 0) := congrFun hk 0
  have e1 := discreteFourierCoeff_inv hζ (fun k => F (rootOfUnityChar (primePowPrimitiveRoot p m) (k 0))) k
  rw [hz', e1]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← prod_rootOfUnityChar_pow_eq_dotProduct hζ, Fin.prod_univ_one]

end
end AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
