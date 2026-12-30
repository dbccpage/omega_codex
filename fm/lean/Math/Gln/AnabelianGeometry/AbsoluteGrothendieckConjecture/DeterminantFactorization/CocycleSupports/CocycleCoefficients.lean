import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleSupports.LevelCoefficients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleSupports.CongruenceSubgroup
namespace AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
  MvPowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def primePowPrimitiveRoot (p : ℕ) [Fact p.Prime] (m : ℕ) : ℂ_[p] :=
  Classical.choose (AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.exists_isPrimitiveRoot_prime_pow₃ (p := p) m)
theorem z_prim (m : ℕ) : IsPrimitiveRoot (primePowPrimitiveRoot p m) (p ^ m) :=
  Classical.choose_spec (AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.exists_isPrimitiveRoot_prime_pow₃ (p := p) m)

def levelCoeff₂ {h : ℕ} (m : ℕ) (f : padicIntMvPowerSeries p h) (b : Fin h → ZMod (p ^ m)) : ℤ_[p] :=
  torsionValueCoeff (z_prim m) f b

def levelMonomial {h m : ℕ} (ξ : Fin h → ℂ_[p]) (b : Fin h → ZMod (p ^ m)) : ℂ_[p] := ∏ i, ξ i ^ (b i).val

theorem ev_eq_sum_levelCoeff_mul_levelMonomial {h m : ℕ} (f : padicIntMvPowerSeries p h) {ξ : Fin h → ℂ_[p]} (hξ : ∀ i, ξ i ^ p ^ m = 1) :
    ev p ξ f = ∑ b, padicIntToComplexPadic p (levelCoeff₂ m f b) * levelMonomial ξ b :=
  ev_eq_sum_torsionValueCoeff (z_prim m) f hξ

theorem levelCoeff_eq_of_ev_eq_sum {h m : ℕ} (f : padicIntMvPowerSeries p h) (c : (Fin h → ZMod (p ^ m)) → ℤ_[p])
    (hc : ∀ ξ : Fin h → ℂ_[p], (∀ i, ξ i ^ p ^ m = 1) → ev p ξ f = ∑ b, padicIntToComplexPadic p (c b) * levelMonomial ξ b) :
    levelCoeff₂ m f = c :=
  torsion_expansion_coeff_unique _ _ fun ξ hξ => (ev_eq_sum_levelCoeff_mul_levelMonomial f hξ).symm.trans (hc ξ hξ)

theorem coC_unique {h m : ℕ} (d d' : (Fin h → ZMod (p ^ m)) → ℂ_[p])
    (hd : ∀ ξ : Fin h → ℂ_[p], (∀ i, ξ i ^ p ^ m = 1) →
      ∑ b, d b * levelMonomial ξ b = ∑ b, d' b * levelMonomial ξ b) : d = d' := by
  have hζ := z_prim (p := p) m
  have key : ∀ (d : (Fin h → ZMod (p ^ m)) → ℂ_[p]) (a : Fin h → ZMod (p ^ m)),
      discreteFourierCoeff (primePowPrimitiveRoot p m) (fun k => ∑ b, d b * levelMonomial (fun i => rootOfUnityChar (primePowPrimitiveRoot p m) (k i)) b) a =
        d a := by
    intro d a
    simp only [levelMonomial, prod_rootOfUnityChar_pow_eq_dotProduct hζ]
    exact discreteFourierCoeff_of hζ d a
  funext a
  have e1 : (fun k : Fin h → ZMod (p ^ m) =>
      ∑ b, d b * levelMonomial (fun i => rootOfUnityChar (primePowPrimitiveRoot p m) (k i)) b) =
      fun k => ∑ b, d' b * levelMonomial (fun i => rootOfUnityChar (primePowPrimitiveRoot p m) (k i)) b :=
    funext fun k => hd _ fun i => rootOfUnityChar_pow_N hζ (k i)
  have e2 := key d a
  rw [e1, key d' a] at e2
  exact e2.symm

theorem ev_add_of_pow_eq_one (hEV : GroupRingEvaluationRules p) {h n : ℕ} {ξ : Fin h → ℂ_[p]} (hξ : ∀ i, ξ i ^ p ^ n = 1)
    (f g : padicIntMvPowerSeries p h) : ev p ξ (f + g) = ev p ξ f + ev p ξ g := by
  obtain ⟨E, hE, -, -⟩ := ((hEV h).2.2 n ξ hξ).1
  rw [← hE, ← hE, ← hE, map_add]

theorem ev_sub_of_pow_eq_one (hEV : GroupRingEvaluationRules p) {h n : ℕ} {ξ : Fin h → ℂ_[p]} (hξ : ∀ i, ξ i ^ p ^ n = 1)
    (f g : padicIntMvPowerSeries p h) : ev p ξ (f - g) = ev p ξ f - ev p ξ g := by
  obtain ⟨E, hE, -, -⟩ := ((hEV h).2.2 n ξ hξ).1
  rw [← hE, ← hE, ← hE, map_sub]

theorem ev_push_fix (hEV : GroupRingEvaluationRules p) {h n : ℕ} {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]}
    {σ : padicInertiaSubgroup p} (hσ : isTrivialModPow p a n σ) (f : padicIntMvPowerSeries p h) {ξ : Fin h → ℂ_[p]}
    (hξ : ∀ i, ξ i ^ p ^ n = 1) : ev p ξ (push p (a σ) f) = ev p ξ f := by
  have hE := (hEV h).2.2 n ξ hξ
  rw [hE.2.2.1]
  congr 1
  funext i
  rw [hE.2.1]
  have hj : ∀ j, ξ j ^ (PadicInt.toZModPow n (a σ i j)).val = if i = j then ξ j else 1 := by
    intro j
    rw [(pow_dvd_sub_iff_toZModPow_eq n _ _).1 (hσ.2 i j), Matrix.one_apply]
    split_ifs
    · rw [map_one, ZMod.val_one_eq_one_mod, pow_mod_of_pow_eq_one₂ (hξ j), pow_one]
    · rw [map_zero, ZMod.val_zero, pow_zero]
  simp only [hj, Finset.prod_ite_eq, Finset.mem_univ, if_true]

theorem levelCoeff_add (hEV : GroupRingEvaluationRules p) {h m : ℕ} (f g : padicIntMvPowerSeries p h) :
    levelCoeff₂ m (f + g) = levelCoeff₂ m f + levelCoeff₂ m g :=
  levelCoeff_eq_of_ev_eq_sum _ _ fun ξ hξ => by
    rw [ev_add_of_pow_eq_one hEV hξ, ev_eq_sum_levelCoeff_mul_levelMonomial f hξ, ev_eq_sum_levelCoeff_mul_levelMonomial g hξ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Pi.add_apply, padicIntToComplexPadic, map_add, add_mul]

theorem levelCoeff_sub (hEV : GroupRingEvaluationRules p) {h m : ℕ} (f g : padicIntMvPowerSeries p h) :
    levelCoeff₂ m (f - g) = levelCoeff₂ m f - levelCoeff₂ m g :=
  levelCoeff_eq_of_ev_eq_sum _ _ fun ξ hξ => by
    rw [ev_sub_of_pow_eq_one hEV hξ, ev_eq_sum_levelCoeff_mul_levelMonomial f hξ, ev_eq_sum_levelCoeff_mul_levelMonomial g hξ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Pi.sub_apply, padicIntToComplexPadic, map_sub, sub_mul]

end
end AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
