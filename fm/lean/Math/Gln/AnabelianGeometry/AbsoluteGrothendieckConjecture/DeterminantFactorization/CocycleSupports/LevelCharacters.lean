import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleSupports.OffLinesVanishing
namespace AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
  MvPowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem levelCharacter_zero {h m : ℕ} (ξ : Fin h → ℂ_[p]) : levelMonomial ξ (0 : Fin h → ZMod (p ^ m)) = 1 := by
  unfold levelMonomial
  simp

theorem levelCharacter_add {h m : ℕ} {ξ : Fin h → ℂ_[p]} (hξ : ∀ i, ξ i ^ p ^ m = 1)
    (y y' : Fin h → ZMod (p ^ m)) : levelMonomial ξ (y + y') = levelMonomial ξ y * levelMonomial ξ y' := by
  unfold levelMonomial
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.add_apply, ZMod.val_add, pow_mod_of_pow_eq_one₂ (hξ i), pow_add]

theorem levelCharacter_sum {h m : ℕ} {ξ : Fin h → ℂ_[p]} (hξ : ∀ i, ξ i ^ p ^ m = 1) {ι : Type}
    (s : Finset ι) (f : ι → Fin h → ZMod (p ^ m)) : levelMonomial ξ (∑ i ∈ s, f i) = ∏ i ∈ s, levelMonomial ξ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, levelCharacter_zero]
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.prod_insert hb, levelCharacter_add hξ, ih]

theorem levelCharacter_vecMul {h m : ℕ} {ξ : Fin h → ℂ_[p]} (hξ : ∀ i, ξ i ^ p ^ m = 1)
    (b : Fin h → ZMod (p ^ m)) (M : Matrix (Fin h) (Fin h) (ZMod (p ^ m))) :
    levelMonomial (fun i => levelMonomial ξ (M i)) b = levelMonomial ξ (b ᵥ* M) := by
  show ∏ i, levelMonomial ξ (M i) ^ (b i).val = _
  simp only [levelCharacter_pow_val_eq_smul hξ]
  rw [← levelCharacter_sum hξ, ← Matrix.vecMul_eq_sum]

def matrixModPow {h : ℕ} (m : ℕ) (A : Matrix (Fin h) (Fin h) ℤ_[p]) : Matrix (Fin h) (Fin h) (ZMod (p ^ m)) :=
  A.map (PadicInt.toZModPow m)

theorem matrixModPow_mul {h : ℕ} (m : ℕ) (A B : Matrix (Fin h) (Fin h) ℤ_[p]) :
    matrixModPow m (A * B) = matrixModPow m A * matrixModPow m B :=
  Matrix.map_mul (f := PadicInt.toZModPow m)

theorem matrixModPow_one {h : ℕ} (m : ℕ) : matrixModPow (p := p) m (1 : Matrix (Fin h) (Fin h) ℤ_[p]) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

theorem ev_push_eq_ev_levelMonomial_matrixModPow (hEV : GroupRingEvaluationRules p) {h m : ℕ} {ξ : Fin h → ℂ_[p]} (hξ : ∀ i, ξ i ^ p ^ m = 1)
    (A : Matrix (Fin h) (Fin h) ℤ_[p]) (f : padicIntMvPowerSeries p h) :
    ev p ξ (push p A f) = ev p (fun i => levelMonomial ξ (matrixModPow m A i)) f := by
  rw [((hEV h).2.2 m ξ hξ).2.2.1]
  congr 1
  funext i
  exact ev_grp hEV hξ (A i)

def levelVecMulEquiv {h m : ℕ} (A B : Matrix (Fin h) (Fin h) (ZMod (p ^ m))) (hAB : A * B = 1) (hBA : B * A = 1) :
    (Fin h → ZMod (p ^ m)) ≃ (Fin h → ZMod (p ^ m)) where
  toFun b := b ᵥ* A
  invFun b := b ᵥ* B
  left_inv b := by simp only [Matrix.vecMul_vecMul, hAB, Matrix.vecMul_one]
  right_inv b := by simp only [Matrix.vecMul_vecMul, hBA, Matrix.vecMul_one]

theorem levelCoeff_push (hEV : GroupRingEvaluationRules p) {h m : ℕ} (A B : Matrix (Fin h) (Fin h) ℤ_[p]) (hAB : A * B = 1)
    (hBA : B * A = 1) (f : padicIntMvPowerSeries p h) :
    levelCoeff₂ m (push p A f) = fun b => levelCoeff₂ m f (b ᵥ* matrixModPow m B) := by
  have hAB' : matrixModPow m A * matrixModPow m B = 1 := by rw [← matrixModPow_mul, hAB, matrixModPow_one]
  have hBA' : matrixModPow m B * matrixModPow m A = 1 := by rw [← matrixModPow_mul, hBA, matrixModPow_one]
  refine levelCoeff_eq_of_ev_eq_sum _ _ fun ξ hξ => ?_
  rw [ev_push_eq_ev_levelMonomial_matrixModPow hEV hξ, ev_eq_sum_levelCoeff_mul_levelMonomial (ξ := fun i => levelMonomial ξ (matrixModPow m A i)) f (fun i => levelCharacter_pow_prime_pow_eq_one hξ _)]
  simp only [levelCharacter_vecMul hξ]
  refine Fintype.sum_equiv (levelVecMulEquiv _ _ hAB' hBA') _ _ fun b => ?_
  show _ = padicIntToComplexPadic p (levelCoeff₂ m f ((b ᵥ* matrixModPow m A) ᵥ* matrixModPow m B)) * _
  rw [Matrix.vecMul_vecMul, hAB', Matrix.vecMul_one]
  rfl

def levelReduction₂ {h m : ℕ} (b : Fin h → ZMod (p ^ (m + 1))) : Fin h → ZMod (p ^ m) :=
  fun i => ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)) (b i)

theorem levelCharacter_eq_levelReduction {h m : ℕ} {ξ : Fin h → ℂ_[p]} (hξ : ∀ i, ξ i ^ p ^ m = 1)
    (b : Fin h → ZMod (p ^ (m + 1))) : levelMonomial ξ b = levelMonomial ξ (levelReduction₂ b) := by
  unfold levelMonomial levelReduction₂
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast, pow_mod_of_pow_eq_one₂ (hξ i)]

theorem pow_prime_pow_succ_eq_one {h m : ℕ} {ξ : Fin h → ℂ_[p]} (hξ : ∀ i, ξ i ^ p ^ m = 1) :
    ∀ i, ξ i ^ p ^ (m + 1) = 1 := fun i => by rw [pow_succ, pow_mul, hξ i, one_pow]

theorem levelCoeff_eq_sum_fiber_succ {h m : ℕ} (f : padicIntMvPowerSeries p h) (b : Fin h → ZMod (p ^ m)) :
    levelCoeff₂ m f b = ∑ b' ∈ Finset.univ.filter (fun b' : Fin h → ZMod (p ^ (m + 1)) => levelReduction₂ b' = b),
      levelCoeff₂ (m + 1) f b' := by
  have e := levelCoeff_eq_of_ev_eq_sum (m := m) f (fun b => ∑ b' ∈ Finset.univ.filter
    (fun b' : Fin h → ZMod (p ^ (m + 1)) => levelReduction₂ b' = b), levelCoeff₂ (m + 1) f b') fun ξ hξ => by
      rw [ev_eq_sum_levelCoeff_mul_levelMonomial (m := m + 1) f (pow_prime_pow_succ_eq_one hξ)]
      simp only [levelCharacter_eq_levelReduction hξ]
      rw [← Finset.sum_fiberwise Finset.univ levelReduction₂]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [padicIntToComplexPadic, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b' hb' => ?_
      rw [(Finset.mem_filter.1 hb').2]
  exact congrFun e b

theorem onLines_levelReduction {h n m : ℕ} {x : Fin n → Fin h → ℤ_[p]} {b : Fin h → ZMod (p ^ (m + 1))}
    (hb : liesOnVectorLines (m + 1) x b) : liesOnVectorLines m x (levelReduction₂ b) := by
  obtain ⟨c, j, rfl⟩ := hb
  refine ⟨c, ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)) j, funext fun i => ?_⟩
  simp only [levelReduction₂, vectorModPow, Pi.smul_apply, smul_eq_mul, map_mul]
  rw [ZMod.castHom_apply (R := ZMod (p ^ m)) (PadicInt.toZModPow (m + 1) (x c i)),
    PadicInt.cast_toZModPow m (m + 1) (Nat.le_succ m)]

end
end AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
