import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.SenOperatorForm.DerivativeCommutation

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {d e : ℕ}

def coordinateWeightIndex (d e : ℕ) : Fin (d + 1 + e) → ℕ :=
  Fin.append (fun _ : Fin (d + 1) => 1) (fun _ : Fin e => 0)

def iteratedLogCoordDeriv (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (w : List (Fin (d + 1 + e)))
    (f : padicComplexPowerSeries p (d + 1 + e)) : padicComplexPowerSeries p (d + 1 + e) :=
  w.foldr (fun k g => logCoordDeriv p c up k g) f

def weightOneIndexCount (d e : ℕ) (w : List (Fin (d + 1 + e))) : ℕ := (w.map (coordinateWeightIndex d e)).sum

variable {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

@[simp] theorem iteratedLogCoordDeriv_nil (f : padicComplexPowerSeries p (d + 1 + e)) : iteratedLogCoordDeriv c up [] f = f := rfl

@[simp] theorem iteratedLogCoordDeriv_cons (k : Fin (d + 1 + e)) (w : List (Fin (d + 1 + e)))
    (f : padicComplexPowerSeries p (d + 1 + e)) :
    iteratedLogCoordDeriv c up (k :: w) f = logCoordDeriv p c up k (iteratedLogCoordDeriv c up w f) := rfl

theorem iteratedLogCoordDeriv_append (w w' : List (Fin (d + 1 + e))) (f : padicComplexPowerSeries p (d + 1 + e)) :
    iteratedLogCoordDeriv c up (w ++ w') f = iteratedLogCoordDeriv c up w (iteratedLogCoordDeriv c up w' f) := by
  unfold iteratedLogCoordDeriv
  rw [List.foldr_append]

theorem iteratedLogCoordDeriv_sub (w : List (Fin (d + 1 + e))) (f g : padicComplexPowerSeries p (d + 1 + e)) :
    iteratedLogCoordDeriv c up w (f - g) = iteratedLogCoordDeriv c up w f - iteratedLogCoordDeriv c up w g := by
  induction w with
  | nil => rfl
  | cons k w ih =>
    rw [iteratedLogCoordDeriv_cons, iteratedLogCoordDeriv_cons, iteratedLogCoordDeriv_cons, ih, sub_eq_add_neg,
      logCoordDeriv_add, sub_eq_add_neg]
    congr 1
    rw [show -iteratedLogCoordDeriv c up w g = C (-1) * iteratedLogCoordDeriv c up w g by simp, logCoordDeriv_C_mul]
    simp

theorem iteratedLogCoordDeriv_C_mul (w : List (Fin (d + 1 + e))) (a : ℂ_[p]) (f : padicComplexPowerSeries p (d + 1 + e)) :
    iteratedLogCoordDeriv c up w (C a * f) = C a * iteratedLogCoordDeriv c up w f := by
  induction w with
  | nil => rfl
  | cons k w ih => rw [iteratedLogCoordDeriv_cons, iteratedLogCoordDeriv_cons, ih, logCoordDeriv_C_mul]

theorem d0_lam (σ : padicInertiaSubgroup p) (k : Fin (d + 1 + e)) :
    AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.cyclotomicEigenvalue d e σ k = (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ coordinateWeightIndex d e k := by
  induction k using Fin.addCases with
  | left j => simp [AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.cyclotomicEigenvalue, coordinateWeightIndex]
  | right l => simp [AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.cyclotomicEigenvalue, coordinateWeightIndex]

theorem d0_wt (k : Fin (d + 1 + e)) :
    coordinateWeight p d e k = (coordinateWeightIndex d e k : ℂ_[p]) := by
  induction k using Fin.addCases with
  | left j => simp [coordinateWeight, coordinateWeightIndex]
  | right l => simp [coordinateWeight, coordinateWeightIndex]

variable {act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))}
  {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {uu : Fin e → padicComplexPowerSeries p (d + 1 + e)}

theorem iteratedLogCoordDeriv_actA (hHT : isHodgeTateDatum p d e act c up) (σ : padicInertiaSubgroup p)
    (w : List (Fin (d + 1 + e))) (f : padicComplexPowerSeries p (d + 1 + e)) :
    iteratedLogCoordDeriv c up w (inertiaPowerSeriesAction p act σ f) =
      C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ weightOneIndexCount d e w) * inertiaPowerSeriesAction p act σ (iteratedLogCoordDeriv c up w f) := by
  induction w with
  | nil => simp [weightOneIndexCount]
  | cons k w ih =>
    rw [iteratedLogCoordDeriv_cons, iteratedLogCoordDeriv_cons, ih, logCoordDeriv_C_mul, logCoordDeriv_actA hHT,
      d0_lam, ← mul_assoc, ← map_mul, ← pow_add]
    simp [weightOneIndexCount, add_comm]

theorem iteratedLogCoordDeriv_E (hHT : isHodgeTateDatum p d e act c up) (hlog : isLogHodgeTateDecomposition p d e c up th uu)
    (w : List (Fin (d + 1 + e))) (f : padicComplexPowerSeries p (d + 1 + e)) :
    iteratedLogCoordDeriv c up w (senDerivation₂ p d e c th f) =
      senDerivation₂ p d e c th (iteratedLogCoordDeriv c up w f) +
        C ((weightOneIndexCount d e w : ℕ) : ℂ_[p]) * iteratedLogCoordDeriv c up w f := by
  induction w with
  | nil => simp [weightOneIndexCount]
  | cons k w ih =>
    rw [iteratedLogCoordDeriv_cons, iteratedLogCoordDeriv_cons, ih, logCoordDeriv_add, logCoordDeriv_E hHT hlog,
      logCoordDeriv_C_mul, d0_wt]
    simp only [weightOneIndexCount, List.map_cons, List.sum_cons, Nat.cast_add, map_add]
    ring

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
