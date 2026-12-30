import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Statement

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  MvPowerSeries Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def mulPPullback (R : Type*) [CommRing R] {h : ℕ} (f : MvPowerSeries (Fin h) R) :
    MvPowerSeries (Fin h) R :=
  MvPowerSeries.subst (fun i : Fin h => ((1 + X i) ^ p - 1 : MvPowerSeries (Fin h) R)) f

theorem hasSubst_one_add_X_pow_sub_one (R : Type*) [CommRing R] (h : ℕ) :
    HasSubst (fun i : Fin h => ((1 + X i) ^ p - 1 : MvPowerSeries (Fin h) R)) :=
  hasSubst_of_constantCoeff_zero (fun i => by simp)

variable {p}

theorem mulPPullback_add {R : Type*} [CommRing R] {h : ℕ} (f g : MvPowerSeries (Fin h) R) :
    mulPPullback p R (f + g) = mulPPullback p R f + mulPPullback p R g :=
  subst_add (hasSubst_one_add_X_pow_sub_one p R h) f g

theorem mulPPullback_sub {R : Type*} [CommRing R] {h : ℕ} (f g : MvPowerSeries (Fin h) R) :
    mulPPullback p R (f - g) = mulPPullback p R f - mulPPullback p R g :=
  subst_sub (hasSubst_one_add_X_pow_sub_one p R h) f g

theorem mulPPullback_mul {R : Type*} [CommRing R] {h : ℕ} (f g : MvPowerSeries (Fin h) R) :
    mulPPullback p R (f * g) = mulPPullback p R f * mulPPullback p R g :=
  subst_mul (hasSubst_one_add_X_pow_sub_one p R h) f g

theorem mulPPullback_C {R : Type*} [CommRing R] {h : ℕ} (r : R) :
    mulPPullback p R (C r : MvPowerSeries (Fin h) R) = C r := by
  unfold mulPPullback
  simp

theorem mulPPullback_C_mul {R : Type*} [CommRing R] {h : ℕ} (r : R) (f : MvPowerSeries (Fin h) R) :
    mulPPullback p R (C r * f) = C r * mulPPullback p R f := by
  rw [mulPPullback_mul, mulPPullback_C]

theorem mulPPullback_const {R : Type*} [CommRing R] {h : ℕ} (f : MvPowerSeries (Fin h) R) :
    constantCoeff (mulPPullback p R f) = constantCoeff f := by
  have hf : f = C (constantCoeff f) + (f - C (constantCoeff f)) := by ring
  have h0 : constantCoeff (f - C (constantCoeff f)) = 0 := by simp
  have h1 : constantCoeff (mulPPullback p R (f - C (constantCoeff f))) = 0 :=
    constantCoeff_subst_eq_zero (hasSubst_one_add_X_pow_sub_one p R h) (fun i => by simp) h0
  rw [hf, mulPPullback_add, map_add, h1, mulPPullback_C]
  simp

theorem mulPPullback_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {h : ℕ}
    (f : MvPowerSeries (Fin h) R) :
    map φ (mulPPullback p R f) = mulPPullback p S (map φ f) := by
  unfold mulPPullback
  rw [map_subst (hasSubst_one_add_X_pow_sub_one p R h)]
  congr 1
  funext i
  simp

theorem euler_C {d e : ℕ} (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) (r : ℂ_[p]) :
    senDerivation₂ p d e c th (C r) = 0 := by
  unfold senDerivation₂
  simp

theorem eulerOperator_add₂ {d e : ℕ} (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) (f g : padicComplexPowerSeries p (d + 1 + e)) :
    senDerivation₂ p d e c th (f + g) = senDerivation₂ p d e c th f + senDerivation₂ p d e c th g := by
  unfold senDerivation₂
  simp only [map_add, mul_add, Finset.sum_add_distrib]

theorem eulerOperator_sub₂ {d e : ℕ} (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) (f g : padicComplexPowerSeries p (d + 1 + e)) :
    senDerivation₂ p d e c th (f - g) = senDerivation₂ p d e c th f - senDerivation₂ p d e c th g := by
  unfold senDerivation₂
  simp only [map_sub, mul_sub, Finset.sum_sub_distrib]

theorem euler_C_mul {d e : ℕ} (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) (r : ℂ_[p]) (f : padicComplexPowerSeries p (d + 1 + e)) :
    senDerivation₂ p d e c th (C r * f) = C r * senDerivation₂ p d e c th f := by
  unfold senDerivation₂
  have : ∀ i, pderiv (R := ℂ_[p]) i (C r * f) = C r * pderiv (R := ℂ_[p]) i f := by
    intro i
    rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul]
  simp only [this, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem E_exp {d e : ℕ} (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) (F u : padicComplexPowerSeries p (d + 1 + e))
    (hu : ∀ i, pderiv (R := ℂ_[p]) i u = pderiv (R := ℂ_[p]) i F * u) :
    senDerivation₂ p d e c th u = senDerivation₂ p d e c th F * u := by
  unfold senDerivation₂
  simp only [hu, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem constantCoeff_eulerOperator_eq_zero {d e : ℕ} (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) (hth : ∀ j, constantCoeff (th j) = 0)
    (f : padicComplexPowerSeries p (d + 1 + e)) : constantCoeff (senDerivation₂ p d e c th f) = 0 := by
  unfold senDerivation₂
  simp [map_sum, hth]

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
