import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.AbelRelation.DeterminantDefs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.DualityAndTransport.ExistenceStatement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.Notation

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.AbelRelation₃
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem PowerSeries Filter Topology Matrix AbsoluteGrothendieck.PointsSpecialisationsForms.EigensectionDeterminant
open AbsoluteGrothendieck.L0 hiding Good CtxAtEveryPrime ArithAtEveryPrime IsModAtEveryPrime ModAtEveryPrime PtAtEveryPrime StepAtEveryPrime SymAtEveryPrime TrAtEveryPrime
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 (CtxAtEveryPrime ModAtEveryPrime PtAtEveryPrime)
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.PointsSpecialisationsForms (InCAtEveryPrime)
open AbsoluteGrothendieck.PointsSpecialisationsForms (GaussFieldCocycleHypothesesAtEveryPrime IsEulerPrimitiveFamily DerivationAgreementNormBound)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

def classCocycleSumAtEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (x : Fin M.R → z.G.CC) (i0 : Fin M.R) :
    z.G.De → M.B :=
  fun σ => ∑ i ∈ Finset.univ.erase i0, z.P (x i) σ
variable (p)

def etaClassSumFormulaAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (x : Fin M.R → z.G.CC)
    (w : Fin M.R → Fin M.R → PowerSeries z.G.CC) (i0 : Fin M.R), EigBasis p z.β z.T x w → x i0 = 0 →
    ∀ XX, z.Reps XX → z.G.IsContinuousHomOnOpenSubgroup (classCocycleSumAtEveryPrime z x i0) ∧
      ∀ i k, z.G.hy (classCocycleSumAtEveryPrime z x i0) i k = ∑ x' ∈ XX, (z.m x' : z.G.CC) * z.eta x' i k

def detLeadingCoeffEquationsAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (gg : Fin (M.d + 1) → PowerSeries z.G.CC),
    IsEulerPrimitiveFamily z.G z.T.trace gg → (∀ k, Hol z.β (gg k)) →
    ∀ (x : Fin M.R → z.G.CC) (w : Fin M.R → Fin M.R → PowerSeries z.G.CC) (i0 : Fin M.R),
    EigBasis p z.β z.T x w → x i0 = 0 →
    ∀ ψ : AddChar M.B z.G.CC, Tors z.β ψ → (∀ a, ψ a ∈ z.G.C') →
    ∃ c : z.G.CC, c ≠ 0 ∧
      (∀ σ : z.G.De, (∀ i, Eqv z.β (x i) (σ.1 (x i))) → σ.1 c = ψ (classCocycleSumAtEveryPrime z x i0 σ) * c) ∧
      ∃ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F)
        (D : Fin (M.d + 1) → z.G.CC → z.G.CC), isLogDerivations (z.G.ext hL) D ∧ c ∈ L ∧
        ∀ k, D k c = -(val z.β ψ (gg k) * c)

def eigensectionDeterminantFormula₂AtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (gg : Fin (M.d + 1) → PowerSeries z.G.CC),
    IsEulerPrimitiveFamily z.G z.T.trace gg → (∀ k, Hol z.β (gg k)) → ∀ XX, z.Reps XX →
    ∀ (l : Fin M.h → ℤ_[p]) (ψ : ℕ → AddChar M.B z.G.CC),
    (∀ ν a, ψ ν a = z.G.io (eps p ν) ^ (PadicInt.toZModPow ν (l ⬝ᵥ a)).val) → ∀ k,
    Tendsto (fun ν : ℕ => -((p : z.G.CC) ^ ν * val z.β (ψ ν) (gg k))) atTop
      (𝓝 (z.G.θ k * ∑ i, z.G.zp (l i) * ∑ x ∈ XX, (z.m x : z.G.CC) * z.eta x i k))
variable {p}

section
variable {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M)

theorem block_beta_mem_FF_atEveryPrime (a : M.B) : z.β a ∈ z.G.FF := by
  unfold AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0.PtAtEveryPrime.β
  exact z.G.FF.sum_mem fun j _ => z.G.FF.mul_mem (theta_mem_FF _ j) (io_mem_FF₂ _ _)
variable {z}

theorem beta_add_of_sum_formula_atEveryPrime (hβ : ∀ a, z.β a = ∑ i, z.G.io (GaussFieldAbelConverse.zc p (a i)) * z.β (Pi.single i 1)) (a b : M.B) :
    z.β (a + b) = z.β a + z.β b := by
  rw [hβ, hβ a, hβ b, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply, map_add, map_add, add_mul]

theorem beta_zero_of_sum_formula_atEveryPrime (hβ : ∀ a, z.β a = ∑ i, z.G.io (GaussFieldAbelConverse.zc p (a i)) * z.β (Pi.single i 1)) :
    z.β 0 = 0 := by
  rw [hβ]; simp

theorem beta_sum_of_sum_formula_atEveryPrime (hβ : ∀ a, z.β a = ∑ i, z.G.io (GaussFieldAbelConverse.zc p (a i)) * z.β (Pi.single i 1)) {ι : Type}
    (s : Finset ι) (a : ι → M.B) : z.β (∑ i ∈ s, a i) = ∑ i ∈ s, z.β (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using beta_zero_of_sum_formula_atEveryPrime hβ
  | @insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, beta_add_of_sum_formula_atEveryPrime hβ, ih]

theorem beta_period_eq_sub₂_atEveryPrime {x : z.G.CC} {σ : z.G.De} (h : Eqv z.β x (σ.1 x)) : z.β (z.P x σ) = σ.1 x - x := by
  obtain ⟨a, ha⟩ := h
  exact Classical.epsilon_spec (p := fun b => z.β b = σ.1 x - x) ⟨a, by rw [ha]; ring⟩

theorem apply_sum_eq_sum_add_classCocycleSum_atEveryPrime (hβ : ∀ a, z.β a = ∑ i, z.G.io (GaussFieldAbelConverse.zc p (a i)) * z.β (Pi.single i 1))
    {x : Fin M.R → z.G.CC} {i0 : Fin M.R} (h0 : x i0 = 0) {σ : z.G.De}
    (hE : ∀ i, Eqv z.β (x i) (σ.1 (x i))) :
    σ.1 (∑ i, x i) = ∑ i, x i + z.β (classCocycleSumAtEveryPrime z x i0 σ) := by
  unfold classCocycleSumAtEveryPrime
  rw [beta_sum_of_sum_formula_atEveryPrime hβ, Finset.sum_congr rfl fun i _ => beta_period_eq_sub₂_atEveryPrime (hE i),
    Finset.sum_erase _ (by rw [h0, map_zero, sub_zero]), map_sum, Finset.sum_sub_distrib]
  ring

end

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.AbelRelation₃
