import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.RestrictionPolydiscFunctions

namespace AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.TransportRankOne.Fl
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem mulVec_eq_zero_of_dotProduct_eq_zero {A : Type} [CommRing A] [IsDomain A] {R : ℕ} (δ w : Fin R → A) (i0 : Fin R) (h0 : δ i0 ≠ 0)
    (N : Matrix (Fin R) (Fin R) A) (hN : ∀ i j, N i j * δ i0 = N i i0 * δ j) (hw : δ ⬝ᵥ w = 0) :
    N.mulVec w = 0 := by
  funext i
  refine (mul_eq_zero.1 (?_ : δ i0 * N.mulVec w i = 0)).resolve_left h0
  have e : δ i0 * N.mulVec w i = N i i0 * (δ ⬝ᵥ w) := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by linear_combination w j * hN i j
  rw [e, hw, mul_zero]

theorem ker_ent {A : Type} [CommRing A] {R : ℕ} (δ : Fin R → A) (T T' : Matrix (Fin R) (Fin R) A) (la : A)
    (H : ∀ v : Fin R → A, ∑ r, v r * δ r = 0 → ∀ i, T'.mulVec v i = T.mulVec v i + la * v i) (i0 i j : Fin R) :
    (T' i j - (T i j + if i = j then la else 0)) * δ i0 = (T' i i0 - (T i i0 + if i = i0 then la else 0)) * δ j := by
  have h := H (fun r => (if r = j then δ i0 else 0) - if r = i0 then δ j else 0) (by
    simp only [sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring) i
  simp only [Matrix.mulVec, dotProduct, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h
  simp only [sub_mul, add_mul, ite_mul, zero_mul]
  linear_combination h

variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R : ℕ} (io : ℂ_[p] →+* CC)
  (β : (Fin h → ℤ_[p]) → CC) (hS : TorsionTranslationRingHom p) {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ)
include hS hζ

theorem res_mulVec_eq_add_smul_of_mem_ker (δ : Fin R → padicComplexPowerSeries p h) (T T' : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)) (la : padicComplexPowerSeries p h)
    (hδ : ∀ r, δ r ∈ polydiscFunctionSubring p h) (hT : ∀ i j, T i j ∈ polydiscFunctionSubring p h) (hT' : ∀ i j, T' i j ∈ polydiscFunctionSubring p h)
    (hla : la ∈ polydiscFunctionSubring p h)
    (H : ∀ v : Fin R → padicComplexPowerSeries p h, ∑ r, v r * δ r = 0 → ∀ i, T'.mulVec v i = T.mulVec v i + la * v i)
    (i0 : Fin R) (h0 : res p io β ζ (δ i0) ≠ 0) (w : Fin R → PowerSeries CC)
    (hw : (fun r => res p io β ζ (δ r)) ⬝ᵥ w = 0) :
    (T'.map (res p io β ζ)).mulVec w = (T.map (res p io β ζ)).mulVec w + res p io β ζ la • w := by
  have hi : ∀ i j : Fin R, (if i = j then la else 0) ∈ polydiscFunctionSubring p h := fun i j => by
    split_ifs
    exacts [hla, zero_mem _]
  have hz : res p io β ζ 0 = 0 := by simpa using translateRes_C io β hS hζ 0
  have hN : ∀ i j, res p io β ζ (T' i j - (T i j + if i = j then la else 0)) =
      (T'.map (res p io β ζ) - (T.map (res p io β ζ) + res p io β ζ la • 1) :
        Matrix (Fin R) (Fin R) (PowerSeries CC)) i j := by
    intro i j
    rw [translateRes_sub io β hS hζ (hT' i j) (add_mem (hT i j) (hi i j)), translateRes_add io β hS hζ (hT i j) (hi i j),
      apply_ite (res p io β ζ), hz]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
  have h1 := mulVec_eq_zero_of_dotProduct_eq_zero (fun r => res p io β ζ (δ r)) w i0 h0
    (T'.map (res p io β ζ) - (T.map (res p io β ζ) + res p io β ζ la • 1)) (fun i j => by
    rw [← hN, ← hN, ← translateRes_mul io β hS hζ (sub_mem (hT' _ _) (add_mem (hT _ _) (hi _ _))) (hδ _),
      ← translateRes_mul io β hS hζ (sub_mem (hT' _ _) (add_mem (hT _ _) (hi _ _))) (hδ _),
      ker_ent δ T T' la H i0 i j]) hw
  rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h1
  exact h1

omit hS hζ in
theorem Th_mulVec_of_intertwining (T T' C : Matrix (Fin R) (Fin R) (PowerSeries CC))
    (hC : C.map (fun f => PowerSeries.X * PowerSeries.derivative (R := CC) f) + T * C = C * T')
    (w : Fin R → PowerSeries CC) : ThetaConnection T (C.mulVec w) = C.mulVec (ThetaConnection T' w) := by
  funext i
  have h1 := congrFun (congrArg (fun A : Matrix (Fin R) (Fin R) (PowerSeries CC) => A.mulVec w) hC) i
  simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Pi.add_apply] at h1
  have e1 : C.mulVec (ThetaConnection T' w) i = C.mulVec (fun j => PowerSeries.X * PowerSeries.derivative (R := CC) (w j)) i +
      C.mulVec (T'.mulVec w) i := by
    rw [← Pi.add_apply, ← Matrix.mulVec_add]; rfl
  have e2 : PowerSeries.X * PowerSeries.derivative (R := CC) (C.mulVec w i) =
      C.mulVec (fun j => PowerSeries.X * PowerSeries.derivative (R := CC) (w j)) i +
      (C.map fun f => PowerSeries.X * PowerSeries.derivative (R := CC) f).mulVec w i := by
    simp only [Matrix.mulVec, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, Matrix.map_apply,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1, ← h1, ThetaConnection, e2, add_assoc]

end
end AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
