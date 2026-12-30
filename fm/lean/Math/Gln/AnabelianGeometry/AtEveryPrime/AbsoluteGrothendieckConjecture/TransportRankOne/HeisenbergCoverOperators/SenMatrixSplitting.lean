import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.SenMatrixSplitting
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.ReductionToCover

namespace AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def senMatrixOnTranslateAtEveryPrime {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} (z : PtAtEveryPrime M) (π : M'.B →ₗ[ℤ_[p]] M.B) (ψ : AddChar M'.B ℂ_[p]) :
    Matrix (Fin M'.R) (Fin M'.R) (PowerSeries z.G.CC) :=
  M'.T.map (res p z.G.io (fun a => z.β (π a)) (addCharBasisValues p ψ))

def deltaRowOnTranslateAtEveryPrime {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} (z : PtAtEveryPrime M) (π : M'.B →ₗ[ℤ_[p]] M.B) (ψ : AddChar M'.B ℂ_[p]) :
    Fin M'.R → PowerSeries z.G.CC :=
  fun r => res p z.G.io (fun a => z.β (π a)) (addCharBasisValues p ψ) (iA p (th p (M'.ab (M'.b r)))) - 1

def isHeisenbergCover₂AtEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (k : ℕ) (i0 l0 : Fin M.h) (k' : ℕ) (M' : ModAtEveryPrime X)
    (ψ : AddChar M'.B ℂ_[p]) (v : Fin M.h → X.F) (π : M'.B →ₗ[ℤ_[p]] M.B) : Prop :=
  M.IsFull ∧ z.Level ∧ l0 < i0 ∧ k ≤ k' ∧ M'.IsFull ∧ M.IsModPowerKernel k' M'.V ∧ (∀ a, ψ a ^ p ^ k = 1) ∧
    (∀ i, v i ∈ M.V ∧ M.ab (v i) = - Pi.single i 1) ∧
    (∀ g ∈ M.V, ∀ w ∈ M'.V, ψ (M'.ab (g * w * g⁻¹)) = ψ (M'.ab w)) ∧
    (∀ i, ψ (M'.ab (v i ^ p ^ k')) = 1) ∧
    (∀ i l, l < i → ψ (M'.ab (v i * v l * (v i)⁻¹ * (v l)⁻¹)) = if i = i0 ∧ l = l0 then eps p k else 1) ∧
    ∀ w ∈ M'.V, M.ab w = π (M'.ab w)

def idempotentAndTranslateDimensionsAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (k : ℕ) (i0 l0 : Fin M.h) (k' : ℕ) (M' : ModAtEveryPrime X)
    (ψ : AddChar M'.B ℂ_[p]) (v : Fin M.h → X.F) (π : M'.B →ₗ[ℤ_[p]] M.B), isHeisenbergCover₂AtEveryPrime p z k i0 l0 k' M' ψ v π →
    (senMatrixOnTranslateAtEveryPrime p z π ψ).map PowerSeries.constantCoeff * (senMatrixOnTranslateAtEveryPrime p z π ψ).map PowerSeries.constantCoeff =
      (senMatrixOnTranslateAtEveryPrime p z π ψ).map PowerSeries.constantCoeff ∧
    ∀ x, z.Cl x → Module.finrank z.G.CC (EigensectionsInKernelDelta p (fun a => z.β (π a)) (senMatrixOnTranslateAtEveryPrime p z π ψ) (deltaRowOnTranslateAtEveryPrime p z π ψ) x) = z.m x

def generatorOperatorsExistAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (k : ℕ) (i0 l0 : Fin M.h) (k' : ℕ) (M' : ModAtEveryPrime X)
    (ψ : AddChar M'.B ℂ_[p]) (v : Fin M.h → X.F) (π : M'.B →ₗ[ℤ_[p]] M.B), isHeisenbergCover₂AtEveryPrime p z k i0 l0 k' M' ψ v π →
    ∃ C C' : Fin M.h → Matrix (Fin M'.R) (Fin M'.R) (PowerSeries z.G.CC),
    (∀ i, C i * C' i = 1 ∧ C' i * C i = 1 ∧ Matrix.vecMul (deltaRowOnTranslateAtEveryPrime p z π ψ) (C i) = deltaRowOnTranslateAtEveryPrime p z π ψ ∧
      (∀ r r', Hol (fun a => z.β (π a)) (C i r r') ∧ Hol (fun a => z.β (π a)) (C' i r r') ∧
        ∀ n, PowerSeries.coeff n (C i r r') ∈ z.G.FF) ∧
      (∀ w, deltaRowOnTranslateAtEveryPrime p z π ψ ⬝ᵥ w = 0 → ThetaConnection (senMatrixOnTranslateAtEveryPrime p z π ψ) ((C i).mulVec w) =
        (C i).mulVec (ThetaConnection (senMatrixOnTranslateAtEveryPrime p z π ψ) w - (PowerSeries.C (z.β (Pi.single i 1)) * PowerSeries.X) • w)) ∧
      ∃ m, C i ^ (p ^ k') = es (- ((p ^ k' : ℕ) : z.G.CC) * z.β (Pi.single i 1)) •
        (1 : Matrix (Fin M'.R) (Fin M'.R) _) - Matrix.vecMulVec m (deltaRowOnTranslateAtEveryPrime p z π ψ)) ∧
    ∀ i l, l < i → ∃ m, C i * C l =
      (PowerSeries.C (if i = i0 ∧ l = l0 then z.G.io (eps p k) else 1) : PowerSeries z.G.CC) • (C l * C i) -
        Matrix.vecMulVec m (deltaRowOnTranslateAtEveryPrime p z π ψ)
variable {p}

theorem coeff_senMatrix_translate_mem_FF_atEveryPrime {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} (z : PtAtEveryPrime M) (π : M'.B →ₗ[ℤ_[p]] M.B) (ψ : AddChar M'.B ℂ_[p])
    (i j : Fin M'.R) (n : ℕ) : PowerSeries.coeff n (senMatrixOnTranslateAtEveryPrime p z π ψ i j) ∈ z.G.FF :=
  coeff_onS_pullback_mem_FF_atEveryPrime z π _ n

theorem coeff_delta_translate_mem_FF_atEveryPrime {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} (z : PtAtEveryPrime M) (π : M'.B →ₗ[ℤ_[p]] M.B) (ψ : AddChar M'.B ℂ_[p])
    (r : Fin M'.R) (n : ℕ) : PowerSeries.coeff n (deltaRowOnTranslateAtEveryPrime p z π ψ r) ∈ z.G.FF := by
  rw [deltaRowOnTranslateAtEveryPrime, map_sub]
  refine sub_mem (coeff_onS_pullback_mem_FF_atEveryPrime z π _ n) ?_
  rw [PowerSeries.coeff_one]
  split_ifs
  · exact one_mem _
  · exact zero_mem _

theorem heisenbergCoverOperatorsExist_of_parts_atEveryPrime (hTD : idempotentAndTranslateDimensionsAtEveryPrime p) (hC : generatorOperatorsExistAtEveryPrime p) : heisenbergCoverOperatorsExistAtEveryPrime p := by
  intro X M z hF hL k i0 l0 hlt k' M' ψ v π hk hF' hV hψ hv hinv hq hcomm hπ
  have hcov : isHeisenbergCover₂AtEveryPrime p z k i0 l0 k' M' ψ v π := ⟨hF, hL, hlt, hk, hF', hV, hψ, hv, hinv, hq, hcomm, hπ⟩
  obtain ⟨h0, hdim⟩ := hTD X M z k i0 l0 k' M' ψ v π hcov
  obtain ⟨C, C', hCi, hCl⟩ := hC X M z k i0 l0 k' M' ψ v π hcov
  exact ⟨M'.R, senMatrixOnTranslateAtEveryPrime p z π ψ, deltaRowOnTranslateAtEveryPrime p z π ψ, C, C',
    ⟨fun i j n => coeff_senMatrix_translate_mem_FF_atEveryPrime z π ψ i j n, fun r n => coeff_delta_translate_mem_FF_atEveryPrime z π ψ r n, h0, hCi, hCl⟩, hdim⟩

theorem levelOperators_of_translateData_atEveryPrime (hEx : GenusZeroDataExistAtEveryPrime p) (hHEI : HeisenbergInvariantCharacterCommutatorAtEveryPrime p) (hTD : idempotentAndTranslateDimensionsAtEveryPrime p) (hC : generatorOperatorsExistAtEveryPrime p) : EigenvalueShiftOperatorsExistAtEveryPrime p :=
  levelOperators_of_coverOperators_atEveryPrime hEx hHEI (heisenbergCoverOperatorsExist_of_parts_atEveryPrime hTD hC)

end

end AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
