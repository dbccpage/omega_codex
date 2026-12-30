import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.ConjugationOperator
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.TwistingCoboundary
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.FoxMatrixConjugation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.ConjugationInvariance
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.SenMatrixSplitting

namespace AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.TransportRankOne.Fl AbsoluteGrothendieck.TransportRankOne.Tra AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem conjugation_operator_on_translate_atEveryPrime (hEx : GenusZeroDataExistAtEveryPrime p) (hFun : FunAuxiliaryStatement p) (hO : RestrictionToSigmaRingHom p) (hCL : ClassesOfPointAtEveryPrime p) (hSec : TwistedActionsDiscIdentityAtEveryPrime p)
    (hPairStatement : TransportsAndPairsExistAtEveryPrime p) (hTRA : TransportedActionAtEveryPrime p) (hS : TorsionTranslationRingHom p) {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} (z : PtAtEveryPrime M) {k k' : ℕ}
    (π : M'.B →ₗ[ℤ_[p]] M.B) (ψ : AddChar M'.B ℂ_[p]) (hF' : M'.IsFull) (hV : M.IsModPowerKernel k' M'.V)
    (hψ : ∀ a, ψ a ^ p ^ k = 1) (hinv : ∀ g ∈ M.V, ∀ w ∈ M'.V, ψ (M'.ab (g * w * g⁻¹)) = ψ (M'.ab w))
    (hπ : ∀ w ∈ M'.V, M.ab w = π (M'.ab w)) (hζ : IsPrimePowerTorsionPoint p (addCharBasisValues p ψ)) (J : padicIntMvPowerSeries p M'.h →+* PowerSeries z.G.CC)
    (hJ : ∀ f, J f = res p z.G.io (fun a => z.β (π a)) (addCharBasisValues p ψ) (iA p f)) {g : X.F} (hg : g ∈ M.V) :
    (∃ Φ' : Matrix (Fin M'.R) (Fin M'.R) (padicIntMvPowerSeries p M'.h), conjugationFoxMatrixAtEveryPrime M' g * Φ' = 1 ∧ Φ' * conjugationFoxMatrixAtEveryPrime M' g = 1) ∧
    Matrix.vecMul (fun r => J (th p (delAtEveryPrime p M' r) - 1)) ((conjugationFoxMatrixAtEveryPrime M' g).map J) = (fun r => J (th p (delAtEveryPrime p M' r) - 1)) ∧
    (∀ v ∈ M'.V, (fun r => J (M'.D (g * v * g⁻¹) r)) = ((conjugationFoxMatrixAtEveryPrime M' g).map J).mulVec fun r => J (M'.D v r)) ∧
    ∀ w, (fun r => J (th p (delAtEveryPrime p M' r) - 1)) ⬝ᵥ w = 0 → ThetaConnection (senMatrixOnTranslateAtEveryPrime p z π ψ) (((conjugationFoxMatrixAtEveryPrime M' g).map J).mulVec w) =
      ((conjugationFoxMatrixAtEveryPrime M' g).map J).mulVec
        (ThetaConnection (senMatrixOnTranslateAtEveryPrime p z π ψ) w + (PowerSeries.C (z.β (M.ab g)) * PowerSeries.X) • w) := by
  obtain ⟨z', ι, act, c, up, U, hD, hι, hc, hβ⟩ := exists_extended_forms_beta_eq_pullback_atEveryPrime hEx z k' π hV hπ
  obtain ⟨y, hy⟩ := (hPairStatement.2 X M').1 g hF' (mem_iff_conj_mem_of_isModPowerKernel_atEveryPrime hV hg)
  obtain ⟨t1, -, Φ, Φ', U', T', H, t3, t4, t5, t6, hB', hHo, t7, t8, t9⟩ :=
    hTRA X X M' M' y act c up U act c up U hD hD
  obtain rfl := eq_conjugationFoxMatrix_atEveryPrime M' hD y hy Φ t5
  have hq := conj_symmetry_preserves_proj_and_char_atEveryPrime π hV hπ ψ hinv y hg hy
  have hp : ∀ f ∈ polydiscFunctionSubring p M'.h, res p z.G.io (fun a => z.β (π a)) (addCharBasisValues p ψ) (twistedSubstitutionCp p 1 (latticeMapMatrix₂ p y.q) f) =
      res p z.G.io (fun a => z.β (π a)) (addCharBasisValues p ψ) f := fun f hf =>
    r_psh z.G.io _ hS hζ ψ ⟨k, hψ⟩ (fun _ => rfl) (onZ_th_eq_expSeries_atEveryPrime hFun z π) _
      (fun i => congrArg z.β (hq _).1) (fun i => (hq _).2) hf
  have hJp : ∀ f, J (psh p (latticeMapMatrix₂ p y.q) f) = J f := fun f => by
    rw [hJ, hJ, ← hp _ ((hS _).1 f), iA, ← semilinear_pushforward_map_iota 1]; rfl
  refine ⟨⟨Φ', t3, t4⟩, funext fun r => ?_, fun v hv => funext fun r => ?_, fun w hw => ?_⟩
  · rw [← hJp, ← t6 r, map_sum]
    simp only [Matrix.vecMul, dotProduct, map_mul, Matrix.map_apply, mul_comm]
  · rw [← hy.2 v hv, t5 v hv]
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, hJp, Matrix.map_apply]
  obtain ⟨W, a, hWo, ha, haι⟩ := twistingClass_eq_coboundary_atEveryPrime hEx z z' π hV hπ ι hι y hg hy
  obtain ⟨i0, h0⟩ := exists_map_th_del_sub_one_ne_zero_atEveryPrime hCL z k' π hV hπ J (fun a => z.G.io (ψ a)) (fun a => by
    rw [hJ]
    exact translateRes_th_eq_C_mul_exp z.G.io _ hS hζ ψ ⟨k, hψ⟩ (fun _ => rfl) (onZ_th_eq_expSeries_atEveryPrime hFun z π) a) t1
  have hδ0 : delAtEveryPrime p M' ≠ 0 := fun h => h0 (by rw [h, Pi.zero_apply, AbsoluteGrothendieck.TransportRankOne.Pair.th_zero_eq_one, sub_self, map_zero])
  obtain ⟨hHT, H0, H1, n1, c', -, hSen⟩ := id hD.2.2
  obtain ⟨-, H0', H1', n1', c'', -, hSen'⟩ := id hB'
  obtain ⟨t, u, hL⟩ := hSen.2.2.2.2.1
  have hT' : ∀ i j, T' i j ∈ polydiscFunctionSubring p M'.h := fun i j r hr => hSen'.2.2.1 r hr i j
  obtain ⟨a0, hA⟩ := hSec (AbsoluteGrothendieck.TransportRankOne.Pair.context_two_le_prime_atEveryPrime X) _ _ _ act c up U M'.T U' T' hD.2.2 hB' (H ⊓ W) (delAtEveryPrime p M')
    (fun σ => M'.ab (y.u σ)) a (by rw [Subgroup.coe_inf]; exact hHo.inter hWo)
    (fun σ hσ => t7 σ (Subgroup.mem_inf.1 hσ).1) (fun σ hσ => t8 σ (Subgroup.mem_inf.1 hσ).1)
    (fun σ hσ j => by rw [hc]; exact ha σ (Subgroup.mem_inf.1 hσ).2 j) t u hL
  have e1 : ∀ r, MvPowerSeries.map (GaussFieldAbelConverse.zc p) (th p (delAtEveryPrime p M' r)) - 1 = iA p (th p (delAtEveryPrime p M' r) - 1) := fun r => by
    rw [iA, map_sub, map_one]; rfl
  simp only [e1] at hA
  have h9 := t9 t u hL
  rw [hy.1] at h9
  have key := symmetry_matrix_shifts_eigenvalue hO hS z.G.io hζ hHT hL _ _ hβ (fun r => iA p (th p (delAtEveryPrime p M' r) - 1)) M'.T T'
    ((conjugationFoxMatrixAtEveryPrime M' g).map (iA p)) _ (fun r => (hS _).1 _) (fun i j r hr => hSen.2.2.1 r hr i j) hT'
    (fun i j => (hS _).1 _) (fun i j => (hS _).2.2.2.2.1 _ _ _ _ (hT' i j))
    (Matrix.ext fun i j => hp _ (hT' i j)) h9 a a0 (fun v hv => hA v hv hδ0) i0 (by rwa [hJ] at h0) w
    (by simpa only [hJ] using hw)
  rw [sum_extend_mul₂] at key
  simp only [haι] at key
  rw [show (conjugationFoxMatrixAtEveryPrime M' g).map J = ((conjugationFoxMatrixAtEveryPrime M' g).map (iA p)).map (res p z.G.io (fun a => z.β (π a)) (addCharBasisValues p ψ))
    from Matrix.ext fun i j => hJ _]
  exact key

end

end AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
