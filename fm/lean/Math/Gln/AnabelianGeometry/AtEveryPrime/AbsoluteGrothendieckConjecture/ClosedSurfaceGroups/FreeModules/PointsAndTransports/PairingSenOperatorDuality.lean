import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.PairingSenOperatorDuality
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.CyclePairingEquivariance
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.MarkedGroupStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.Notation

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Du
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.O
  AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Sn MvPowerSeries Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_basisBoundaryValue_ne_zero_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) {act : OpenInertiaAction p M.h} (hP : Pair p X.ρ M.V act M.ab) :
    ∃ r, basisBoundaryValueAtEveryPrime M r ≠ 0 := by
  by_contra hc
  push Not at hc
  let i : Fin M.h := ⟨0, by unfold ModAtEveryPrime.h; omega⟩
  obtain ⟨v, hv, hvi⟩ := hP.2.2.2.1 (Pi.single i 1)
  have := sum_foxDerivative_mul_basisBoundaryValue_atEveryPrime M ⟨v, hv⟩
  simp only [hc, mul_zero, Finset.sum_const_zero, hvi] at this
  rw [(BinomialCharacter.binomialCharacterProperties_holds p M.h).2.2.1 i, add_sub_cancel_left] at this
  have h2 := congrArg (coeff (Finsupp.single i 1)) this
  simp [coeff_X] at h2

set_option maxHeartbeats 800000 in
theorem dualityThetaCompatibility_of_jets_atEveryPrime (hF : ProPSurfaceGroupDuality.FormStatement) (hB : ProPSurfaceGroupDuality.BaseStatement) (hL : ProPSurfaceGroupDuality.LinkStatement p) (hNat : ProPSurfaceGroupDuality.NaturalityStatement p)
    (hC : ProPSurfaceGroupDuality.CoefficientProperties p) (hJ : ThetaEigenvalueOnJetsAtEveryPrime p) (hFJ : EulerEigenvalueOnFunctionJetsAtEveryPrime p) (hDH : EquivariantMapCommutesThetaAtEveryPrime p) : DualityThetaCompatibilityAtEveryPrime p := by
  intro X M act c up U hP hD hBa t u0 hLog g n α β y s u hM hCu hs hu v v' h h' k k' hh hh' hv hv' hk hk'
  have hp : 2 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    have h3 : 2 ≤ p := X.hyp.1.1
    omega
  obtain ⟨ψ, hψ, hrel, -, hco, N0, e, Φ, hN0, hΦ⟩ := exists_foxMatrix_generators_splitting_atEveryPrime hL hF hC M α β y hM
  set s' : ProPSurfaceGroupDuality.Gen g n → M.V := Sum.elim α (Sum.elim β y) with hs'
  have hst : ∀ j, s j = (s' j : X.F) := by
    intro j; rw [hs]; rcases j with i | i | i <;> rfl
  let N : Matrix (Fin M.R) (ProPSurfaceGroupDuality.Gen g n) (padicIntMvPowerSeries p M.h) := Matrix.of N0
  have hN : N * generatorFoxMatrixAtEveryPrime M s' = 1 := by
    ext1 r' r
    rw [Matrix.one_apply, ← hN0]
    rfl
  obtain ⟨H, hHo, hHG, hH⟩ := cycle_pairing_equivariant_atEveryPrime hNat hC M hP hD α β y hM hCu s' hs' ψ hψ hco N hN
  set z : padicIntMvPowerSeries p M.h →+* padicComplexPowerSeries p M.h := MvPowerSeries.map (GaussFieldAbelConverse.zc p) with hz
  have hzu : ∀ j, z ((ψ ∘ s') j) = u j := fun j => by rw [hu, hst, Function.comp_apply, hψ]
  obtain ⟨hρ, -, hBf⟩ := hB.1 _ _ z g n (ψ ∘ s') u hrel hzu
  have hzι : ∀ f, inversionRingHom (z f) = z (integralInversionRingHom f) := fun f => by rw [inversionHom_apply_eq_invA, inversion_map_zc]
  have hrelu : ProPSurfaceGroupDuality.surfaceRelator₄ u = 1 := by
    have e1 : u = (Units.map z.toMonoidHom) ∘ (ψ ∘ s') := funext fun j => Units.ext (hzu j).symm
    rw [e1, map_relG, hrel, map_one]
  have hιu : ∀ j, inversionRingHom (u j : padicComplexPowerSeries p M.h) = ((u j)⁻¹ : (padicComplexPowerSeries p M.h)ˣ) := fun j => by
    refine Units.eq_inv_of_mul_eq_one_left ?_
    rw [← hzu, hzι, ← map_mul, Function.comp_apply, inversion_groupLike_eq_inv_atEveryPrime M ψ hψ, Units.mul_inv, map_one]
  have hNz : N.map z * (generatorFoxMatrixAtEveryPrime M s').map z = 1 := by
    rw [← Matrix.map_mul, hN, Matrix.map_one _ (map_zero z) (map_one z)]
  have hvm : ∀ x : ProPSurfaceGroupDuality.Gen g n → padicComplexPowerSeries p M.h, ∀ r, (x ᵥ* (generatorFoxMatrixAtEveryPrime M s').map z) r = ∑ j, x j * z (M.D (s j) r) :=
    fun x r => by simp only [hst, vecMul, dotProduct, Matrix.map_apply, generatorFoxMatrixAtEveryPrime, of_apply]
  have hker : ∀ x : ProPSurfaceGroupDuality.Gen g n → padicComplexPowerSeries p M.h, x ᵥ* (generatorFoxMatrixAtEveryPrime M s').map z = 0 →
      ∃ f : padicComplexPowerSeries p M.h, x = f • ProPSurfaceGroupDuality.rho u := fun x hx => by
    obtain ⟨f, hf⟩ := (baseChange_surjective_and_ker_eq_line z _ _ N0 e Φ hN0 hΦ).2 x fun r => congrFun hx r
    exact ⟨f, funext fun j => by rw [hf j, hρ]; rfl⟩
  have hbd : ProPSurfaceGroupDuality.bd u = (generatorFoxMatrixAtEveryPrime M s').map z *ᵥ (z ∘ basisBoundaryValueAtEveryPrime M) := by
    rw [← ringHom_comp_mulVec, ← boundary_eq_generatorFoxMatrix_mulVec_atEveryPrime M s' ψ hψ]
    funext j
    simp only [ProPSurfaceGroupDuality.bd, Function.comp_apply, map_sub, map_one, ← hzu]
  have hBm : moduleFormMatrix inversionRingHom u (N.map z) = (moduleFormMatrix integralInversionRingHom (ψ ∘ s') N).map z := by
    rw [moduleFormMatrix, moduleFormMatrix, Matrix.map_mul, Matrix.map_mul, hBf, transpose_map]
    congr 2
    ext1 r j
    exact hzι _
  have ev : h ᵥ* (generatorFoxMatrixAtEveryPrime M s').map z = v := funext fun r => by rw [hvm, hv]
  have ev' : h' ᵥ* (generatorFoxMatrixAtEveryPrime M s').map z = v' := funext fun r => by rw [hvm, hv']
  have ek : k ᵥ* (generatorFoxMatrixAtEveryPrime M s').map z = senDerivation₂ p M.d M.e c t ∘ v + M.T *ᵥ v := funext fun r => by
    rw [hvm, ← hk]; rfl
  have ek' : k' ᵥ* (generatorFoxMatrixAtEveryPrime M s').map z = senDerivation₂ p M.d M.e c t ∘ v' + M.T *ᵥ v' := funext fun r => by
    rw [hvm, ← hk']; rfl
  have cv : (z ∘ basisBoundaryValueAtEveryPrime M) ⬝ᵥ v = 0 := by
    rw [← ev, dotProduct_comm, ← dotProduct_mulVec, ← hbd, dotProduct_comm, hh]
  have cv' : (z ∘ basisBoundaryValueAtEveryPrime M) ⬝ᵥ v' = 0 := by
    rw [← ev', dotProduct_comm, ← dotProduct_mulVec, ← hbd, dotProduct_comm, hh']
  have hEφ : senDerivation₂ p M.d M.e c t ∘ (z ∘ basisBoundaryValueAtEveryPrime M) = (z ∘ basisBoundaryValueAtEveryPrime M) ᵥ* M.T := funext fun r =>
    (hDH hp M.d M.e M.R act c up U M.T hBa act.G (basisBoundaryValueAtEveryPrime M) act.G_open (fun σ hσ r => foxDerivative_boundary_equivariant_atEveryPrime M hP hD σ hσ r)
      t u0 hLog r).trans (Finset.sum_congr rfl fun l _ => mul_comm _ _)
  have cΘ : ∀ x, (z ∘ basisBoundaryValueAtEveryPrime M) ⬝ᵥ x = 0 → (z ∘ basisBoundaryValueAtEveryPrime M) ⬝ᵥ (senDerivation₂ p M.d M.e c t ∘ x + M.T *ᵥ x) = 0 := fun x hx => by
    have e1 := derivation_dotProduct _ (eulerOperator_add₃ c t) (eulerOperator_mul₃ c t) (z ∘ basisBoundaryValueAtEveryPrime M) x
    rw [hx, hEφ, ← dotProduct_mulVec] at e1
    rw [dotProduct_add, add_comm, ← e1]
    exact map_zero (derivationAddHom₂ _ (eulerOperator_add₃ c t))
  obtain ⟨r0, hr0⟩ := exists_basisBoundaryValue_ne_zero_atEveryPrime M hP
  have key := horizontal_of_equivariant_form_atEveryPrime hJ hFJ hp hBa hLog H hHo (z ∘ basisBoundaryValueAtEveryPrime M) ((moduleFormMatrix integralInversionRingHom (ψ ∘ s') N).map z)
    (fun σ hσ => funext fun r => by
      rw [← ringHom_comp_vecMul, Function.comp_apply, Function.comp_apply, Function.comp_apply, powerSeriesAction_map_zc,
        ← foxDerivative_boundary_equivariant_atEveryPrime M hP hD σ (hHG hσ) r]
      refine congrArg z ?_
      show ∑ l : Fin M.R, basisBoundaryValueAtEveryPrime M l * U σ l r = _
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _)
    (fun σ hσ a b a' b' => by
      have hθ : ∀ f, galoisSubstRingHom (openActionMatrix act) σ f = openActionSubst p act σ f :=
        fun f => (congrFun (openActionSubst_eq_galoisSubstRingHom act σ) f).symm
      have homv : ∀ x, U σ *ᵥ (galoisSubstRingHom (openActionMatrix act) σ ∘ x) = auxiliaryActionDatum p act U σ x := fun x => by
        unfold auxiliaryActionDatum
        congr 1
        exact funext fun r => hθ _
      have := koszul_form_equivariant_baseChange z (galoisSubstRingHom (openActionMatrix act) σ) integralInversionRingHom (powerSeriesActionRingHom act σ) inversionRingHom
        (fun f => by rw [hθ]; exact powerSeriesAction_map_zc act σ f) hzι (action_comm_inversion act σ) (basisBoundaryValueAtEveryPrime M)
        (moduleFormMatrix integralInversionRingHom (ψ ∘ s') N) (U σ) (C (inertiaCyclotomicCharVal p σ))
        (fun x x' hx hx' => by rw [homv, homv, hθ, hH σ hσ x x' hx hx', smul_eq_C_mul]) a b a' b'
      rw [actV_eq_map_mulVec, actV_eq_map_mulVec, this, hz, MvPowerSeries.map_C]
      rfl)
    r0 (fun h0 => hr0 (mvPowerSeries_map_coefficients_injective (h0.trans (map_zero z).symm))) v v' cv cv'
  have hιE : ∀ a, senDerivation₂ p M.d M.e c t (inversionRingHom a) = inversionRingHom (senDerivation₂ p M.d M.e c t a) := fun a => by
    rw [inversionHom_apply_eq_invA, inversionHom_apply_eq_invA, eulerOperator_comm_invA hBa.1 hLog]
  rw [← derivation_defect_eq_dotProduct_mulVec _ (eulerOperator_add₃ c t) (eulerOperator_mul₃ c t) inversionRingHom hιE, ← hBm] at key
  have ch := bf_eq_dotProduct_moduleFormMatrix hF hB inversionRingHom u hrelu hιu _ _ hNz hker _ hbd
  have hi : ∀ x : ProPSurfaceGroupDuality.Gen g n → padicComplexPowerSeries p M.h, groupInversionSubst p ∘ x = inversionRingHom ∘ x :=
    fun x => funext fun j => (inversionHom_apply_eq_invA _).symm
  rw [hi, hi, ch h h' (by rw [ev, cv]) (by rw [ev', cv']), ch k h' (by rw [ek, cΘ v cv]) (by rw [ev', cv']),
    ch h k' (by rw [ev, cv]) (by rw [ek', cΘ v' cv']), ev, ev', ek, ek']
  linear_combination key

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Du

end
