import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.DualityForm.HorizontalForm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.DualityForm.FormEquivariance

namespace AbsoluteGrothendieck.W71.Du
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.O
  AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.W71.Sn MvPowerSeries Matrix
noncomputable section

theorem bf_eq_dotProduct_moduleFormMatrix (hF : ProPSurfaceGroupDuality.FormStatement) (hB : ProPSurfaceGroupDuality.BaseStatement) {S : Type} [CommRing S] {g n R : ℕ} (ι : S →+* S)
    (u : ProPSurfaceGroupDuality.Gen g n → Sˣ) (hrel : ProPSurfaceGroupDuality.surfaceRelator₄ u = 1) (hιu : ∀ j, ι (u j) = ((u j)⁻¹ : Sˣ))
    (A : Matrix (ProPSurfaceGroupDuality.Gen g n) (Fin R) S) (N : Matrix (Fin R) (ProPSurfaceGroupDuality.Gen g n) S) (hN : N * A = 1)
    (hker : ∀ h : ProPSurfaceGroupDuality.Gen g n → S, h ᵥ* A = 0 → ∃ f : S, h = f • ProPSurfaceGroupDuality.rho u) (φ : Fin R → S)
    (hbd : ProPSurfaceGroupDuality.bd u = A *ᵥ φ) (h h' : ProPSurfaceGroupDuality.Gen g n → S) (hh : φ ⬝ᵥ (h ᵥ* A) = 0) (hh' : φ ⬝ᵥ (h' ᵥ* A) = 0) :
    ProPSurfaceGroupDuality.bf u h (ι ∘ h') = (ι ∘ (h' ᵥ* A)) ⬝ᵥ (moduleFormMatrix ι u N *ᵥ (h ᵥ* A)) := by
  obtain ⟨-, -, -, -, -, hρ1, hρ2, -⟩ := hF S g n u hrel
  have hρι : ProPSurfaceGroupDuality.rho u⁻¹ = ι ∘ ProPSurfaceGroupDuality.rho u := (hB.1 S S ι g n u u⁻¹ hrel hιu).1
  have hd : ∀ x : ProPSurfaceGroupDuality.Gen g n → S, ProPSurfaceGroupDuality.bd u ⬝ᵥ x = φ ⬝ᵥ (x ᵥ* A) := fun x => by
    rw [hbd, dotProduct_comm, dotProduct_mulVec, dotProduct_comm]
  have hdec : ∀ x : ProPSurfaceGroupDuality.Gen g n → S, ∃ f : S, x = (x ᵥ* A) ᵥ* N + f • ProPSurfaceGroupDuality.rho u := fun x => by
    obtain ⟨f, hf⟩ := hker (x - (x ᵥ* A) ᵥ* N) (by
      rw [sub_vecMul, vecMul_vecMul (x ᵥ* A), hN, vecMul_one, sub_self])
    exact ⟨f, by rw [← hf]; abel⟩
  obtain ⟨f, hf⟩ := hdec h
  obtain ⟨f', hf'⟩ := hdec h'
  have h1 : ProPSurfaceGroupDuality.bf u (ProPSurfaceGroupDuality.rho u) (ι ∘ h') = 0 := by
    have : ProPSurfaceGroupDuality.bd u⁻¹ = ι ∘ ProPSurfaceGroupDuality.bd u := by
      funext j
      simp [ProPSurfaceGroupDuality.bd, hιu]
    rw [hρ1, this, ← ringHom_map_dotProduct_comp, hd, hh', map_zero]
  have h2 : ProPSurfaceGroupDuality.bf u ((h ᵥ* A) ᵥ* N) (ProPSurfaceGroupDuality.rho u⁻¹) = 0 := by
    rw [hρ2, hd, vecMul_vecMul (h ᵥ* A), hN, vecMul_one, hh, neg_zero]
  have h3 : ι ∘ h' = ι ∘ ((h' ᵥ* A) ᵥ* N) + ι f' • ProPSurfaceGroupDuality.rho u⁻¹ := by
    funext j
    rw [hρι, Function.comp_apply, congrFun hf' j]
    simp
  have h4 : ProPSurfaceGroupDuality.bf u h (ι ∘ h') = ProPSurfaceGroupDuality.bf u ((h ᵥ* A) ᵥ* N) (ι ∘ h') + f * ProPSurfaceGroupDuality.bf u (ProPSurfaceGroupDuality.rho u) (ι ∘ h') := by
    conv_lhs => rw [hf]
    simp only [ProPSurfaceGroupDuality.bf, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_formMatrix_mulVec_eq_bf, h4, h1, mul_zero, add_zero]
  conv_lhs => rw [h3]
  simp only [ProPSurfaceGroupDuality.bf] at h2 ⊢
  rw [add_dotProduct, smul_dotProduct, h2, smul_zero, add_zero]

variable {p : ℕ} [Fact p.Prime]

theorem exists_basisBoundary_ne_zero {X : Ctx p} (M : Mod X) {act : OpenInertiaAction p M.h} (hP : Pair p X.ρ M.V act M.ab) :
    ∃ r, basisBoundary M r ≠ 0 := by
  by_contra hc
  push Not at hc
  let i : Fin M.h := ⟨0, by unfold Mod.h; omega⟩
  obtain ⟨v, hv, hvi⟩ := hP.2.2.2.1 (Pi.single i 1)
  have := fox_fundamental_formula₂ M ⟨v, hv⟩
  simp only [hc, mul_zero, Finset.sum_const_zero, hvi] at this
  rw [(BinomialCharacter.binomialCharacterProperties_holds p M.h).2.2.1 i, add_sub_cancel_left] at this
  have h2 := congrArg (coeff (Finsupp.single i 1)) this
  simp [coeff_X] at h2

set_option maxHeartbeats 800000 in
theorem dualityThetaCompatibility_of_jets₂ (hF : ProPSurfaceGroupDuality.FormStatement) (hB : ProPSurfaceGroupDuality.BaseStatement) (hL : ProPSurfaceGroupDuality.LinkStatement p) (hNat : ProPSurfaceGroupDuality.NaturalityStatement p)
    (hC : ProPSurfaceGroupDuality.CoefficientProperties p) (hJ : ThetaEigenvalueOnJets p) (hFJ : EulerEigenvalueOnFunctionJets p) (hDH : EquivariantMapCommutesTheta p) : DualityThetaCompatibility p := by
  intro X M act c up U hP hD hBa t u0 hLog g n α β y s u hM hCu hs hu v v' h h' k k' hh hh' hv hv' hk hk'
  have hp : 3 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    have h3 : p ≠ 2 := X.hyp.1.1
    omega
  obtain ⟨ψ, hψ, hrel, -, hco, N0, e, Φ, hN0, hΦ⟩ := exists_foxMatrix_section hL hF hC M α β y hM
  set s' : ProPSurfaceGroupDuality.Gen g n → M.V := Sum.elim α (Sum.elim β y) with hs'
  have hst : ∀ j, s j = (s' j : X.F) := by
    intro j; rw [hs]; rcases j with i | i | i <;> rfl
  let N : Matrix (Fin M.R) (ProPSurfaceGroupDuality.Gen g n) (padicIntMvPowerSeries p M.h) := Matrix.of N0
  have hN : N * generatorFoxMatrix₂ M s' = 1 := by
    ext1 r' r
    rw [Matrix.one_apply, ← hN0]
    rfl
  obtain ⟨H, hHo, hHG, hH⟩ := bf_equivariant_on_cycles hNat hC M hP hD α β y hM hCu s' hs' ψ hψ hco N hN
  set z : padicIntMvPowerSeries p M.h →+* padicComplexPowerSeries p M.h := MvPowerSeries.map (GaussFieldAbelConverse.zc p) with hz
  have hzu : ∀ j, z ((ψ ∘ s') j) = u j := fun j => by rw [hu, hst, Function.comp_apply, hψ]
  obtain ⟨hρ, -, hBf⟩ := hB.1 _ _ z g n (ψ ∘ s') u hrel hzu
  have hzι : ∀ f, inversionRingHom (z f) = z (integralInversionRingHom f) := fun f => by rw [inversionHom_apply_eq_invA, inversion_map_zc]
  have hrelu : ProPSurfaceGroupDuality.surfaceRelator₄ u = 1 := by
    have e1 : u = (Units.map z.toMonoidHom) ∘ (ψ ∘ s') := funext fun j => Units.ext (hzu j).symm
    rw [e1, map_relG, hrel, map_one]
  have hιu : ∀ j, inversionRingHom (u j : padicComplexPowerSeries p M.h) = ((u j)⁻¹ : (padicComplexPowerSeries p M.h)ˣ) := fun j => by
    refine Units.eq_inv_of_mul_eq_one_left ?_
    rw [← hzu, hzι, ← map_mul, Function.comp_apply, integralInversionRingHom_unit_eq_inv M ψ hψ, Units.mul_inv, map_one]
  have hNz : N.map z * (generatorFoxMatrix₂ M s').map z = 1 := by
    rw [← Matrix.map_mul, hN, Matrix.map_one _ (map_zero z) (map_one z)]
  have hvm : ∀ x : ProPSurfaceGroupDuality.Gen g n → padicComplexPowerSeries p M.h, ∀ r, (x ᵥ* (generatorFoxMatrix₂ M s').map z) r = ∑ j, x j * z (M.D (s j) r) :=
    fun x r => by simp only [hst, vecMul, dotProduct, Matrix.map_apply, generatorFoxMatrix₂, of_apply]
  have hker : ∀ x : ProPSurfaceGroupDuality.Gen g n → padicComplexPowerSeries p M.h, x ᵥ* (generatorFoxMatrix₂ M s').map z = 0 →
      ∃ f : padicComplexPowerSeries p M.h, x = f • ProPSurfaceGroupDuality.rho u := fun x hx => by
    obtain ⟨f, hf⟩ := (baseChange_surjective_and_ker_eq_line z _ _ N0 e Φ hN0 hΦ).2 x fun r => congrFun hx r
    exact ⟨f, funext fun j => by rw [hf j, hρ]; rfl⟩
  have hbd : ProPSurfaceGroupDuality.bd u = (generatorFoxMatrix₂ M s').map z *ᵥ (z ∘ basisBoundary M) := by
    rw [← ringHom_comp_mulVec, ← bd_eq_generatorFoxMatrix_mulVec M s' ψ hψ]
    funext j
    simp only [ProPSurfaceGroupDuality.bd, Function.comp_apply, map_sub, map_one, ← hzu]
  have hBm : moduleFormMatrix inversionRingHom u (N.map z) = (moduleFormMatrix integralInversionRingHom (ψ ∘ s') N).map z := by
    rw [moduleFormMatrix, moduleFormMatrix, Matrix.map_mul, Matrix.map_mul, hBf, transpose_map]
    congr 2
    ext1 r j
    exact hzι _
  have ev : h ᵥ* (generatorFoxMatrix₂ M s').map z = v := funext fun r => by rw [hvm, hv]
  have ev' : h' ᵥ* (generatorFoxMatrix₂ M s').map z = v' := funext fun r => by rw [hvm, hv']
  have ek : k ᵥ* (generatorFoxMatrix₂ M s').map z = senDerivation₂ p M.d M.e c t ∘ v + M.T *ᵥ v := funext fun r => by
    rw [hvm, ← hk]; rfl
  have ek' : k' ᵥ* (generatorFoxMatrix₂ M s').map z = senDerivation₂ p M.d M.e c t ∘ v' + M.T *ᵥ v' := funext fun r => by
    rw [hvm, ← hk']; rfl
  have cv : (z ∘ basisBoundary M) ⬝ᵥ v = 0 := by
    rw [← ev, dotProduct_comm, ← dotProduct_mulVec, ← hbd, dotProduct_comm, hh]
  have cv' : (z ∘ basisBoundary M) ⬝ᵥ v' = 0 := by
    rw [← ev', dotProduct_comm, ← dotProduct_mulVec, ← hbd, dotProduct_comm, hh']
  have hEφ : senDerivation₂ p M.d M.e c t ∘ (z ∘ basisBoundary M) = (z ∘ basisBoundary M) ᵥ* M.T := funext fun r =>
    (hDH hp M.d M.e M.R act c up U M.T hBa act.G (basisBoundary M) act.G_open (fun σ hσ r => basisBoundary_equivariant M hP hD σ hσ r)
      t u0 hLog r).trans (Finset.sum_congr rfl fun l _ => mul_comm _ _)
  have cΘ : ∀ x, (z ∘ basisBoundary M) ⬝ᵥ x = 0 → (z ∘ basisBoundary M) ⬝ᵥ (senDerivation₂ p M.d M.e c t ∘ x + M.T *ᵥ x) = 0 := fun x hx => by
    have e1 := derivation_dotProduct _ (eulerOperator_add₃ c t) (eulerOperator_mul₃ c t) (z ∘ basisBoundary M) x
    rw [hx, hEφ, ← dotProduct_mulVec] at e1
    rw [dotProduct_add, add_comm, ← e1]
    exact map_zero (derivationAddHom₂ _ (eulerOperator_add₃ c t))
  obtain ⟨r0, hr0⟩ := exists_basisBoundary_ne_zero M hP
  have key := horizontal_of_equivariant_form hJ hFJ hp hBa hLog H hHo (z ∘ basisBoundary M) ((moduleFormMatrix integralInversionRingHom (ψ ∘ s') N).map z)
    (fun σ hσ => funext fun r => by
      rw [← ringHom_comp_vecMul, Function.comp_apply, Function.comp_apply, Function.comp_apply, powerSeriesAction_map_zc,
        ← basisBoundary_equivariant M hP hD σ (hHG hσ) r]
      refine congrArg z ?_
      show ∑ l : Fin M.R, basisBoundary M l * U σ l r = _
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _)
    (fun σ hσ a b a' b' => by
      have hθ : ∀ f, galoisSubstRingHom (openActionMatrix act) σ f = openActionSubst p act σ f :=
        fun f => (congrFun (openActionSubst_eq_galoisSubstRingHom act σ) f).symm
      have homv : ∀ x, U σ *ᵥ (galoisSubstRingHom (openActionMatrix act) σ ∘ x) = auxiliaryActionDatum p act U σ x := fun x => by
        unfold auxiliaryActionDatum
        congr 1
        exact funext fun r => hθ _
      have := koszul_form_equivariant_baseChange z (galoisSubstRingHom (openActionMatrix act) σ) integralInversionRingHom (powerSeriesActionRingHom act σ) inversionRingHom
        (fun f => by rw [hθ]; exact powerSeriesAction_map_zc act σ f) hzι (action_comm_inversion act σ) (basisBoundary M)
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
end AbsoluteGrothendieck.W71.Du
