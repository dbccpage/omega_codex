import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.TranslateOperators
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.SenMatrixOnTranslate
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.ConjugationMatrix
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.ConjugationCoboundary

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.S0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.Tra AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂ AbsoluteGrothendieck.TransportRankOne.FormDescentKernel AbsoluteGrothendieck.TransportRankOne.Fl AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace AbsoluteGrothendieck.TransportRankOne.Pair AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem r1_one_atEveryPrime (hEx : MarkedGroupDataExist₂AtEveryPrime p) (hFun : FunAuxiliaryStatement p) (hO : RestrictionToSigmaRingHom p) (hCL : ClassesOfPointAtEveryPrime p) (hSec : ClosedSurfaceClasses.UnconditionalSenOperator.SenSectionChangeOnKoszulVectorsAtEveryPrime p)
    (hTRA : TransportedActionAtEveryPrime p) (hS : TorsionTranslationRingHom p) {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} (z : PtAtEveryPrime M) {k k' : ℕ}
    (π : M'.B →ₗ[ℤ_[p]] M.B) (ψ : AddChar M'.B ℂ_[p]) 
    (hF' : ∀ g ∈ M.V, ∃ q : M'.B ≃ₗ[ℤ_[p]] M'.B, ∀ w ∈ M'.V, M'.ab (g * w * g⁻¹) = q (M'.ab w)) (hV : M.IsModPowerKernel k' M'.V)
    (hψ : ∀ a, ψ a ^ p ^ k = 1) (hinv : ∀ g ∈ M.V, ∀ w ∈ M'.V, ψ (M'.ab (g * w * g⁻¹)) = ψ (M'.ab w))
    (hπ : ∀ w ∈ M'.V, M.ab w = π (M'.ab w)) (hζ : IsPrimePowerTorsionPoint p (addCharBasisValues p ψ)) (J : padicIntMvPowerSeries p M'.h →+* PowerSeries z.G.CC)
    (hJ : ∀ f, J f = res p z.G.io (fun a => z.β (π a)) (addCharBasisValues p ψ) (iA p f)) {g : X.F} (hg : g ∈ M.V) :
    (∃ Φ' : Matrix (Fin M'.R) (Fin M'.R) (padicIntMvPowerSeries p M'.h), r1_Phi_atEveryPrime M' g * Φ' = 1 ∧ Φ' * r1_Phi_atEveryPrime M' g = 1) ∧
    Matrix.vecMul (fun r => J (th p (delAtEveryPrime p M' r) - 1)) ((r1_Phi_atEveryPrime M' g).map J) = (fun r => J (th p (delAtEveryPrime p M' r) - 1)) ∧
    (∀ v ∈ M'.V, (fun r => J (M'.D (g * v * g⁻¹) r)) = ((r1_Phi_atEveryPrime M' g).map J).mulVec fun r => J (M'.D v r)) ∧
    ∀ w, (fun r => J (th p (delAtEveryPrime p M' r) - 1)) ⬝ᵥ w = 0 → ThetaConnection (r1_T_atEveryPrime p z π ψ) (((r1_Phi_atEveryPrime M' g).map J).mulVec w) =
      ((r1_Phi_atEveryPrime M' g).map J).mulVec
        (ThetaConnection (r1_T_atEveryPrime p z π ψ) w + (PowerSeries.C (z.β (M.ab g)) * PowerSeries.X) • w) := by
  obtain ⟨z', ι, act, c, up, U, hD, hι, hc, hβ⟩ := r1_data_atEveryPrime hEx z k' π hV hπ
  obtain ⟨q, hq0⟩ := hF' g hg
  obtain ⟨y, hy, hyu⟩ := r1_sym_atEveryPrime M' act hD.1 g (r1_conj_mem_atEveryPrime hV hg) q hq0
  obtain ⟨t1, -, Φ, Φ', U', T', H, t3, t4, t5, t6, hB', hHo, t7, t8, t9⟩ :=
    hTRA X X M' M' y act c up U act c up U hD hD
  obtain rfl := r1_Phi_eq_atEveryPrime M' hD y hy Φ t5
  have hq := r1_q_inv_atEveryPrime π hV hπ ψ hinv y hg hy
  have hp : ∀ f ∈ polydiscFunctionSubring p M'.h, res p z.G.io (fun a => z.β (π a)) (addCharBasisValues p ψ) (twistedSubstitutionCp p 1 (latticeMapMatrix₂ p y.q) f) =
      res p z.G.io (fun a => z.β (π a)) (addCharBasisValues p ψ) f := fun f hf =>
    r_psh z.G.io _ hS hζ ψ ⟨k, hψ⟩ (fun _ => rfl) (onZ_pullback_th_eq_exp_atEveryPrime hFun z π) _
      (fun i => congrArg z.β (hq _).1) (fun i => (hq _).2) hf
  have hJp : ∀ f, J (psh p (latticeMapMatrix₂ p y.q) f) = J f := fun f => by
    rw [hJ, hJ, ← hp _ ((hS _).1 f), iA, ← AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport.semilinear_pushforward_map_iota 1]; rfl
  refine ⟨⟨Φ', t3, t4⟩, funext fun r => ?_, fun v hv => funext fun r => ?_, fun w hw => ?_⟩
  · rw [← hJp, ← t6 r, map_sum]
    simp only [Matrix.vecMul, dotProduct, map_mul, Matrix.map_apply, mul_comm]
  · rw [← hy.2 v hv, t5 v hv]
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, hJp, Matrix.map_apply]
  obtain ⟨W, a, hWo, ha, haι⟩ := twisting_element_form_coboundary_atEveryPrime hEx z z' π hV hπ ι hι hg
  rw [← hyu] at ha
  obtain ⟨i0, h0⟩ := r1_del_ne_atEveryPrime hCL z k' π hV hπ J (fun a => z.G.io (ψ a)) (fun a => by
    rw [hJ]
    exact translateRes_th_eq_C_mul_exp z.G.io _ hS hζ ψ ⟨k, hψ⟩ (fun _ => rfl) (onZ_pullback_th_eq_exp_atEveryPrime hFun z π) a) t1
  have hδ0 : delAtEveryPrime p M' ≠ 0 := fun h => h0 (by rw [h, Pi.zero_apply, AbsoluteGrothendieck.TransportRankOne.Pair.th_zero_eq_one, sub_self, map_zero])
  obtain ⟨hHT, H0, H1, n1, c', -, hSen⟩ := id hD.2.2
  obtain ⟨-, H0', H1', n1', c'', -, hSen'⟩ := id hB'
  obtain ⟨t, u, hL⟩ := hSen.2.2.2.2.1
  have hT' : ∀ i j, T' i j ∈ polydiscFunctionSubring p M'.h := fun i j r hr => hSen'.2.2.1 r hr i j
  obtain ⟨a0, hA⟩ := hSec (two_le_prime_periodMapRank_atEveryPrime X) _ _ _ act c up U M'.T U' T' (isFreeSenModule_of_isFreeSenModuleWith hD.2.2) hB' (H ⊓ W) (delAtEveryPrime p M')
    (fun σ => M'.ab (y.u σ)) a (by rw [Subgroup.coe_inf]; exact hHo.inter hWo)
    (fun σ hσ => t7 σ (Subgroup.mem_inf.1 hσ).1) (fun σ hσ => t8 σ (Subgroup.mem_inf.1 hσ).1)
    (fun σ hσ j => by rw [hc]; exact ha σ (Subgroup.mem_inf.1 hσ).2 j) t u hL
  have e1 : ∀ r, MvPowerSeries.map (GaussFieldAbelConverse.zc p) (th p (delAtEveryPrime p M' r)) - 1 = iA p (th p (delAtEveryPrime p M' r) - 1) := fun r => by
    rw [iA, map_sub, map_one]; rfl
  simp only [e1] at hA
  have h9 := t9 t u hL
  rw [hy.1] at h9
  have key := symmetry_matrix_shifts_eigenvalue hO hS z.G.io hζ hHT hL _ _ hβ (fun r => iA p (th p (delAtEveryPrime p M' r) - 1)) M'.T T'
    ((r1_Phi_atEveryPrime M' g).map (iA p)) _ (fun r => (hS _).1 _) (fun i j r hr => hSen.2.2.1 r hr i j) hT'
    (fun i j => (hS _).1 _) (fun i j => (hS _).2.2.2.2.1 _ _ _ _ (hT' i j))
    (Matrix.ext fun i j => hp _ (hT' i j)) h9 a a0 (fun v hv => hA v hv hδ0) i0 (by rwa [hJ] at h0) w
    (by simpa only [hJ] using hw)
  rw [sum_extend_mul₂] at key
  simp only [haι] at key
  rw [show (r1_Phi_atEveryPrime M' g).map J = ((r1_Phi_atEveryPrime M' g).map (iA p)).map (res p z.G.io (fun a => z.β (π a)) (addCharBasisValues p ψ))
    from Matrix.ext fun i j => hJ _]
  exact key

theorem r1_Cg_atEveryPrime (hEx : MarkedGroupDataExist₂AtEveryPrime p) (hFun : FunAuxiliaryStatement p) (hO : RestrictionToSigmaRingHom p) (hCL : ClassesOfPointAtEveryPrime p) (hSec : ClosedSurfaceClasses.UnconditionalSenOperator.SenSectionChangeOnKoszulVectorsAtEveryPrime p)
    (hTRA : TransportedActionAtEveryPrime p) (hS : TorsionTranslationRingHom p) : r1_Cg_St_atEveryPrime p := by
  classical
  intro X M z k cm k' M' ψ v π hcov
  obtain ⟨hF', hV, hψ, -, hinv, -, -, hπ⟩ := hcov
  have hζ : IsPrimePowerTorsionPoint p (addCharBasisValues p ψ) := ⟨k, fun i => hψ _⟩
  obtain ⟨J, hJ⟩ : ∃ J : padicIntMvPowerSeries p M'.h →+* PowerSeries z.G.CC,
      ∀ f, J f = res p z.G.io (fun a => z.β (π a)) (addCharBasisValues p ψ) (iA p f) :=
    ⟨translateRestrictionHom hS z.G.io (fun a => z.β (π a)) (addCharBasisValues p ψ) hζ, fun _ => rfl⟩
  have hH : ∀ f, Hol (fun a => z.β (π a)) (J f) := fun f => by
    rw [hJ]; exact r1_hol_atEveryPrime hFun hS z π hζ f
  have hδ : r1_δ_atEveryPrime p z π ψ = fun r => J (th p (delAtEveryPrime p M' r) - 1) := funext fun r => by
    rw [map_sub, map_one, hJ]; rfl
  have h1 := fun g (hg : g ∈ M.V) => r1_one_atEveryPrime hEx hFun hO hCL hSec hTRA hS z π ψ hF' hV hψ hinv hπ hζ J hJ hg
  have h2 : ∀ g, ∃ Φ' : Matrix (Fin M'.R) (Fin M'.R) (padicIntMvPowerSeries p M'.h), g ∈ M.V →
      r1_Phi_atEveryPrime M' g * Φ' = 1 ∧ Φ' * r1_Phi_atEveryPrime M' g = 1 := fun g => by
    by_cases hg : g ∈ M.V
    · exact (h1 g hg).1.imp fun _ h _ => h
    · exact ⟨0, fun h => absurd h hg⟩
  choose Φ' hΦ' using h2
  obtain ⟨-, -, act, c, up, U, -, hD⟩ : ∃ (_ : PtAtEveryPrime M') (_ : Fin (M.d + 1) ↪ Fin (M'.d + 1)) (act : _) (c : _)
      (up : _) (U : _), True ∧ DataAtEveryPrime p M' act c up U := by
    obtain ⟨z', ι, act, c, up, U, hD, -⟩ := r1_data_atEveryPrime hEx z k' π hV hπ
    exact ⟨z', ι, act, c, up, U, trivial, hD⟩
  rw [hδ]
  refine ⟨fun g => (r1_Phi_atEveryPrime M' g).map J, fun g => (Φ' g).map J, fun g hg => ⟨?_, ?_, (h1 g hg).2.1,
    fun r r' => ⟨hH _, hH _, fun n => ?_⟩, (h1 g hg).2.2.2⟩, fun g hg y hy => ?_, fun g hg g' hg' => ⟨0, ?_⟩,
    fun g hg => ⟨fun r => J (M'.D g r), ?_⟩⟩
  · rw [← Matrix.map_mul, (hΦ' g hg).1, Matrix.map_one _ (map_zero J) (map_one J)]
  · rw [← Matrix.map_mul, (hΦ' g hg).2, Matrix.map_one _ (map_zero J) (map_one J)]
  · show PowerSeries.coeff n (J (r1_Phi_atEveryPrime M' g r r')) ∈ _
    rw [hJ]
    exact coeff_onS_pullback_mem_FF₃_atEveryPrime z π _ n
  · have hw : ∀ y, r1_w_atEveryPrime p z π ψ y = fun r => J (M'.D y r) := fun y => funext fun r => (hJ _).symm
    have hm : ∀ g, r1_w_atEveryPrime p z π ψ (g * y * g⁻¹) ∈ M'.TranslateCuspSpan z.G (fun a => z.β (π a)) (addCharBasisValues p ψ) := fun g =>
      Submodule.subset_span ⟨_, (AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections.rad_normal₂ X.x).conj_mem y hy g, rfl⟩
    have h3 := (h1 g hg).2.2.1 _ ((r1_conj_mem_atEveryPrime hV (inv_mem hg) y).1 (M'.cap.1 hy))
    rw [show g * (g⁻¹ * y * g⁻¹⁻¹) * g⁻¹ = y by group] at h3
    refine ⟨?_, ?_⟩
    · rw [hw, ← (h1 g hg).2.2.1 y (M'.cap.1 hy), ← hw]
      exact hm g
    · rw [hw, h3, Matrix.mulVec_mulVec, ← Matrix.map_mul, (hΦ' g hg).2, Matrix.map_one _ (map_zero J) (map_one J),
        Matrix.one_mulVec, ← hw]
      exact hm g⁻¹
  · rw [vecMulVec_zero_left, sub_zero]
    refine Matrix.ext fun i r => ?_
    have h3 := congrFun ((h1 g hg).2.2.1 _ ((r1_conj_mem_atEveryPrime hV hg' _).1 (M'.b r).2)) i
    rw [show g * (g' * (M'.b r : X.F) * g'⁻¹) * g⁻¹ = g * g' * (M'.b r : X.F) * (g * g')⁻¹ by group] at h3
    exact h3
  · have h4 : J (th p (M'.ab g)) = PowerSeries.C (z.G.io (ψ (M'.ab g))) * es (z.β (M.ab g)) := by
      rw [hJ, hπ g hg]
      exact translateRes_th_eq_C_mul_exp z.G.io _ hS hζ ψ ⟨k, hψ⟩ (fun _ => rfl) (onZ_pullback_th_eq_exp_atEveryPrime hFun z π) _
    refine Matrix.ext fun i r => ?_
    show J (r1_Phi_atEveryPrime M' g i r) = _
    rw [← h4, r1_Phi_in_atEveryPrime M' hD hg, Matrix.sub_apply, map_sub J]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, map_mul, apply_ite J, map_zero]

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
