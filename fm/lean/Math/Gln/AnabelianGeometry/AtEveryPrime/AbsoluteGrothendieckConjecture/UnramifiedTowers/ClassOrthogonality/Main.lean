import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.ClassOrthogonality.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.UnramifiedTowers.FreeQuotientStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.Duality

namespace AbsoluteGrothendieck.UnramifiedTowerOpen.ClassOrthogonality
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W71 AbsoluteGrothendieck.W71.EigensectionDuality₂ AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Matrix

noncomputable section

theorem classOrthogonality_holds_atEveryPrime (p : ℕ) [Fact p.Prime] : AbsoluteGrothendieck.UnramifiedTowerOpen.Orth_Cut_atEveryPrime p := by
  intro X M z g n α β y u hM hCu hu
  have hL := ProPSurfaceGroupDuality.cuspGroupConditionsImply_holds p
  have hF := ProPSurfaceGroupDuality.openSubgroupFormulation_holds₃
  have hB := ProPSurfaceGroupDuality.leafBaseOverGaussField_holds
  have hC := ProPSurfaceGroupDuality.coefficientProperties_holds p
  have hFun := discFunctionProperties_holds₃ p
  obtain ⟨s, hs'⟩ : ∃ s, s = gensAtEveryPrime α β y := ⟨_, rfl⟩
  have hs : s = Sum.elim (fun i => (α i : X.F)) (Sum.elim (fun i => (β i : X.F)) fun c => (y c : X.F)) := hs'
  rw [← hs'] at hu ⊢
  have hrel := Du.relG_expSeriesUnit_eq_one_atEveryPrime z α β y s u hM hs hu
  obtain ⟨hl1, hl2⟩ := Du.exists_lift_and_lift_zero_eq_smul_rho_atEveryPrime hL hF hC hB hFun z α β y s u hM hs hu
  refine ⟨hrel, hl1, hl2, ?_⟩
  obtain ⟨⟨xs, ws, i0, hE, -, h0, h1⟩, -, hβ, -⟩ := classesOfPoint_holds₂_atEveryPrime p X M z
  obtain ⟨hops, -, -, -, -, -, hL3, -⟩ := hFun z.G.CC z.G.io M.h z.β z.G.io_norm hβ
  obtain ⟨l0, l1, l2, -⟩ := pointMap_padicInt_linear hβ
  have hc : holomorphicClosureProperties z.β := ⟨l0, l1, l2, fun r hr f g hf hg =>
    ⟨(hops r hr f g hf hg).1, (hops r hr f g hf hg).2.1, (hops r hr f g hf hg).2.2.1⟩⟩
  obtain ⟨r0, hr0⟩ : ∃ r, es (z.β (M.ab (M.b r))) - 1 ≠ 0 := by
    by_contra hn
    push Not at hn
    simp only [dd, hn, mul_zero, Finset.sum_const_zero] at h0
    exact PowerSeries.X_ne_zero h0.symm
  obtain ⟨N, hN, hd, hode⟩ := eigensectionForm_differential_equation_atEveryPrime (dualityThetaCompatibility_holds₄_atEveryPrime p) (w71_Ex_atEveryPrime p) (restrictionToSigmaRingHom_holds p) hFun hL hF hC hB z α β y s u hM hCu hs
    hu r0 hr0
  obtain ⟨ψ, hψ, hrZ, -⟩ := Du.foxMatrix_mul_rho_eq_zero_atEveryPrime hL hF hC M α β y hM
  have hst : ∀ t, s t = ((Sum.elim α (Sum.elim β y) t : M.V) : X.F) := by
    intro t; rw [hs]; rcases t with i | i | i <;> rfl
  have hθu : ∀ t, Du.restrictToSigmaHomAtEveryPrime z (ψ (Sum.elim α (Sum.elim β y) t)) = u t := by
    intro t
    rw [hψ, Du.restrictToSigmaHom_th_atEveryPrime hFun, hu t, hst t]
    rfl
  obtain ⟨-, -, hBf⟩ := hB.1 (padicIntMvPowerSeries p M.h) (PowerSeries z.G.CC) (Du.restrictToSigmaHomAtEveryPrime z) g n
    (ψ ∘ Sum.elim α (Sum.elim β y)) u hrZ hθu
  let A : ProPSurfaceGroupDuality.Gen g n → Fin M.R → PowerSeries z.G.CC := fun t r => Du.restrictToSigmaHomAtEveryPrime z (M.D (s t) r)
  let G : Fin M.R → ProPSurfaceGroupDuality.Gen g n → PowerSeries z.G.CC := fun i t => Du.restrictToSigmaHomAtEveryPrime z (N i t)
  have hLift : ∀ k w, LiftAtEveryPrime p z s k w ↔ chainImage A k = w := fun k w => by
    simp only [LiftAtEveryPrime, funext_iff, chainImage, A, Du.restrictToSigmaHom_apply_atEveryPrime]
    exact forall_congr' fun r => eq_comm
  have hι : ∀ t, PowerSeries.rescale (-1 : z.G.CC) (u t : PowerSeries z.G.CC) =
      ((u t)⁻¹ : (PowerSeries z.G.CC)ˣ) := fun t => by
    rw [hu]
    exact rescale_neg_one_es _
  have hG : ∀ i r, ∑ t, G i t * A t r = if i = r then 1 else 0 := fun i r => by
    have q := congrArg (Du.restrictToSigmaHomAtEveryPrime z) (hN i r)
    rw [map_sum, apply_ite (Du.restrictToSigmaHomAtEveryPrime z), map_one, map_zero] at q
    rw [← q]
    exact Finset.sum_congr rfl fun t _ => (map_mul _ _ _).symm
  have hrι : ProPSurfaceGroupDuality.rho u⁻¹ = (PowerSeries.rescale (-1 : z.G.CC)) ∘ ProPSurfaceGroupDuality.rho u :=
    (hB.1 _ _ (PowerSeries.rescale (-1 : z.G.CC)) g n u u⁻¹ hrel hι).1
  intro x x' w hw w' hw' hn k k' hk hk'
  obtain ⟨a1, a2⟩ := (mem_KK_iff_isEig_and_dd_eq_zero hc z.T _ x w).mp hw
  obtain ⟨b1, b2⟩ := (mem_KK_iff_isEig_and_dd_eq_zero hc z.T _ x' w').mp hw'
  obtain ⟨c, e⟩ := eigensectionClass_odeFirst (hode w w' x x' (funext a1.2) (funext b1.2) a2 b2)
  have e1 : sectionInducedForm u G w w' = PowerSeries.C c * PowerSeries.X * es (x - x') := e
  have e2 : c = 0 := by
    by_contra hne
    have a := F_hol u G hc (fun i t => hol_restrictToSigmaHom_atEveryPrime hFun z _) (fun a b => by rw [hBf]; exact hol_restrictToSigmaHom_atEveryPrime hFun z _)
      a1.1 b1.1
    rw [e1, mul_comm] at a
    obtain ⟨b, hb⟩ := hL3 _ _ (mul_ne_zero (by simpa using hne) PowerSeries.X_ne_zero)
      ((holomorphicSubring hc).mul_mem (hol_C₂ hc.zero _) (hol_X hc.zero)) a
    exact hn (exponentEqv_symm hc ⟨b, by linear_combination hb⟩)
  rw [e2, map_zero, zero_mul, zero_mul] at e1
  exact (bf_eq_bf_seriesSectionLift hF u hrel hι hrι (fun k q => hl2 k ((hLift k 0).mpr q)) hG hd ((hLift _ _).mp hk)
    ((hLift _ _).mp hk') a2 b2).trans e1

end

end AbsoluteGrothendieck.UnramifiedTowerOpen.ClassOrthogonality
