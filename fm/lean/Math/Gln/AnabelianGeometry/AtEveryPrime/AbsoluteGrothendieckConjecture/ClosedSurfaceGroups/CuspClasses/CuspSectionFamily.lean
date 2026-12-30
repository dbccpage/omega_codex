import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CuspClasses.CuspSectionFamily
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CuspSections.SectionsAtPoint

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspClasses₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 AbsoluteGrothendieck.W71 AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M)
  {g n : ℕ} {α β : Fin g → M.V} {y : Fin n → M.V}

open Classical in
theorem exists_cusp_section_finrank_eq_card_atEveryPrime (hM : MarkSys p α β y) (hC : CuspsOf X.x M.V y) :
    ∃ a : Fin n → Fin (M.d + 1) → ℂ_[p], ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
      [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (io : ℂ_[p] →+* CC) (θ : Fin (M.d + 1) → CC) (b : M.B → CC),
      (∀ c, ‖io c‖ = ‖c‖) → (∀ v, b v = ∑ j, θ j * io (form (z.c j) v)) → (∃ v, b v ≠ 0) → ∀ x : CC,
      Module.finrank CC ↥(KK b (M.T.map (onS io b)) (fun r => M.ab (M.b r)) x ⊓
        (Submodule.span (PowerSeries CC) ((fun (v : X.F) (r : Fin M.R) => onZ io b (M.D v r)) ''
          (Rad X.x : Set X.F))).restrictScalars CC) =
      (Finset.univ.filter fun f => Eqv b (∑ j, θ j * io (a f j)) x).card := by
  obtain ⟨-, act, c, up, U, hP, hX, hB, hcz, hG⟩ := (((Up.up_Ex_atEveryPrime p).2.2.2 X).2.2 M).2.2.2.2 z
  obtain ⟨a, t, H, hHo, hHU, hH⟩ := exists_cusp_cocycle_coboundary_atEveryPrime z hG hM hC
  refine ⟨a, fun CC _ _ _ _ _ io θ b hio hb ⟨v0, hv0⟩ x => ?_⟩
  have eβ : beta p io θ c = b := funext fun v => by simp only [beta, hb, hcz]
  have hlin : ∀ v, b v = ∑ i, io (GaussFieldAbelConverse.zc p (v i)) * b (Pi.single i 1) := fun v => by
    simp only [hb, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [form_eq_sum_form_single, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; ring
  obtain ⟨hops, -, -, -, -, -, hL3, hm, hth, hhol⟩ := discFunctionProperties_holds₃ p CC io M.h b hio hlin
  obtain ⟨l0, l1, l2, -⟩ := pointMap_padicInt_linear hlin
  have hE : exponentialProperties b := ⟨⟨l0, l1, l2, fun r hr f g hf hg =>
    ⟨(hops r hr f g hf hg).1, (hops r hr f g hf hg).2.1, (hops r hr f g hf hg).2.2.1⟩⟩, hL3, hm⟩
  have hol : ∀ f : padicIntMvPowerSeries p M.h, Hol b (onZ io b f) := fun f =>
    (hhol _ fun r hr => AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.u_int_tate f (le_trans (by positivity) hr.1) hr.2.1).1
  obtain ⟨j, hj⟩ : ∃ j : padicIntMvPowerSeries p M.h →+* PowerSeries CC, ∀ f, j f = onZ io b f := by
    obtain ⟨⟨j, hj, -⟩, -⟩ := restrictionToSigmaRingHom_holds p M.d M.e c up CC io θ
    rw [eβ] at hj
    exact ⟨j.comp (MvPowerSeries.map (GaussFieldAbelConverse.zc p)), fun f => hj _⟩
  obtain ⟨ρ0, h0, Ψ, hΨ⟩ := cuspSection_key_atEveryPrime M hM (y_rad hC) j v0 (by
    rw [hj, hth]
    intro h
    have h1 := congrArg (PowerSeries.coeff 1) h
    simp only [AbsoluteGrothendieck.L0.es, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_one] at h1
    exact hv0 (by simpa using h1))
  obtain ⟨h1, h2⟩ := cusp_vectors_linearIndependent j h0 hΨ
  have h4 := span_image_rad_eq_span_cusp_vectors_atEveryPrime hC j
  have h5 : ∀ f, dd b (fun r => M.ab (M.b r)) (fun r => onZ io b (M.D (y f) r)) = 0 := fun f => by
    have h := congrArg j (Up.W71.Du.sum_foxDerivative_mul_basisBoundaryValue_atEveryPrime M (y f))
    rw [M.cap.2 _ (y_rad hC f), binomialMonomial_zero, sub_self, map_zero, map_sum] at h
    refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) h
    rw [map_mul, hj, ← hth, ← hj, ← map_one j, ← map_sub]
  simp only [hj] at h0 h1 h2 h4
  have hF : independentEigensectionFamily b (M.T.map (onS io b)) (fun r => M.ab (M.b r)) (fun f => ∑ j, θ j * io (a f j))
      fun f r => onZ io b (M.D (y f) r) := by
    refine ⟨hE, fun f => ⟨fun r => hol _, fun i => ?_⟩, h5, h2, _, _, h0, hol _, fun f r => hol (Ψ f r), h1⟩
    have h3 := thetaEigenvalueOnSigma_holds_atEveryPrime p (cuspSection_two_le_prime_atEveryPrime X) M.d M.e M.R act c up U M.T hB H (M.D (y f)) 1 (fun σ => M.ab (t f σ)) (a f) hHo
      (fun σ hσ => by
        rw [pow_one, ← (hH f ⟨σ, hP.1 (hHU hσ)⟩ hσ).2.2.1]
        exact (hX.2.2.2.2 ⟨σ, hP.1 (hHU hσ)⟩ (hHU hσ) _ (y f).2).symm)
      (fun σ hσ k => by rw [hcz]; exact (hH f ⟨σ, hP.1 (hHU hσ)⟩ hσ).2.2.2 k) CC io θ i
    rw [eβ, Nat.cast_one] at h3
    exact h3
  rw [h4, hF.cu x, hF.rank x]

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspClasses₂
