import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.SectionMap

namespace AbsoluteGrothendieck.TransportRankOne.Tra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {CC CC1 : Type} [NontriviallyNormedField CC] [CharZero CC] [NontriviallyNormedField CC1] [CharZero CC1]
  {h h1 R R1 : ℕ}

theorem finrank_eq_of_semilinear_bijective (γ : CC ≃+* CC1) {E E1 : Type} [AddCommGroup E] [Module CC E] [AddCommGroup E1] [Module CC1 E1]
    (S : E → E1) (ha : ∀ v w, S (v + w) = S v + S w) (hs : ∀ (a : CC) w, S (a • w) = γ a • S w)
    (hb : Function.Bijective S) (K : Submodule CC E) (K1 : Submodule CC1 E1) (hK : ∀ w, w ∈ K ↔ S w ∈ K1) :
    Module.finrank CC1 K1 = Module.finrank CC K := by
  let f : K →+ K1 := AddMonoidHom.mk' (fun w => ⟨S w, (hK w).mp w.2⟩) fun v w => Subtype.ext (ha v w)
  have hf : Function.Bijective f := ⟨fun v w e => Subtype.ext (hb.1 (congrArg Subtype.val e)), fun w => by
    obtain ⟨v, hv⟩ := hb.2 w
    exact ⟨⟨v, (hK v).mpr (hv ▸ w.2)⟩, Subtype.ext hv⟩⟩
  have := rank_eq_of_equiv_equiv (γ : CC → CC1) (AddEquiv.ofBijective f hf) γ.bijective
    fun a w => Subtype.ext (hs a w)
  unfold Module.finrank
  rw [this]

variable (γ : CC ≃+* CC1) {c : CC1} {β : (Fin h → ℤ_[p]) → CC} {β1 : (Fin h1 → ℤ_[p]) → CC1}
  {A : Matrix (Fin R1) (Fin R) (PowerSeries CC1)} {A' : Matrix (Fin R) (Fin R1) (PowerSeries CC1)}

theorem rescaleMap_rescaleMap_symm (hc : c ≠ 0) (f : PowerSeries CC1) :
    mapRescaleRingHom (γ : CC →+* CC1) c (mapRescaleRingHom (γ.symm : CC1 →+* CC) (γ.symm c⁻¹) f) = f :=
  rescaleMap_rescaleMap_of_rightInverse _ _ _ _ (fun a => γ.apply_symm_apply a) (by
    show c * γ (γ.symm c⁻¹) = 1
    rw [γ.apply_symm_apply, mul_inv_cancel₀ hc]) f

theorem semilinearSectionMap_bijective (hc : c ≠ 0) (h1 : A * A' = 1) (h2 : A' * A = 1) :
    Function.Bijective (semilinearSectionMap (γ : CC →+* CC1) c A) := by
  refine ⟨semilinearSectionMap_injective _ hc h2, fun w => ⟨fun r => mapRescaleRingHom (γ.symm : CC1 →+* CC) (γ.symm c⁻¹) (A'.mulVec w r), ?_⟩⟩
  simp only [semilinearSectionMap, rescaleMap_rescaleMap_symm γ hc]
  show A.mulVec (A'.mulVec w) = w
  rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]

theorem S_hol (q : (Fin h → ℤ_[p]) ≃ (Fin h1 → ℤ_[p])) (hγ : ∀ a, ‖γ a‖ = ‖a‖) (hc : ‖c‖ = 1)
    (hβ : ∀ a, β1 (q a) = c * γ (β a)) (hH : ∀ f g, Hol β1 f → Hol β1 g → Hol β1 (f + g) ∧ Hol β1 (f * g))
    (hA : ∀ i j, Hol β1 (A i j)) (hA' : ∀ i j, Hol β1 (A' i j)) (h2 : A' * A = 1) (w : Fin R → PowerSeries CC) :
    (∀ i, Hol β (w i)) ↔ ∀ i, Hol β1 (semilinearSectionMap (γ : CC →+* CC1) c A w i) := by
  have hc0 : c ≠ 0 := fun e => by rw [e, norm_zero] at hc; exact zero_ne_one hc
  have hγ' : ∀ a, ‖γ.symm a‖ = ‖a‖ := fun a => by rw [← hγ, γ.apply_symm_apply]
  refine ⟨fun hw => hol_mulVec hH hA fun j => hol_rescaleMap _ c β β1 q hγ hc hβ (hw j), fun hw i => ?_⟩
  have k := hol_mulVec hH hA' hw i
  simp only [semilinearSectionMap, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec] at k
  have k2 := hol_rescaleMap (γ.symm : CC1 →+* CC) (γ.symm c⁻¹) β1 β q.symm hγ' (by rw [hγ', norm_inv, hc, inv_one])
    (fun b => by
      have := hβ (q.symm b)
      rw [q.apply_symm_apply] at this
      show _ = γ.symm c⁻¹ * γ.symm (β1 b)
      rw [← map_mul, this, inv_mul_cancel_left₀ hc0, γ.symm_apply_apply]) k
  have e : mapRescaleRingHom (γ.symm : CC1 →+* CC) (γ.symm c⁻¹) (mapRescaleRingHom (γ : CC →+* CC1) c (w i)) = w i :=
    rescaleMap_injective (γ : CC →+* CC1) c hc0 (rescaleMap_rescaleMap_symm γ hc0 _)
  rwa [e] at k2

theorem semilinearSectionMap_eigensection (hc : c ≠ 0) (h2 : A' * A = 1) {T' : Matrix (Fin R) (Fin R) (PowerSeries CC)}
    {T1 : Matrix (Fin R1) (Fin R1) (PowerSeries CC1)}
    (hA : (A.map fun f => PowerSeries.X * PowerSeries.derivative (R := CC1) f) + T1 * A =
      A * T'.map (mapRescaleRingHom (γ : CC →+* CC1) c)) (x : CC) (w : Fin R → PowerSeries CC) :
    (∀ i, ThetaConnection T' w i = (1 + PowerSeries.C x * PowerSeries.X) * w i) ↔ ∀ i, ThetaConnection T1 (semilinearSectionMap (γ : CC →+* CC1) c A w) i =
      (1 + PowerSeries.C (c * γ x) * PowerSeries.X) * semilinearSectionMap (γ : CC →+* CC1) c A w i := by
  have e1 : ThetaConnection T1 (semilinearSectionMap (γ : CC →+* CC1) c A w) = semilinearSectionMap (γ : CC →+* CC1) c A (ThetaConnection T' w) := by
    unfold semilinearSectionMap
    rw [Th_mulVec_of_intertwines hA]
    congr 1
    funext i
    exact Th_map_rescaleMap _ c T' w i
  have e2 : mapRescaleRingHom (γ : CC →+* CC1) c (1 + PowerSeries.C x * PowerSeries.X) =
      1 + PowerSeries.C (c * γ x) * PowerSeries.X := by
    rw [map_add, map_one, map_mul, rescaleMap_C, rescaleMap_X, map_mul, RingHom.coe_coe]; ring
  rw [e1, ← e2]
  have e3 := semilinearSectionMap_series_smul (γ : CC →+* CC1) c A (1 + PowerSeries.C x * PowerSeries.X) w
  constructor
  · intro hw i
    rw [show ThetaConnection T' w = (1 + PowerSeries.C x * PowerSeries.X : PowerSeries CC) • w from funext hw, e3]; rfl
  · intro hw
    exact congrFun (semilinearSectionMap_injective _ hc h2 ((funext hw).trans e3.symm))
end
