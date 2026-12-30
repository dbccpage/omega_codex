import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.UniversalUnramifiedNorms.PeriodHomomorphism
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.Statements

namespace AbsoluteGrothendieck.TransportRankOne.S0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem sz_beta_mem_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (a : M.B) : z.β a ∈ z.G.FF :=
  sum_mem fun j _ => mul_mem (sz_theta_mem z.G j) (gaussField_io_mem z.G _)

theorem sz_beta_add_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (a b : M.B) : z.β (a + b) = z.β a + z.β b := by
  simp only [PtAtEveryPrime.β, form, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, mul_add]

theorem sz_beta_inj_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) : Function.Injective z.β := by
  obtain ⟨c, hc, h⟩ := (hC X M z).2.1
  intro a b hab
  have h1 : z.β (a - b) = 0 := by
    have := sz_beta_add_atEveryPrime z (a - b) b
    rw [sub_add_cancel, hab] at this
    exact (add_eq_right.1 this.symm)
  have h2 := h (a - b)
  rw [h1, norm_zero] at h2
  have h3 : ‖a - b‖ ≤ 0 := by
    by_contra hn
    exact absurd h2 (not_le.2 (mul_pos hc (not_le.1 hn)))
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h3)

theorem sz_P_spec_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (x : z.G.CC) (σ : z.G.De) (h : Eqv z.β x (σ.1 x)) :
    σ.1 x = x + z.β (z.P x σ) := by
  obtain ⟨a, ha⟩ := h
  have : z.β (z.P x σ) = σ.1 x - x :=
    Classical.epsilon_spec (p := fun a => z.β a = σ.1 x - x) ⟨a, by rw [ha]; ring⟩
  rw [this]; ring

theorem sz_P_hom_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (x : z.G.CC) (hx : z.Cl x)
    {L : Subfield z.G.CC} (hle : z.G.FF ≤ L) (hE : ∀ σ : isometricAutFixing L, Eqv z.β x (σ.1 x)) (i : Fin M.h) :
    GaussFieldAbelConverse.Hom L fun σ => z.P x (sz_j z.G hle σ) i := by
  have hs : ∀ σ : isometricAutFixing L, σ.1 x = x + z.β (z.P x (sz_j z.G hle σ)) := fun σ =>
    sz_P_spec_atEveryPrime z x (sz_j z.G hle σ) (hE σ)
  have hadd : ∀ σ τ : isometricAutFixing L, z.P x (sz_j z.G hle (σ * τ)) =
      z.P x (sz_j z.G hle σ) + z.P x (sz_j z.G hle τ) := by
    intro σ τ
    apply sz_beta_inj_atEveryPrime hC z
    have h1 : (σ * τ).1 x = σ.1 (τ.1 x) := rfl
    rw [hs (σ * τ), hs τ, map_add, hs σ, σ.2.2 _ (hle (sz_beta_mem_atEveryPrime z _)), add_assoc] at h1
    rw [sz_beta_add_atEveryPrime]
    exact add_left_cancel h1
  refine ⟨fun σ τ => congrFun (hadd σ τ) i, fun k => ?_⟩
  obtain ⟨-, -, -, hk⟩ := ((hC X M z).2.2.2.2.2.2.2.2 x hx).1
  obtain ⟨T, hT, hT2⟩ := hk k
  refine ⟨T, fun s hs' => ?_, fun σ τ hστ => ?_⟩
  · obtain ⟨q, h0, h1, h2⟩ := hT s hs'
    exact ⟨q, h0, fun n => hle (h1 n), h2⟩
  · have h1 := hT2 (sz_j z.G hle (σ⁻¹ * τ)) (fun s hs' => by
      show (σ⁻¹).1 (τ.1 s) = s
      rw [← hστ s hs']
      exact σ.1.symm_apply_apply s) i
    have h2 := congrFun (hadd σ (σ⁻¹ * τ)) i
    rw [mul_inv_cancel_left] at h2
    show PadicInt.toZModPow k (z.P x (sz_j z.G hle σ) i) = PadicInt.toZModPow k (z.P x (sz_j z.G hle τ) i)
    rw [h2, Pi.add_apply, map_add]
    obtain ⟨b, hb⟩ := h1
    rw [hb, map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul, add_zero]

end

end AbsoluteGrothendieck.TransportRankOne.S0
