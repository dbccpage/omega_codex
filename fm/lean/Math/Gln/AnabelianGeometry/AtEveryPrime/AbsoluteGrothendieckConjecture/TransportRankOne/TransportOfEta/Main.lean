import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TransportOfEta.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.UniversalUnramifiedNorms.PeriodHomomorphism
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.TransportOfEta.GaussFieldPairing

namespace AbsoluteGrothendieck.TransportRankOne.Te
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne.S0 Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem transport_eta_eq_sum_atEveryPrime (hEx : GenusZeroDataExistAtEveryPrime p) (hC : ClassesOfPointAtEveryPrime p) (hH : EtaExistsUnique p) (hN : EtaEmbeddingNaturality p) :
    ∀ (X X1 : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (M1 : ModAtEveryPrime X1) (z : PtAtEveryPrime M) (z1 : PtAtEveryPrime M1) (t : TrAtEveryPrime z z1) (x : z.G.CC),
      z.Cl x → ∀ i l, z1.G.io (chi p t.y.σ) * z1.eta (t.map x) i l =
        ∑ i0, ∑ k, z1.G.zp (t.y.q (Pi.single i0 1) i) * t.γ (z.eta x i0 k) * z1.G.io (t.N l k) := by
  intro X X1 M M1 z z1 t x hx i l
  obtain ⟨hG, -, -, -, L, x0, F, hL, -, hiff, -⟩ := (hC X M z).2.2.2.2.2.2.2.2 x hx
  obtain ⟨⟨π, hπ⟩, hN2⟩ := hN (M.d + 1) (M1.d + 1) M.h z.G z1.G t.y.σ t.N t.γ.toRingHom t.γ_norm t.mapEmbeddingEqSmul t.γ_θ
  have hπ' : ∀ (τ : z1.G.De) (a : z.G.CC), t.γ ((π τ).1 a) = τ.1 (t.γ a) := hπ
  obtain ⟨hG0, hNeq⟩ := hN2 π hπ (z.P x) hG
  have hNeq' : ∀ (i : Fin M.h) (l : Fin (M1.d + 1)), z1.G.io (chi p t.y.σ) *
      z1.G.hy (fun τ => z.P x (π τ)) i l = ∑ k, t.γ (z.eta x i k) * z1.G.io (t.N l k) := hNeq
  obtain ⟨hG1, hlin⟩ := ((hH (M1.d + 1) M.h z1.G).2.1 (fun τ => z.P x (π τ)) hG0).2.2.2.1 M1.h
    t.y.q.toLinearMap
  have hlin' : ∀ (i : Fin M1.h) (k : Fin (M1.d + 1)), z1.G.hy (fun τ => t.y.q (z.P x (π τ))) i k =
      ∑ i', z1.G.zp (t.y.q (Pi.single i' 1) i) * z1.G.hy (fun τ => z.P x (π τ)) i' k := hlin
  have hcomp : ∀ τ : z1.G.De, (π τ).1 x0 = x0 →
      τ.1 (t.map x) - t.map x = z1.G.io (chi p t.y.σ) * t.γ (z.β (z.P x (π τ))) := by
    intro τ h1
    have hE : Eqv z.β x ((π τ).1 x) := (hiff (π τ)).1 (fixes_subfield_of_fixes_generator p z.G (π τ) hL h1)
    have hs := sz_P_spec_atEveryPrime z x (π τ) hE
    have hs0 : (π τ).1 (∑ j, z.G.θ j * z.G.io (t.a j)) = ∑ j, z.G.θ j * z.G.io (t.a j) :=
      (π τ).2.2 _ (sum_mem fun j _ => mul_mem (sz_theta_mem _ _) (gaussField_io_mem _ _))
    unfold TrAtEveryPrime.map
    rw [map_mul, τ.2.2 _ (gaussField_io_mem _ _), ← hπ', map_add (π τ).1, hs, hs0]
    simp only [map_add]
    ring
  have hEv : z1.G.HoldsOnOpenGaussSubgroup fun τ => z1.P (t.map x) τ = t.y.q (z.P x (π τ)) := by
    refine ⟨{t.γ x0}, ?_, ?_⟩
    · intro s hs
      rw [Finset.mem_singleton] at hs
      subst hs
      refine ⟨F.map t.γ.toRingHom, (hL.1.map _).ne_zero, fun n => ?_, ?_⟩
      · rw [Polynomial.coeff_map]; exact transport_gamma_mem_gaussField₂_atEveryPrime p t (hL.2.1 n).1
      · show (F.map t.γ.toRingHom).eval (t.γ.toRingHom x0) = 0
        rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hL.2.2.1, map_zero]
    · intro τ hτ
      have h0 : t.γ ((π τ).1 x0) = t.γ x0 := by
        rw [hπ']; exact hτ _ (Finset.mem_singleton_self _)
      have h1 : (π τ).1 x0 = x0 := t.γ.injective h0
      have hc := hcomp τ h1
      have hspec : z1.β (z1.P (t.map x) τ) = τ.1 (t.map x) - t.map x :=
        Classical.epsilon_spec (p := fun a => z1.β a = τ.1 (t.map x) - t.map x)
          ⟨t.y.q (z.P x (π τ)), by rw [beta_transport_q_eq_chi_mul_atEveryPrime p t, hc]⟩
      apply sz_beta_inj_atEveryPrime hC z1
      rw [hspec, hc, beta_transport_q_eq_chi_mul_atEveryPrime p t]
  have hgerm := ((hH (M1.d + 1) M1.h z1.G).2.1 (fun τ => t.y.q (z.P x (π τ))) hG1).2.1
    (z1.P (t.map x)) hEv
  show z1.G.io (chi p t.y.σ) * z1.G.hy (z1.P (t.map x)) i l = _
  rw [hgerm.2, hlin', Finset.mul_sum]
  refine Finset.sum_congr rfl fun i0 _ => ?_
  rw [mul_left_comm, hNeq', Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm

end

end AbsoluteGrothendieck.TransportRankOne.Te
