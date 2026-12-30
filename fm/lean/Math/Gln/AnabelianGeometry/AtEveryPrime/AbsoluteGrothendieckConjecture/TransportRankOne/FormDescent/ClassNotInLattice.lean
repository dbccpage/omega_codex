import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.FormDescent.ClassNotInLattice
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.EquivariantMapCommutes
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.LatticeMapPullback
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.ConjugationDerivative

namespace AbsoluteGrothendieck.TransportRankOne.FormDescentKernel
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0
  AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂ AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem h2_not_lat_atEveryPrime (hCL : ClassesOfPointAtEveryPrime p) (hHy : EtaExistsUnique p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (hL : z.Level)
    (x : z.G.CC) (hx : z.Cl x) (a : M.B) : x ≠ z.β a := by
  intro he
  obtain ⟨c, hc, hb⟩ := (hCL X M z).2.1
  have hP : z.P x = fun _ _ => 0 := by
    funext σ
    have h0 : σ.1 x - x = 0 := by rw [he, σ.2.2 _ (sz_beta_mem_atEveryPrime z a), sub_self]
    have h1 : z.β (z.P x σ) = σ.1 x - x :=
      Classical.epsilon_spec (p := fun a => z.β a = σ.1 x - x) ⟨0, by rw [h0, point_beta_zero₂_atEveryPrime]⟩
    have h2 := hb (z.P x σ)
    rw [h1, h0, norm_zero] at h2
    exact norm_le_zero_iff.1 (le_of_mul_le_mul_left (by rwa [mul_zero]) hc)
  have h3 : z.G.IsEtaFormOf (fun _ (_ : Fin M.h) => 0) fun _ _ => 0 :=
    ⟨0, ∅, fun _ hs => absurd hs (Finset.notMem_empty _), fun σ _ => by simp⟩
  have h4 : z.G.IsEtaFormOf (fun _ (_ : Fin M.h) => 0) (z.G.hy fun _ _ => 0) := Classical.epsilon_spec ⟨_, h3⟩
  refine hL x hx ?_
  rw [PtAtEveryPrime.eta, hP]
  exact (hHy _ _ z.G).1 _ _ _ h4 h3

theorem groupElement_sub_one_row_commutes_senOperator_atEveryPrime {X : CtxAtEveryPrime p} (hp : 2 ≤ p) (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h)
    (c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])) (up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p]))
    (U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)) (hD : DataAtEveryPrime p M act c up U)
    (t : Fin (M.d + 1) → padicComplexPowerSeries p M.h) (u : Fin M.e → padicComplexPowerSeries p M.h) (hL : isLogHodgeTateDecomposition p M.d M.e c up t u)
    (r : Fin M.R) : senDerivation₂ p M.d M.e c t (iA p (th p (delAtEveryPrime p M r) - 1)) =
      ∑ l, M.T l r * iA p (th p (delAtEveryPrime p M l) - 1) :=
  AbsoluteGrothendieck.W71.Sn.equivariant_map_commutes_with_theta_atEveryPrime hp M.d M.e M.R act c up U M.T hD.2.2 act.G (fun r => th p (delAtEveryPrime p M r) - 1) act.G_open
    (fun σ hσ r => by
      have h1 := Tra.dZ_omv_eq_atEveryPrime M act c up U hD hσ (Pi.single r 1)
      rw [omv_single_eq_column, Tra.dZ_single_one] at h1
      exact h1) t u hL r

end

end AbsoluteGrothendieck.TransportRankOne.FormDescentKernel
