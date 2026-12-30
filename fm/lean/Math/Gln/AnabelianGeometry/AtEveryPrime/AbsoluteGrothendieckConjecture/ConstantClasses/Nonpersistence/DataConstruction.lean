import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.Nonpersistence.DataConstruction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.Nonpersistence.ConstantClassData

namespace AbsoluteGrothendieck.ConstantClassPlane.Top
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_eigBasis_and_eigensection_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} (s : SrcAtEveryPrime z) (ho : s.OnP) (hB : BaseChangeStatement p) (hC : ClassesOfPointAtEveryPrime p) :
    (∃ xs ws, EigBasis p s.β (s.T.map restrictYZero) xs ws) ∧
    ∃ w, IsEig s.β (s.T.map restrictYZero) 0 w ∧ dd s.β s.δ w = PowerSeries.X := by
  obtain ⟨⟨x, w, i0, he, hx, hd, -⟩, -, hl, -⟩ := hC X M z
  have hβ : s.β = fun a => s.φ (z.β a) := funext (beta_eq_map_beta₂_atEveryPrime s)
  have h := (hB z.G.CC s.G.CC z.G.io s.φ M.h M.R z.β z.T x w z.G.io_norm s.φ_norm hl he).1
  rw [← hβ, ← map_restrictYZero_eq_map_map_atEveryPrime s ho] at h
  refine ⟨⟨_, _, h⟩, fun r => PowerSeries.map s.φ (w i0 r), ?_, ?_⟩
  · have := h.1.2.2.1 i0
    simp only [hx, map_zero] at this
    exact this
  · have := congrArg (PowerSeries.map s.φ) hd
    rw [PowerSeries.map_X] at this
    rw [← this]
    simp only [dd, map_sum, map_mul, map_sub, map_one, map_expSeries_fieldHom, beta_eq_map_beta₂_atEveryPrime, SrcAtEveryPrime.δ]

theorem build_of_atEveryPrime (H : HypAtEveryPrime p) (hSx : ConstantClassBaseExistsAtEveryPrime p) (hBp : ConstantClassBasePropertiesAtEveryPrime p) (hOnp : Onp_Cut_atEveryPrime p) (hOna : Ona_Cut_atEveryPrime p)
    (hGrp : Grp_Cut_atEveryPrime p) (hDth : Dth_Cut_atEveryPrime p) (hUd : ActionCommutesWithDifferentialAtEveryPrime p) (hNorm : Norm_Cut_atEveryPrime p) (hLg : PlaneSplittingProjectorBound₂AtEveryPrime p)
    (hJets : Jets_Cut_atEveryPrime p) (hDual : Dual_Cut_atEveryPrime p) (hLft : Lft_Cut_atEveryPrime p) : Build_Cut_atEveryPrime p := by
  obtain ⟨hLeaf, hEx, hEmb, hBase, hHyN, hFun, hInd, hJet, hBC, hCL, hDu, hDA⟩ := H
  intro X M z x hfull hperf hx hη
  obtain ⟨s⟩ := hSx hEx hEmb hBase X M z
  have ho : s.OnP := hOnp X M z s ⊤ (hBp hFun hInd X M z s ⊤ isOpen_univ le_top)
  obtain ⟨W, hW, hjets⟩ := hJets hJet X M z s ho
  obtain ⟨G, κ, hG, hDe, hres, hxF, hκ, hκ0⟩ := hGrp hFun hInd hHyN hBC hCL X M z s x hx hη (W ⊓ s.H1)
    (hW.inter s.sen.1)
  have b : s.BaseProperties₂ G := hBp hFun hInd X M z s G hG hDe
  have hA := hOna X M z s G b ho
  obtain ⟨Bz, hD1, ⟨nc, xc, hxc, hD2⟩, hpr⟩ := hDual hDA hDu hBC hCL hDth X M z s G b ho hperf
  obtain ⟨hidem, hlg⟩ := hLg hLeaf X M z s G b ho
  obtain ⟨L, hL⟩ := hLft hJet X M z s hfull
  have hsig := exists_eigBasis_and_eigensection_atEveryPrime s ho hBC hCL
  let D : PlaneClassDataAtEveryPrime p M.h M.R :=
    { toPBAtEveryPrime := s.pb G b
      T := s.T
      δ := s.δ
      U := fun σ : G => (s.U (s.O.res (σ : s.Γ))).map s.iwasawaToPlane
      x := s.φ x
      κ := fun σ : G => κ (σ : s.Γ)
      Bm := Bz.map s.iwasawaToPlane
      nrm := hNorm X M z s G b
      T_A := fun n i j => (hA n).1 _ fun r hr => s.sen.2.2.1 r hr i j
      idem := hidem
      dTh := planeBoundary_theta_atEveryPrime s ho hJet hDth
      U_A := fun (σ : G) n i j => (hA n).2 _
      U_one := by
        show (s.U (s.O.res 1)).map s.iwasawaToPlane = 1
        rw [map_one]
        exact cocycle_map_iwasawaToPlane_one₂_atEveryPrime s ho
      U_mul := fun (σ τ : G) => cocycle_map_iwasawaToPlane_mul₂_atEveryPrime s ho σ τ (s.sen.2.1 (hres σ σ.2).2) (s.sen.2.1 (hres τ τ.2).2)
      U_T := fun σ : G => cocycle_mul_thetaMatrix_atEveryPrime s ho σ (hres σ σ.2).2
      U_d := fun (σ : G) v => planeBoundary_cocycle_mulVec_atEveryPrime s ho hUd σ v
      x_F := hxF
      κ_β := fun σ : G => hκ σ σ.2
      Trivial_on_De := fun (σ : G) hσ => ⟨by
        show (s.U (s.O.res (σ : s.Γ))).map s.iwasawaToPlane = 1
        rw [(b.Chi_act_trivial_on_De σ hσ).2.2]
        exact cocycle_map_iwasawaToPlane_one₂_atEveryPrime s ho, hκ0 σ hσ⟩
      jets := hjets G hG b fun σ hσ => (hres σ hσ).1
      eb := hsig.1
      w0 := hsig.2
      B_A := fun n i j => (hA n).2 _
      D1 := hD1
      D2 := ⟨nc, xc, hxc, fun kk r0 => by
        obtain ⟨η, h1, h2⟩ := hD2 kk r0
        exact ⟨fun r => s.iwasawaToPlane (η r), fun n r => (hA n).2 _, h1, h2⟩⟩
      pairing_nondegenerate := fun w hw => (hpr x w hw).1
      pairing_symm := fun w hw w' hw' => ((hpr x w hw).2 w' hw').1
      kernelPairCondition₂ := fun w hw w' hw' => ((hpr x w hw).2 w' hw').2
      lft := ⟨L.map s.G.io, fun i j => b.io_mem_field _, by
        have h := congrArg (fun A => A.map s.G.io) hL
        simp only [Matrix.map_mul] at h
        have e : (M.T.map (MvPowerSeries.constantCoeff (σ := Fin M.h) (R := ℂ_[p]))).map s.G.io =
            s.T.map (fun f => co f 0 0) := by
          ext i j
          exact (ho.2.2.2.2.2.2.2.2 _).symm
        rw [e] at h
        exact h⟩
      lg := hlg (s.φ x) }
  exact ⟨D, s.φ, s.φ_norm, beta_eq_map_beta₂_atEveryPrime s, map_restrictYZero_eq_map_map_atEveryPrime s ho, fun _ => rfl, rfl⟩

end

end AbsoluteGrothendieck.ConstantClassPlane.Top
