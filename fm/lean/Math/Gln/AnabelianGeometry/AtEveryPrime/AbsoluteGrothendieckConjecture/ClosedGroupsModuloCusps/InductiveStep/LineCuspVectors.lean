import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.LineCuspVectors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.CuspCocycles
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.IwasawaCuspVectorsKey
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.PointLine

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 Filter Topology Matrix Module AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃ AbsoluteGrothendieck.W71 AbsoluteGrothendieck.W71.Ch
open AbsoluteGrothendieck.L0 (Eig EigBasis Eqv GaussField₂ Hol IsHolomorphicOverRadius IsEig KK Split ThetaConnection Tors beta chi dZ dd es expSeries_add₅ expSeries_zero₅ form onS onZ
  shift toV val)
open AbsoluteGrothendieck.W72 (Cong Lin IsNearModLattice Tate ev0)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections (exponentialProperties independentEigensectionFamily y_rad cusp_vectors_linearIndependent powerSeriesSaturation shiftedSectionSpan eigenDefectOperator differentialLinearMap rad_normal₂)
open AbsoluteGrothendieck.TransportRankOne (iA IsPrimePowerTorsionPoint res ConvergesOnOpenPolydisc₂)

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {g n : ℕ} {α β : Fin g → M.V} {y : Fin n → M.V}

theorem tate_T_entry_atEveryPrime (M : ModAtEveryPrime X) (i j : Fin M.R) : Tate (M.T i j) := by
  obtain ⟨-, -, act, c, up, U, -, -, -, _, _, _, _, -, hSen⟩ := M.ex
  exact fun r hr => hSen.2.2.1 r hr i j

theorem span_onZ_D_rad_eq_span_range_atEveryPrime (hC : CuspsOf X.x M.V y) {CC : Type} [NontriviallyNormedField CC] [CharZero CC]
    (io : ℂ_[p] →+* CC) (b : M.B → CC) :
    Submodule.span (PowerSeries CC) ((fun (v : X.F) (r : Fin M.R) => onZ io b (M.D v r)) '' (Rad X.x : Set X.F)) =
      Submodule.span (PowerSeries CC) (Set.range fun f r => onZ io b (M.D (y f) r)) := by
  have h := eucl_map_span_atEveryPrime hC (W72.Th.th_J io b)
  simpa only [W72.Th.th_J_eq] using h

theorem exists_fam_cusp_vectors_on_line_atEveryPrime (hEx : MarkedGroupDataExist₂AtEveryPrime p) (hE : UnconditionalSenOperator.SenEigenvalueOfCoboundaryTwistAtEveryPrime p) (z : PtAtEveryPrime M) (hM : MarkSys p α β y) (hC : CuspsOf X.x M.V y) :
    ∃ a : Fin n → Fin (M.d + 1) → ℂ_[p], ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
      [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (io : ℂ_[p] →+* CC) (θ : Fin (M.d + 1) → CC) (b : M.B → CC),
      (∀ c, ‖io c‖ = ‖c‖) → (∀ v, b v = ∑ j, θ j * io (form (z.c j) v)) → (∃ v, b v ≠ 0) →
      independentEigensectionFamily b (M.T.map (onS io b)) (fun r => M.ab (M.b r)) (fun f => ∑ j, θ j * io (a f j))
        fun f r => onZ io b (M.D (y f) r) := by
  obtain ⟨-, act, c, up, U, hP, hX, hB, hcz, hG⟩ := ((hEx.2.2.2 X).2.2 M).2.2.2.2 z
  obtain ⟨a, t, H, hHo, hHU, hH⟩ := eucl_gal_atEveryPrime z hG hM hC
  refine ⟨a, fun CC _ _ _ _ _ io θ b hio hb ⟨v0, hv0⟩ => ?_⟩
  have eβ : beta p io θ c = b := funext fun v => by simp only [beta, hb, hcz]
  have hlin : Lin io b := fun v => by
    simp only [hb, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [form_eq_sum_form_single, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; ring
  have hth := onZ_th_eq_es hio hlin
  have hol := hol_onZ_of_lin hio hlin
  obtain ⟨j, hj⟩ : ∃ j : padicIntMvPowerSeries p M.h →+* PowerSeries CC, ∀ f, j f = onZ io b f :=
    ⟨W72.Th.th_J io b, W72.Th.th_J_eq io b⟩
  obtain ⟨ρ0, h0, Ψ, hΨ⟩ := eucl_key_atEveryPrime M hM (y_rad hC) j v0 (by rw [hj, hth]; exact es_ne_one_of_ne_zero hv0)
  obtain ⟨h1, h2⟩ := cusp_vectors_linearIndependent j h0 hΨ
  have h5 : ∀ f, dd b (fun r => M.ab (M.b r)) (fun r => onZ io b (M.D (y f) r)) = 0 := fun f => by
    have h := congrArg j (eucl_fund_atEveryPrime M (y f))
    rw [M.cap.2 _ (y_rad hC f), binomialMonomial_zero, sub_self, map_zero, map_sum] at h
    refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) h
    rw [map_mul, hj, ← hth, ← hj, ← map_one j, ← map_sub]
  simp only [hj] at h0 h1 h2
  refine ⟨exp_of_lin hio hlin, fun f => ⟨fun r => hol _, fun i => ?_⟩, h5, h2, _, _, h0, hol _,
    fun f r => hol (Ψ f r), h1⟩
  have h3 := hE (two_le_prime_cuspClasses_atEveryPrime X) M.d M.e M.R act c up U M.T (bare0_of_bareQ hB) H (M.D (y f)) 1 (fun σ => M.ab (t f σ)) (a f) hHo
    (fun σ hσ => by
      rw [pow_one, ← (hH f ⟨σ, hP.1 (hHU hσ)⟩ hσ).2.2.1]
      exact (hX.2.2.2.2 ⟨σ, hP.1 (hHU hσ)⟩ (hHU hσ) _ (y f).2).symm)
    (fun σ hσ k => by rw [hcz]; exact (hH f ⟨σ, hP.1 (hHU hσ)⟩ hσ).2.2.2 k) CC io θ i
  rw [eβ, Nat.cast_one] at h3
  exact h3

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
