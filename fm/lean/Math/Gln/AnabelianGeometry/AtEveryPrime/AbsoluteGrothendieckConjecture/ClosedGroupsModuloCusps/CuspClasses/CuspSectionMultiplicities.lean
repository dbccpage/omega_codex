import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.CuspSectionMultiplicities
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.CuspCocycles
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.IwasawaCuspVectorsKey
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.PointLine

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.W71 AbsoluteGrothendieck.W71.Ch
open AbsoluteGrothendieck.L0 (GaussField₂ Hol Tors val es expSeries_add₅ expSeries_zero₅ Eqv onZ onS dd dZ chi form toV beta ThetaConnection IsEig Eig KK EigBasis eps)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections (exponentialProperties independentEigensectionFamily y_rad cusp_vectors_linearIndependent)

noncomputable section
open Matrix
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M)

theorem eucl_grd_atEveryPrime (hGr : GradedOrGrowthStatementAtEveryPrime p) :
    Grd z.G.FF z.β z.T0 (fun r => es (z.β (M.ab (M.b r))) - 1) (M.CuspSpanOnLine z.G z.β) z.T :=
  (hGr X M M z LinearMap.id z.β le_rfl (fun _ _ => rfl) rfl).1

theorem eucl_dot_atEveryPrime (v : Fin M.R → PowerSeries z.G.CC) :
    (fun r => es (z.β (M.ab (M.b r))) - 1) ⬝ᵥ v = dd z.β (fun r => M.ab (M.b r)) v := dotProduct_comm _ _

theorem eucl_basis_atEveryPrime (hGr : GradedOrGrowthStatementAtEveryPrime p) : ∃ x w i0, EigBasis p z.β z.T x w ∧ x i0 = 0 ∧
    dd z.β (fun r => M.ab (M.b r)) (w i0) = PowerSeries.X ∧
      ∀ i, i ≠ i0 → dd z.β (fun r => M.ab (M.b r)) (w i) = 0 := by
  simpa only [eucl_dot_atEveryPrime] using (eucl_grd_atEveryPrime z hGr).2.2.2.2.2

theorem eucl_fin_atEveryPrime (hGr : GradedOrGrowthStatementAtEveryPrime p) (x : z.G.CC) : FiniteDimensional z.G.CC (z.K x) := by
  obtain ⟨_, _, _, hE, -⟩ := eucl_basis_atEveryPrime z hGr
  have := (hE.2.2.2.2 x).2.2.1
  exact Submodule.finiteDimensional_of_le (S₂ := Eig z.β z.T x) (Submodule.span_mono fun _ hv => hv.1)
variable {g n : ℕ} {α β : Fin g → M.V} {y : Fin n → M.V}

theorem cuspSections_eq_span_range_atEveryPrime (hC : CuspsOf X.x M.V y) : M.CuspSpanOnLine z.G z.β =
    Submodule.span (PowerSeries z.G.CC) (Set.range fun f r => onZ z.G.io z.β (M.D (y f) r)) := by
  obtain ⟨j, hj⟩ := exists_ringHom_iwasawa_to_line_atEveryPrime z
  have h := eucl_map_span_atEveryPrime hC j
  simp only [hj] at h
  exact h

theorem eucl_fam_atEveryPrime (hEx : MarkedGroupDataExist₂AtEveryPrime p) (hGr : GradedOrGrowthStatementAtEveryPrime p) (hE : UnconditionalSenOperator.SenEigenvalueOfCoboundaryTwistAtEveryPrime p) (hM : MarkSys p α β y) (hC : CuspsOf X.x M.V y) :
    ∃ (a : Fin n → Fin (M.d + 1) → ℂ_[p]) (t : Fin n → padicInertiaSubgroup p → X.F) (H : Subgroup (padicInertiaSubgroup p)),
      IsOpen (H : Set (padicInertiaSubgroup p)) ∧ (∀ f, ∀ σ : X.H0, (σ : padicInertiaSubgroup p) ∈ H → t f σ ∈ M.V ∧
        X.ρ σ (y f) ∈ Cyc (t f σ * y f * (t f σ)⁻¹) ∧
        M.D (X.ρ σ (y f)) = (MvPowerSeries.C (inertiaCyclotomicCharVal p σ) * th p (M.ab (t f σ))) • M.D (y f) ∧
        ∀ j, form (z.c j) (M.ab (t f σ)) =
          chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • a f j - a f j) ∧
      independentEigensectionFamily z.β z.T (fun r => M.ab (M.b r)) (fun f => ∑ j, z.G.θ j * z.G.io (a f j))
        fun f r => onZ z.G.io z.β (M.D (y f) r) := by
  obtain ⟨-, act, c, up, U, hP, hX, hB, hcz, hG⟩ := ((hEx.2.2.2 X).2.2 M).2.2.2.2 z
  have eβ : beta p z.G.io z.G.θ c = z.β := funext fun a => by simp only [beta, PtAtEveryPrime.β, hcz]
  obtain ⟨a, t, H, hHo, hHU, hH⟩ := eucl_gal_atEveryPrime z hG hM hC
  obtain ⟨j, hj⟩ := exists_ringHom_iwasawa_to_line_atEveryPrime z
  obtain ⟨ρ0, h0, Ψ, hΨ⟩ := eucl_key_atEveryPrime M hM (y_rad hC) j _ (by rw [hj]; exact eucl_th_ne_atEveryPrime z hEx)
  obtain ⟨h1, h2⟩ := cusp_vectors_linearIndependent j h0 hΨ
  simp only [hj] at h0 h1 h2
  refine ⟨a, t, H, hHo, hH, eucl_exp_atEveryPrime z, fun f => ⟨fun r => eucl_hol_atEveryPrime z _, fun i => ?_⟩, fun f => ?_, h2,
    _, _, h0, eucl_hol_atEveryPrime z _, fun f r => eucl_hol_atEveryPrime z (Ψ f r), h1⟩
  · have h3 := hE (two_le_prime_cuspClasses_atEveryPrime X) M.d M.e M.R act c up U M.T (bare0_of_bareQ hB) H (M.D (y f)) 1 (fun σ => M.ab (t f σ)) (a f) hHo
      (fun σ hσ => by
        rw [pow_one, ← (hH f ⟨σ, hP.1 (hHU hσ)⟩ hσ).2.2.1]
        exact (hX.2.2.2.2 ⟨σ, hP.1 (hHU hσ)⟩ (hHU hσ) _ (y f).2).symm)
      (fun σ hσ k => by rw [hcz]; exact (hH f ⟨σ, hP.1 (hHU hσ)⟩ hσ).2.2.2 k) z.G.CC z.G.io z.G.θ i
    rw [eβ, Nat.cast_one] at h3
    refine Eq.trans ?_ h3
    exact congrArg (_ + ·) (congrFun ((eucl_grd_atEveryPrime z hGr).2.1 _
      ⟨1, one_ne_zero, by rw [one_smul]; exact Submodule.subset_span ⟨_, y_rad hC f, rfl⟩⟩) i)
  · rw [boundary_foxDerivative_eq_exp_sub_one_atEveryPrime z (y f).2, M.cap.2 _ (y_rad hC f), (eucl_exp_atEveryPrime z).cl.zero, expSeries_zero₅, sub_self]

theorem eucl_cls_atEveryPrime {U : Subgroup (padicInertiaSubgroup p)} (hU : z.Grp U) {σ : RingAut z.G.CC} {u : padicInertiaSubgroup p} (hu : u ∈ U)
    (hσ : z.G.IsIsometricAutomorphismOver σ u) {a : Fin (M.d + 1) → ℂ_[p]} {t : M.B}
    (ht : ∀ j, form (z.c j) t = chi p (u : padicAbsGaloisGroup p) * (u : padicAbsGaloisGroup p) • a j - a j) (x : z.G.CC)
    (hx : Eqv z.β (∑ j, z.G.θ j * z.G.io (a j)) x) :
    Eqv z.β (∑ j, z.G.θ j * z.G.io (a j)) (z.G.io (chi p u) * σ x) := by
  obtain ⟨b, rfl⟩ := hx
  obtain ⟨-, -, act, -, -, -, hP, -⟩ := M.ex
  obtain ⟨v, hv, rfl⟩ := hP.2.2.2.1 b
  have h2 := eucl_β_act_atEveryPrime z hU ⟨u, hU.2.1 hu⟩ hu hσ hv
  have h3 : z.G.io (chi p u) * σ (∑ j, z.G.θ j * z.G.io (a j)) = ∑ j, z.G.θ j * z.G.io (a j) + z.β t := by
    simp only [PtAtEveryPrime.β, ht, map_sum, map_mul, map_sub, hσ.2.1, hσ.2.2, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  refine ⟨t + M.ab (X.ρ ⟨u, hU.2.1 hu⟩ v), ?_⟩
  rw [map_add, mul_add, h3, add_assoc]
  exact congrArg _ ((congrArg _ h2).trans ((eucl_exp_atEveryPrime z).cl.add _ _).symm)

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃
