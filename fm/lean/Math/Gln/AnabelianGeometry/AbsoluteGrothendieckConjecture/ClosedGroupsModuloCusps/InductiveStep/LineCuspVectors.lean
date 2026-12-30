import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.EigensectionComparison
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.CuspSectionMultiplicities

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

section
variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R n : ℕ} {β : (Fin h → ℤ_[p]) → CC}
  {T0 T : Matrix (Fin R) (Fin R) (PowerSeries CC)} {δ : Fin R → Fin h → ℤ_[p]} {y : Fin n → CC}
  {w : Fin n → Fin R → PowerSeries CC}

theorem fam_of_mulVec_eq (H : independentEigensectionFamily β T0 δ y w) (e : ∀ f, T *ᵥ w f = T0 *ᵥ w f) : independentEigensectionFamily β T δ y w :=
  ⟨H.ex, fun f => ⟨(H.eig f).1, fun i => (congrArg (_ + ·) (congrFun (e f) i)).trans ((H.eig f).2 i)⟩,
    H.cyc, H.li, H.form⟩

theorem es_sub_one_dotProduct_eq_dd (β : (Fin h → ℤ_[p]) → CC) (δ : Fin R → Fin h → ℤ_[p]) (v : Fin R → PowerSeries CC) :
    (fun r => es (β (δ r)) - 1) ⬝ᵥ v = dd β δ v := dotProduct_comm _ _

theorem splitsAgreeingModSaturation_of (H : independentEigensectionFamily β T0 δ y w) (h0 : ∀ i j, Hol β (T0 i j)) {F : Subfield CC}
    (G : Grd F β T0 (fun r => es (β (δ r)) - 1) (Submodule.span (PowerSeries CC) (Set.range w)) T) :
    splitsAgreeingModSaturation β T0 T δ y w := by
  have e : ∀ f, T *ᵥ w f = T0 *ᵥ w f := fun f =>
    G.2.1 _ ⟨1, one_ne_zero, by rw [one_smul]; exact Submodule.subset_span ⟨f, rfl⟩⟩
  obtain ⟨x, u, -, hE, -⟩ := G.2.2.2.2.2
  exact ⟨fam_of_mulVec_eq H e, ⟨x, u, hE⟩,
    fun v hv => ⟨1, one_ne_zero, by rw [one_smul]; exact G.2.2.1 v (by rw [es_sub_one_dotProduct_eq_dd]; exact hv)⟩, e, h0⟩
end

section
variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC] [CharZero CC]
  [IsAlgClosed CC] {h : ℕ} {io : ℂ_[p] →+* CC} {b : (Fin h → ℤ_[p]) → CC}

theorem exp_of_lin (hio : ∀ c, ‖io c‖ = ‖c‖) (hlin : Lin io b) : exponentialProperties b := by
  obtain ⟨hops, -, -, -, -, -, hL3, hm, -⟩ := discFunctionProperties_holds₃ p CC io h b hio hlin
  obtain ⟨l0, l1, l2, -⟩ := pointMap_padicInt_linear hlin
  exact ⟨⟨l0, l1, l2, fun r hr f g hf hg =>
    ⟨(hops r hr f g hf hg).1, (hops r hr f g hf hg).2.1, (hops r hr f g hf hg).2.2.1⟩⟩, hL3, hm⟩

theorem hol_onS_of_tate (hio : ∀ c, ‖io c‖ = ‖c‖) (hlin : Lin io b) {f : padicComplexPowerSeries p h} (hf : Tate f) : Hol b (onS io b f) :=
  ((discFunctionProperties_holds₃ p CC io h b hio hlin).2.2.2.2.2.2.2.2.2 f hf).1

theorem hol_onZ_of_lin (hio : ∀ c, ‖io c‖ = ‖c‖) (hlin : Lin io b) (f : padicIntMvPowerSeries p h) : Hol b (onZ io b f) :=
  hol_onS_of_tate hio hlin fun _ hr => AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.u_int_tate f (le_trans (by positivity) hr.1) hr.2.1

theorem onZ_th_eq_es (hio : ∀ c, ‖io c‖ = ‖c‖) (hlin : Lin io b) (a : Fin h → ℤ_[p]) : onZ io b (th p a) = es (b a) :=
  (discFunctionProperties_holds₃ p CC io h b hio hlin).2.2.2.2.2.2.2.2.1 a

theorem es_ne_one_of_ne_zero {y : CC} (hy : y ≠ 0) : es y ≠ 1 := fun h => by
  have h1 := congrArg (PowerSeries.coeff 1) h
  simp only [AbsoluteGrothendieck.L0.es, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_one] at h1
  exact hy (by simpa using h1)
end

variable {X : Ctx p} {M : Mod X} {g n : ℕ} {α β : Fin g → M.V} {y : Fin n → M.V}

theorem tate_T_entry (M : Mod X) (i j : Fin M.R) : Tate (M.T i j) := by
  obtain ⟨-, -, act, c, up, U, -, -, -, _, _, _, _, -, hSen⟩ := M.ex
  exact fun r hr => hSen.2.2.1 r hr i j

theorem span_onZ_D_rad_eq_span_range (hC : CuspsOf X.x M.V y) {CC : Type} [NontriviallyNormedField CC] [CharZero CC]
    (io : ℂ_[p] →+* CC) (b : M.B → CC) :
    Submodule.span (PowerSeries CC) ((fun (v : X.F) (r : Fin M.R) => onZ io b (M.D v r)) '' (Rad X.x : Set X.F)) =
      Submodule.span (PowerSeries CC) (Set.range fun f r => onZ io b (M.D (y f) r)) := by
  have h := eucl_map_span hC (W72.Th.th_J io b)
  simpa only [W72.Th.th_J_eq] using h

theorem exists_fam_cusp_vectors_on_line (hEx : MarkedGroupDataExist₂ p) (hE : UnconditionalSenOperator.SenEigenvalueOfCoboundaryTwist p) (z : Pt M) (hM : MarkSys p α β y) (hC : CuspsOf X.x M.V y) :
    ∃ a : Fin n → Fin (M.d + 1) → ℂ_[p], ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
      [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (io : ℂ_[p] →+* CC) (θ : Fin (M.d + 1) → CC) (b : M.B → CC),
      (∀ c, ‖io c‖ = ‖c‖) → (∀ v, b v = ∑ j, θ j * io (form (z.c j) v)) → (∃ v, b v ≠ 0) →
      independentEigensectionFamily b (M.T.map (onS io b)) (fun r => M.ab (M.b r)) (fun f => ∑ j, θ j * io (a f j))
        fun f r => onZ io b (M.D (y f) r) := by
  obtain ⟨-, act, c, up, U, hP, hX, hB, hcz, hG⟩ := ((hEx.2.2.2 X).2.2 M).2.2.2.2 z
  obtain ⟨a, t, H, hHo, hHU, hH⟩ := eucl_gal z hG hM hC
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
  obtain ⟨ρ0, h0, Ψ, hΨ⟩ := eucl_key M hM (y_rad hC) j v0 (by rw [hj, hth]; exact es_ne_one_of_ne_zero hv0)
  obtain ⟨h1, h2⟩ := cusp_vectors_linearIndependent j h0 hΨ
  have h5 : ∀ f, dd b (fun r => M.ab (M.b r)) (fun r => onZ io b (M.D (y f) r)) = 0 := fun f => by
    have h := congrArg j (eucl_fund M (y f))
    rw [M.cap.2 _ (y_rad hC f), binomialMonomial_zero, sub_self, map_zero, map_sum] at h
    refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) h
    rw [map_mul, hj, ← hth, ← hj, ← map_one j, ← map_sub]
  simp only [hj] at h0 h1 h2
  refine ⟨exp_of_lin hio hlin, fun f => ⟨fun r => hol _, fun i => ?_⟩, h5, h2, _, _, h0, hol _,
    fun f r => hol (Ψ f r), h1⟩
  have h3 := hE (eucl_p3 X) M.d M.e M.R act c up U M.T (bare0_of_bareQ hB) H (M.D (y f)) 1 (fun σ => M.ab (t f σ)) (a f) hHo
    (fun σ hσ => by
      rw [pow_one, ← (hH f ⟨σ, hP.1 (hHU hσ)⟩ hσ).2.2.1]
      exact (hX.2.2.2.2 ⟨σ, hP.1 (hHU hσ)⟩ (hHU hσ) _ (y f).2).symm)
    (fun σ hσ k => by rw [hcz]; exact (hH f ⟨σ, hP.1 (hHU hσ)⟩ hσ).2.2.2 k) CC io θ i
  rw [eβ, Nat.cast_one] at h3
  exact h3

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
