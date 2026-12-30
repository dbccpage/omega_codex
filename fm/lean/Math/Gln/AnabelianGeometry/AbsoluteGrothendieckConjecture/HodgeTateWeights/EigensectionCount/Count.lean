import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.EigensectionCount.PointEigensections
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LocalTheoremGenusZero

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.EigensectionCount
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71 AbsoluteGrothendieck.W71.Ch Filter Topology PowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem hy_congr_of_ev_eq {g h : ℕ} {G : GaussField₂ p g} {P Q : G.De → Fin h → ℤ_[p]} (hP : G.IsContinuousHomOnOpenSubgroup P)
    (e : G.HoldsOnOpenGaussSubgroup fun σ => P σ = Q σ) : G.hy Q = G.hy P := by
  obtain ⟨u, hu⟩ := ((etaExistsUnique_holds₂ p g h G).2.1 _ hP).1
  have h1 : G.IsEtaFormOf Q (G.hy P) := ⟨u, gaussField_eventually_mono (gaussField_eventually_and hu e) fun σ hσ => hσ.2 ▸ hσ.1⟩
  exact (etaExistsUnique_holds₂ p g h G).1 _ _ _ (Classical.epsilon_spec (p := G.IsEtaFormOf Q) ⟨_, h1⟩) h1

theorem sum_mul_hy_eq_sum_theta_mul_hy {g h : ℕ} {G : GaussField₂ p g} {P : G.De → Fin h → ℤ_[p]} {κ : Fin g → G.De → ℤ_[p]}
    {b : Fin h → G.CC} (hb : ∀ i, b i ∈ G.FF) (hP : G.IsContinuousHomOnOpenSubgroup P) (hκ : ∀ j, G.IsContinuousHomOnOpenSubgroup fun σ => ![κ j σ])
    (e : G.HoldsOnOpenGaussSubgroup fun σ => ∑ i, G.zp (P σ i) * b i = ∑ j, G.θ j * G.zp (κ j σ)) (k : Fin g) :
    ∑ i, b i * G.hy P i k = ∑ j, G.θ j * G.hy (fun σ => ![κ j σ]) 0 k := by
  obtain ⟨u, hu⟩ := ((etaExistsUnique_holds₂ p g h G).2.1 _ hP).1
  choose v hv using fun j => ((etaExistsUnique_holds₂ p g 1 G).2.1 _ (hκ j)).1
  have h1 := kummer_coefficients_unique (etaExistsUnique_holds₂ p) (c := fun σ => ∑ i, G.zp (P σ i) * b i)
    (ζ := fun k => (∑ i, b i * G.hy P i k) * G.θ k) (ζ' := fun k => (∑ j, G.θ j * G.hy (fun σ => ![κ j σ]) 0 k) * G.θ k)
    (u := ∑ i, b i * u i) (u' := ∑ j, G.θ j * v j 0) (gaussField_eventually_mono hu fun σ hσ => ⟨fun k => by
      simp only [map_mul, map_sum, hσ.1, σ.2.2 _ (hb _), σ.2.2 _ (theta_mem_baseField G _)], by
      simp only [map_mul, map_sum, σ.2.2 _ (hb _), ← Finset.sum_sub_distrib, ← mul_sub, ← hσ.2, Finset.sum_mul]
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1
      · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring⟩)
    (gaussField_eventually_mono (gaussField_eventually_and e (gaussField_eventually_forall_finset Finset.univ fun j _ => hv j)) fun σ hσ => ⟨fun k => by
      simp only [map_mul, map_sum, fun j => (hσ.2 j (Finset.mem_univ j)).1, σ.2.2 _ (theta_mem_baseField G _)], by
      have h2 := fun j => (hσ.2 j (Finset.mem_univ j)).2 0
      simp only [Matrix.cons_val_zero] at h2
      simp only [hσ.1, map_mul, map_sum, σ.2.2 _ (theta_mem_baseField G _), ← Finset.sum_sub_distrib, ← mul_sub, ← h2,
        Finset.sum_mul]
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [Finset.sum_comm (f := fun k j => G.θ j * G.hy (fun σ => ![κ j σ]) 0 k * G.θ k * G.zp (G.κ k σ))]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring⟩)
  exact mul_right_cancel₀ (gaussField_theta_ne_zero₂ k) (congrFun h1 k)

theorem dec_core (hO : SenMatrixExists p) (hP : SectionGivesEigensections p) (hS : KernelSolutionsBound) (hE : End_Cut p)
    (hC : Cls_Cut p) (hK : Kum_Cut p) (hL : Lat_Cut p) (hT : Sct_Cut p) (hQ : Pts_Cut p) (hZ : Sep_Cut p) :
    CoreStatement₂ p := by
  intro X A C
  classical
  obtain ⟨κ, hκ⟩ := hK X A C
  obtain ⟨act, ab, c, hPa, hHT, hc⟩ := hL X A C κ hκ
  obtain ⟨D, U, hF, hU⟩ := OpenGroupFoxCalculus.foxDerivationExists_holds p X.H0 X.F X.ρ X.proP X.act C.V C.V C.V_open C.R 0 C.b Fin.elim0
    ⟨le_rfl, C.free, fun k => k.elim0, fun y hy hn => absurd hy hn⟩ _ act ab hPa hPa.2.1
  obtain ⟨T, hB⟩ := hO (dec_three X) C.d 0 C.R act c Fin.elim0 U hHT hU
  let M : WeightOneQuotientModule X := ⟨C.V, C.d, C.R, C.b, act, ab, c, D, U, T, C.V_open, C.free, hPa, hF, hB⟩
  obtain ⟨G⟩ := (w71_Ex p).2.1 (C.d + 1)
  obtain ⟨io, hio, hinj⟩ := hQ X A C G
  have := (R.r_Gal p X A C.T.toPre0 C.V C.V_open).1
  obtain ⟨m, g, -, hg, -, -, hde⟩ := R.homDifferentialFormExists_holds p X A C.T C.V C.V_open
  have hκV : ∀ j, IsHom p C.V fun v => κ v j := fun j =>
    ⟨(hκ.1 j).1.mono (Set.subset_univ _), fun a _ b _ => (hκ.1 j).2 a trivial b trivial⟩
  obtain ⟨L, x0, F, hL0, D0, hLy, hD0, -, hDy⟩ := TowerFormsPoints.finiteSetInFiniteExtension_holds p (l0_parts p).towerFormsPoints_hypotheses_hold _ G (Finset.univ.image fun i => io i C.T.x) fun s hs => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨q, q0, q1, q2⟩ := (hio i).2.2.1
    refine ⟨q, q0, fun n => (Subfield.closure_le (t := G.FF)).mpr ?_ (q1 n), q2⟩
    rintro _ (⟨s, rfl⟩ | ⟨k, rfl⟩)
    · exact pointMap_io_mem_FF G _
    · exact theta_mem_baseField G k
  have hy : ∀ i, io i C.T.x ∈ L := fun i => hLy _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  choose! kk hkk using hDy
  set β := M.β G with eβ
  have hβκ : ∀ v ∈ C.V, β (ab v) = ∑ j, G.θ j * G.zp (κ v j) := fun v hv =>
    show ∑ j : Fin (C.d + 1), G.θ j * G.io (c j (toV p (ab v))) = _ from
      Finset.sum_congr rfl fun j _ => congrArg (fun t => G.θ j * G.io t) (hc v hv j)
  have hka : ∀ i q, C.IsEmbeddingCocycleNearOne G (io i) q → ∀ j, (G.IsContinuousHomOnOpenSubgroup fun σ => ![κ (q σ) j]) ∧ ∀ k,
      G.hy (fun σ => ![κ (q σ) j]) 0 k * G.θ k =
        (io i C.T.x - G.io (algebraMap (Qb p) ℂ_[p] (C.a j)))⁻¹ * D0 k (io i C.T.x) := fun i q hq j => by
    have h1 := hκ.2.2 j _ G (io i) q L x0 F hL0 D0 (hio i).1 (hio i).2.1 (hy i) hD0 hq
    refine ⟨h1.1, fun k => ?_⟩
    have h2 := h1.2 k
    simpa [GaussField₂.frm, (hio i).1 (C.a j)] using h2
  have hsec : ∀ i, ∃ q x w, C.IsEmbeddingCocycleNearOne G (io i) q ∧ (G.IsContinuousHomOnOpenSubgroup fun σ => ab (q σ)) ∧ M.Sec G q (kk (io i C.T.x)) x w := by
    intro i
    obtain ⟨L1, x1, F1, hL1, B, res, cc, b1, b2, b3, b4, b5, b6, b7⟩ :=
      hT X A C _ G (io i) act.G act.G_open (hio i).1 (hio i).2.2.1
    have S : dec_S B res C.V cc := ⟨b1, b2, b4, b5, b6⟩
    have hg1 := S.galoisHom_comp_cocycle C.V_open hPa.2.2.1
    obtain ⟨x, hx⟩ := hP X M G L1 x1 F1 hL1 B res cc b1 b2 b3 b4 b5 b6 fun k => by
      refine (sum_mul_hy_eq_sum_theta_mul_hy (fun i => dec_mem M G _) hg1 (fun j => (hka i _ b7 j).1)
        (gaussField_eventually_mono b7 fun σ hσ => (dec_lin M G _).symm.trans (hβκ _ hσ.1.2)) k).trans ?_
      refine (mul_eq_zero.mp ?_).resolve_right (gaussField_theta_ne_zero₂ k)
      simp only [Finset.sum_mul, mul_assoc, (hka i _ b7 _).2]
      simp only [← mul_assoc, ← Finset.sum_mul]
      exact mul_eq_zero_of_left (hio i).2.2.2 _
    obtain ⟨w, hw⟩ := hx (kk (io i C.T.x))
    exact ⟨_, x, w, b7, hg1, hw⟩
  choose q x w hq hqg hw using hsec
  obtain ⟨l0, l1, l2, -⟩ := pointMap_padicInt_linear (dec_lin M G)
  have hcl : holomorphicClosureProperties β := ⟨l0, l1, l2, fun r hr f g hf hg =>
    ⟨(holR_add_mul_derivative l1 r hr f g hf hg).1, (holR_add_mul_derivative l1 r hr f g hf hg).2.1, (holR_add_mul_derivative l1 r hr f g hf hg).2.2.1⟩⟩
  have hsame : ∀ i i', Eqv β (x i) (x i') → io i' C.T.x = io i C.T.x := by
    rintro i i' ⟨a, ha⟩
    have h1 : G.HoldsOnOpenGaussSubgroup fun σ => κ (q i σ) = κ (q i' σ) := gaussField_eventually_mono (gaussField_eventually_and (gaussField_eventually_and (hq i) (hq i'))
      (gaussField_eventually_and (hw i).2.2.1 (hw i').2.2.1)) fun σ hσ => funext fun j => by
        have h2 : ab (q i σ) = ab (q i' σ) := eq_of_beta_eq hcl (dec_inj M G) (by
          have h3 := hσ.2.2
          rw [ha, map_add, σ.2.2 _ (dec_mem M G a)] at h3
          have h4 := hσ.2.1
          change _ = -β (ab _) at h3 h4
          linear_combination h4 - h3)
        refine (AddMonoidHomClass.isometry_of_norm _ GaussFieldAbelConverse.GaloisRestriction.norm_zc₂).injective ?_
        rw [← hc _ hσ.1.1.1.2, ← hc _ hσ.1.2.1.2, h2]
    have h5 : ∀ j, (io i C.T.x - G.io (algebraMap (Qb p) ℂ_[p] (C.a j)))⁻¹ * D0 (kk (io i C.T.x)) (io i C.T.x) =
        (io i' C.T.x - G.io (algebraMap (Qb p) ℂ_[p] (C.a j)))⁻¹ * D0 (kk (io i C.T.x)) (io i' C.T.x) := fun j => by
      rw [← (hka i _ (hq i) j).2, ← (hka i' _ (hq i') j).2,
        hy_congr_of_ev_eq (Q := fun σ => ![κ (q i' σ) j]) (hka i _ (hq i) j).1 (gaussField_eventually_mono h1 fun σ hσ => by rw [hσ])]
    have hn : ∀ i j, io i C.T.x - G.io (algebraMap (Qb p) ℂ_[p] (C.a j)) ≠ 0 := fun i j h0 =>
      (hio i).2.1 (sub_eq_zero.mp h0 ▸ (G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩)
    have j1 : (⟨1, by have := C.d1; omega⟩ : Fin (C.d + 1)) ≠ 0 := by simp
    have h6 := h5 0
    have h7 := h5 ⟨1, by have := C.d1; omega⟩
    have h8 : G.io (algebraMap (Qb p) ℂ_[p] (C.a ⟨1, by have := C.d1; omega⟩)) -
        G.io (algebraMap (Qb p) ℂ_[p] (C.a 0)) ≠ 0 :=
      sub_ne_zero.mpr fun e => j1 (C.inj ((algebraMap (Qb p) ℂ_[p]).injective (G.io.injective e)))
    rw [inv_mul_eq_div, inv_mul_eq_div, div_eq_div_iff (hn _ _) (hn _ _)] at h6 h7
    have h9 := mul_left_cancel₀ h8 (show _ * D0 (kk (io i C.T.x)) (io i C.T.x) =
      _ * D0 (kk (io i C.T.x)) (io i' C.T.x) by linear_combination h6 - h7)
    refine mul_left_cancel₀ (hkk _ (hy i) (hio i).2.1) ?_
    rw [← h9] at h6
    linear_combination h6
  have hli : LinearIndependent G.CC fun i => es (-x i) • w i := Fintype.linearIndependent_iff.mpr fun e he i0 => by
    let S := Finset.univ.filter fun i => Eqv β (x i0) (x i)
    have h1 : ∀ r, ∑ i ∈ S, e i * constantCoeff (w i r) = 0 := fun r => by
      have h2 := hC G.CC G.io _ β G.io_norm (dec_lin M G) _ x (fun i => PowerSeries.C (e i) * w i r)
        (fun i => (holomorphicSubring hcl).mul_mem (hol_C₂ l0 _) ((hw i).1.1 r)) (by
          have := congrFun he r
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, smul_eq_C_mul, Pi.zero_apply] at this
          exact (Finset.sum_congr rfl fun i _ => by ring).trans this) (x i0) S (by simp [S])
      simpa using h2
    have h3 := hZ X A C _ G S (fun i => io i) (io i0 C.T.x) m g (fun i => e i) (hio i0).2.1
      (fun i => ⟨(hio i).1, hsame _ _ (Finset.mem_filter.mp i.2).2⟩) (fun i i' h => Subtype.ext (hinj _ _ h)) hg
      fun l hl => by
        obtain ⟨a, ha1, ha2⟩ := hde l hl
        refine ⟨a, ha2, (mul_eq_zero.mp ?_).resolve_right (hkk _ (hy i0) (hio i0).2.1)⟩
        have h4 := congrArg (fun t : Fin C.R → G.CC => ∑ r, t r * G.zp (l (C.b r))) (funext h1)
        simp only [Finset.sum_mul, zero_mul, Finset.sum_const_zero] at h4
        rw [Finset.sum_comm, ← Finset.sum_coe_sort S] at h4
        rw [← h4, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h5 := (ha1 _ G (io i) (q i) L x0 F hL0 D0 (hio i).1 (hio i).2.1 (hy i) hD0 (hq i)).2 (kk (io i C.T.x))
        have h6 := (hw i).2.2.2 l hl
        have h7 := hsame _ _ (Finset.mem_filter.mp i.2).2
        simp only [GaussField₂.frm, Fin.sum_univ_one, Matrix.cons_val_zero, map_one, one_mul] at h5
        simp only [mul_assoc, ← Finset.mul_sum]
        rw [← h7, ← h5]
        exact congrArg (e i * ·) h6.symm
    exact congrFun h3 ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, exponentEqv_refl hcl _⟩⟩
  have hc1 : ∀ y : G.CC, coeff 1 (es y - 1) = y := fun y => by simp [es, coeff_one]
  obtain ⟨h1, h2⟩ := hS G.CC C.R _ (M.RestrictedSenMatrix G) (fun r => es (β (M.δ r)) - 1) _
    (fun r => by rw [map_sub, eigensection_constantCoeff_es, map_one, sub_self]) (by
      by_contra hn
      push Not at hn
      simp only [hc1] at hn
      obtain ⟨v, hv1, hv2⟩ := hPa.2.2.2.1 (fun _ => 1)
      have h3 : ab v = 0 := funext fun i => by
        rw [dec_exp M (hPa.2.2.1 i) hv1]
        exact Finset.sum_eq_zero fun r _ => mul_eq_zero_of_right _ (congrFun (dec_inj M G _ (hn r)) i)
      exact one_ne_zero (congrFun (hv2.symm.trans h3) ⟨0, by omega⟩)) hli
    (fun i => funext fun r => by
      rw [thetaOperator_smul₂, (hw i).1.2, eigensection_derivative_es, Pi.smul_apply, smul_eq_mul, map_neg]
      ring)
    fun i => (dd_series_smul (β := β) (δ := M.δ) _ _).trans (mul_eq_zero_of_right _ (hw i).2.1)
  refine ⟨h1, fun e => ?_⟩
  obtain ⟨J, hJ⟩ := h2 e
  exact hE X M G J C.d1 fun a ha => hJ a (by simpa only [hc1] using ha)

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.EigensectionCount
