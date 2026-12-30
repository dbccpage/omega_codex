import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.NodeTowers.TwoForms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNode.Forms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.NodeTowers.WeightOneHomomorphisms

namespace AbsoluteGrothendieck.NodalSurfaceGroup.NodeTowers
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ Filter
open AbsoluteGrothendieck.L0 (chi Qb)
open AbsoluteGrothendieck.MarkedGraphOfGroups (IsPadicPower₄)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (BaseAtEveryPrime ArithAtEveryPrime)
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers (SurfaceWeightOneHomsAtEveryPrime closedSurfaceTowers_Gal_atEveryPrime)
open AbsoluteGrothendieck.ClosedSurfaceTowers.N (FinitelyRamifiedPretowerAtEveryPrime NodeAtEveryPrime closedSurfaceTowers_Om1_atEveryPrime)
open AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints (TwoAtEveryPrime)
open AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints.KY (exists_place_below_fixedField_atEveryPrime exists_moves_to_atEveryPrime moves_inv₃_atEveryPrime moves_mul₂_atEveryPrime moves_pow₂_atEveryPrime)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem tw_zero_atEveryPrime (T : FinitelyRamifiedPretowerAtEveryPrime A) {N : Subgroup X.F} (hN : IsOpen (N : Set X.F)) {w : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHomsAtEveryPrime A N)
    (h : T.IsDifferentialFormOf N w 0) {P : Place (Qb p) T.KK} {z : X.F} (hz : z ∈ N) (hP : T.MapsTowerPlaceTo z P P) : w z = 0 := by
  have hg := closedSurfaceTowers_Gal_atEveryPrime p X A T.toPre0AtEveryPrime N hN
  have := hg.1
  obtain ⟨ν, hν, -⟩ := (hg.2.2.2.2.2.1 P).2
  obtain ⟨b, hb⟩ := exists_place_below_fixedField_atEveryPrime (closedSurfaceTowers_Gal_atEveryPrime p) T.toPre0AtEveryPrime hN P
  obtain ⟨t, ht⟩ := exists_isUnif_thm b
  obtain ⟨g0, h0, h1⟩ := (((closedSurfaceTowers_Om1_atEveryPrime p X A T N hN).1 w hw).2 0 h).2.1
  obtain rfl : g0 = 0 := Subtype.ext h0
  have h3 := (h1 b P ν hb hν).2
  rw [dlog_resF_eq_zero_of_isRegularAt b ⟨t, ht, dx_ne_zero_of_uniformiser b ht, by simp⟩, map_zero] at h3
  exact tw_van X.hyp.1.2.2.1 hN ((hν.1 ν).1 (grp_self ν)).1 ((hν.1 z).2 ⟨hz, hP⟩) w hw.1 hw.2.1 h3.symm

theorem tw_two_atEveryPrime (T : FinitelyRamifiedPretowerAtEveryPrime A) {J : Type} [Finite J] (y : J → X.F) {g d : X.F} {m : ℕ} {N : Subgroup X.F}
    (hN : IsOpen (N : Set X.F)) {O : Place (Qb p) T.KK} (hO : T.MapsTowerPlaceTo g O O) (hd : d ∈ T.D)
    (hmk : ∀ σ : A.G1, ∃ (j : J) (t : X.F),
      IsPadicPower₄ p (y j) ((padicCyclotomicChar (σ : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p]) (t⁻¹ * A.ρ1 σ g * t))
    (h0 : g ^ m ∈ N) (h1 : (d * g * d⁻¹) ^ m ∈ N) (hl : ∀ r0 r1 : ℤ_[p], ∃ l : X.F → ℤ_[p], IsHom p N l ∧
      l (g ^ m) = r0 ∧ l ((d * g * d⁻¹) ^ m) = r1) : NodeAtEveryPrime T.toPre0AtEveryPrime ∧ TwoAtEveryPrime T.toPre0AtEveryPrime N := by
  obtain ⟨l1, a1, a2, -⟩ := hl 1 0
  obtain ⟨l2, b1, b2, b3⟩ := hl 0 1
  refine ⟨⟨O, g, fun e => ?_, hO⟩, ?_⟩
  · rw [e, one_pow, SecondMomentDistributions.MM.isHom_map_one₂ p a1] at a2
    exact zero_ne_one a2
  have hP := X.hyp.1.2.2.1
  have hχ : Continuous fun σ : A.G1 => ((padicCyclotomicChar (σ : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p]) :=
    padicCyclotomicChar_cont.comp continuous_subtype_val
  have e0 := tw_loc hP A.ρ1 A.cont _ hχ (by simp) y g hmk N hN
  have e1 := tw_loc hP A.ρ1 A.cont _ hχ (by simp) y (d * g * d⁻¹) (fun σ => by
    obtain ⟨j, t, ht⟩ := hmk σ
    refine ⟨j, A.ρ1 σ d * t, ?_⟩
    convert ht using 1
    rw [map_mul, map_mul, map_inv]
    group) N hN
  obtain ⟨U1, hU1⟩ := exists_openSubgroup_action_mapsTo_open p A.G1_open A.ρ1 A.cont N hN
  obtain ⟨U2, hU2⟩ := exists_openSubgroup_forall_of_eventually_nhds_one p A.G1 A.G1_open _ (e0.and e1)
  have hw := exists_weightOne_hom_with_values_atEveryPrime A N hN ![⟨_, h0⟩, ⟨_, h1⟩] (U1 ⊓ U2) fun σ hσ => ⟨hU1 σ hσ.1, fun i ψ c1 c2 => by
    obtain ⟨⟨u, k1, k2⟩, u', k3, k4⟩ := hU2 σ hσ.2
    fin_cases i
    · exact tw_val hN _ k1 k2 h0 ψ c1 c2
    · exact tw_val hN _ k3 k4 h1 ψ c1 c2⟩
  obtain ⟨w1, c1, c2⟩ := hw l1 a1
  obtain ⟨w2, d1, d2⟩ := hw l2 b1
  have v10 : w1 (g ^ m) = 1 := (c2 0).trans (by simp [a2])
  have v20 : w2 (g ^ m) = 0 := (d2 0).trans (by simp [b2])
  have v21 : w2 ((d * g * d⁻¹) ^ m) = 1 := (d2 1).trans (by simpa using congrArg (GaussFieldAbelConverse.zc p) b3)
  have := (closedSurfaceTowers_Gal_atEveryPrime p X A T.toPre0AtEveryPrime N hN).1
  have ho := (closedSurfaceTowers_Om1_atEveryPrime p X A T N hN).1
  obtain ⟨g1, hg1⟩ := (ho w1 c1).1.exists
  obtain ⟨g2, hg2⟩ := (ho w2 d1).1.exists
  obtain ⟨O', k1⟩ := exists_moves_to_atEveryPrime T.toPre0AtEveryPrime (T.D.inv_mem hd) O
  have k2 := moves_inv₃_atEveryPrime T.toPre0AtEveryPrime k1
  rw [inv_inv] at k2
  have k3 := moves_mul₂_atEveryPrime T.toPre0AtEveryPrime (moves_mul₂_atEveryPrime T.toPre0AtEveryPrime k1 hO) k2
  rw [← mul_assoc] at k3
  refine ⟨g1, ⟨w1, c1, hg1⟩, g2, ⟨w2, d1, hg2⟩, ?_⟩
  rw [LinearIndependent.pair_iff]
  intro s t hs
  have hs0 : s = 0 := by
    by_contra hn
    obtain ⟨q1, q2⟩ := ((ho w1 c1).2 g1 hg1).2.2.2.1 w2 d1 g2 hg2 (s⁻¹ * t)
    have : g1 + algebraMap (Qb p) T.KK (s⁻¹ * t) * g2 = 0 := by
      have := congrArg (fun z : T.KK => s⁻¹ • z) hs
      rw [← Algebra.smul_def]
      simpa [smul_smul, hn] using this
    rw [this] at q2
    simpa [v10, v20] using tw_zero_atEveryPrime T hN q1 q2 h0 (moves_pow₂_atEveryPrime T.toPre0AtEveryPrime hO m)
  refine ⟨hs0, ?_⟩
  by_contra hn
  rw [hs0, zero_smul, zero_add, smul_eq_zero] at hs
  rw [hs.resolve_left hn] at hg2
  exact one_ne_zero (v21.symm.trans (tw_zero_atEveryPrime T hN d1 hg2 h1 (moves_pow₂_atEveryPrime T.toPre0AtEveryPrime k3 m)))

end

end AbsoluteGrothendieck.NodalSurfaceGroup.NodeTowers
