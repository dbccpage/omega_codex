import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Tower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.AbelConverse.ClassCoboundary
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Persistence.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Persistence.VanishingClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Tower.ScalingLemmas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.LimitForm.Defs

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem gHom_comp_and_eta_restrict (hI : In p) {g g' : ℕ} (G : GaussField₂ p g) (G' : GaussField₂ p g') (ι : Fin g → Fin g') (hι : Function.Injective ι)
    (φ : G.CC →+* G'.CC) (hn : ∀ a, ‖φ a‖ = ‖a‖) (hio : ∀ a, φ (G.io a) = G'.io a)
    (hθ : ∀ j, φ (G.θ j) = G'.θ (ι j)) : ∃ π : G'.De →* G.De, (∀ τ a, φ ((π τ).1 a) = τ.1 (φ a)) ∧
      (∀ W : Subgroup G.De, G.HoldsOnOpenGaussSubgroup (· ∈ W) → G'.HoldsOnOpenGaussSubgroup (· ∈ W.comap π) ∧ (W.comap π).index ≤ W.index) ∧
      ∀ (h : ℕ) (P : G.De → Fin h → ℤ_[p]), G.IsContinuousHomOnOpenSubgroup P → G'.IsContinuousHomOnOpenSubgroup (fun τ => P (π τ)) ∧
        ∀ i b, G'.hy (fun τ => P (π τ)) i (ι b) = φ (G.hy P i b) := by
  have H := fun h => hI.hyN g g' h G G' 1 (fun l k => if l = ι k then 1 else 0) φ hn
    (fun a => (hio a).trans (congrArg G'.io (one_smul (padicAbsGaloisGroup p) a).symm))
    fun k => by rw [hθ, Finset.sum_eq_single (ι k) (fun l _ hl => by simp [hl]) (by simp)]; simp
  obtain ⟨π, hπ⟩ := (H 0).1
  have hmul : ∀ τ τ', π (τ * τ') = π τ * π τ' := fun τ τ' => Subtype.ext (RingEquiv.ext fun a => φ.injective (by
    change _ = φ ((π τ).1 ((π τ').1 a))
    rw [hπ, hπ, hπ]; rfl))
  refine ⟨MonoidHom.mk' π hmul, hπ, fun W hW => ⟨PointsSpecialisationsForms.Xr.gaussField_ev_comap G G' φ
    (PointsSpecialisationsForms.Xr.map_mem_FF_of_isometric G G' ⟨ι, hι⟩ φ hn hio hθ) π hπ hW, ?_⟩, fun h P hP => ⟨((H h).2 π hπ P hP).1, fun i b => ?_⟩⟩
  · rw [Subgroup.index_comap]
    exact (Subgroup.relIndex_le_of_le_right le_top (by
      rw [Subgroup.relIndex_top_right]; exact (hI.fld.1 g G W hW).1)).trans (by rw [Subgroup.relIndex_top_right])
  · have h1 := ((H h).2 π hπ P hP).2 i (ι b)
    have h2 : chi p 1 = 1 := by simp [chi]
    rw [h2, map_one, one_mul, Finset.sum_eq_single b (fun k _ hk => by simp [hι.eq_iff, Ne.symm hk]) (by simp)] at h1
    simpa using h1

theorem norm_eta_le_rpow_index (hI : In p) {g h : ℕ} (G : GaussField₂ p g) (W : Subgroup G.De) (P : G.De → Fin h → ℤ_[p]) (k N : ℕ)
    (hN : 0 < N) (hW : G.HoldsOnOpenGaussSubgroup (· ∈ W)) (hP : G.IsContinuousHomOnOpenSubgroup P) (ha : ∀ σ ∈ W, ∀ τ ∈ W, P (σ * τ) = P σ + P τ)
    (hd : ∀ σ ∈ W, ∀ i, (p : ℤ_[p]) ^ k ∣ (N : ℤ_[p]) * P σ i) (i : Fin h) (l : Fin g) :
    ‖G.hy P i l‖ ≤ (p : ℝ) ^ (9 * ((W.index : ℝ) - 1) - k + N) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  let π : (Fin h → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h → ℤ_[p]) := (N : ℤ_[p]) • LinearMap.id
  have hl := ((hI.hy g h G).2.1 P hP).2.2.2.1 h π
  have h1 := hI.fld.2 g h G W _ k hW hl.1 (fun σ hσ τ hτ => by simp only [ha σ hσ τ hτ, map_add])
    (fun σ hσ i => hd σ hσ i) i l
  have h2 : G.hy (fun σ => π (P σ)) i l = G.zp (N : ℤ_[p]) * G.hy P i l := by
    rw [hl.2, Finset.sum_eq_single i (fun k _ hk => by simp [π, Ne.symm hk]) (by simp)]
    simp [π]
  have h3 : (p : ℝ) ^ (-(N : ℝ)) ≤ ‖G.zp (N : ℤ_[p])‖ := by
    have e : ‖G.zp (N : ℤ_[p])‖ = ‖((N : ℤ) : ℤ_[p])‖ := by
      rw [GF.zp, RingHom.comp_apply, G.io_norm, GaussFieldAbelConverse.GaloisRestriction.norm_zc₂, Int.cast_natCast]
    rw [e, Real.rpow_neg hp0.le, Real.rpow_natCast, ← zpow_natCast, ← _root_.zpow_neg]
    by_contra hc
    have h4 := PadicInt.norm_int_le_pow_iff_dvd.1 (not_le.1 hc).le
    have h5 : p ^ N ∣ N := by exact_mod_cast h4
    exact absurd (Nat.le_of_dvd hN h5) (not_le.2 (Nat.lt_pow_self (Fact.out : p.Prime).one_lt))
  rw [h2, norm_mul] at h1
  have h6 := (mul_le_mul_of_nonneg_right h3 (norm_nonneg (G.hy P i l))).trans h1
  rw [Real.rpow_neg hp0.le, inv_mul_le_iff₀ (by positivity), ← Real.rpow_add hp0] at h6
  rwa [add_comm]

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Pp
end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem sectionBlock_deck_fixes_beta {X : Ctx p} {M : L0.Mod X} (z : Pt M) (σ : z.G.De) (a : M.B) : σ.1 (z.β a) = z.β a := by
  simp only [Pt.β, map_sum, map_mul, σ.2.2 _ (Yy.gaussField_theta_mem₂ _ _), σ.2.2 _ (Yy.io_mem_gaussField _ _)]

theorem eqv_beta_map₂ {X : Ctx p} {M : L0.Mod X} (z : Pt M) (σ : z.G.De) {x x' : z.G.CC} (h : Eqv z.β x x') :
    Eqv z.β (σ.1 x) (σ.1 x') := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨a, by rw [map_add, sectionBlock_deck_fixes_beta]⟩

def ppS {X : Ctx p} {M : L0.Mod X} (z : Pt M) (x : z.G.CC) : Subgroup z.G.De where
  carrier := {σ | Eqv z.β x (σ.1 x)}
  one_mem' := ⟨0, by
    have h0 : z.β 0 = 0 := by simpa using top_beta_add z 0 0
    rw [h0, add_zero]; rfl⟩
  mul_mem' := fun {σ τ} h1 h2 => top_eqv_trans (top_beta_add z) h1 (eqv_beta_map₂ z σ h2)
  inv_mem' := fun {σ} h => by
    have h1 := eqv_beta_map₂ z σ⁻¹ h
    have e : (σ⁻¹).1 (σ.1 x) = x := σ.1.symm_apply_apply x
    rw [e] at h1
    exact top_eqv_symm (top_beta_add z) h1

theorem classStabiliser_index_le_and_translation_add (hI : In p) {X : Ctx p} {M : L0.Mod X} (z : Pt M) (x : z.G.CC) (hx : z.Cl x) :
    z.G.HoldsOnOpenGaussSubgroup (· ∈ ppS z x) ∧ (ppS z x).index ≤ M.R ∧ z.G.IsContinuousHomOnOpenSubgroup (z.P x) ∧
      ∀ σ ∈ ppS z x, ∀ τ ∈ ppS z x, z.P x (σ * τ) = z.P x σ + z.P x τ := by
  classical
  obtain ⟨-, ⟨c, hc, hc'⟩, -, ⟨XX, hXX⟩, hsum, -, hx1, -, hx2⟩ := hI.cl X M z
  obtain ⟨hg, -, -, -, L, x0, F, hL, -, hfix, -⟩ := hx2 x hx
  have hβ := top_beta_add z
  refine ⟨?_, ?_, hg, fun σ hσ τ hτ => ?_⟩
  · obtain ⟨S, h1, h2⟩ := PointsSpecialisationsForms.Dx.gaussField_ev_fixes_of_genOver z.G hL
    exact ⟨S, h1, fun σ hσ => (hfix σ).1 (h2 σ hσ)⟩
  · have hex : ∀ σ : z.G.De, ∃ u : XX, Eqv z.β u.1 (σ.1 x) := fun σ => by
      obtain ⟨u, hu, e⟩ := hXX.2.2 (σ.1 x) (by unfold Pt.Cl; rw [(hx1 x).2.2.2.2 σ]; exact hx)
      exact ⟨⟨u, hu⟩, e⟩
    choose r hr using hex
    have hinj : Function.Injective fun c : z.G.De ⧸ ppS z x => r c.out := fun c c' e => by
      have e : r c.out = r c'.out := e
      have h1 := top_eqv_trans hβ (top_eqv_symm hβ (hr c.out)) (e ▸ hr c'.out)
      have h2 := eqv_beta_map₂ z c.out⁻¹ h1
      have e2 : (c.out⁻¹).1 (c.out.1 x) = x := c.out.1.symm_apply_apply x
      rw [e2] at h2
      rw [← c.out_eq, ← c'.out_eq]
      exact QuotientGroup.eq.2 h2
    have h3 := Nat.card_le_card_of_injective _ hinj
    rw [Nat.card_eq_finsetCard] at h3
    have h4 : XX.card ≤ ∑ x ∈ XX, z.m x := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun u hu => hXX.1 u hu
    have h5 := hsum XX hXX
    change Nat.card _ ≤ _
    omega
  · have hP : ∀ σ ∈ ppS z x, z.β (z.P x σ) = σ.1 x - x := fun σ ⟨a, ha⟩ =>
      Classical.epsilon_spec (p := fun a => z.β a = σ.1 x - x) ⟨a, by rw [ha]; ring⟩
    have h1 : z.β (z.P x (σ * τ) - (z.P x σ + z.P x τ)) = 0 := by
      have h2 := hβ (z.P x (σ * τ) - (z.P x σ + z.P x τ)) (z.P x σ + z.P x τ)
      have h3 := sectionBlock_deck_fixes_beta z σ (z.P x τ)
      rw [sub_add_cancel, hβ, hP _ (mul_mem hσ hτ), hP σ hσ] at h2
      rw [hP τ hτ, map_sub] at h3
      rw [hP τ hτ] at h2
      have e : (σ * τ).1 x = σ.1 (τ.1 x) := rfl
      rw [e] at h2
      linear_combination h3 - h2
    have h6 := hc' (z.P x (σ * τ) - (z.P x σ + z.P x τ))
    rw [h1, norm_zero] at h6
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by nlinarith [norm_nonneg (z.P x (σ * τ) - (z.P x σ + z.P x τ))]))

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Pp
end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ancestorEtaNearNegEta_of_towerStabiliserGroup (hI : In p) (hnl : LevelMatricesCocycle p) (hpr : PairsPermuteClasses p) (hb0 : AncestorLimitsBaseLevel p) (hcnt : OrbitCountBound p)
    (hqw : TowerStabiliserGroup p) : AncestorEtaNearNegEta p := by
  intro X A hG Φ hB a T f τ q hT hP hQ l
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hg := gHom_ab_comp_of_point hqw hG Φ a T f τ q hT hP hQ l
  obtain ⟨hfree, -, hW, -⟩ := hqw X A hG Φ a T f τ hT hP
  obtain ⟨W, hW1, hW2, hW3, hW4, -⟩ := hW q hQ l
  obtain ⟨m1, hm1⟩ := (hcnt X A hG Φ a).2.2 _ hP.2.2 hfree (l + 1)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, n13, n14, -, n16, n17, n18, n19⟩ := hnl X A Φ.toAp.toSc l
  obtain ⟨π, hπ, hπW, hπP⟩ := gHom_comp_and_eta_restrict hI (Φ.z 0).G (Φ.z l).G (Φ.ι0 l) n16 (Φ.φ0 l) n17 n18 n19
  obtain ⟨hA, hsum, -⟩ := hb0 X A Φ
  refine ⟨max m1 (l + 1), fun n hn x hx => ?_⟩
  obtain ⟨x', hx'⟩ : ∃ x', x' = ppA Φ l n x := ⟨_, rfl⟩
  have ha : Φ.IsAncestor₃ x l x' := hx' ▸ ancestor_iteratedAncestor l n x
  rw [← hx']
  have hR : l ≤ (Φ.M l).R := by
    have h1 := hsum l
    have h2 : Φ.m l x' ≤ ∑ u, Φ.m l u := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x')
    have h3 := (hA l x').2.2.2.1
    have h4 : (Φ.M 0).R - 1 ≠ 0 := fun h => by rw [h] at n13; omega
    have h5 := Nat.le_mul_of_pos_right ((Φ.V l).relIndex (Φ.V 0)) (Nat.pos_of_ne_zero h4)
    omega
  filter_upwards [pow_dvd_factorial_mul_translation_add_ab (q := q) hnl hpr hT hP l (l + n) (by omega) π hπ (hm1 _ (by omega)) x hx x' ha,
    (hA l x').2.2.2.2.1] with t ht hcl r b
  obtain ⟨s1, s2, s3, s4⟩ := classStabiliser_index_le_and_translation_add hI (Φ.zt t l) _ hcl
  obtain ⟨w1, w2⟩ := hπW W hW2
  obtain ⟨g1, g2⟩ := hπP _ _ hg
  obtain ⟨a1, a2⟩ := ((hI.hy _ _ (Φ.z l).G).2.1 ((Φ.zt t l).P (Φ.rep l x' t)) s3).2.2.1 _ g1
  obtain ⟨S, hS⟩ : ∃ S : Subgroup (Φ.z l).G.De, S = ppS (Φ.zt t l) (Φ.rep l x' t) := ⟨_, rfl⟩
  have s1' : (Φ.z l).G.HoldsOnOpenGaussSubgroup (· ∈ S) := hS ▸ s1
  have s2' : S.index ≤ (Φ.M l).R := hS ▸ s2
  have hev : (Φ.z l).G.HoldsOnOpenGaussSubgroup (· ∈ S ⊓ W.comap π) := by
    obtain ⟨U, u1, u2⟩ := PointsSpecialisationsForms.Dx.gaussField_ev_forall_fintype (Φ.z l).G (Q := fun (i : Bool) σ => σ ∈ if i then S else W.comap π)
      (fun i => by cases i; exacts [w1, s1'])
    exact ⟨U, u1, fun σ hσ => ⟨u2 σ hσ true, u2 σ hσ false⟩⟩
  have hb := norm_eta_le_rpow_index hI (Φ.z l).G (S ⊓ W.comap π) _ (Φ.k l) (Φ.M 0).R.factorial (Nat.factorial_pos _) hev a1
    (fun σ hσ σ' hσ' => by
      subst hS
      have e1 := s4 σ hσ.1 σ' hσ'.1
      funext i
      have e2 := (isHom_ab_apply₃ (Φ.M l) i).2 _ ((hW1 _).1 hσ.2).2 _ ((hW1 _).1 hσ'.2).2
      have e3 : (Φ.zt t l).P (Φ.rep l x' t) (σ * σ') i =
        (Φ.zt t l).P (Φ.rep l x' t) σ i + (Φ.zt t l).P (Φ.rep l x' t) σ' i := congrFun e1 i
      have e4 : (Φ.M l).ab (q (π (σ * σ'))) i = (Φ.M l).ab (q (π σ)) i + (Φ.M l).ab (q (π σ')) i := by
        rw [map_mul, hW4 _ hσ.2 _ hσ'.2]; exact e2
      exact (congrArg₂ (· + ·) e3 e4).trans (add_add_add_comm _ _ _ _))
    (fun σ hσ i => by
      subst hS
      exact ht σ ⟨hσ.1, (hW1 _).1 hσ.2⟩ i) r (Φ.ι0 l b)
  rw [a2, Pi.add_apply, Pi.add_apply, g2] at hb
  refine le_trans hb (Real.rpow_le_rpow_of_exponent_le hp.le ?_)
  have i1 : (S ⊓ W.comap π).index ≤ (Φ.M l).R ^ 2 :=
    Subgroup.index_inf_le.trans (by rw [sq]; exact Nat.mul_le_mul s2' (w2.trans hW3.le))
  have i2 : 9 * (Φ.M l).R ^ 2 + (Φ.M 0).R.factorial + (Φ.M l).R + 9 ≤ Φ.k l := hB l
  have i3 : 9 * (S ⊓ W.comap π).index + (Φ.M 0).R.factorial + l ≤ Φ.k l := by omega
  have i4 : (9 * (S ⊓ W.comap π).index + (Φ.M 0).R.factorial + l : ℝ) ≤ Φ.k l := by exact_mod_cast i3
  linarith

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Pp
end
