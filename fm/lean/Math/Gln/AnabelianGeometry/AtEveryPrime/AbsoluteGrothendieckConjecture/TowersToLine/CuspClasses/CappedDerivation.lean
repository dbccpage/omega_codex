import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.CappedDerivation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspGroups.AdditiveFunctionForm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspGroups.CappedGroupPreimage
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.Statement


namespace AbsoluteGrothendieck.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem eq_zero_of_forall_form_eq_zero_atEveryPrime (h : InAtEveryPrime p) {Y : CtxAtEveryPrime p} {M : ModAtEveryPrime Y} (z : PtAtEveryPrime M) (a : M.B) (ha : ∀ j, form (z.c j) a = 0) : a = 0 := by
  obtain ⟨e, he, h4⟩ := (h.cl Y M z).2.1
  have h5 := h4 a
  simp only [PtAtEveryPrime.β, ha, map_zero, mul_zero, Finset.sum_const_zero, norm_zero] at h5
  by_contra h7
  exact absurd h5 (not_le.mpr (mul_pos he (norm_pos_iff.mpr h7)))

theorem mem_of_twisted_coboundaries_atEveryPrime (h : InAtEveryPrime p) (htw : TwistedActionFiniteOrbitEqZeroAtEveryPrime₂ p) {Y : CtxAtEveryPrime p} {M M0 : ModAtEveryPrime Y} (z : PtAtEveryPrime M) (hf : M.IsFull) {k : ℕ}
    {W : Subgroup Y.F} (hW : M0.IsModPowerKernel k W) (hle : M.V ≤ W) {γ : Y.F} (hγ : γ ∈ M0.V) {H : Subgroup (padicInertiaSubgroup p)}
    (hH : z.Grp H) (a0 a1 : Fin (M.d + 1) → ℂ_[p]) (b0 : M.B) (hb : ∀ j, a0 j = a1 j + form (z.c j) b0)
    (hσ : ∀ σ : Y.H0, (σ : padicInertiaSubgroup p) ∈ H → ∃ c0 ∈ M.V, ∃ c1 ∈ M.V, c1 * γ = Y.ρ σ γ * c0 ∧ ∀ j,
      form (z.c j) (M.ab c0) = chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • a0 j - a0 j ∧
      form (z.c j) (M.ab c1) = chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • a1 j - a1 j) :
    γ ∈ W := by
  have hp : 2 ≤ p := by
    have h1 := (Fact.out : p.Prime).two_le
    have h2 : 2 ≤ p := Y.hyp.1.1
    omega
  have hle0 : M.V ≤ M0.V := fun v hv => ((hW v).mp (hle hv)).1
  obtain ⟨z0⟩ := ((h.ex.2.2.2 Y).2.2 M0).2.1
  obtain ⟨pr, hpr⟩ := ((h.ex.2.2.2 Y).2.2 M0).2.2.2.1 M hle0 hf
  obtain ⟨U0, hU0, -⟩ := (h.cl Y M0 z0).2.2.2.2.2.2.2.1
  obtain ⟨v0, hv0, rfl⟩ := CU.exists_mem_ab_eq₅_atEveryPrime M b0
  have hg : γ * v0 ∈ M0.V := M0.V.mul_mem hγ (hle0 hv0)
  have hfix : ∀ σ : Y.H0, (σ : padicInertiaSubgroup p) ∈ H ⊓ U0 → M0.ab (Y.ρ σ (γ * v0)) = M0.ab (γ * v0) := fun σ hs => by
    obtain ⟨c0, h0, c1, h1, h2, h3⟩ := hσ σ hs.1
    have hρ : Y.ρ σ v0 ∈ M.V := (hH.2.2.1 σ hs.1 v0).mpr hv0
    have hργ : Y.ρ σ γ ∈ M0.V := (hU0.2.2.1 σ hs.2 γ).mpr hγ
    have h4 : M.ab c1 + M.ab (Y.ρ σ v0) + -(M.ab c0 + M.ab v0) = 0 := eq_zero_of_forall_form_eq_zero_atEveryPrime h z _ fun j => by
      rw [form_apply_add, form_apply_add, form_apply_neg, form_apply_add, (h3 j).1, (h3 j).2, hH.2.2.2 σ hs.1 v0 hv0, hb,
        galois_smul_add]
      ring
    have h5 := congrArg pr h4
    rw [map_add, map_add, map_neg, map_add, map_zero, ← hpr _ h1, ← hpr _ hρ, ← hpr _ h0, ← hpr _ hv0] at h5
    have h6 := congrArg M0.ab h2
    rw [CU.ab_mul₃_atEveryPrime M0 (hle0 h1) hγ, CU.ab_mul₃_atEveryPrime M0 hργ (hle0 h0)] at h6
    rw [map_mul, CU.ab_mul₃_atEveryPrime M0 hργ (hle0 hρ), CU.ab_mul₃_atEveryPrime M0 hγ (hle0 hv0)]
    linear_combination h5 - h6
  have h0 : M0.ab (γ * v0) = 0 := eq_zero_of_forall_form_eq_zero_atEveryPrime h z0 _ fun j => by
    refine z0.G.io.injective ((htw hp _ z0.G (H ⊓ U0) _ 1 (hH.1.inter hU0.1) fun σ u hu => ?_).trans (map_zero _).symm)
    have h1 : ∀ i, z0.G.io (chi p (u i)) * σ i (z0.G.io (form (z0.c j) (M0.ab (γ * v0)))) =
        z0.G.io (form (z0.c j) (M0.ab (γ * v0))) := fun i => by
      have h2 := hU0.2.2.2 ⟨u i, hU0.2.1 (hu i).1.2⟩ (hu i).1.2 _ hg j
      rw [hfix _ (hu i).1] at h2
      rw [(hu i).2.2.1, ← map_mul, ← h2]
    exact ⟨0, 1, by decide, by rw [h1, h1]⟩
  have h1 : γ * v0 ∈ W := (hW _).mpr ⟨hg, fun i => by rw [h0]; exact dvd_zero _⟩
  simpa using W.mul_mem h1 (W.inv_mem (hle hv0))
variable {X Y : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {A' : ArithAtEveryPrime Y} {U : Subgroup X.F} {y0 : X.F} {π : X.F → Y.F}

theorem cap_map_eq_one_of_mem_cyc_conj_atEveryPrime (hc : CapAtEveryPrime A A' U y0 π) {f d : X.F} (hf : f ∈ U) (hd : d ∈ Cyc (f * y0 * f⁻¹)) : d ∈ U ∧ π d = 1 := by
  have h1 : d ∈ U := CU.cyc_le_of_isOpen_of_mem hc.1 (U.mul_mem (U.mul_mem hf hc.2.1) (U.inv_mem hf)) hd
  refine ⟨h1, (hc.2.2.2.2.2.1 d h1).mpr (Subgroup.topologicalClosure_mono ?_ hd)⟩
  rw [Subgroup.zpowers_le]
  exact Subgroup.subset_closure ⟨f, hf, rfl⟩

open AbsoluteGrothendieck.SenSplittingMarkedGroup in
theorem pair_capPreimage_atEveryPrime (hc : CapAtEveryPrime A A' U y0 π) {V' : Subgroup Y.F} {n : ℕ} {act : OpenInertiaAction p n} {ab : Y.F → Fin n → ℤ_[p]}
    (hP : Pair p Y.ρ V' act ab) : Pair p X.ρ (CU.capPreimageAtEveryPrime hc V') act fun v => ab (π v) := by
  have hH : Y.H0 ≤ X.H0 := hc.2.2.2.2.2.2.2.1
  have hk : ∀ σ : X.H0, (σ : padicInertiaSubgroup p) ∈ act.G → ∀ u ∈ CU.capPreimageAtEveryPrime hc V', X.ρ σ u ∈ CU.capPreimageAtEveryPrime hc V' := fun σ hσ u hu => by
    obtain ⟨h1, h2⟩ := CU.cap_map_action_atEveryPrime hc σ ⟨σ, hP.1 hσ⟩ rfl hu.1
    exact ⟨h1, by rw [h2]; exact (hP.2.1 _ hσ _).mpr hu.2⟩
  refine ⟨hP.1.trans hH, fun σ hσ u => ⟨fun hu => ?_, hk σ hσ u⟩, fun i => ⟨?_, fun a ha b hb => ?_⟩, fun a => ?_,
    fun σ hσ v hv i => ?_⟩
  · rw [← CU.action_inv_apply_action₂_atEveryPrime X σ u]
    exact hk σ⁻¹ (act.G.inv_mem hσ) _ hu
  · exact (hP.2.2.1 i).1.comp (hc.2.2.1.mono fun v hv => hv.1) fun v hv => hv.2
  · change ab (π (a * b)) i = _
    rw [hc.2.2.2.1 a ha.1 b hb.1]
    exact (hP.2.2.1 i).2 _ ha.2 _ hb.2
  · obtain ⟨v, hv, rfl⟩ := hP.2.2.2.1 a
    obtain ⟨u, hu, rfl⟩ := hc.2.2.2.2.1 v
    exact ⟨u, ⟨hu, hv⟩, rfl⟩
  · change ((ab (π (X.ρ σ v)) i : ℤ_[p]) : ℚ_[p]) = _
    rw [(CU.cap_map_action_atEveryPrime hc σ ⟨σ, hP.1 hσ⟩ rfl hv.1).2]
    exact hP.2.2.2.2 ⟨σ, hP.1 hσ⟩ hσ _ hv.2 i

theorem form_capPreimage_galois_equivariant_atEveryPrime (hc : CapAtEveryPrime A A' U y0 π) {M : ModAtEveryPrime Y} (z : PtAtEveryPrime M) (hz : z.Alg A') :
    ∃ U0 : Subgroup (padicAbsGaloisGroup p), IsOpen (U0 : Set (padicAbsGaloisGroup p)) ∧ ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U0 →
      ∀ v ∈ CU.capPreimageAtEveryPrime hc M.V, A.ρ1 u v ∈ CU.capPreimageAtEveryPrime hc M.V ∧ ∀ j, form (z.c j) (M.ab (π (A.ρ1 u v))) =
        chi p u * (u : padicAbsGaloisGroup p) • form (z.c j) (M.ab (π v)) := by
  obtain ⟨U0, h0, h1⟩ := hz
  refine ⟨U0 ⊓ A'.G1, h0.inter A'.G1_open, fun u hu v hv => ?_⟩
  obtain ⟨h2, h3⟩ := hc.2.2.2.2.2.2.2.2.2 u ⟨u, hu.2⟩ rfl v hv.1
  obtain ⟨h4, h5⟩ := h1 ⟨u, hu.2⟩ hu.1 _ hv.2
  exact ⟨⟨h2, h3 ▸ h4⟩, fun j => h3 ▸ h5 j⟩

open AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights in
theorem isFoxDerivationMatrix_cap_atEveryPrime (hc : CapAtEveryPrime A A' U y0 π) {V' : Subgroup Y.F} {n R q : ℕ} {act : OpenInertiaAction p n}
    {ab : Y.F → Fin n → ℤ_[p]} (hP : Pair p Y.ρ V' act ab) {b' : Fin R → V'} {D' : Y.F → Fin R → padicIntMvPowerSeries p n}
    {U' : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p n)}
    (hF' : IsFoxDerivationMatrix (R := R) (m := 0) p Y.ρ V' V' act ab b' Fin.elim0 D' U') {b : Fin (R + q) → CU.capPreimageAtEveryPrime hc V'}
    (hb : IsFreeProPBasis p (CU.capPreimageAtEveryPrime hc V') (R + q) b) (hb1 : ∀ i, π (b (Fin.castAdd q i)) = b' i)
    (hb2 : ∀ k, π (b (Fin.natAdd R k)) = 1) {D : X.F → Fin (R + q) → padicIntMvPowerSeries p n}
    {U1 : padicInertiaSubgroup p → Matrix (Fin (R + q)) (Fin (R + q)) (padicIntMvPowerSeries p n)}
    (hF : IsFoxDerivationMatrix (R := R + q) (m := 0) p X.ρ (CU.capPreimageAtEveryPrime hc V') (CU.capPreimageAtEveryPrime hc V') act (fun v => ab (π v)) b Fin.elim0 D U1)
    (σ : padicInertiaSubgroup p) (hσ : σ ∈ act.G) (v : Fin (R + q) → padicIntMvPowerSeries p n) (i : Fin R) :
    auxiliaryActionDatum p act U1 σ v (Fin.castAdd q i) = auxiliaryActionDatum p act U' σ (fun r => v (Fin.castAdd q r)) i := by
  have hP1 := pair_capPreimage_atEveryPrime hc hP
  have hD : ∀ r, D (b r) = Pi.single r 1 := hF.2.1
  have hD' : ∀ r, D' (b' r) = Pi.single r 1 := hF'.2.1
  have h1 : D' 1 = 0 := CU.foxDerivative_one₂ hP.2.2.1 hF'.1
  have hπ : Continuous fun u : CU.capPreimageAtEveryPrime hc V' => (⟨π u, u.2.2⟩ : V') :=
    (hc.2.2.1.comp_continuous continuous_subtype_val fun u : CU.capPreimageAtEveryPrime hc V' => u.2.1).subtype_mk _
  have hE : ∀ u : CU.capPreimageAtEveryPrime hc V', D u (Fin.castAdd q i) = D' (π u) i :=
    OpenGroupFoxCalculus.crossedMap_ext_of_basis hb (a := fun u => ab (π u)) (fun u w => OpenGroupFoxCalculus.abelianCoords_mul hP1.2.2.1 u.2 w.2)
      (fun k => OpenGroupFoxCalculus.isLocallyConstant_pi_fin fun j => (AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices.isLocallyConstant_toZModPow₃ k).comp_continuous (hP1.2.2.1 j).1.domRestrict)
      (E1 := fun u => D u (Fin.castAdd q i)) (E2 := fun u => D' (π u) i)
      (fun u w => congrFun (hF.1 u u.2 w w.2) _)
      (fun u w => by
        change D' (π (u * w)) i = _
        rw [hc.2.2.2.1 _ u.2.1 _ w.2.1]
        exact congrFun (hF'.1 _ u.2.2 _ w.2.2) i)
      (fun k => hF.2.2.2.1 k _) (fun k => (hF'.2.2.2.1 k i).comp_continuous hπ)
      fun r => by
        change D (b r) _ = D' (π (b r)) i
        refine Fin.addCases (fun r => ?_) (fun r => ?_) r
        · rw [hD, hb1, hD', Pi.single_apply, Pi.single_apply]
          simp [Fin.ext_iff]
        · rw [hD, hb2, h1, Pi.single_eq_of_ne (fun h => by
            have := congrArg Fin.val h
            simp at this
            omega)]
          rfl
  have hcol : ∀ r, U1 σ (Fin.castAdd q i) r = auxiliaryActionDatum p act U' σ (D' (π (b r))) i := fun r => by
    have h2 := hF.2.2.2.2 ⟨σ, hP1.1 hσ⟩ hσ _ (b r).2
    have h3 : auxiliaryActionDatum p act U1 σ (D (b r)) = fun i => U1 σ i r := by rw [hD]; exact OpenGroupFoxCalculus.omv_single_eq_column _ _ _ _
    have h4 := hF'.2.2.2.2 ⟨σ, hP.1 hσ⟩ hσ _ (b r).2.2
    rw [← (CU.cap_map_action_atEveryPrime hc ⟨σ, hP1.1 hσ⟩ ⟨σ, hP.1 hσ⟩ rfl (b r).2.1).2] at h4
    exact (congrFun (h2.trans h3) _).symm.trans ((hE ⟨_, (hP1.2.1 _ hσ _).mpr (b r).2⟩).trans (congrFun h4 i))
  have h0 : auxiliaryActionDatum p act U' σ 0 = 0 := by
    have := OpenGroupFoxCalculus.omv_smul_semilinear act U' σ 0 0
    rwa [OpenGroupFoxCalculus.openActionSubst_map_zero, zero_smul, zero_smul] at this
  change ∑ r, U1 σ (Fin.castAdd q i) r * _ = ∑ r, U' σ i r * _
  rw [Fin.sum_univ_add]
  simp only [hcol, hb1, hb2, h1, h0, hD', OpenGroupFoxCalculus.omv_single_eq_column, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]

end

end AbsoluteGrothendieck.TowerFormsPoints.KY
