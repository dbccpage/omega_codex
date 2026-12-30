import Gln.Functoriality.SmallRank.LFunctions.UnitaryUnfolding.UnramifiedUniqueness
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.HeckeEigenvalueBound
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnramifiedFixedVectorUnique
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
theorem pureSectionUnfoldingIdentityAll₂ : PureSectionUnfoldingIdentityAll := by
  intro hB hL hJS E _ _ _ n κ ψ m σ0 ℒ hU hn hG hLf
  intro π descentField1 p S du hoff μ D hμ hD
  obtain ⟨hQ, hIwa, hWh, hSph1, hFl, hCSL, hSec, hRat, hMatG, h22a, h22b, h22c, h23b, h24, hProjectiveLineFourPlaces, hUnr, hExt, hS0⟩ := hL
  obtain ⟨hPl, hs, hEis, hSmV, hFlathDecomposition, hWhR, hGS, hEG, hEH, hyp149, hConv, hNv, hEnt, hUnf⟩ := hG
  have localCharacter_admissible_of_unramified : ∀ v, IsUnramifiedAdditiveDatum (ψ.at v) := hPl.2.2.2.2.2.2.1
  have hh : IsLocalHeightEquivariant E n := hGS.1
  have hG' : ∀ w, (π.loc w).Good ∧ AutomorphicRepresentationsGL.Generic (π.loc w) (ψ.loc w) := fun w =>
    ⟨((hGS.2.2 π descentField1 du).1 w).1, ((hGS.2.2 π descentField1 du).1 w).2.2⟩
  have hhv : ∀ v (a : LocalSiegelLevi n v) (b : Skew n (SemilocalCompletion v)) (k : LocalEvenUnitary n v), k ∈ UnitaryLift.EvenUnitaryIntegralPoints n v →
      UnitaryWhittaker.hv (UnitaryLift.mH a * UnitaryLift.nH b * k) = abA a := fun v a b k hk => by
    rw [(hh v a b k).1, ((hh v 1 0 1).2.2 k hk).2, mul_one]
  have sph : ∀ v, ∃ (fA : LocalEvenUnitary n v → FnL n v) (χ : ZZ (p.F v)), v ∉ S → SphericalLocalData ψ π p v du fA χ := fun v => by
    by_cases hv : v ∈ S
    · exact ⟨0, 0, fun h => absurd hv h⟩
    · obtain ⟨fA, χ, h⟩ := exists_sphericalLocalData p (hFl E n v (ψ.at v) hn (localCharacter_admissible_of_unramified v) (p.F v) ⊥)
        (hCSL E n v (ψ.at v) hn (localCharacter_admissible_of_unramified v) (p.F v) ⊥) (hSec E n v (ψ.at v) hn (localCharacter_admissible_of_unramified v) (p.F v) ⊥)
        (hIwa E n v (ψ.at v) hn (localCharacter_admissible_of_unramified v)) (hhv v) hG' (hoff v hv).1 (localCharacter_admissible_of_unramified v) (hoff v hv).2.1 (hoff v hv).2.2 du
      exact ⟨fA, χ, fun _ => h⟩
  choose fA χ hD' using sph
  obtain ⟨C, hC⟩ := RankinSelbergTheory.HeckeEigenvalueBound.crude_holds₂ E n π ⟨0, by simp, descentField1⟩
  obtain ⟨DN, hDN⟩ := hyp149.2.1 μ hμ
  obtain ⟨c, hc0, hEul⟩ := hEH μ DN hμ hDN
  obtain ⟨Xu, hXu⟩ := hUnf μ D DN hμ hD hDN
  set a : ℂ → V E → ℂ := fun s v => invAsaiLValueAtOne (yS du (yV (p.F v) (χ v) (p.Z v)) s) with ha_def
  have aB : ∀ s : ℂ, C + 2 ≤ s.re → ∀ v ∉ S, a s v ≠ 0 ∧ ‖a s v - 1‖ ≤ 3 * 2 ^ (n * n + n) * residueCardAbove v ^ (-2 : ℝ) :=
    fun s hs v hv => iAs_near fun w i => (norm_yS_le (y0_bd (hD' v hv) hC) du s w i).trans
      (Real.rpow_le_rpow_of_exponent_le (one_lt_placeResidueCard v).le (by linarith))
  refine ⟨fA, fun s => c * ∏' v : {v // v ∉ S}, a s v, max Xu (C + 2), fun v hv =>
    ⟨(hD' v hv).sec, (hD' v hv).one, (hD' v hv).sphericalInvariant, (hD' v hv).uniq⟩, fun s hs =>
    mul_ne_zero (by exact_mod_cast hc0.ne') (eulerProduct_ne_zero_and_tprod_inv (aB s ((le_max_right _ _).trans hs.le))).2.1, ?_⟩
  intro σ 𝒲 z hT hO WR W φ hOcc hφ hW𝒲 hWs hφW FR fv f hOF hLS hfA hf hp s hsX
  have hs1 : Xu < s.re := lt_of_le_of_lt (le_max_left _ _) hsX
  have hs2 : C + 2 ≤ s.re := (le_max_right _ _).trans hsX.le
  obtain ⟨-, hInt, hEq⟩ := hXu σ φ π du f hT.1 hφ descentField1 hf s hs1
  rw [hEq]
  obtain ⟨φ', hφ', h0, hh0, hWR⟩ := hOcc
  obtain ⟨φc, φΓ, -⟩ := hT.1.1.1 hφ'.1
  obtain ⟨f0, hf0, x0, hx0, hFR⟩ := hOF
  have me := hB.2.2.2.1 E _ _ (unitaryDatumG E n) hU
  have hwm : ∀ v, IsUnitaryWhittakerModel (ψ.at v) (𝒲 v) := hT.2.2.1.1
  have FLv := fun v => hFl E n v (ψ.at v) hn (localCharacter_admissible_of_unramified v) (p.F v) ⊥
  have whittakerProperty : ∀ v h, WhL (ψ.at v) (fv v h) := fun v h => by
    obtain ⟨Λ, hΛ⟩ := (FLv v).1
    exact (((FLv v).2 Λ hΛ du).good (p.Z v)).wh _ (UV_le_whittakerModelOverPlaces₂ p du v ((hLS.1 v).1 h))
  have sphW : ∀ᶠ v in cofinite, IsNormalizedSphericalOddUnitary (W v) := S.eventually_cofinite_notMem.mono fun v hv => hWs v hv
  set F : ∀ v : V E, LocalEvenUnitary n v → ℂ := fun v => LocalZetaIntegrand (W v) s (fv v) with hF_def
  have Fsph : ∀ v ∉ S, F v 1 = 1 ∧ ∀ k ∈ UnitaryLift.EvenUnitaryIntegralPoints n v, rt k (F v) = F v := fun v hv => by
    have D' := hD' v hv
    simp only [hF_def, hfA v hv]
    exact Fv_one_and_KH_invariant_of_isSph hh (hIwa E n v (ψ.at v) hn (localCharacter_admissible_of_unramified v)) (hWs v hv) ⟨⟨fun _ => trivial, D'.sec.2.1, D'.sec.2.2⟩, D'.sphericalInvariant⟩
      D'.one.1 s
  have Ffin : ∀ x ∈ FinitePartUnitaryNN E n, (Function.mulSupport fun v => F v (evenFinitePlaceProjection v x)).Finite := fun x hx =>
    Filter.eventually_cofinite.1 (((UnfoldingPlaceByPlace.ae_K x).and S.eventually_cofinite_notMem).mono fun v h => by
      have := congrFun ((Fsph v h.2).2 _ h.1) 1
      simp only [rt, one_mul] at this
      show F v (evenFinitePlaceProjection v x) = 1
      rw [this, (Fsph v h.2).1])
  have hb : ∀ v, ∀ j : FamilyBlockIndex (p.F v), ∀ Q ∈ ({(lf (p.F v) (ℒ.at σ v) j).P, (lf (p.F v) (ℒ.at σ v) j).Pd} :
      Set (Polynomial ℂ)), ∀ x, Q.eval x = 0 → qv j.1.1 ^ (-1 / 2 : ℝ) ≤ ‖x‖ := fun v j Q hQ x hx =>
    ((hLf.basic σ 𝒲 z hT j.1.1 _ j.2 _).2 Q hQ).2.2 x hx
  have pk : ∀ v ∉ S, _ := fun v hv => unr_pack hn (h23b E n v (ψ.at v) hn (localCharacter_admissible_of_unramified v)) (hSph1 E n v (ψ.at v) hn (localCharacter_admissible_of_unramified v))
    (hO v hv).1.1 (hD' v hv) (hO v hv).2.1 (hwm v) (hW𝒲 v) (hWs v hv) (hO v hv).1.2 (hb v) hC hs2
  have hZ : ∀ v ∉ S, doubleCosetIntegral (EvenUnitaryBorelRadical n _) (UnitaryLift.EvenUnitaryIntegralPoints n v) (F v) =
      a s v * (InverseLocalLFactor (p.F v) (ℒ.at σ v) (p.Z v) du s)⁻¹ := fun v hv => by
    rw [hF_def, intQ_Fv_eq_ZH, hfA v hv]; exact (pk v hv).2.2
  have aM := (eulerProduct_ne_zero_and_tprod_inv (aB s hs2)).1
  have LM := multipliable_inv_local_factor_and_tprod_ne_zero (S := S) (L := fun v => InverseLocalLFactor (p.F v) (ℒ.at σ v) (p.Z v) du s) (fun v hv => (pk v hv).1)
  have eL : ∏' v : {v // v ∉ S}, (InverseLocalLFactor (p.F v) (ℒ.at σ v) (p.Z v) du s)⁻¹ =
      if du then LSd ℒ p σ S s else PartialLFunctionProduct ℒ p σ S s := by
    cases du <;> rfl
  have eZR : ∫ y : ArchimedeanPartUnitaryNN E n, (βI E n y : ℝ) * fR WR FR s y.1 ∂haarAny _ = ArchimedeanZetaIntegral₂ WR FR s := by
    simp only [ArchimedeanZetaIntegral₂, zI, fR]; congr 1; funext y; ring
  by_cases hnd : (∃ y ∈ ArchimedeanPartUnitaryNN E n, fR WR FR s y ≠ 0) ∧ ∀ v, F v ≠ 0
  · obtain ⟨-, -, A, hA, hI⟩ := hEul (Phi ψ m φ f s) (fR WR FR s) F (fR_cont hs φc hWR hf0.1 hFR s)
      (fR_N hs me φΓ hWR hf0 hFR s) (fun v => continuous_Fv hh ((hwm v).1.2.2.1 _ (hW𝒲 v)) (hLS.1 v) s)
      (fun v => Fv_mul_left_of_mem_NH hh ((hwm v).2.1 _ (hW𝒲 v)) (hLS.1 v) (whittakerProperty v) s)
      (S.eventually_cofinite_notMem.mono fun v hv => Fsph v hv)
      (fun y hy x hx => phi_fac hs hGS hφW sphW hp hLS s hy hx) hInt hnd.1 hnd.2
    refine hI.trans ?_
    have eS : (∏ v ∈ S, doubleCosetIntegral (EvenUnitaryBorelRadical n (SemilocalCompletion v)) (UnitaryLift.EvenUnitaryIntegralPoints n v) (F v)) = ∏ v ∈ S, EvenUnitaryZetaIntegral (W v) (localHeightTwist s (fv v)) := rfl
    rw [eZR, euler_fin S hA hZ aM LM.1, eL, eS]
    ring
  · have h0 : (∀ y ∈ ArchimedeanPartUnitaryNN E n, fR WR FR s y = 0) ∨ ∃ v, ∀ h, F v h = 0 := by
      rcases not_and_or.1 hnd with h1 | h1
      · exact Or.inl fun y hy => by by_contra e; exact h1 ⟨y, hy, e⟩
      · push_neg at h1
        obtain ⟨v, hv⟩ := h1
        exact Or.inr ⟨v, fun h => congrFun hv h⟩
    rw [show (fun h => Wφ ψ m φ (emb h) * ((hH h : ℂ) ^ s * SectionWhittakerValue₂ ψ f h)) = fun _ => (0 : ℂ) from
      funext (phi_zero hs hGS hφW sphW hp hLS s Ffin h0), integral_zero]
    rcases h0 with h1 | ⟨v, hv⟩
    · have : ArchimedeanZetaIntegral₂ WR FR s = 0 := by
        rw [← eZR]
        simp only [show ∀ y : ArchimedeanPartUnitaryNN E n, fR WR FR s y.1 = 0 from fun y => h1 _ y.2, mul_zero, integral_zero]
      rw [this]; ring
    · have vS : v ∈ S := by
        by_contra h
        have := (Fsph v h).1
        rw [hv] at this; exact zero_ne_one this
      have : ∏ v ∈ S, EvenUnitaryZetaIntegral (W v) (localHeightTwist s (fv v)) = 0 := Finset.prod_eq_zero vS (by
        rw [← intQ_Fv_eq_ZH]
        have e : LocalZetaIntegrand (W v) s (fv v) = fun _ => 0 := funext hv
        rw [e]; simp [doubleCosetIntegral])
      rw [this]; ring
end UnitaryWhittaker.UnramifiedFixedVectorUnique
