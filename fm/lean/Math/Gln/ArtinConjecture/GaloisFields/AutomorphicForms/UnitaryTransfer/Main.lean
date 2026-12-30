import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryTransfer.ConductorInvariance
set_option autoImplicit false
open NumberField
noncomputable section
open scoped Classical
theorem ArtinGalois.GL.f_transfer_holds : ArtinGalois.GL.F_transfer := by
  unfold ArtinGalois.GL.F_transfer ArtinGalois.GL.Transfer
  intro hAD hSI hRL hSp hEC hUp p _ d1 d2 d3 κ _ Sf f₀ r₀ w₀ w₁ w₁' hκ hBase hw0 hw1 hC e₀ B _ _ _ _ _ C A F l π₀ σ₀ hOk
    e ϖ ψ₀ β θ π σ he hϖ hψ₀ hβ hθm hθ1 hθσ hCst hmlt hUT hSph
  obtain ⟨hUnr, hD, hHyp, hla, hpSf, -, -, -, hpw1, -, -, -, -, -, -, -, hyp291⟩ := hOk
  have hp : p = 2 * d3.b + 1 := d3.hb
  have hodd : Odd p := ⟨d3.b, by omega⟩
  have h1p : 1 < p := (Fact.out : p.Prime).one_lt
  have hp0 : 0 < p := by omega
  obtain ⟨w, hw⟩ := hD.ne
  obtain ⟨Pi, hPi⟩ := hUp d2.k B p C Sf A hUnr hodd h1p hD l π hCst.1 ⟨w, hw, σ w, hCst.2.2.2 w hw⟩
  obtain ⟨eG, φ, heG, hcusp, hsph, hrel, hsat, hinf, hopen⟩ := ArtinGaloisProofs.CuspidalIsomorphismTransfer.formOf hAD.2.2.2.2 hp0 Pi hPi.unit
  obtain ⟨σ', hσ'⟩ := hAD.2.1 d2.k p φ w₁ hcusp hsph
  have hw1' : w₁' = AutomorphyLiftingStatement.conjPlace d2.k w₁ := by
    rw [UnitarySimilitudeShimura.HeckePolynomialTransfer.cPl_eq]; exact ArtinGaloisProofs.g1true.conjPl_eq hC
  have hw1S := hpSf w₁ hpw1
  have hloc : ∀ v (hv : v ∉ Sf) (hc : AutomorphyLiftingStatement.conjPlace d2.k v ≠ v), AutomorphicRepresentationsGL.IsIsomorphicRep (σ v) (Pi.loc v) := by
    intro v hv hc
    obtain ⟨σ'', hc'', hl''⟩ := hPi.split v hv hc (F.ψ v hv)
    exact ArtinGaloisProofs.CuspidalIsomorphismTransfer.repIso_trans₇ (ArtinGaloisProofs.CuspidalIsomorphismTransfer.comp_uniq hD h1p F l hCst.1 hv hc (hCst.2.2.1 v hv hc) hc'')
      (UnitarySimilitudeShimura.HeckePolynomialTransfer.loc_iso hl'')
  have hsv : ∀ v ∉ Sf, v ≠ w₁ → v ≠ w₁' → (Pi.loc v).Sph := by
    intro v hv hv1 hv1'
    by_cases hc : AutomorphyLiftingStatement.conjPlace d2.k v = v
    · exact hPi.inert v hc ⟨_, hHyp v hc, hCst.2.1 v hc⟩
    · exact ArtinGaloisProofs.CuspidalIsomorphismTransfer.sph_iso (hloc v hv hc) (hSph v hv hc hv1 (by rw [← hw1']; exact hv1'))
  have hriso : AutomorphicRepresentationsGL.IsIsomorphicRep (ArtinGalois.GL.localGeneralLinearRep σ') (σ w₁) :=
    ArtinGaloisProofs.CuspidalIsomorphismTransfer.repIso_trans₇ (UnitarySimilitudeShimura.HeckePolynomialTransfer.loc_iso (ArtinGaloisProofs.CuspidalIsomorphismTransfer.isLoc_of_loc heG hrel hσ'))
      (ArtinGaloisProofs.CuspidalIsomorphismTransfer.repIso_symm_of_repIso (hloc w₁ hw1S.2 hw1S.1))
  have hinf' : ∀ τ, Pi.inf τ = (ArtinGalois.Data.stepWeights d3.b κ).map fun x : ℤ => (x : ℂ) :=
    ArtinGaloisProofs.CuspidalIsomorphismTransfer.inf_step hp hPi.wt hla
  have hI : ∀ τ, RamanujanSelberg.HasInfinitesimalCharacter τ φ ((ArtinGalois.Data.stepWeights d3.b κ).map fun x : ℤ => (x : ℂ)) := fun τ => by
    rw [← hinf' τ]; exact hinf τ
  let f : RamanujanSelberg.Form d2.k := ⟨p, (Fact.out : p.Prime).pos, φ, hcusp⟩
  have polarization_condition : ArtinGalois.Aut.Polarised f := by
    refine ⟨hsph, fun τ => ⟨_, hI τ, ArtinGaloisProofs.CuspidalIsomorphismTransfer.nodup_map_intCast_stepWeights _ _ hκ, fun z hz => ?_⟩, ?_⟩
    · obtain ⟨m, hm⟩ := ArtinGaloisProofs.CuspidalIsomorphismTransfer.exists_int_add_half_of_mem_stepWeights hz
      refine ⟨m, hm.trans ?_⟩
      rw [show ((2 * d3.b + 1 : ℕ) : ℂ) = (p : ℂ) from congrArg (fun n : ℕ => (n : ℂ)) hp.symm]
    · refine ArtinGaloisProofs.CuspidalIsomorphismTransfer.eventually_satake_conj_place_inv hp0 hPi.unit hPi.conjSelfDual₂ hsat (insert w₁ (insert w₁' Sf)) fun v hv => ?_
      simp only [Finset.mem_insert, not_or] at hv
      exact hsv v hv.2.2 hv.1 hv.2.1
  have hell1 : ArtinGalois.FieldTowers.Elliptic e w₁ f := by
    have hm : ArtinGalois.EllipticPrimeRank.mult e ϖ ψ₀ β σ' ≠ 0 := by
      rw [hθσ σ', ArtinGaloisProofs.CuspidalIsomorphismTransfer.multiplicity_eq_of_repIso (e - 1) θ hriso]; exact hmlt
    unfold ArtinGalois.EllipticPrimeRank.mult at hm
    obtain ⟨a, ha, ha0⟩ := ArtinGaloisProofs.CuspidalIsomorphismTransfer.ex_of_finrank hm
    exact ArtinGaloisProofs.CuspidalIsomorphismTransfer.ell_of hSp f hsph (hopen w₁) hσ' he hϖ hψ₀ hβ ha0 ha
  refine ⟨φ, hcusp, σ', fun w => AutomorphicTensorProduct.sat (Pi.loc w), Pi, ?_⟩
  refine ⟨hPi, polarization_condition, (hSI d2.k f d3.b κ hp hsph).1 hI, hσ', hriso, hell1,
    hEC d2.k f e w₁ w₁' polarization_condition (hopen w₁') hC hell1, hI, fun v hv => ?_, fun v hv hv1 hv1' => ?_⟩
  · obtain ⟨σv, hσv⟩ := hAD.2.1 d2.k p φ v hcusp hsph
    have hiso : AutomorphicRepresentationsGL.IsIsomorphicRep (σ v) (ArtinGalois.GL.localGeneralLinearRep σv) :=
      ArtinGaloisProofs.CuspidalIsomorphismTransfer.repIso_trans₇ (UnitarySimilitudeShimura.HeckePolynomialTransfer.loc_iso (hPi.div v hv (σ v) (hCst.2.2.2 v hv)))
        (ArtinGaloisProofs.CuspidalIsomorphismTransfer.repIso_symm_of_repIso (UnitarySimilitudeShimura.HeckePolynomialTransfer.loc_iso (ArtinGaloisProofs.CuspidalIsomorphismTransfer.isLoc_of_loc heG hrel hσv)))
    have hok := hyp291 v hv (σ v) (hUT v hv)
    exact ⟨⟨σv, hσv, ArtinGaloisProofs.CuspidalIsomorphismTransfer.sc_of hok.1 hiso⟩,
      ArtinGaloisProofs.CuspidalIsomorphismTransfer.condLe_of hSp f hsph (hopen v) hσv (ArtinGaloisProofs.CuspidalIsomorphismTransfer.conductorExponentLe_iso hiso hok.2)⟩
  · have h := hsv v hv hv1 hv1'
    exact ⟨hsat v h, h, rfl, fun hc => (ArtinGaloisProofs.CuspidalIsomorphismTransfer.sat_iso (hloc v hv hc)).symm⟩
