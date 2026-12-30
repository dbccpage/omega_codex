import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalUnramified.ThirdPlace
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCM.FrobeniusApproximation

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical Pointwise
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open LocalGlobalTorsion LocalGlobalTorsion.AdmissibleCharacterExistence DerivedPatching.AbelianFunctionsCommutators

noncomputable section
namespace LocalGlobalTorsion.UnramifiedAdmissibleExistence
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F] {D : PGL2HeckeData F E}

theorem nocExU_holds : NocExU := by
  intro l _ ι E E' F _ _ D ρb ab c w₀ X θ R hP hb U Z hU
  have hcm := hP.res.bs.2.2
  have fd : FiniteDimensional ℚ F := hcm.fd
  obtain ⟨s, hs, hs'⟩ := ex_s hcm
  have hcj : ∀ g, g ∈ Gal F ↔ s * g * s⁻¹ ∈ Gal F := RankTwoModularityLifting.FiniteOrderCharacterChoice.conj_iff hcm hs hs'
  obtain ⟨h, hc, d1, d2⟩ := hP.res.big s hs hs'
  have hF := comm_le hc
  obtain ⟨Θ₁, a1, ⟨N₁, f1, l1⟩, t1⟩ := LocalGlobalTorsion.T.cft_holds F c.T.R (productRayClassChar c θ) hP.pc.fin
  obtain ⟨Θ₂, a2, ⟨N₂, f2, l2⟩, t2⟩ := LocalGlobalTorsion.T.cft_holds F _ (ray hU) (ray_fin hU)
  obtain ⟨hom, ⟨N₃, f3, l3⟩, -⟩ := hP.res.ovr
  obtain ⟨z, hz⟩ := ex_root (l := l) (Fact.out : l.Prime).pos
  obtain ⟨Bd, hBd⟩ := unr_fin (ray hU)
  have hzi : IsIntegral ℚ z := Algebra.IsIntegral.isIntegral z
  let N₄ : Fld := IntermediateField.adjoin ℚ {z}
  have f4 : FiniteDimensional ℚ N₄ := IntermediateField.adjoin.finiteDimensional hzi
  let K : Subgroup G := Gal N₁ ⊓ Gal N₂ ⊓ Gal N₃ ⊓ Gal N₄
  have hK : IsOpen (K : Set G) :=
    (((isOpen_Gal N₁).inter (isOpen_Gal N₂)).inter (isOpen_Gal N₃)).inter (isOpen_Gal N₄)
  obtain ⟨w, P, φ, hw, hne, o, hφ, k1, k2⟩ := near hcm (D.B ∪ X ∪ R ∪ Z ∪ Bd) hK hF s
  simp only [Finset.mem_union, not_or] at hw
  obtain ⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩ := hw
  have hx : φ⁻¹ ∈ Gal F := inv_mem hφ.1
  have hx' := (hcj _).1 hx
  have hh' := (hcj _).1 hF
  have cpp : cP (E := F) (cP (E := F) w) = w := AutomorphyLiftingStatement.cPl_cPl w
  have cB : cP (E := F) w ∉ D.B := fun e => b1 (cpp ▸ hP.ok.cj.1 _ e)
  have cX : cP (E := F) w ∉ X := fun e => b2 (cpp ▸ hP.xc _ e)
  have cR : cP (E := F) w ∉ R := fun e => b3 (cpp ▸ (hb.cj _ e).1)
  have sub := hP.ok.sub.2.2
  have o' : TameTaylorWilesSystems.Ov (cP (E := F) w) (s • P) := by
    have := TameTaylorWilesSystems.UnitaryDatumConstruction₂.liesOver_conjPlace_smul o hs hs'
    rwa [UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply] at this
  have f' : IsFrob F (s • P) (s * φ * s⁻¹) := AutomorphicRepresentationsGL.frob_conj AutomorphicRepresentationsGL.GaloisRepresentationBasics.satRes' fd hcj o.1 hφ
  have ei : (s * φ * s⁻¹)⁻¹ = s * φ⁻¹ * s⁻¹ := by group
  have e1 : c.eta θ w (D.ϖ w) = 1 := by
    rw [← productRayClassChar_loc]
    exact unif_one _ fd t1 o hφ ((lc_eq l1 hF hx k1.1.1.1).trans (hom_comm a1 hc))
      (productRayClassChar_unramified (hP.pc.unr w b2 fun e => b1 (sub e)) (hb.unr w b3)) _ (hP.ok.unif w)
  have e1' : c.eta θ (cP (E := F) w) (D.ϖ (cP (E := F) w)) = 1 := by
    rw [← productRayClassChar_loc]
    refine unif_one _ fd t1 o' f' ?_
      (productRayClassChar_unramified (hP.pc.unr _ cX fun e => cB (sub e)) (hb.unr _ cR)) _ (hP.ok.unif _)
    rw [ei]
    exact (lc_eq l1 hh' hx' k2.1.1.1).trans (hom_comm (hom_conj a1 hcj) hc)
  have e2 := unif_one _ fd t2 o hφ ((lc_eq l2 hF hx k1.1.1.2).trans (hom_units a2 hc)) (hBd w b5) _ (hP.ok.unif w)
  have hl : (l : Zb) ∉ P := fun e => b1 (sub (show (l : 𝓞 F) ∈ w.asIdeal by
    rw [← o.2]
    exact Ideal.mem_comap.2 (by simpa using e)))
  have fz : φ z = z := by
    have u : (h⁻¹ * φ⁻¹) z = z := (IntermediateField.mem_fixingSubgroup_iff _ _).1 k1.2 z
      (IntermediateField.subset_adjoin _ _ rfl)
    have hfix := fix_comm (Fact.out : l.Prime).pos hz hc
    have : φ⁻¹ z = z := by
      have e : φ⁻¹ = h * (h⁻¹ * φ⁻¹) := by group
      rw [e, AlgEquiv.mul_apply, u, hfix]
    calc φ z = φ (φ⁻¹ z) := by rw [this]
      _ = z := by rw [← AlgEquiv.mul_apply, mul_inv_cancel]; rfl
  have l3' : ∀ g ∈ Gal F, ∀ u ∈ Gal F, u ∈ Gal N₃ → ρb (g * u) = ρb g := fun g hg u hu hN => by
    rw [hom g hg u hu, l3 u hu hN, mul_one]
  have m1 : ρb φ⁻¹ = ρb h := lc_eq l3' hF hx k1.1.2
  have m2 : ρb (s * φ⁻¹ * s⁻¹) = ρb (s * h * s⁻¹) := lc_eq l3' hh' hx' k2.1.2
  have r1 := res_of hP w b1 hne P φ o hφ
  have r2 := res_of hP _ cB (by rw [cpp]; exact hne.symm) _ _ o' f'
  rw [m1] at r1
  rw [ei, m2] at r2
  obtain ⟨H, H1, H2⟩ := p4_res c θ w e1 e1' (q_one o hl hφ hz fz) r1 r2
  refine ⟨w, ?_, hne, ray_ex (y := (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (D.ϖ w)).2) ?_, q_one o hl hφ hz fz, H, H1, ?_⟩
  · simp only [Finset.mem_union, not_or]
    exact ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩
  · simpa [RC.loc, ray] using e2
  · rw [H2]
    exact mul_ne_zero (two_sub _ (det_one hom hc) d1)
      (two_sub _ (det_one (ρb := fun g => ρb (s * g * s⁻¹)) (hom_conj hom hcj) hc) d2)

end LocalGlobalTorsion.UnramifiedAdmissibleExistence
