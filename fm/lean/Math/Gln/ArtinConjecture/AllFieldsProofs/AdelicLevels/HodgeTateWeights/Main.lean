import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.WeightStep.Main
import Gln.ArtinConjecture.GaloisFields.RealGroups.InfinitesimalCharacterStep.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnramifiedCompatibility.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpanOfForm.Spherical
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpanOfForm.CuspidalRepresentation
import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.LocalComponentExistence
import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.LocalComponentUniqueness
import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.SatakeReciprocity
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.Chebotarev.ClassicalStatements
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open scoped NumberField
open NumberField DworkFamily.St
noncomputable section
namespace ArtinAllFieldsProofs.PolarisedHodgeTateWeights

theorem belAtt : ArtinGalois.AutomorphyLiftingGlobalData.UnramifiedSatakeCompatibility := by
  have x2 : ArtinGalois.TopN2.X2 := ArtinSoluble.X.d8.X2_holds
  have l2 : ArtinGalois.LocalGlobalInputs.Lent2 := ArtinSoluble.X.d8.Lent2_holds
  have lex : ArtinGalois.TopN.LocExists := ArtinGalois.TopN3.nLocEx2_holds x2 l2
  have lun : ArtinGalois.TopN.LocUnique := ArtinGalois.TopN2.localComponentsUniqueOf_holds x2
  have srec : ArtinGalois.TopN.SatRec := ArtinGalois.TopN3.nSatRec2_holds x2 l2
  have tc := ArtinGalois.AutomorphyLiftingGlobalData.toCusp_holds
  exact ArtinGalois.AutomorphyLiftingGlobalData.satakeCompatibilityOfSphericalCusp_holds ⟨x2.1, lex, lun, srec, tc⟩ (ArtinGalois.AutomorphyLiftingGlobalData.sphericalCuspFormOfToCusp_holds tc)

theorem inf_unique {k : Type} [Field k] [NumberField k] (f : RamanujanSelberg.Form k) {τ : k →+* ℂ} {l l' : Multiset ℂ}
    (h : RamanujanSelberg.HasInfinitesimalCharacter τ f.φ l) (h' : RamanujanSelberg.HasInfinitesimalCharacter τ f.φ l') : l = l' := by
  obtain ⟨π, -, hl⟩ := RamanujanSelberg.down k f
  exact (hl.2 τ l h).symm.trans (hl.2 τ l' h')

variable {p : ℕ} [Fact p.Prime]

theorem ht_all {n : ℕ} {F : Fld} {ρ : Rep p n} {P : Ideal Zb} {μ : (Qb →+* Ql p) → Multiset ℤ}
    (h : ∀ j : Qb →+* Ql p, Ind j P → IsDeRhamLocalRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j ρ) ∧ HasHodgeTateWeightMultiset (localGaloisSubgroup j F P) (pullbackToLocalGalois j ρ) 1 (μ j))
    {j : Qb →+* Ql p} (hj : Ind j P) (γ : Γ p) :
    HasHodgeTateWeightMultiset (localGaloisSubgroup j F P) (pullbackToLocalGalois j ρ) γ (μ (ArtinGaloisProofs.StepHodgeTateTransfer.cj γ j)) := by
  have h1 := h (ArtinGaloisProofs.StepHodgeTateTransfer.cj γ j) (ArtinGaloisProofs.StepHodgeTateTransfer.ind_conjEmbedding₂ γ hj)
  have hop : IsOpen ((localGaloisSubgroup j F P : Subgroup (Γ p)) : Set (Γ p)) := (h j hj).1.1.1
  have hmem : ∀ g ∈ localGaloisSubgroup j F P, γ⁻¹⁻¹ * g * γ⁻¹ ∈ localGaloisSubgroup (ArtinGaloisProofs.StepHodgeTateTransfer.cj γ j) F P := by
    intro g hg
    rw [inv_inv]
    show res (ArtinGaloisProofs.StepHodgeTateTransfer.cj γ j) (γ * g * γ⁻¹) ∈ DecompositionGroupAt P ⊓ Gal F
    rw [ArtinGaloisProofs.StepHodgeTateTransfer.res_conjEmbedding₃]
    exact hg
  have hconj : ∀ g ∈ localGaloisSubgroup j F P, pullbackToLocalGalois j ρ g =
      (1 : GL (Fin n) (Ql p)) * pullbackToLocalGalois (ArtinGaloisProofs.StepHodgeTateTransfer.cj γ j) ρ (γ⁻¹⁻¹ * g * γ⁻¹) * 1⁻¹ := by
    intro g _
    rw [inv_inv, inv_one, one_mul, mul_one]
    show ρ (res j g) = ρ (res (ArtinGaloisProofs.StepHodgeTateTransfer.cj γ j) (γ * g * γ⁻¹))
    rw [ArtinGaloisProofs.StepHodgeTateTransfer.res_conjEmbedding₃]
  have R := ((PadicHodge.local_admissibility_laws p).res n (localGaloisSubgroup (ArtinGaloisProofs.StepHodgeTateTransfer.cj γ j) F P) (localGaloisSubgroup j F P) (pullbackToLocalGalois (ArtinGaloisProofs.StepHodgeTateTransfer.cj γ j) ρ)
    (pullbackToLocalGalois j ρ) 1 γ⁻¹ hop hmem hconj).2.2.2.1 ((PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham n _ _ h1.1)
  exact (R.2 γ _).1 (by rw [mul_inv_cancel]; exact h1.2)

theorem main (k : Fld) [NumberField k] [IsCMField k] (ι : Ql p ≃+* ℂ) (f : RamanujanSelberg.Form k)
    (l : (k →+* ℂ) → Multiset ℤ) (ρ : Rep p f.n) (polarization_condition : ArtinGalois.Aut.Polarised f) (hw : ArtinGalois.FieldTowers.HasWeight l f)
    (hbel : ArtinGalois.Aut.Belongs ι f ρ) (j : Qb →+* Ql p) (P : Ideal Zb) (hmax : P.IsMaximal) (hp : (p : Zb) ∈ P)
    (hj : Ind j P) (γ : Γ p) :
    HasHodgeTateWeightMultiset (localGaloisSubgroup j k P) (pullbackToLocalGalois j ρ) γ
      ((l (ι.toRingHom.comp ((ArtinGaloisProofs.StepHodgeTateTransfer.cj γ j).comp (algebraMap k Qb)))).map Neg.neg) := by
  have hb := hbel
  unfold ArtinGalois.Aut.Belongs at hb
  obtain ⟨hsph, hrep, hss, -⟩ := hb
  have hatt : RegularReciprocity.St.AttachedAlmostEverywhere ι f.φ ((f.n : ℤ) - 1) ρ := by
    obtain ⟨B, hB⟩ := ArtinGaloisProofs.b1_b91.ev_off (K := k) hsph
    refine ⟨insert p B, fun Q v hQ hoff hv => ?_⟩
    have hpQ : (p : Zb) ∉ Q := hoff p (Finset.mem_insert_self _ _) (Fact.out)
    have hoffB : Off B Q := fun q hq hqp => hoff q (Finset.mem_insert_of_mem hq) hqp
    have hv' : v = ArtinGaloisProofs.b1_b91.pl k Q hQ :=
      IsDedekindDomain.HeightOneSpectrum.ext (hv.trans (ArtinGaloisProofs.b1_b91.asIdeal_pl_eq_under k Q hQ).symm)
    obtain ⟨a, ha⟩ := hB Q hQ hoffB
    rw [← hv'] at ha
    refine ⟨a, ha, ?_⟩
    have hsat : ArtinGalois.AutomorphyLiftingGlobalData.SatOf v f.φ a :=
      ⟨f.φ, Submodule.subset_span ⟨hsph, f.cusp, Filter.Eventually.of_forall fun _ _ h => h⟩, f.cusp.ne, ha⟩
    exact ((belAtt p k ι f ρ Q v a hbel hQ hv hsat).1 hpQ).2
  have hra : UnitaryTraceFormula.RegAlgTw f ((f.n : ℤ) - 1) := by
    intro τ
    obtain ⟨l', hl', hnd, -⟩ := polarization_condition.2.1 τ
    rw [inf_unique f hl' (hw τ)] at hnd
    refine ⟨_, hw τ, hnd, fun z hz => ?_⟩
    obtain ⟨m, -, rfl⟩ := Multiset.mem_map.1 hz
    exact ⟨m, by push_cast; ring⟩
  have hgeo : RegularReciprocity.St.GaloisRepresentationGeometric .dR := ArtinSoluble.X.d8.ReciprocityC_holds.1.1.2.1.2.2.2.2.2.1
  obtain ⟨μ, hRG, hWt⟩ := hgeo p k ι f ((f.n : ℤ) - 1) (Or.inr inferInstance) hra hsph ρ hrep hss hatt
  have hμ : μ (ArtinGaloisProofs.StepHodgeTateTransfer.cj γ j) =
      (l (ι.toRingHom.comp ((ArtinGaloisProofs.StepHodgeTateTransfer.cj γ j).comp (algebraMap k Qb)))).map Neg.neg := by
    have inj : Function.Injective (fun m : ℤ => -(m : ℂ)) := fun x y hxy => by
      have : (x : ℂ) = y := neg_injective hxy
      exact_mod_cast this
    have h2 := inf_unique f (hWt (ArtinGaloisProofs.StepHodgeTateTransfer.cj γ j)) (hw _)
    apply Multiset.map_injective inj
    rw [Multiset.map_map]
    refine Eq.trans ?_ (h2.trans (Multiset.map_congr rfl fun x _ => ?_))
    · apply Multiset.map_congr rfl
      intro m _
      push_cast
      ring
    · simp
  rw [← hμ]
  exact ht_all (fun j' hj' => (hRG.loc P hmax hp).2 j' hj') hj γ

end ArtinAllFieldsProofs.PolarisedHodgeTateWeights
