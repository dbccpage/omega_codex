import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeFibres.ConjugateForms
import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Pointwise
open DworkFamily.St (Fld)
noncomputable section
namespace ArtinGaloisProofs.BaseChangeFibres
open ArtinGalois ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.InducedDatumApproximation ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.Par ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)

theorem baseChangeFibresFinite_of_restrictedInductionAutomorphic (hm : ArtinGalois.LocalGlobalCompatibilityInputs.Main) (hB : ArtinGalois.BaseChangeIntermediate.Base) (hops : ArtinGalois.E.Ops) (h53 : ArtinGalois.BaseChangeIntermediate.UnramifiedConstituentsMatch) (h3 : ArtinGalois.E.RestrictedInductionAutomorphic) :
    ArtinGalois.E.BaseChangeFibresFinite := by
  intro K K' M _ _ _ h h' hiK hgal hiM hbK hbM hgd
  letI := Top.alg h'
  haveI := isGalois_rat_of_galois_over_rat hgal
  intro P hP
  have hid : ∀ x : K, @algebraMap K K _ _ (Top.alg (le_refl K)) x = x := fun x => Subtype.ext rfl
  have hA : ∀ π : RamanujanSelberg.Form K, Sph π.φ → ∃ (k : ℕ) (f : Fin k → RamanujanSelberg.Form M), (∀ i, Sph (f i).φ) ∧
      EqAtAlmostAllPlaces (formFamilySum f) (res M (cuspFormDatum π)) := by
    intro π hπ
    obtain ⟨S, hS, hSe⟩ := h3 K K M le_rfl h' hiK hgal hiM hbK hbM hgd π hπ (hgd π hπ)
    refine ⟨S.r, S.f, hS.2, ae_symm ?_⟩
    rw [← datS_formFamilySum hS]
    refine ae_trans (ae_symm (res_ae' ?_)) hSe
    exact Eventually.of_forall fun v m _ => @ind_self _ _ _ (Top.alg (le_refl K)) hid (cuspFormDatum π) v m
  refine ⟨fibre hm.orth hm.lrs hm.one hB.dict hiK hiM hbK hbM hA P hP, ?_⟩
  obtain ⟨a, ε, r, hL⟩ := hm.llc.2.2.1
  refine conjugate hL (fun u => (hm.llc.2.1.1 (lf u)).2.2) hm.orth hm.lrs hm.one hB.dict hB.tw hm.norm hm.comp
    hops.1 hm.compTw hB.nearPar hiK hiM hbK hbM hA ?_ P hP
  intro π hπ
  obtain ⟨bad, hbad⟩ := h53 a ε r hL K K M le_rfl h' hiK hgal hiM hbK hbM hgd π hπ (hgd π hπ)
  refine ⟨bad, fun Sg hSg => ?_⟩
  obtain ⟨χ, hχn, hχ, hsep, hrest⟩ := hbad Sg hSg
  obtain ⟨φ', hφ'⟩ := par_exists hm.comp hops.1 hL π hπ
  letI algK := Top.alg (le_refl K)
  obtain ⟨φ, hφ⟩ := (hops.1 a ε r hL K K).2.1 φ'
  have hres := ((@hops.1 a ε r hL K M _ _ _ _ (Top.alg h')).1 φ φ).2.2.2.2
  obtain ⟨φM, hφM⟩ := hres
  obtain ⟨⟨S, X, hS, hX, hSe, hmult⟩, -⟩ := hrest φ' φ φM hφ' hφ hφM
  refine ⟨χ, hχn, hχ, hsep, S, X, φ, (ind_id_n hid hφ).trans hφ'.1.symm, hS, hX, ?_, fun l hl u hu => (hmult l hl u hu).2⟩
  refine ae_trans hSe ?_
  have e : EqAtAlmostAllPlaces (cuspFormDatum χ * ind K (cuspFormDatum π)) (cuspFormDatum χ * cuspFormDatum π) :=
    ae_mul (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun v m _ => ind_self hid (cuspFormDatum π) v m)
  exact @res_ae' ℚ _ _ K _ _ _ _ _ (@ind_ae' ℚ _ _ K _ _ _ _ _ e)

end ArtinGaloisProofs.BaseChangeFibres

theorem ArtinGalois.EN.baseChangeFibresReduction_holds : ArtinGalois.EN.BaseChangeFibresReduction := ArtinGaloisProofs.BaseChangeFibres.baseChangeFibresFinite_of_restrictedInductionAutomorphic
