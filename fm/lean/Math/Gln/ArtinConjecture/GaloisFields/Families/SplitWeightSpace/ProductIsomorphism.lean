import Gln.ArtinConjecture.GaloisFields.Families.SplitWeightSpace.ProductMap
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DegreeOneLocalUnits
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt)
open ArtinGalois.Fam
open LocalCorrespondence (lf)

variable [CanP] {B : Base} {D D' : Datum B} {A : F0 D} {A' : F0 D'} {f : ℕ} (Y : Cyc A A' f) (hS : Y.Spl)
include hS

theorem Lam_congr (v' : D'.P) (y : ZMod f → ArtinGaloisProofs.F8R_S.LocalUnitsProduct₂ D) (p q : ZMod f × D.P) (h : p = q) :
    Lam Y hS v' p.2 (y p.1 p.2) = Lam Y hS v' q.2 (y q.1 q.2) := by subst h; rfl

theorem single_congr (w : D.P) (a : (w.1.adicCompletionIntegers D.F)ˣ) (v1 v2 : D'.P) (h : v1 = v2) :
    (Pi.mulSingle v1 (Lam Y hS v1 w a) : ArtinGaloisProofs.F8R_S.LocalUnitsProduct₂ D') = Pi.mulSingle v2 (Lam Y hS v2 w a) := by
  subst h; rfl

variable [NeZero f] (hT : PlacesAboveFormTorsors Y)
include hT

theorem Rm_mulSingle_mulSingle (g : ZMod f) (w : D.P) (a : (w.1.adicCompletionIntegers D.F)ˣ) :
    LocalUnitsProductMap Y hS hT (Pi.mulSingle g (Pi.mulSingle w a : ArtinGaloisProofs.F8R_S.LocalUnitsProduct₂ D)) =
      Pi.mulSingle (eqv Y hS hT (g, w)) (Lam Y hS (eqv Y hS hT (g, w)) w a) := by
  funext v'
  show Lam Y hS v' ((eqv Y hS hT).symm v').2 ((Pi.mulSingle g (Pi.mulSingle w a : ArtinGaloisProofs.F8R_S.LocalUnitsProduct₂ D) :
    ZMod f → ArtinGaloisProofs.F8R_S.LocalUnitsProduct₂ D) ((eqv Y hS hT).symm v').1 ((eqv Y hS hT).symm v').2) = _
  by_cases hv : v' = eqv Y hS hT (g, w)
  · subst hv
    rw [Lam_congr Y hS _ (Pi.mulSingle g (Pi.mulSingle w a : ArtinGaloisProofs.F8R_S.LocalUnitsProduct₂ D)) _ (g, w) (Equiv.symm_apply_apply _ _)]
    simp
  · rw [Pi.mulSingle_eq_of_ne hv]
    have hne : (eqv Y hS hT).symm v' ≠ (g, w) := fun h => hv (by rw [← h, Equiv.apply_symm_apply])
    by_cases h1 : ((eqv Y hS hT).symm v').1 = g
    · have h2 : ((eqv Y hS hT).symm v').2 ≠ w := fun h2 => hne (Prod.ext h1 h2)
      rw [h1, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne h2, map_one]
    · rw [Pi.mulSingle_eq_of_ne h1, Pi.one_apply, map_one]

theorem psi_mk (g : ZMod f) (y : ArtinGaloisProofs.F8R_S.LocalUnitsProduct₂ D) :
    psi Y hS hT g (QuotientGroup.mk y) = QuotientGroup.mk (LocalUnitsProductMap Y hS hT (Pi.mulSingle g y)) := rfl

theorem Rb_mulSingle_eq_psi (g : ZMod f) (c : WeightGroup D) : Rb Y hS hT (Pi.mulSingle g c) = psi Y hS hT g c := by
  show ∏ h, psi Y hS hT h ((Pi.mulSingle g c : ZMod f → WeightGroup D) h) = _
  rw [Finset.prod_eq_single g (fun h _ hh => by rw [Pi.mulSingle_eq_of_ne hh, map_one])
    (fun hg => absurd (Finset.mem_univ g) hg), Pi.mulSingle_eq_same]

theorem Rb_mulSingle_mk_eq_mk_mulSingle (g : ZMod f) (w : D.P) (a : (w.1.adicCompletionIntegers D.F)ˣ) :
    Rb Y hS hT (Pi.mulSingle g (QuotientGroup.mk (Pi.mulSingle w a : ArtinGaloisProofs.F8R_S.LocalUnitsProduct₂ D))) =
      QuotientGroup.mk (Pi.mulSingle (eqv Y hS hT (g, w)) (Lam Y hS (eqv Y hS hT (g, w)) w a) :
        ArtinGaloisProofs.F8R_S.LocalUnitsProduct₂ D') := by
  rw [Rb_mulSingle_eq_psi, psi_mk, Rm_mulSingle_mulSingle]

theorem Rb_mk_eq_mk_Rm (y : ZMod f → ArtinGaloisProofs.F8R_S.LocalUnitsProduct₂ D) :
    Rb Y hS hT (fun g => (QuotientGroup.mk (y g) : WeightGroup D)) = QuotientGroup.mk (LocalUnitsProductMap Y hS hT y) := by
  show ∏ g, psi Y hS hT g (QuotientGroup.mk (y g)) = _
  simp only [psi_mk]
  have : ∀ g, (QuotientGroup.mk (LocalUnitsProductMap Y hS hT (Pi.mulSingle g (y g))) : WeightGroup D') =
      QuotientGroup.mk' (CommGroup.torsion (ArtinGaloisProofs.F8R_S.LocalUnitsProduct₂ D')) (LocalUnitsProductMap Y hS hT (Pi.mulSingle g (y g))) := fun g => rfl
  simp only [this]
  rw [← map_prod, ← map_prod, Finset.univ_prod_mulSingle]
  rfl

theorem Rm_apply_eq_Lam (y : ZMod f → ArtinGaloisProofs.F8R_S.LocalUnitsProduct₂ D) (v' : D'.P) :
    LocalUnitsProductMap Y hS hT y v' = Lam Y hS v' ((eqv Y hS hT).symm v').2 (y ((eqv Y hS hT).symm v').1 ((eqv Y hS hT).symm v').2) :=
  rfl

theorem isOfFinOrder_of_isOfFinOrder_Rm (y : ZMod f → ArtinGaloisProofs.F8R_S.LocalUnitsProduct₂ D) (hz : IsOfFinOrder (LocalUnitsProductMap Y hS hT y)) (g : ZMod f) (w : D.P) :
    IsOfFinOrder (y g w) := by
  have hc : ∀ v' : D'.P, IsOfFinOrder (y ((eqv Y hS hT).symm v').1 ((eqv Y hS hT).symm v').2) := fun v' => by
    have h1 : IsOfFinOrder (LocalUnitsProductMap Y hS hT y v') := by
      have := (Pi.evalMonoidHom (fun v' : D'.P => (v'.1.adicCompletionIntegers D'.F)ˣ) v').isOfFinOrder hz
      rwa [Pi.evalMonoidHom_apply] at this
    rw [Rm_apply_eq_Lam] at h1
    exact fin_of_inj (Lam Y hS v' ((eqv Y hS hT).symm v').2) (Lam_inj Y hS (eqv_ov' Y hS hT v'))
      (x := y ((eqv Y hS hT).symm v').1 ((eqv Y hS hT).symm v').2) h1
  have := hc (eqv Y hS hT (g, w))
  rwa [Equiv.symm_apply_apply] at this

theorem Rb_injective : Function.Injective (Rb Y hS hT) := by
  rw [injective_iff_map_eq_one]
  intro z hz
  choose y hy using fun g => QuotientGroup.mk_surjective (z g)
  have hz' : z = fun g => (QuotientGroup.mk (y g) : WeightGroup D) := funext fun g => (hy g).symm
  subst hz'
  rw [Rb_mk_eq_mk_Rm, QuotientGroup.eq_one_iff, CommGroup.mem_torsion] at hz
  have : Finite D.P := ArtinGaloisProofs.F8R_S.finite_P D
  funext g
  rw [Pi.one_apply, QuotientGroup.eq_one_iff, CommGroup.mem_torsion]
  exact pi_fin _ fun w => isOfFinOrder_of_isOfFinOrder_Rm Y hS hT y hz g w

theorem surjective_Rb : Function.Surjective (Rb Y hS hT) := by
  intro x
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
  haveI : Finite D'.P := ArtinGaloisProofs.F8R_S.finite_P D'
  haveI : Fintype D'.P := Fintype.ofFinite _
  have hmem : ∀ v' : D'.P, (QuotientGroup.mk (Pi.mulSingle v' (u v') : ArtinGaloisProofs.F8R_S.LocalUnitsProduct₂ D') : WeightGroup D') ∈
      (Rb Y hS hT).range := by
    intro v'
    obtain ⟨a, ha⟩ := Lam_surj Y hS (eqv_ov' Y hS hT v') (u v')
    refine ⟨Pi.mulSingle ((eqv Y hS hT).symm v').1
      (QuotientGroup.mk (Pi.mulSingle ((eqv Y hS hT).symm v').2 a : ArtinGaloisProofs.F8R_S.LocalUnitsProduct₂ D)), ?_⟩
    rw [Rb_mulSingle_mk_eq_mk_mulSingle]
    have he : eqv Y hS hT (((eqv Y hS hT).symm v').1, ((eqv Y hS hT).symm v').2) = v' := by
      rw [Prod.mk.eta, Equiv.apply_symm_apply]
    rw [single_congr Y hS _ a _ v' he, ha]
  show (QuotientGroup.mk u : WeightGroup D') ∈ (Rb Y hS hT).range
  rw [← Finset.univ_prod_mulSingle u]
  show QuotientGroup.mk' (CommGroup.torsion (ArtinGaloisProofs.F8R_S.LocalUnitsProduct₂ D')) (∏ v', Pi.mulSingle v' (u v')) ∈ _
  rw [map_prod]
  exact prod_mem fun v' _ => hmem v'

def Req : (ZMod f → WeightGroup D) ≃ₜ* WeightGroup D' :=
  { MulEquiv.ofBijective (Rb Y hS hT) ⟨Rb_injective Y hS hT, surjective_Rb Y hS hT⟩ with
    continuous_toFun := continuous_Rb Y hS hT
    continuous_invFun := by
      haveI := ArtinGaloisProofs.F8R_S.compactSpace_localUnitsProduct D
      haveI : CompactSpace (WeightGroup D) := Quotient.compactSpace
      obtain ⟨m, ⟨e⟩⟩ := (ArtinGaloisProofs.F8R_S.exists_weightGroup_equiv_padicInt_pi D').2
      haveI : T2Space (WeightGroup D') := e.toHomeomorph.symm.t2Space
      exact (continuous_Rb Y hS hT).continuous_symm_of_equiv_compact_to_t2
        (f := (MulEquiv.ofBijective (Rb Y hS hT) ⟨Rb_injective Y hS hT, surjective_Rb Y hS hT⟩).toEquiv) }

theorem Req_apply (z : ZMod f → WeightGroup D) : Req Y hS hT z = Rb Y hS hT z := rfl

end ArtinGaloisProofs.DegreeOneLocalUnits
