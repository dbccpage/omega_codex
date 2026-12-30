import Gln.ArtinConjecture.GaloisFields.Families.DatumTransport.NormUniqueness
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.rks_nu
open ArtinGalois.Fam (Base Datum WeightGroup Dg atv EOv)
open LocalCorrespondence (lf)

section nu
variable {B : Base} {D D' : Datum B} (hF : D.F ≤ D'.F)

def Partner (v' : D'.P) : Prop := ∃ v : D.P, Nonempty {e : LocalCorrespondence.Ext (lf v.1) (lf v'.1) // EOv hF e}

abbrev UP (D : Datum B) : Type := ∀ v : D.P, (v.1.adicCompletionIntegers D.F)ˣ

def psi (v' : D'.P) : (v'.1.adicCompletionIntegers D'.F)ˣ →* UP D :=
  if hp : Partner hF v' then
    (MonoidHom.mulSingle (fun v : D.P => (v.1.adicCompletionIntegers D.F)ˣ) hp.choose).comp
      (Units.map (nmI hp.choose_spec.some.1))
  else 1

theorem psi_cont (v' : D'.P) : Continuous (psi hF v') := by
  unfold psi
  split_ifs with hp
  · exact (continuous_mulSingle _).comp (continuous_unitsMap_localIntegerNorm _)
  · exact continuous_const

theorem single_eq (v' : D'.P) (v0 v : D.P) (e0 : LocalCorrespondence.Ext (lf v0.1) (lf v'.1)) (he0 : EOv hF e0)
    (e : LocalCorrespondence.Ext (lf v.1) (lf v'.1)) (he : EOv hF e) (x' : (v'.1.adicCompletionIntegers D'.F)ˣ)
    (x : (v.1.adicCompletionIntegers D.F)ˣ)
    (hx : e.nm ((x' : v'.1.adicCompletionIntegers D'.F) : v'.1.adicCompletion D'.F) =
      (x : v.1.adicCompletionIntegers D.F)) :
    Pi.mulSingle (M := fun v : D.P => (v.1.adicCompletionIntegers D.F)ˣ) v0 (Units.map (nmI e0) x') = atv v x := by
  obtain rfl : v0 = v := Subtype.ext (place_unique hF e0 e he0 he)
  have hn := nm_eq_nm_of_eOv hF e0 e he0 he
  unfold atv
  congr 1
  refine Units.ext (Subtype.ext ?_)
  rw [Units.coe_map, coe_localIntegerNorm, hn, hx]

theorem psi_spec (v' : D'.P) (v : D.P) (e : LocalCorrespondence.Ext (lf v.1) (lf v'.1)) (he : EOv hF e)
    (x' : (v'.1.adicCompletionIntegers D'.F)ˣ) (x : (v.1.adicCompletionIntegers D.F)ˣ)
    (hx : e.nm ((x' : v'.1.adicCompletionIntegers D'.F) : v'.1.adicCompletion D'.F) =
      (x : v.1.adicCompletionIntegers D.F)) : psi hF v' x' = atv v x := by
  have hp : Partner hF v' := ⟨v, ⟨⟨e, he⟩⟩⟩
  unfold psi
  rw [dif_pos hp]
  exact single_eq hF v' _ v _ hp.choose_spec.some.2 e he x' x hx

def Phi : UP D' →* UP D := ∏ v' : D'.P, (psi hF v').comp (Pi.evalMonoidHom _ v')

theorem Phi_apply (x : UP D') : Phi hF x = ∏ v' : D'.P, psi hF v' (x v') := by
  unfold Phi
  rw [MonoidHom.finsetProd_apply]
  rfl

theorem Phi_cont : Continuous (Phi hF) := by
  have : (Phi hF : UP D' → UP D) = fun x => ∏ v' : D'.P, psi hF v' (x v') := funext (Phi_apply hF)
  rw [this]
  exact continuous_finsetProd _ fun v' _ => (psi_cont hF v').comp (continuous_apply v')

theorem Phi_localUnit (v' : D'.P) (x' : (v'.1.adicCompletionIntegers D'.F)ˣ) : Phi hF (atv v' x') = psi hF v' x' := by
  rw [Phi_apply, Finset.prod_eq_single v']
  · simp [atv]
  · intro b _ hb
    simp [atv, Pi.mulSingle_eq_of_ne hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

def nuW : WeightGroup D' →* WeightGroup D :=
  QuotientGroup.map _ _ (Phi hF) (fun x hx => by
    rw [Subgroup.mem_comap, CommGroup.mem_torsion]
    exact (Phi hF).isOfFinOrder ((CommGroup.mem_torsion _).1 hx))

theorem continuous_nuW : Continuous (nuW hF) := by
  refine (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 ?_
  have : (nuW hF ∘ QuotientGroup.mk) = (QuotientGroup.mk ∘ Phi hF : UP D' → WeightGroup D) := funext fun x => rfl
  rw [this]
  exact (QuotientGroup.isQuotientMap_mk _).continuous.comp (Phi_cont hF)


end nu
end ArtinGaloisProofs.rks_nu
