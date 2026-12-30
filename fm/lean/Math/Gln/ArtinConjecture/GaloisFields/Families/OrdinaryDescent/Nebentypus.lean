import Gln.ArtinConjecture.GaloisFields.Families.OrdinaryDescent.PlacesOverP
import Gln.ArtinConjecture.GaloisFields.Families.BlockPolynomials.DegreeOnePlaces
import Gln.ArtinConjecture.GaloisFields.LFunctions.FlickerIntegrals.WhittakerTransport
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.SplitPlaceOrdinarity
open ArtinGalois.Fam ArtinGalois.Fam.CyclicDescentOldform
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt Ql)
open LocalCorrespondence (lf)

section units
variable {F F' : Type} [Field F] [NumberField F] [Field F'] [NumberField F'] {v : RamanujanSelberg.Pl F} {v' : RamanujanSelberg.Pl F'}

theorem val_f (e : LocalCorrespondence.Ext (lf v) (lf v')) (hd : e.deg = 1) (x : (v.adicCompletionIntegers F)ˣ) :
    Valued.v (e.f ((x : v.adicCompletionIntegers F) : v.adicCompletion F)) = 1 :=
  ArtinGaloisProofs.F8_blocks.v_one.2 (by
    rw [ArtinGaloisProofs.a5_l5s.norm_f e hd]
    exact ArtinGaloisProofs.F8_blocks.v_one.1 (ArtinGaloisProofs.WeightGaloisAction.val_unit v x))

def iU (e : LocalCorrespondence.Ext (lf v) (lf v')) (hd : e.deg = 1) :
    (v.adicCompletionIntegers F)ˣ →* (v'.adicCompletionIntegers F')ˣ where
  toFun x := ArtinGaloisProofs.WeightGaloisAction.mkU v' _ (val_f e hd x)
  map_one' := Units.ext (Subtype.ext (by
    show e.f ((1 : v.adicCompletionIntegers F) : v.adicCompletion F) = 1
    rw [OneMemClass.coe_one, map_one]))
  map_mul' a b := Units.ext (Subtype.ext (by
    show e.f (((a * b : (v.adicCompletionIntegers F)ˣ) : v.adicCompletionIntegers F) : v.adicCompletion F) =
      e.f ((a : v.adicCompletionIntegers F) : v.adicCompletion F) * e.f ((b : v.adicCompletionIntegers F) : v.adicCompletion F)
    rw [Units.val_mul, MulMemClass.coe_mul, map_mul]))

theorem coe_iU_eq (e : LocalCorrespondence.Ext (lf v) (lf v')) (hd : e.deg = 1) (x : (v.adicCompletionIntegers F)ˣ) :
    ((iU e hd x : (v'.adicCompletionIntegers F')ˣ) : v'.adicCompletionIntegers F') =
      e.f ((x : v.adicCompletionIntegers F) : v.adicCompletion F) := rfl
end units

variable {B : Base} {D D' : Datum B}

@[instance_reducible] def fP (D : Datum B) : Fintype D.P := @Fintype.ofFinite _ (ArtinGaloisProofs.F8R_S.finite_P D)

theorem ex_above (L : DatumLiesOver D D') (v : D.P) : ∃ v' : D'.P, PlaceLiesAbove v'.1 v.1 := by
  obtain ⟨P, hP⟩ := ArtinGaloisProofs.F8T_form.ex_lies v.1
  obtain ⟨v', hv'⟩ := ArtinGaloisProofs.F13_zero.exists_place_under_of_le L.hF v.1 P hP.1 hP.2
  have ho : PlaceLiesAbove v' v.1 := ⟨P, hP.1, hv', hP.2⟩
  exact ⟨⟨v', (L.hP v').2 ⟨v.1, v.2, ho⟩⟩, ho⟩

def sel (L : DatumLiesOver D D') (v : D.P) : D'.P := (ex_above L v).choose

theorem ov_sel (L : DatumLiesOver D D') (v : D.P) : PlaceLiesAbove (sel L v).1 v.1 := (ex_above L v).choose_spec

def eF (L : DatumLiesOver D D') (v : D.P) : LocalCorrespondence.Ext (lf v.1) (lf (sel L v).1) :=
  (ArtinGaloisProofs.F8R_T.ext_exists L.hF v.1 _ (ov_sel L v)).choose

theorem eOv_eF (L : DatumLiesOver D D') (v : D.P) : EOv L.hF (eF L v) :=
  (ArtinGaloisProofs.F8R_T.ext_exists L.hF v.1 _ (ov_sel L v)).choose_spec

def Psi (L : DatumLiesOver D D') (hd : ∀ v, (eF L v).deg = 1) :
    (∀ v : D.P, (v.1.adicCompletionIntegers D.F)ˣ) →* (∀ v' : D'.P, (v'.1.adicCompletionIntegers D'.F)ˣ) :=
  letI := fP D
  ∏ v : D.P, (MonoidHom.mulSingle (fun v' : D'.P => (v'.1.adicCompletionIntegers D'.F)ˣ) (sel L v)).comp
    ((iU (eF L v) (hd v)).comp (Pi.evalMonoidHom (fun v : D.P => (v.1.adicCompletionIntegers D.F)ˣ) v))

theorem Psi_single (L : DatumLiesOver D D') (hd : ∀ v, (eF L v).deg = 1) (v : D.P) (x : (v.1.adicCompletionIntegers D.F)ˣ) :
    Psi L hd (atv v x) = atv (sel L v) (iU (eF L v) (hd v) x) := by
  letI := fP D
  unfold Psi
  rw [MonoidHom.finsetProd_apply]
  rw [Finset.prod_eq_single v]
  · simp [atv]
  · intro u _ hu
    simp [atv, Pi.mulSingle_eq_of_ne hu]
  · intro h
    exact absurd (Finset.mem_univ v) h

def mu0 (L : DatumLiesOver D D') (hd : ∀ v, (eF L v).deg = 1) (χ' : Arith D') :
    (∀ v : D.P, (v.1.adicCompletionIntegers D.F)ˣ) →* (Ql B.p)ˣ :=
  χ'.μ.comp ((QuotientGroup.mk' _).comp (Psi L hd))

theorem torsion_le_ker_mu0 (L : DatumLiesOver D D') (hd : ∀ v, (eF L v).deg = 1) (χ' : Arith D') :
    CommGroup.torsion (∀ v : D.P, (v.1.adicCompletionIntegers D.F)ˣ) ≤ (mu0 L hd χ').ker := by
  intro x hx
  rw [MonoidHom.mem_ker]
  have h1 : Psi L hd x ∈ CommGroup.torsion (∀ v' : D'.P, (v'.1.adicCompletionIntegers D'.F)ˣ) :=
    (CommGroup.mem_torsion _).2 (MonoidHom.isOfFinOrder _ ((CommGroup.mem_torsion _).1 hx))
  show χ'.μ (QuotientGroup.mk (Psi L hd x)) = 1
  rw [(QuotientGroup.eq_one_iff _).2 h1, map_one]

def mu (L : DatumLiesOver D D') (hd : ∀ v, (eF L v).deg = 1) (χ' : Arith D') : WeightGroup D →* (Ql B.p)ˣ :=
  QuotientGroup.lift _ (mu0 L hd χ') (torsion_le_ker_mu0 L hd χ')

theorem mu_mk (L : DatumLiesOver D D') (hd : ∀ v, (eF L v).deg = 1) (χ' : Arith D')
    (y : ∀ v : D.P, (v.1.adicCompletionIntegers D.F)ˣ) :
    mu L hd χ' (QuotientGroup.mk y) = χ'.μ (QuotientGroup.mk (Psi L hd y)) := rfl

theorem mu_range (L : DatumLiesOver D D') (hd : ∀ v, (eF L v).deg = 1) (χ' : Arith D') (x : WeightGroup D) :
    ∃ x' : WeightGroup D', mu L hd χ' x = χ'.μ x' := by
  induction x using QuotientGroup.induction_on with
  | H y => exact ⟨_, mu_mk L hd χ' y⟩

theorem mu_fin (L : DatumLiesOver D D') (hd : ∀ v, (eF L v).deg = 1) (χ' : Arith D') (hf : IsOfFinOrder χ'.μ) :
    IsOfFinOrder (mu L hd χ') := by
  obtain ⟨n, hn, hpow⟩ := hf.exists_pow_eq_one
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, MonoidHom.ext fun x => ?_⟩
  induction x using QuotientGroup.induction_on with
  | H y =>
    rw [MonoidHom.pow_apply, mu_mk, ← MonoidHom.pow_apply, hpow, MonoidHom.one_apply, MonoidHom.one_apply]

theorem atP_mu_eq_character (L : DatumLiesOver D D') (hd : ∀ v, (eF L v).deg = 1) (χ' : Arith D') (hm : ∀ τ, χ'.m τ = 0) (v : D.P)
    (x : (v.1.adicCompletionIntegers D.F)ˣ) :
    atP (mu L hd χ') v x = χ'.χ (sel L v) (iU (eF L v) (hd v) x) := by
  have h1 : atP (mu L hd χ') v x = χ'.μ (QuotientGroup.mk (atv (sel L v) (iU (eF L v) (hd v) x))) := by
    rw [← Psi_single]
    rfl
  rw [h1]
  apply Units.ext
  have q := χ'.eq (sel L v) (iU (eF L v) (hd v) x)
  simp only [hm, Nat.cast_zero, neg_zero, zpow_zero, finprod_one, mul_one] at q
  exact q

end ArtinGaloisProofs.SplitPlaceOrdinarity
