import Gln.ArtinConjecture.GaloisFields.Families.DescentComponent.HenselLiftStatement
import Gln.ArtinConjecture.GaloisFields.Families.DihedralFamily.QuadraticDatum
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.DescentLiesOver
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt)

theorem completion_extension_apply_eq_self {F : Fld} [NumberField F] (h : F ≤ F) {v : RamanujanSelberg.Pl F} (e : LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf v))
    (he : EOv h e) (y : (LocalCorrespondence.lf v).K) : e.f y = y :=
  congrFun (ArtinGaloisProofs.e_deg.eq_on (f := fun y => e.f y) (g := fun y => y) e.cont continuous_id (fun a => he a)) y

variable [CanP] {B : Base}

def lies (D : Datum B) (K1 K2 : Fld) [NumberField K1] [NumberField K2] (h1 : D.kF ≤ K1) (h1' : K1 ≤ D.K)
    (h2 : D.kF ≤ K2) (h2' : K2 ≤ D.K) (hr : Reach K1 K2) : DatumLiesOver (D.sub K1 h1 h1') (D.sub K2 h2 h2') where
  hF := le_refl D.F
  reach := hr
  hP v' := ⟨fun h => ⟨v', h, ArtinGaloisProofs.DescentQuadraticField.over_refl (F := D.F) v'⟩,
    fun ⟨_, hv, ho⟩ => (ArtinGaloisProofs.DescentQuadraticField.eq_of_over_self (F := D.F) ho).symm ▸ hv⟩
  ρ i := i
  hR := Filter.Eventually.of_forall fun n =>
    ⟨fun i => ⟨ArtinGaloisProofs.DescentQuadraticField.over_refl (F := D.F) _, ArtinGaloisProofs.DescentQuadraticField.over_refl (F := B.E ⊔ D.F) _⟩,
      fun i _ ho => ⟨i, rfl, ArtinGaloisProofs.DescentQuadraticField.eq_of_over_self (F := D.F) ho⟩,
      fun _ _ _ => inf_le_right,
      fun i e he => completion_extension_apply_eq_self (F := D.F) _ e he (D.unif i n),
      fun i y y' t t' hy ht ht' => by
        have e1 : y' = y := Subtype.ext (Subtype.ext hy)
        subst e1
        have e2 : t' = t := Units.ext (ht'.trans ht.symm)
        subst e2
        rfl⟩
  ν := MonoidHom.id (WeightGroup (D.sub K1 h1 h1') × Dg (D.sub K1 h1 h1'))
  cont := continuous_id
  νW := fun ⟨v', hv'⟩ ⟨v, hv⟩ e he x' x hx => by
    obtain ⟨hvv, hnm⟩ := ArtinGaloisProofs.DescentQuadraticField.completion_extension_over_id (F := D.F) _ e he
    subst hvv
    rw [hnm rfl] at hx
    have : x' = x := Units.ext (Subtype.ext hx)
    subst this
    rfl
  νD z := by
    refine Prod.ext rfl ?_
    refine congrArg Multiplicative.ofAdd (funext fun i => ?_)
    exact (by simp [Finset.sum_filter] : z i = ∑ i' : Fin D.r with i' = i, z i')

end ArtinGaloisProofs.DescentLiesOver

theorem ArtinGalois.Fam.SubfieldDescentStep.liesSub_holds : ArtinGalois.Fam.SubfieldDescentStep.LiesSub := by
  intro _ B D K1 K2 _ _ h1 h12 h2 l hc
  exact ⟨ArtinGaloisProofs.DescentLiesOver.lies D K1 K2 h1 (h12.trans h2) (h1.trans h12) h2
    (Relation.ReflTransGen.single ⟨l, hc⟩), fun g => rfl⟩
