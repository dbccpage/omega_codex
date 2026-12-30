import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.TaylorExpansion.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.QuotientCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.ScalarReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.Connection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.NormalFormUniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionIdentities.Derivation

namespace AbsoluteGrothendieck.SenModuleBundle.GroupRingTaylorExpansion

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

def characterExpHom (χ : AddChar (padicRationalSpace p S.h) Cp) : Multiplicative (padicRationalSpace p S.h) →* S.PS where
  toFun a := C (χ a.toAdd) * S.expLin (S.lin a.toAdd)
  map_one' := by
    simp [aedeca_lin_zero, aedeca_expLin_zero]
  map_mul' a b := by
    rw [toAdd_mul, AddChar.map_add_eq_mul, aedeca_lin_add, aedeca_expLin_add, map_mul]
    ring

def groupRingTaylorHom (χ : AddChar (padicRationalSpace p S.h) Cp) : AddMonoidAlgebra S.PS (padicRationalSpace p S.h) →+* S.PS :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id S.PS) (characterExpHom S χ) (fun _ _ => Commute.all _ _)

theorem groupRingTaylorHom_single (χ : AddChar (padicRationalSpace p S.h) Cp) (a : padicRationalSpace p S.h) (f : S.PS) :
    groupRingTaylorHom S χ (AddMonoidAlgebra.single a f) = C (χ a) * S.expLin (S.lin a) * f := by
  rw [groupRingTaylorHom, AddMonoidAlgebra.liftNCRingHom_single]
  show f * (C (χ a) * S.expLin (S.lin a)) = _
  ring

theorem groupRingTaylorHom_rel (χ : AddChar (padicRationalSpace p S.h) Cp) (hχ : ∀ t ∈ S.T, χ t = 1) :
    Ideal.span S.rel ≤ RingHom.ker (groupRingTaylorHom S χ) := by
  rw [Ideal.span_le]
  rintro r ⟨t, ht, rfl⟩
  show groupRingTaylorHom S χ _ = 0
  rw [map_sub, groupRingTaylorHom_single, groupRingTaylorHom_single, hχ t ht, AddChar.map_zero_eq_one,
    aedeca_lin_zero, aedeca_expLin_zero]
  simp

def ainfTaylorHom (χ : AddChar (padicRationalSpace p S.h) Cp) (hχ : ∀ t ∈ S.T, χ t = 1) : S.Ainf →+* S.PS :=
  Ideal.Quotient.lift _ (groupRingTaylorHom S χ) fun _ hx => (RingHom.mem_ker).1 (groupRingTaylorHom_rel S χ hχ hx)

theorem ainfTaylorHom_mono (χ : AddChar (padicRationalSpace p S.h) Cp) (hχ : ∀ t ∈ S.T, χ t = 1)
    (a : padicRationalSpace p S.h) (f : S.PS) :
    ainfTaylorHom S χ hχ (S.mono a f) = C (χ a) * S.expLin (S.lin a) * f := by
  unfold W4Base.mono
  rw [ainfTaylorHom, Ideal.Quotient.lift_mk, groupRingTaylorHom_single]

theorem tayRep_eq (χ : AddChar (padicRationalSpace p S.h) Cp) (y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) :
    taylorExpansionOfRep S χ y = groupRingTaylorHom S χ y := by
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp [taylorExpansionOfRep]
  | add y z hy hz =>
    rw [map_add, ← hy, ← hz]
    unfold taylorExpansionOfRep
    rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)]
  | single a f =>
    rw [groupRingTaylorHom_single]
    unfold taylorExpansionOfRep
    rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]

theorem taylorExpansionAtChar_eq_ainfTaylorHom (χ : AddChar (padicRationalSpace p S.h) Cp) (hχ : ∀ t ∈ S.T, χ t = 1) (x : S.Ainf) :
    taylorExpansionAtChar S χ x = ainfTaylorHom S χ hχ x := by
  unfold taylorExpansionAtChar
  rw [tayRep_eq]
  conv_rhs => rw [← Ideal.Quotient.mk_out x]
  rfl

theorem taylorIndepOfRepresentative_holds : taylorIndepOfRepresentative S := by
  intro χ hχ y
  rw [taylorExpansionAtChar_eq_ainfTaylorHom S χ hχ, tayRep_eq, ainfTaylorHom, Ideal.Quotient.lift_mk]

theorem taylorExpansionRingHom_holds (L : LeafData S) (Y : leafFunctionData S L) : taylorExpansionRingHom S L Y := by
  intro χ hχ
  simp only [taylorExpansionAtChar_eq_ainfTaylorHom S χ hχ]
  refine ⟨fun x y => map_add _ _ _, fun x y => map_mul _ _ _, fun a f => ainfTaylorHom_mono S χ hχ a f,
    fun n x => ?_⟩
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz, mul_add]
  | single a f =>
    have hm : (Ideal.Quotient.mk (Ideal.span S.rel)) (AddMonoidAlgebra.single a f) = S.mono a f := rfl
    rw [hm, Y.levelDeriv_monomial, ainfTaylorHom_mono, ainfTaylorHom_mono]
    simp only [Derivation.leibniz, pderiv_C, AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionMapIdentities.pderiv_expLin, smul_eq_mul]
    simp only [W4Base.lin, Fin.cons_zero]
    ring

end

end AbsoluteGrothendieck.SenModuleBundle.GroupRingTaylorExpansion
