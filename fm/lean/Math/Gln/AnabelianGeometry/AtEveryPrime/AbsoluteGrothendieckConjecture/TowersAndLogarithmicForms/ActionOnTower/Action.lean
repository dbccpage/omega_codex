import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.Action
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.ActionOnFunctionFields

namespace AbsoluteGrothendieck.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

structure e3_Hyp_atEveryPrime (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) : Prop where
  gal : GaloisTheoryStatementAtEveryPrime p
  om : DifferentialOfCharacterAtEveryPrime p
  conj : ConjugationStatementAtEveryPrime p
  s82 : BranchedTowersHaveSameCurvesAtEveryPrime A

theorem e3_uniq_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) (hT : T.Tower) (ψ1 ψ2 : T.KK →+* T.KK)
    (h0 : ∀ s : Qb p, ψ1 (algebraMap (Qb p) T.KK s) = ψ2 (algebraMap (Qb p) T.KK s))
    (h1 : ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∀ w ∈ WeightOneHomomorphismsAtEveryPrime A V, ∀ w' ∈ WeightOneHomomorphismsAtEveryPrime A V,
      ψ1 (formRatio₂AtEveryPrime T.toPre0AtEveryPrime V w w') = ψ2 (formRatio₂AtEveryPrime T.toPre0AtEveryPrime V w w')) : ψ1 = ψ2 := by
  let S : IntermediateField (Qb p) T.KK := Subfield.toIntermediateField (RingHom.eqLocusField ψ1 ψ2) h0
  have hS : IntermediateField.adjoin (Qb p) (Set.range (e3_ι_atEveryPrime T.toPre0AtEveryPrime T.toPre0AtEveryPrime)) ≤ S := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact h1 i.1.1 i.2.1 i.1.2.1 i.2.2.1 i.1.2.2 i.2.2.2.1
  rw [e3_top_atEveryPrime hGal hOm T hT] at hS
  ext z
  exact hS IntermediateField.mem_top

section
variable (H : e3_Hyp_atEveryPrime X A) (T : PreAtEveryPrime A) (hT : T.Tower) (hB : T.Br)

def e3_ψ_atEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) : T.KK →+* T.KK := (e3_ex_atEveryPrime H.gal H.om H.conj T hT hB H.s82 f).choose

theorem e3_ψ_good_atEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) : e3_Good_atEveryPrime T.toPre0AtEveryPrime f (e3_ψ_atEveryPrime H T hT hB f) :=
  (e3_ex_atEveryPrime H.gal H.om H.conj T hT hB H.s82 f).choose_spec

theorem e3_ψ_mul_atEveryPrime (f g : ArithSemidirectProduct₂AtEveryPrime A) : e3_ψ_atEveryPrime H T hT hB (f * g) = (e3_ψ_atEveryPrime H T hT hB f).comp (e3_ψ_atEveryPrime H T hT hB g) := by
  apply e3_uniq_atEveryPrime H.gal H.om T hT
  · intro s
    rw [RingHom.comp_apply, (e3_ψ_good_atEveryPrime H T hT hB g).1, (e3_ψ_good_atEveryPrime H T hT hB f).1, (e3_ψ_good_atEveryPrime H T hT hB _).1,
      galoisComponent_mul₂_atEveryPrime, AlgEquiv.mul_apply]
  · intro V hV w hw w' hw'
    obtain ⟨hV1, hw1⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime H.conj T g hV hw
    obtain ⟨-, hw1'⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime H.conj T g hV hw'
    rw [RingHom.comp_apply, (e3_ψ_good_atEveryPrime H T hT hB g).2 V hV w hw w' hw',
      (e3_ψ_good_atEveryPrime H T hT hB f).2 _ hV1 _ hw1 _ hw1', (e3_ψ_good_atEveryPrime H T hT hB _).2 V hV w hw w' hw',
      conjugateSubgroup_mul₂_atEveryPrime, e3_tr_mul_atEveryPrime, e3_tr_mul_atEveryPrime]

theorem e3_ψ_one_atEveryPrime : e3_ψ_atEveryPrime H T hT hB 1 = RingHom.id T.KK := by
  apply e3_uniq_atEveryPrime H.gal H.om T hT
  · intro s
    rw [(e3_ψ_good_atEveryPrime H T hT hB 1).1, galoisComponent_one₂_atEveryPrime]; rfl
  · intro V hV w hw w' hw'
    rw [(e3_ψ_good_atEveryPrime H T hT hB 1).2 V hV w hw w' hw', conjugateSubgroup_one₂_atEveryPrime, e3_tr_one_atEveryPrime, e3_tr_one_atEveryPrime]; rfl

def e3_aut_atEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) : RingAut T.KK :=
  RingEquiv.ofRingHom (e3_ψ_atEveryPrime H T hT hB f) (e3_ψ_atEveryPrime H T hT hB f⁻¹)
    (by rw [← e3_ψ_mul_atEveryPrime, mul_inv_cancel, e3_ψ_one_atEveryPrime]) (by rw [← e3_ψ_mul_atEveryPrime, inv_mul_cancel, e3_ψ_one_atEveryPrime])

theorem e3_aut_apply_atEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) (z : T.KK) : e3_aut_atEveryPrime H T hT hB f z = e3_ψ_atEveryPrime H T hT hB f z := rfl

def e3_act_atEveryPrime : ArithSemidirectProduct₂AtEveryPrime A →* RingAut T.KK where
  toFun := e3_aut_atEveryPrime H T hT hB
  map_one' := by
    ext z; rw [e3_aut_apply_atEveryPrime, e3_ψ_one_atEveryPrime]; rfl
  map_mul' f g := by
    ext z
    rw [e3_aut_apply_atEveryPrime, e3_ψ_mul_atEveryPrime]; rfl

theorem e3_act_apply_atEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) (z : T.KK) : e3_act_atEveryPrime H T hT hB f z = e3_ψ_atEveryPrime H T hT hB f z := rfl

end

end

end AbsoluteGrothendieck.CrossedProductTowers.E3
