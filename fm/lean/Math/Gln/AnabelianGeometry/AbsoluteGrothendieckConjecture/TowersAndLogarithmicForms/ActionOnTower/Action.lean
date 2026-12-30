import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.ActionOnFunctionFields

namespace AbsoluteGrothendieck.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

structure e3_Hyp (X : Ctx p) (A : Arith X) : Prop where
  gal : GaloisTheoryStatement p
  om : DifferentialOfCharacter p
  conj : ConjugationStatement p
  s82 : BranchedTowersHaveSameCurves A

theorem e3_uniq (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T : Pre A) (hT : T.Tower) (ψ1 ψ2 : T.KK →+* T.KK)
    (h0 : ∀ s : Qb p, ψ1 (algebraMap (Qb p) T.KK s) = ψ2 (algebraMap (Qb p) T.KK s))
    (h1 : ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∀ w ∈ WeightOneHomomorphisms A V, ∀ w' ∈ WeightOneHomomorphisms A V,
      ψ1 (formRatio₂ T.toPre0 V w w') = ψ2 (formRatio₂ T.toPre0 V w w')) : ψ1 = ψ2 := by
  let S : IntermediateField (Qb p) T.KK := Subfield.toIntermediateField (RingHom.eqLocusField ψ1 ψ2) h0
  have hS : IntermediateField.adjoin (Qb p) (Set.range (e3_ι T.toPre0 T.toPre0)) ≤ S := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact h1 i.1.1 i.2.1 i.1.2.1 i.2.2.1 i.1.2.2 i.2.2.2.1
  rw [e3_top hGal hOm T hT] at hS
  ext z
  exact hS IntermediateField.mem_top

section
variable (H : e3_Hyp X A) (T : Pre A) (hT : T.Tower) (hB : T.Br)

def e3_ψ (f : ArithSemidirectProduct₂ A) : T.KK →+* T.KK := (e3_ex H.gal H.om H.conj T hT hB H.s82 f).choose

theorem e3_ψ_good (f : ArithSemidirectProduct₂ A) : e3_Good T.toPre0 f (e3_ψ H T hT hB f) :=
  (e3_ex H.gal H.om H.conj T hT hB H.s82 f).choose_spec

theorem e3_ψ_mul (f g : ArithSemidirectProduct₂ A) : e3_ψ H T hT hB (f * g) = (e3_ψ H T hT hB f).comp (e3_ψ H T hT hB g) := by
  apply e3_uniq H.gal H.om T hT
  · intro s
    rw [RingHom.comp_apply, (e3_ψ_good H T hT hB g).1, (e3_ψ_good H T hT hB f).1, (e3_ψ_good H T hT hB _).1,
      galoisComponent_mul₂, AlgEquiv.mul_apply]
  · intro V hV w hw w' hw'
    obtain ⟨hV1, hw1⟩ := isOpen_conj_and_conj_form_mem H.conj T g hV hw
    obtain ⟨-, hw1'⟩ := isOpen_conj_and_conj_form_mem H.conj T g hV hw'
    rw [RingHom.comp_apply, (e3_ψ_good H T hT hB g).2 V hV w hw w' hw',
      (e3_ψ_good H T hT hB f).2 _ hV1 _ hw1 _ hw1', (e3_ψ_good H T hT hB _).2 V hV w hw w' hw',
      conjugateSubgroup_mul₂, e3_tr_mul, e3_tr_mul]

theorem e3_ψ_one : e3_ψ H T hT hB 1 = RingHom.id T.KK := by
  apply e3_uniq H.gal H.om T hT
  · intro s
    rw [(e3_ψ_good H T hT hB 1).1, galoisComponent_one₂]; rfl
  · intro V hV w hw w' hw'
    rw [(e3_ψ_good H T hT hB 1).2 V hV w hw w' hw', conjugateSubgroup_one₂, e3_tr_one, e3_tr_one]; rfl

def e3_aut (f : ArithSemidirectProduct₂ A) : RingAut T.KK :=
  RingEquiv.ofRingHom (e3_ψ H T hT hB f) (e3_ψ H T hT hB f⁻¹)
    (by rw [← e3_ψ_mul, mul_inv_cancel, e3_ψ_one]) (by rw [← e3_ψ_mul, inv_mul_cancel, e3_ψ_one])

theorem e3_aut_apply (f : ArithSemidirectProduct₂ A) (z : T.KK) : e3_aut H T hT hB f z = e3_ψ H T hT hB f z := rfl

def e3_act : ArithSemidirectProduct₂ A →* RingAut T.KK where
  toFun := e3_aut H T hT hB
  map_one' := by
    ext z; rw [e3_aut_apply, e3_ψ_one]; rfl
  map_mul' f g := by
    ext z
    rw [e3_aut_apply, e3_ψ_mul]; rfl

theorem e3_act_apply (f : ArithSemidirectProduct₂ A) (z : T.KK) : e3_act H T hT hB f z = e3_ψ H T hT hB f z := rfl

end
end
end AbsoluteGrothendieck.CrossedProductTowers.E3
