import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.Main

namespace AbsoluteGrothendieck.W82.En
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.E3
set_option autoImplicit false
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

structure towerEnlargementHypotheses (X : Ctx p) (A : Arith X) : Prop where
  gal : GaloisTheoryStatement p
  om : DifferentialOfCharacter p
  conj : ConjugationStatement p
  pnt : Pnt_Cut p
  gi : AbsoluteGrothendieck.DeterminantFactorization.SurfaceSubgroupFirstProperty p
  cuspCondition₂ : Cus_Cut p

theorem eq_conj_transform_of_trn {f : ArithSemidirectProduct₂ A} {V V' : Subgroup X.F} {w w' : X.F → ℂ_[p]} (h : Trn f V V' w w') :
    V' = conjugateSubgroup₄ f V ∧ w' = e3_tr f w := by
  have hs : ∀ v', SemidirectProduct.inl v' = f * SemidirectProduct.inl (kernelConj₂ f⁻¹ v') * f⁻¹ := fun v' => by
    rw [← inl_kernelConj, kernelConj_kernelConj_inv]
  refine ⟨?_, funext fun v' => (h _ v' (hs v')).2⟩
  ext v'
  rw [mem_conjugateSubgroup_iff₅]
  exact (h _ v' (hs v')).1

theorem branchPoint_good_iff_good₂ (H : towerEnlargementHypotheses X A) (T : Pre A) (f : ArithSemidirectProduct₂ A) (ψ : T.KK →+* T.KK) :
    W82.Good T.toPre0 f ψ ↔ e3_Good T.toPre0 f ψ := by
  constructor
  · intro h
    refine ⟨h.1, fun V hV w hw w' hw' => ?_⟩
    obtain ⟨hV', ht⟩ := isOpen_conj_and_conj_form_mem H.conj T f hV hw
    obtain ⟨-, ht'⟩ := isOpen_conj_and_conj_form_mem H.conj T f hV hw'
    exact h.2 V (conjugateSubgroup₄ f V) w w' (e3_tr f w) (e3_tr f w') _ _ _ _ hV hw hw'
      (fun v v' hv => e3_tr_cond f V w v v' hv) (fun v v' hv => e3_tr_cond f V w' v v' hv)
      (om_formOfWeightFunction H.gal H.om T hV hw) (om_formOfWeightFunction H.gal H.om T hV hw')
      (om_formOfWeightFunction H.gal H.om T hV' ht) (om_formOfWeightFunction H.gal H.om T hV' ht')
  · intro h
    refine ⟨h.1, fun V V' w1 w2 w1' w2' g1 g2 g1' g2' hV hw1 hw2 ht1 ht2 hg1 hg2 hg1' hg2' => ?_⟩
    obtain ⟨rfl, rfl⟩ := eq_conj_transform_of_trn ht1
    obtain ⟨-, rfl⟩ := eq_conj_transform_of_trn ht2
    obtain ⟨hV', ht⟩ := isOpen_conj_and_conj_form_mem H.conj T f hV hw1
    obtain ⟨-, ht'⟩ := isOpen_conj_and_conj_form_mem H.conj T f hV hw2
    have k := h.2 V hV w1 hw1 w2 hw2
    rw [formRatio₂, formRatio₂, formOfWeightFunction_eq_of_om H.gal H.om T hV hw1 hg1, formOfWeightFunction_eq_of_om H.gal H.om T hV hw2 hg2,
      formOfWeightFunction_eq_of_om H.gal H.om T hV' ht hg1', formOfWeightFunction_eq_of_om H.gal H.om T hV' ht' hg2'] at k
    exact k

theorem good_mul_comp₂ (H : towerEnlargementHypotheses X A) (T : Pre A) {f g : ArithSemidirectProduct₂ A} {ψ ψ' : T.KK →+* T.KK}
    (hf : e3_Good T.toPre0 f ψ) (hg : e3_Good T.toPre0 g ψ') : e3_Good T.toPre0 (f * g) (ψ.comp ψ') := by
  refine ⟨fun s => ?_, fun V hV w hw w' hw' => ?_⟩
  · rw [RingHom.comp_apply, hg.1, hf.1, galoisComponent_mul₂, AlgEquiv.mul_apply]
  · obtain ⟨hV1, hw1⟩ := isOpen_conj_and_conj_form_mem H.conj T g hV hw
    obtain ⟨-, hw1'⟩ := isOpen_conj_and_conj_form_mem H.conj T g hV hw'
    rw [RingHom.comp_apply, hg.2 V hV w hw w' hw', hf.2 _ hV1 _ hw1 _ hw1', conjugateSubgroup_mul₂, e3_tr_mul, e3_tr_mul]

theorem good_one_id₂ (T : Pre0 A) : e3_Good T 1 (RingHom.id T.KK) := by
  refine ⟨fun s => ?_, fun V _ w _ w' _ => ?_⟩
  · rw [galoisComponent_one₂]; rfl
  · rw [conjugateSubgroup_one₂, e3_tr_one, e3_tr_one]; rfl

theorem exists_good_inv₂ (H : towerEnlargementHypotheses X A) (T : Pre A) (hT : T.Tower) {f : ArithSemidirectProduct₂ A} {ψ : T.KK →+* T.KK}
    (hf : e3_Good T.toPre0 f ψ) : ∃ ψ' : T.KK →+* T.KK, e3_Good T.toPre0 f⁻¹ ψ' := by
  have hpre : ∀ s : Qb p, ψ (algebraMap (Qb p) T.KK (galoisComponent₂ f⁻¹ s)) = algebraMap (Qb p) T.KK s := fun s => by
    rw [hf.1, ← AlgEquiv.mul_apply, ← galoisComponent_mul₂, mul_inv_cancel, galoisComponent_one₂]; rfl
  have hrt : ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∀ w ∈ WeightOneHomomorphisms A V, ∀ w' ∈ WeightOneHomomorphisms A V,
      ψ (formRatio₂ T.toPre0 (conjugateSubgroup₄ f⁻¹ V) (e3_tr f⁻¹ w) (e3_tr f⁻¹ w')) = formRatio₂ T.toPre0 V w w' := by
    intro V hV w hw w' hw'
    obtain ⟨hV1, hw1⟩ := isOpen_conj_and_conj_form_mem H.conj T f⁻¹ hV hw
    obtain ⟨-, hw1'⟩ := isOpen_conj_and_conj_form_mem H.conj T f⁻¹ hV hw'
    rw [hf.2 _ hV1 _ hw1 _ hw1', conjugateSubgroup_conjugateSubgroup_inv₂, transport_transport_inv, transport_transport_inv]
  let S : IntermediateField (Qb p) T.KK :=
    Subfield.toIntermediateField ψ.fieldRange fun s => ⟨_, hpre s⟩
  have hS : IntermediateField.adjoin (Qb p) (Set.range (e3_ι T.toPre0 T.toPre0)) ≤ S := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨_, hrt i.1.1 i.2.1 i.1.2.1 i.2.2.1 i.1.2.2 i.2.2.2.1⟩
  rw [e3_top H.gal H.om T hT] at hS
  have hsurj : Function.Surjective ψ := fun z => hS IntermediateField.mem_top
  let ψe : T.KK ≃+* T.KK := RingEquiv.ofBijective ψ ⟨ψ.injective, hsurj⟩
  refine ⟨ψe.symm.toRingHom, fun s => ?_, fun V hV w hw w' hw' => ?_⟩
  · show ψe.symm _ = _
    rw [RingEquiv.symm_apply_eq]; exact (hpre s).symm
  · show ψe.symm _ = _
    rw [RingEquiv.symm_apply_eq]; exact (hrt V hV w hw w' hw').symm

def curveStabiliser (H : towerEnlargementHypotheses X A) (T : Pre A) (hT : T.Tower) : Subgroup (ArithSemidirectProduct₂ A) where
  carrier := {f | ∃ ψ : T.KK →+* T.KK, e3_Good T.toPre0 f ψ}
  mul_mem' := fun ⟨_, h1⟩ ⟨_, h2⟩ => ⟨_, good_mul_comp₂ H T h1 h2⟩
  one_mem' := ⟨_, good_one_id₂ T.toPre0⟩
  inv_mem' := fun ⟨_, h1⟩ => exists_good_inv₂ H T hT h1

end
end AbsoluteGrothendieck.W82.En
