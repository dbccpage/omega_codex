import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.TowerEnlargement.EnlargedGroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.ActionOnFunctionFields
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.Defs


namespace AbsoluteGrothendieck.W82.En
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.E3
set_option autoImplicit false

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

structure towerEnlargementHypothesesAtEveryPrime (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) : Prop where
  gal : GaloisTheoryStatementAtEveryPrime p
  om : DifferentialOfCharacterAtEveryPrime p
  conj : ConjugationStatementAtEveryPrime p
  pnt : Pnt_Cut_atEveryPrime p
  gi : AbsoluteGrothendieck.DeterminantFactorization.SurfaceSubgroupFirstProperty p
  cuspCondition₂ : Cus_Cut_atEveryPrime p

theorem eq_conj_transform_of_trn_atEveryPrime {f : ArithSemidirectProduct₂AtEveryPrime A} {V V' : Subgroup X.F} {w w' : X.F → ℂ_[p]} (h : TrnAtEveryPrime f V V' w w') :
    V' = conjugateSubgroup₄AtEveryPrime f V ∧ w' = e3_tr_atEveryPrime f w := by
  have hs : ∀ v', SemidirectProduct.inl v' = f * SemidirectProduct.inl (kernelConj₂AtEveryPrime f⁻¹ v') * f⁻¹ := fun v' => by
    rw [← inl_kernelConj_atEveryPrime, kernelConj_kernelConj_inv_atEveryPrime]
  refine ⟨?_, funext fun v' => (h _ v' (hs v')).2⟩
  ext v'
  rw [mem_conjugateSubgroup_iff₅_atEveryPrime]
  exact (h _ v' (hs v')).1

theorem branchPoint_good_iff_good₂_atEveryPrime (H : towerEnlargementHypothesesAtEveryPrime X A) (T : PreAtEveryPrime A) (f : ArithSemidirectProduct₂AtEveryPrime A) (ψ : T.KK →+* T.KK) :
    W82.GoodAtEveryPrime T.toPre0AtEveryPrime f ψ ↔ e3_Good_atEveryPrime T.toPre0AtEveryPrime f ψ := by
  constructor
  · intro h
    refine ⟨h.1, fun V hV w hw w' hw' => ?_⟩
    obtain ⟨hV', ht⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime H.conj T f hV hw
    obtain ⟨-, ht'⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime H.conj T f hV hw'
    exact h.2 V (conjugateSubgroup₄AtEveryPrime f V) w w' (e3_tr_atEveryPrime f w) (e3_tr_atEveryPrime f w') _ _ _ _ hV hw hw'
      (fun v v' hv => e3_tr_cond_atEveryPrime f V w v v' hv) (fun v v' hv => e3_tr_cond_atEveryPrime f V w' v v' hv)
      (om_formOfWeightFunction_atEveryPrime H.gal H.om T hV hw) (om_formOfWeightFunction_atEveryPrime H.gal H.om T hV hw')
      (om_formOfWeightFunction_atEveryPrime H.gal H.om T hV' ht) (om_formOfWeightFunction_atEveryPrime H.gal H.om T hV' ht')
  · intro h
    refine ⟨h.1, fun V V' w1 w2 w1' w2' g1 g2 g1' g2' hV hw1 hw2 ht1 ht2 hg1 hg2 hg1' hg2' => ?_⟩
    obtain ⟨rfl, rfl⟩ := eq_conj_transform_of_trn_atEveryPrime ht1
    obtain ⟨-, rfl⟩ := eq_conj_transform_of_trn_atEveryPrime ht2
    obtain ⟨hV', ht⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime H.conj T f hV hw1
    obtain ⟨-, ht'⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime H.conj T f hV hw2
    have k := h.2 V hV w1 hw1 w2 hw2
    rw [formRatio₂AtEveryPrime, formRatio₂AtEveryPrime, formOfWeightFunction_eq_of_om_atEveryPrime H.gal H.om T hV hw1 hg1, formOfWeightFunction_eq_of_om_atEveryPrime H.gal H.om T hV hw2 hg2,
      formOfWeightFunction_eq_of_om_atEveryPrime H.gal H.om T hV' ht hg1', formOfWeightFunction_eq_of_om_atEveryPrime H.gal H.om T hV' ht' hg2'] at k
    exact k

theorem good_mul_comp₂_atEveryPrime (H : towerEnlargementHypothesesAtEveryPrime X A) (T : PreAtEveryPrime A) {f g : ArithSemidirectProduct₂AtEveryPrime A} {ψ ψ' : T.KK →+* T.KK}
    (hf : e3_Good_atEveryPrime T.toPre0AtEveryPrime f ψ) (hg : e3_Good_atEveryPrime T.toPre0AtEveryPrime g ψ') : e3_Good_atEveryPrime T.toPre0AtEveryPrime (f * g) (ψ.comp ψ') := by
  refine ⟨fun s => ?_, fun V hV w hw w' hw' => ?_⟩
  · rw [RingHom.comp_apply, hg.1, hf.1, galoisComponent_mul₂_atEveryPrime, AlgEquiv.mul_apply]
  · obtain ⟨hV1, hw1⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime H.conj T g hV hw
    obtain ⟨-, hw1'⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime H.conj T g hV hw'
    rw [RingHom.comp_apply, hg.2 V hV w hw w' hw', hf.2 _ hV1 _ hw1 _ hw1', conjugateSubgroup_mul₂_atEveryPrime, e3_tr_mul_atEveryPrime, e3_tr_mul_atEveryPrime]

theorem good_one_id₂_atEveryPrime (T : Pre0AtEveryPrime A) : e3_Good_atEveryPrime T 1 (RingHom.id T.KK) := by
  refine ⟨fun s => ?_, fun V _ w _ w' _ => ?_⟩
  · rw [galoisComponent_one₂_atEveryPrime]; rfl
  · rw [conjugateSubgroup_one₂_atEveryPrime, e3_tr_one_atEveryPrime, e3_tr_one_atEveryPrime]; rfl

theorem exists_good_inv₂_atEveryPrime (H : towerEnlargementHypothesesAtEveryPrime X A) (T : PreAtEveryPrime A) (hT : T.Tower) {f : ArithSemidirectProduct₂AtEveryPrime A} {ψ : T.KK →+* T.KK}
    (hf : e3_Good_atEveryPrime T.toPre0AtEveryPrime f ψ) : ∃ ψ' : T.KK →+* T.KK, e3_Good_atEveryPrime T.toPre0AtEveryPrime f⁻¹ ψ' := by
  have hpre : ∀ s : Qb p, ψ (algebraMap (Qb p) T.KK (galoisComponent₂AtEveryPrime f⁻¹ s)) = algebraMap (Qb p) T.KK s := fun s => by
    rw [hf.1, ← AlgEquiv.mul_apply, ← galoisComponent_mul₂_atEveryPrime, mul_inv_cancel, galoisComponent_one₂_atEveryPrime]; rfl
  have hrt : ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∀ w ∈ WeightOneHomomorphismsAtEveryPrime A V, ∀ w' ∈ WeightOneHomomorphismsAtEveryPrime A V,
      ψ (formRatio₂AtEveryPrime T.toPre0AtEveryPrime (conjugateSubgroup₄AtEveryPrime f⁻¹ V) (e3_tr_atEveryPrime f⁻¹ w) (e3_tr_atEveryPrime f⁻¹ w')) = formRatio₂AtEveryPrime T.toPre0AtEveryPrime V w w' := by
    intro V hV w hw w' hw'
    obtain ⟨hV1, hw1⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime H.conj T f⁻¹ hV hw
    obtain ⟨-, hw1'⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime H.conj T f⁻¹ hV hw'
    rw [hf.2 _ hV1 _ hw1 _ hw1', conjugateSubgroup_conjugateSubgroup_inv₂_atEveryPrime, transport_transport_inv_atEveryPrime, transport_transport_inv_atEveryPrime]
  let S : IntermediateField (Qb p) T.KK :=
    Subfield.toIntermediateField ψ.fieldRange fun s => ⟨_, hpre s⟩
  have hS : IntermediateField.adjoin (Qb p) (Set.range (e3_ι_atEveryPrime T.toPre0AtEveryPrime T.toPre0AtEveryPrime)) ≤ S := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨_, hrt i.1.1 i.2.1 i.1.2.1 i.2.2.1 i.1.2.2 i.2.2.2.1⟩
  rw [e3_top_atEveryPrime H.gal H.om T hT] at hS
  have hsurj : Function.Surjective ψ := fun z => hS IntermediateField.mem_top
  let ψe : T.KK ≃+* T.KK := RingEquiv.ofBijective ψ ⟨ψ.injective, hsurj⟩
  refine ⟨ψe.symm.toRingHom, fun s => ?_, fun V hV w hw w' hw' => ?_⟩
  · show ψe.symm _ = _
    rw [RingEquiv.symm_apply_eq]; exact (hpre s).symm
  · show ψe.symm _ = _
    rw [RingEquiv.symm_apply_eq]; exact (hrt V hV w hw w' hw').symm

def curveStabiliserAtEveryPrime (H : towerEnlargementHypothesesAtEveryPrime X A) (T : PreAtEveryPrime A) (hT : T.Tower) : Subgroup (ArithSemidirectProduct₂AtEveryPrime A) where
  carrier := {f | ∃ ψ : T.KK →+* T.KK, e3_Good_atEveryPrime T.toPre0AtEveryPrime f ψ}
  mul_mem' := fun ⟨_, h1⟩ ⟨_, h2⟩ => ⟨_, good_mul_comp₂_atEveryPrime H T h1 h2⟩
  one_mem' := ⟨_, good_one_id₂_atEveryPrime T.toPre0AtEveryPrime⟩
  inv_mem' := fun ⟨_, h1⟩ => exists_good_inv₂_atEveryPrime H T hT h1

end

end AbsoluteGrothendieck.W82.En
