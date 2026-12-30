import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.EnlargementRamification
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.CappedGroups.ActionCompatibility


section

namespace AbsoluteGrothendieck.WeakMarkings.U.W82.En
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.E3
set_option autoImplicit false

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

structure enlargementHypothesesAtEveryPrime (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) : Prop where
  gal : GaloisTheoryStatementAtEveryPrime p
  om : DifferentialOfCharacterAtEveryPrime p
  conj : ConjugationStatementAtEveryPrime p
  pnt : Pnt_Cut_atEveryPrime p
  gi : AbsoluteGrothendieck.DeterminantFactorization.SurfaceSubgroupFirstProperty p
  cuspCondition₂ : Cus_Cut_atEveryPrime p

theorem trn_eq_conj_and_transport_atEveryPrime {f : CrossedProductGroupAtEveryPrime A} {V V' : Subgroup X.F} {w w' : X.F → ℂ_[p]} (h : TrnAtEveryPrime f V V' w w') :
    V' = conjugateSubgroup₃AtEveryPrime f V ∧ w' = e3_tr_atEveryPrime f w := by
  have hs : ∀ v', CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl v' = f * CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl (conjOnKernel₂AtEveryPrime f⁻¹ v') * f⁻¹ := fun v' => by
    rw [← inl_conjOnKernel₂_atEveryPrime, conjOnKernel_conjOnKernel_inv₂_atEveryPrime]
  refine ⟨?_, funext fun v' => (h _ v' (hs v')).2⟩
  ext v'
  rw [mem_conjugateSubgroup_iff₄_atEveryPrime]
  exact (h _ v' (hs v')).1

theorem branchPoint_good_iff_good_atEveryPrime (H : enlargementHypothesesAtEveryPrime X A) (T : PreAtEveryPrime A) (f : CrossedProductGroupAtEveryPrime A) (ψ : T.KK →+* T.KK) :
    W82.GoodAtEveryPrime T.toPre0AtEveryPrime f ψ ↔ e3_Good_atEveryPrime T.toPre0AtEveryPrime f ψ := by
  constructor
  · intro h
    refine ⟨h.1, fun V hV w hw w' hw' => ?_⟩
    obtain ⟨hV', ht⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime H.conj T f hV hw
    obtain ⟨-, ht'⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime H.conj T f hV hw'
    exact h.2 V (conjugateSubgroup₃AtEveryPrime f V) w w' (e3_tr_atEveryPrime f w) (e3_tr_atEveryPrime f w') _ _ _ _ hV hw hw'
      (fun v v' hv => e3_tr_cond_atEveryPrime f V w v v' hv) (fun v v' hv => e3_tr_cond_atEveryPrime f V w' v v' hv)
      (formOfWeightFunction_spec_atEveryPrime H.gal H.om T hV hw) (formOfWeightFunction_spec_atEveryPrime H.gal H.om T hV hw')
      (formOfWeightFunction_spec_atEveryPrime H.gal H.om T hV' ht) (formOfWeightFunction_spec_atEveryPrime H.gal H.om T hV' ht')
  · intro h
    refine ⟨h.1, fun V V' w1 w2 w1' w2' g1 g2 g1' g2' hV hw1 hw2 ht1 ht2 hg1 hg2 hg1' hg2' => ?_⟩
    obtain ⟨rfl, rfl⟩ := trn_eq_conj_and_transport_atEveryPrime ht1
    obtain ⟨-, rfl⟩ := trn_eq_conj_and_transport_atEveryPrime ht2
    obtain ⟨hV', ht⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime H.conj T f hV hw1
    obtain ⟨-, ht'⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime H.conj T f hV hw2
    have k := h.2 V hV w1 hw1 w2 hw2
    rw [weightFormRatioAtEveryPrime, weightFormRatioAtEveryPrime, formOfWeightFunction_eq_atEveryPrime H.gal H.om T hV hw1 hg1, formOfWeightFunction_eq_atEveryPrime H.gal H.om T hV hw2 hg2,
      formOfWeightFunction_eq_atEveryPrime H.gal H.om T hV' ht hg1', formOfWeightFunction_eq_atEveryPrime H.gal H.om T hV' ht' hg2'] at k
    exact k

theorem good_mul_comp_atEveryPrime (H : enlargementHypothesesAtEveryPrime X A) (T : PreAtEveryPrime A) {f g : CrossedProductGroupAtEveryPrime A} {ψ ψ' : T.KK →+* T.KK}
    (hf : e3_Good_atEveryPrime T.toPre0AtEveryPrime f ψ) (hg : e3_Good_atEveryPrime T.toPre0AtEveryPrime g ψ') : e3_Good_atEveryPrime T.toPre0AtEveryPrime (f * g) (ψ.comp ψ') := by
  refine ⟨fun s => ?_, fun V hV w hw w' hw' => ?_⟩
  · rw [RingHom.comp_apply, hg.1, hf.1, galoisComponent_mul_atEveryPrime, AlgEquiv.mul_apply]
  · obtain ⟨hV1, hw1⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime H.conj T g hV hw
    obtain ⟨-, hw1'⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime H.conj T g hV hw'
    rw [RingHom.comp_apply, hg.2 V hV w hw w' hw', hf.2 _ hV1 _ hw1 _ hw1', conjugateSubgroup_mul_atEveryPrime, e3_tr_mul_atEveryPrime, e3_tr_mul_atEveryPrime]

theorem good_one_id_atEveryPrime (T : Pre0AtEveryPrime A) : e3_Good_atEveryPrime T 1 (RingHom.id T.KK) := by
  refine ⟨fun s => ?_, fun V _ w _ w' _ => ?_⟩
  · rw [galoisComponent_one_atEveryPrime]; rfl
  · rw [conjugateSubgroup_one_atEveryPrime, e3_tr_one_atEveryPrime, e3_tr_one_atEveryPrime]; rfl

theorem exists_good_inv_atEveryPrime (H : enlargementHypothesesAtEveryPrime X A) (T : PreAtEveryPrime A) (hT : T.Tower) {f : CrossedProductGroupAtEveryPrime A} {ψ : T.KK →+* T.KK}
    (hf : e3_Good_atEveryPrime T.toPre0AtEveryPrime f ψ) : ∃ ψ' : T.KK →+* T.KK, e3_Good_atEveryPrime T.toPre0AtEveryPrime f⁻¹ ψ' := by
  have hpre : ∀ s : Qb p, ψ (algebraMap (Qb p) T.KK (galoisComponentAtEveryPrime f⁻¹ s)) = algebraMap (Qb p) T.KK s := fun s => by
    rw [hf.1, ← AlgEquiv.mul_apply, ← galoisComponent_mul_atEveryPrime, mul_inv_cancel, galoisComponent_one_atEveryPrime]; rfl
  have hrt : ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∀ w ∈ WeightOneHoms₃AtEveryPrime A V, ∀ w' ∈ WeightOneHoms₃AtEveryPrime A V,
      ψ (weightFormRatioAtEveryPrime T.toPre0AtEveryPrime (conjugateSubgroup₃AtEveryPrime f⁻¹ V) (e3_tr_atEveryPrime f⁻¹ w) (e3_tr_atEveryPrime f⁻¹ w')) = weightFormRatioAtEveryPrime T.toPre0AtEveryPrime V w w' := by
    intro V hV w hw w' hw'
    obtain ⟨hV1, hw1⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime H.conj T f⁻¹ hV hw
    obtain ⟨-, hw1'⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime H.conj T f⁻¹ hV hw'
    rw [hf.2 _ hV1 _ hw1 _ hw1', conjugateSubgroup_conjugateSubgroup_inv_atEveryPrime, weightTransport_weightTransport_inv_atEveryPrime, weightTransport_weightTransport_inv_atEveryPrime]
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

def curveActingSubgroupAtEveryPrime (H : enlargementHypothesesAtEveryPrime X A) (T : PreAtEveryPrime A) (hT : T.Tower) : Subgroup (CrossedProductGroupAtEveryPrime A) where
  carrier := {f | ∃ ψ : T.KK →+* T.KK, e3_Good_atEveryPrime T.toPre0AtEveryPrime f ψ}
  mul_mem' := fun ⟨_, h1⟩ ⟨_, h2⟩ => ⟨_, good_mul_comp_atEveryPrime H T h1 h2⟩
  one_mem' := ⟨_, good_one_id_atEveryPrime T.toPre0AtEveryPrime⟩
  inv_mem' := fun ⟨_, h1⟩ => exists_good_inv_atEveryPrime H T hT h1

end

end AbsoluteGrothendieck.WeakMarkings.U.W82.En

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.W82.En
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.E3
set_option autoImplicit false

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

section
variable (H : enlargementHypothesesAtEveryPrime X A) (T : PreAtEveryPrime A) (hT : T.Tower)
include H hT

theorem good_unique₂_atEveryPrime {f : CrossedProductGroupAtEveryPrime A} {ψ1 ψ2 : T.KK →+* T.KK} (h1 : e3_Good_atEveryPrime T.toPre0AtEveryPrime f ψ1)
    (h2 : e3_Good_atEveryPrime T.toPre0AtEveryPrime f ψ2) : ψ1 = ψ2 :=
  e3_uniq_atEveryPrime H.gal H.om T hT ψ1 ψ2 (fun s => by rw [h1.1, h2.1])
    (fun V hV w hw w' hw' => by rw [h1.2 V hV w hw w' hw', h2.2 V hV w hw w' hw'])

def curveActingHomAtEveryPrime (f : curveActingSubgroupAtEveryPrime H T hT) : T.KK →+* T.KK := f.2.choose

theorem curveActingHom_good_atEveryPrime (f : curveActingSubgroupAtEveryPrime H T hT) : e3_Good_atEveryPrime T.toPre0AtEveryPrime f (curveActingHomAtEveryPrime H T hT f) := f.2.choose_spec

theorem curveActingHom_mul_atEveryPrime (f g : curveActingSubgroupAtEveryPrime H T hT) : curveActingHomAtEveryPrime H T hT (f * g) = (curveActingHomAtEveryPrime H T hT f).comp (curveActingHomAtEveryPrime H T hT g) :=
  good_unique₂_atEveryPrime H T hT (curveActingHom_good_atEveryPrime H T hT _) (good_mul_comp_atEveryPrime H T (curveActingHom_good_atEveryPrime H T hT f) (curveActingHom_good_atEveryPrime H T hT g))

theorem curveActingHom_one_atEveryPrime : curveActingHomAtEveryPrime H T hT 1 = RingHom.id T.KK :=
  good_unique₂_atEveryPrime H T hT (curveActingHom_good_atEveryPrime H T hT _) (good_one_id_atEveryPrime T.toPre0AtEveryPrime)

def curveActingAutAtEveryPrime (f : curveActingSubgroupAtEveryPrime H T hT) : RingAut T.KK :=
  RingEquiv.ofRingHom (curveActingHomAtEveryPrime H T hT f) (curveActingHomAtEveryPrime H T hT f⁻¹)
    (by rw [← curveActingHom_mul_atEveryPrime, mul_inv_cancel, curveActingHom_one_atEveryPrime]) (by rw [← curveActingHom_mul_atEveryPrime, inv_mul_cancel, curveActingHom_one_atEveryPrime])

def curveAction₂AtEveryPrime : curveActingSubgroupAtEveryPrime H T hT →* RingAut T.KK where
  toFun := curveActingAutAtEveryPrime H T hT
  map_one' := by
    ext z; show curveActingHomAtEveryPrime H T hT 1 z = z; rw [curveActingHom_one_atEveryPrime]; rfl
  map_mul' f g := by
    ext z; show curveActingHomAtEveryPrime H T hT (f * g) z = _; rw [curveActingHom_mul_atEveryPrime]; rfl

theorem curveAction_apply_atEveryPrime (f : curveActingSubgroupAtEveryPrime H T hT) (z : T.KK) : curveAction₂AtEveryPrime H T hT f z = curveActingHomAtEveryPrime H T hT f z := rfl

theorem good_act₂_atEveryPrime (e : T.E) : e3_Good_atEveryPrime T.toPre0AtEveryPrime (e : CrossedProductGroupAtEveryPrime A) (T.act e : T.KK →+* T.KK) := by
  have htop : IsOpen ((⊤ : Subgroup X.F) : Set X.F) := isOpen_univ
  have := e3_fd_atEveryPrime H.gal T.toPre0AtEveryPrime htop
  obtain ⟨Dx, hDx, -⟩ := (H.om X A T ⊤ htop).2
  refine ⟨fun s => T.semi e s, fun V hV w hw w' hw' => ?_⟩
  obtain ⟨hV', hwt⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime H.conj T (e : CrossedProductGroupAtEveryPrime A) hV hw
  obtain ⟨-, hwt'⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime H.conj T (e : CrossedProductGroupAtEveryPrime A) hV hw'
  show T.act e _ = _
  rw [weightFormRatioAtEveryPrime, weightFormRatioAtEveryPrime, formOfWeightFunction_transport_atEveryPrime H.gal H.om T e Dx hDx hV hw hV', formOfWeightFunction_transport_atEveryPrime H.gal H.om T e Dx hDx hV hw' hV']
  by_cases hb : formOfWeightFunctionAtEveryPrime T.toPre0AtEveryPrime V w' = 0
  · rw [hb, div_zero, map_zero, zero_mul, div_zero]
  · have hc : Dx (T.act e T.x) ≠ 0 := by
      intro hc
      apply hb
      have k := formOfWeightFunction_transport_atEveryPrime H.gal H.om T e⁻¹ Dx hDx hV' hwt' (by
        rw [InvMemClass.coe_inv, conjugateSubgroup_inv_conjugateSubgroup_atEveryPrime]; exact hV)
      rw [InvMemClass.coe_inv, conjugateSubgroup_inv_conjugateSubgroup_atEveryPrime, e3_tr_inv_atEveryPrime, formOfWeightFunction_transport_atEveryPrime H.gal H.om T e Dx hDx hV hw' hV', hc,
        mul_zero, map_zero, zero_mul] at k
      exact k
    rw [mul_div_mul_right _ _ hc, map_div₀]

theorem le_curveActingSubgroup_atEveryPrime : T.E ≤ curveActingSubgroupAtEveryPrime H T hT := fun e he => ⟨_, good_act₂_atEveryPrime H T hT ⟨e, he⟩⟩

theorem curveAction_eq_act_atEveryPrime (e : T.E) (z : T.KK) : curveAction₂AtEveryPrime H T hT ⟨e, le_curveActingSubgroup_atEveryPrime H T hT e.2⟩ z = T.act e z := by
  rw [curveAction_apply_atEveryPrime, good_unique₂_atEveryPrime H T hT (curveActingHom_good_atEveryPrime H T hT _) (good_act₂_atEveryPrime H T hT e)]; rfl

end

end

end AbsoluteGrothendieck.WeakMarkings.U.W82.En

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.W82.En
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.E3
set_option autoImplicit false

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

section
variable (H : enlargementHypothesesAtEveryPrime X A) (T : PreAtEveryPrime A) (hT : T.Tower)
include H hT

open Classical in
def curveActingHomOrIdAtEveryPrime (f : CrossedProductGroupAtEveryPrime A) : T.KK →+* T.KK := if h : f ∈ curveActingSubgroupAtEveryPrime H T hT then curveActingHomAtEveryPrime H T hT ⟨f, h⟩ else RingHom.id _

theorem mem_fixS_curveActingHomOrId_atEveryPrime (z : T.KK) : z ∈ locallyFixedSubfieldAtEveryPrime (curveActingHomOrIdAtEveryPrime H T hT) := by
  obtain ⟨V, hV, hz⟩ := hT z
  rw [curve_field_eq_adjoin_ratios_atEveryPrime H.gal H.om T hV] at hz
  let S := locallyFixedSubfieldAtEveryPrime (curveActingHomOrIdAtEveryPrime H T hT)
  have halg : ∀ s : Qb p, algebraMap (Qb p) T.KK s ∈ S := by
    intro s
    refine ⟨⊤, MulAction.stabilizer (padicAbsGaloisGroup p) s, isOpen_univ, stabilizer_isOpen_of_isIntegral s,
      fun f _ hf => ?_⟩
    unfold curveActingHomOrIdAtEveryPrime; split_ifs with h
    · rw [(curveActingHom_good_atEveryPrime H T hT ⟨f, h⟩).1]; congr 1
    · rfl
  have hle : IntermediateField.adjoin (Qb p) (e3_S_atEveryPrime T.toPre0AtEveryPrime V) ≤ S.toIntermediateField halg := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨w, hw, w', hw', rfl⟩
    obtain ⟨U1, hU1, h1⟩ := exists_open_conjugateSubgroup_eq_and_transport_eqOn_atEveryPrime hV hw
    obtain ⟨U2, hU2, h2⟩ := exists_open_conjugateSubgroup_eq_and_transport_eqOn_atEveryPrime hV hw'
    refine ⟨V, U1 ⊓ U2, hV, hU1.inter hU2, fun f hf hσ => ?_⟩
    unfold curveActingHomOrIdAtEveryPrime; split_ifs with h
    · rw [(curveActingHom_good_atEveryPrime H T hT ⟨f, h⟩).2 V hV w hw w' hw', (h1 f hf hσ.1).1, weightFormRatioAtEveryPrime, weightFormRatioAtEveryPrime,
        formOfWeightFunction_congr_atEveryPrime T.toPre0AtEveryPrime (h1 f hf hσ.1).2, formOfWeightFunction_congr_atEveryPrime T.toPre0AtEveryPrime (h2 f hf hσ.2).2]
    · rfl
  exact hle hz

theorem exists_open_curveAction_fix_atEveryPrime (z : T.KK) : ∃ (N : Subgroup X.F) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (N : Set X.F) ∧
    IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ e : curveActingSubgroupAtEveryPrime H T hT, (e : CrossedProductGroupAtEveryPrime A).left ∈ N → galoisComponentAtEveryPrime (e : CrossedProductGroupAtEveryPrime A) ∈ U →
      curveAction₂AtEveryPrime H T hT e z = z := by
  obtain ⟨N, U, hN, hU, h⟩ := mem_fixS_curveActingHomOrId_atEveryPrime H T hT z
  refine ⟨N, U, hN, hU, fun e he hσ => ?_⟩
  have k := h e he hσ
  unfold curveActingHomOrIdAtEveryPrime at k
  rw [dif_pos e.2] at k
  exact k

theorem exists_open_le_image_curveActingSubgroup_atEveryPrime (N : Subgroup X.F) (hN : IsOpen (N : Set X.F)) : ∃ U : Subgroup (padicAbsGaloisGroup p),
    IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ σ ∈ U, ∃ e : curveActingSubgroupAtEveryPrime H T hT, (e : CrossedProductGroupAtEveryPrime A).left ∈ N ∧ galoisComponentAtEveryPrime (e : CrossedProductGroupAtEveryPrime A) = σ := by
  obtain ⟨U, hU, h⟩ := T.img N hN
  refine ⟨U, hU, fun σ hσ => ?_⟩
  obtain ⟨e, he, hs⟩ := h σ hσ
  exact ⟨⟨e, le_curveActingSubgroup_atEveryPrime H T hT e.2⟩, he, hs⟩
variable {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) (hMx : MxAtEveryPrime T.toPre0AtEveryPrime V)
include hV hMx

theorem exists_pow_mem_D_of_inl_mem_atEveryPrime {d : X.F} (hd : CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl d ∈ curveActingSubgroupAtEveryPrime H T hT) : ∃ n : ℕ, 0 < n ∧ d ^ n ∈ T.D := by
  obtain ⟨n, hn, hdn⟩ := e3_pow_mem hV d
  have hmem : CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl (d ^ n) ∈ curveActingSubgroupAtEveryPrime H T hT := by
    rw [map_pow]; exact Subgroup.pow_mem _ hd n
  obtain ⟨ψ, hψ⟩ := hmem
  exact ⟨n, hn, hMx _ hdn ψ ((branchPoint_good_iff_good_atEveryPrime H T _ ψ).2 hψ)⟩

theorem mem_D_of_inl_mem_of_mem_atEveryPrime {d : X.F} (hd : CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl d ∈ curveActingSubgroupAtEveryPrime H T hT) (hdV : d ∈ V) : d ∈ T.D := by
  obtain ⟨ψ, hψ⟩ := hd
  exact hMx _ hdV ψ ((branchPoint_good_iff_good_atEveryPrime H T _ ψ).2 hψ)

theorem isClosed_inl_mem_curveActingSubgroup_atEveryPrime : IsClosed {d : X.F | CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl d ∈ curveActingSubgroupAtEveryPrime H T hT} := by
  let K : Subgroup X.F := (curveActingSubgroupAtEveryPrime H T hT).comap CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl
  have hVc : IsClosed (V : Set X.F) := Subgroup.isClosed_of_isOpen V hV
  have e : (V : Set X.F) ∩ K = (V : Set X.F) ∩ {d | CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl d ∈ T.E} := by
    ext d
    exact ⟨fun h => ⟨h.1, mem_D_of_inl_mem_of_mem_atEveryPrime H T hT hV hMx h.2 h.1⟩, fun h => ⟨h.1, le_curveActingSubgroup_atEveryPrime H T hT h.2⟩⟩
  have := isClosed_subgroup_of_isClosed_inter_open (K := K) hV (by rw [e]; exact hVc.inter T.D_closed)
  exact this

end

end

end AbsoluteGrothendieck.WeakMarkings.U.W82.En

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.W82.En
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.E3
set_option autoImplicit false

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

section
variable (H : enlargementHypothesesAtEveryPrime X A) (T : PreAtEveryPrime A) (hT : T.Tower)
include H hT

def curveActionComapInlAtEveryPrime : ((curveActingSubgroupAtEveryPrime H T hT).comap CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl) →* RingAut T.KK :=
  (curveAction₂AtEveryPrime H T hT).comp ((CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl).subgroupComap (curveActingSubgroupAtEveryPrime H T hT))

theorem curveActionComapInl_apply_atEveryPrime (d : (curveActingSubgroupAtEveryPrime H T hT).comap CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl) (z : T.KK) :
    curveActionComapInlAtEveryPrime H T hT d z = curveActingHomAtEveryPrime H T hT ⟨_, d.2⟩ z := rfl
variable {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) (hMx : MxAtEveryPrime T.toPre0AtEveryPrime V)
include hV hMx

theorem curveAction_injective_atEveryPrime : Function.Injective (curveAction₂AtEveryPrime H T hT) := by
  rw [injective_iff_map_eq_one]
  intro f hf
  have hid : ∀ z, curveActingHomAtEveryPrime H T hT f z = z := fun z => by rw [← curveAction_apply_atEveryPrime, hf]; rfl
  have hσ : ∀ s : Qb p, galoisComponentAtEveryPrime (f : CrossedProductGroupAtEveryPrime A) s = s := fun s => by
    apply (algebraMap (Qb p) T.KK).injective
    rw [← (curveActingHom_good_atEveryPrime H T hT f).1, hid]
  have hr : (f : CrossedProductGroupAtEveryPrime A).right = 1 := by
    apply Subtype.ext
    exact AlgEquiv.ext hσ
  have hf' : (f : CrossedProductGroupAtEveryPrime A) = CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl (f : CrossedProductGroupAtEveryPrime A).left := CrossedProductTowers.CrossedProductGroupAtEveryPrime.eq_inl _ hr
  obtain ⟨n, hn, hdn⟩ := exists_pow_mem_D_of_inl_mem_atEveryPrime H T hT hV hMx (d := (f : CrossedProductGroupAtEveryPrime A).left) (by rw [← hf']; exact f.2)
  have hE : CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl ((f : CrossedProductGroupAtEveryPrime A).left ^ n) ∈ T.E := hdn
  have hfn : (⟨_, le_curveActingSubgroup_atEveryPrime H T hT hE⟩ : curveActingSubgroupAtEveryPrime H T hT) = f ^ n := Subtype.ext (by
    show CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl ((f : CrossedProductGroupAtEveryPrime A).left ^ n) = (f : CrossedProductGroupAtEveryPrime A) ^ n
    rw [map_pow, ← hf'])
  have h1 : T.act ⟨_, hE⟩ = 1 := by
    ext z
    rw [← curveAction_eq_act_atEveryPrime H T hT ⟨_, hE⟩ z]
    show curveAction₂AtEveryPrime H T hT ⟨_, le_curveActingSubgroup_atEveryPrime H T hT hE⟩ z = z
    rw [hfn, map_pow, hf, one_pow]; rfl
  have h2 : (⟨_, hE⟩ : T.E) = 1 := T.faith (h1.trans (map_one _).symm)
  have h3 : (f : CrossedProductGroupAtEveryPrime A).left ^ n = 1 := e3_inl_inj_atEveryPrime (by
    have := congrArg Subtype.val h2
    simpa using this)
  exact Subtype.ext (by rw [hf', eq_one_of_pow_eq_one_surface_atEveryPrime H.gi X hn h3, map_one]; rfl)

theorem curveActionComapInl_fix_of_mem_atEveryPrime (d : (curveActingSubgroupAtEveryPrime H T hT).comap CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl) (hd : (d : X.F) ∈ V) (z : T.KK)
    (hz : z ∈ T.M ⊤) : curveActionComapInlAtEveryPrime H T hT d z = z := by
  have hD := mem_D_of_inl_mem_of_mem_atEveryPrime H T hT hV hMx d.2 hd
  have k := curveAction_eq_act_atEveryPrime H T hT ⟨_, hD⟩ z
  rw [curveActionComapInl_apply_atEveryPrime]
  refine k.trans ?_
  have hE : CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl (d : X.F) ∈ T.E := hD
  have := hz d ⟨hD, trivial⟩
  rw [Pre0AtEveryPrime.a, dif_pos hE] at this
  exact this

theorem finite_orbit_curveActionComapInl_atEveryPrime : (Set.range fun d => curveActionComapInlAtEveryPrime H T hT d T.x).Finite := by
  classical
  have := Subgroup.quotient_finite_of_isOpen V hV
  refine (Set.finite_range (fun c : X.F ⧸ V =>
    if h : ∃ d : (curveActingSubgroupAtEveryPrime H T hT).comap CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl, (QuotientGroup.mk (d : X.F) : X.F ⧸ V) = c
    then curveActionComapInlAtEveryPrime H T hT h.choose T.x else 0)).subset ?_
  rintro _ ⟨d, rfl⟩
  refine ⟨QuotientGroup.mk (d : X.F), ?_⟩
  have h : ∃ d' : (curveActingSubgroupAtEveryPrime H T hT).comap CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl,
      (QuotientGroup.mk (d' : X.F) : X.F ⧸ V) = QuotientGroup.mk (d : X.F) := ⟨d, rfl⟩
  dsimp only
  rw [dif_pos h]
  have hq : ((h.choose⁻¹ * d : (curveActingSubgroupAtEveryPrime H T hT).comap CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl) : X.F) ∈ V := by
    have := QuotientGroup.eq.1 h.choose_spec
    simpa using this
  have hx : T.x ∈ T.M ⊤ := (T.M ⊤).algebraMap_mem RatFunc.X
  calc curveActionComapInlAtEveryPrime H T hT h.choose T.x
      = curveActionComapInlAtEveryPrime H T hT h.choose (curveActionComapInlAtEveryPrime H T hT (h.choose⁻¹ * d) T.x) := by
        rw [curveActionComapInl_fix_of_mem_atEveryPrime H T hT hV hMx _ hq _ hx]
    _ = curveActionComapInlAtEveryPrime H T hT (h.choose * (h.choose⁻¹ * d)) T.x := by rw [map_mul (curveActionComapInlAtEveryPrime H T hT) h.choose]; rfl
    _ = curveActionComapInlAtEveryPrime H T hT d T.x := by rw [mul_inv_cancel_left]

theorem exists_invariant_coordinate_finite_span_atEveryPrime : ∃ φ : RatFunc (Qb p) →ₐ[Qb p] T.KK,
    (∀ (e : curveActingSubgroupAtEveryPrime H T hT), (e : CrossedProductGroupAtEveryPrime A).right = 1 → ∀ r, curveAction₂AtEveryPrime H T hT e (φ r) = φ r) ∧
    ∃ B : Finset T.KK, ∀ P : T.KK → Prop, (∀ b ∈ B, P b) → P 0 →
      (∀ a b, P a → P b → P (a + b)) → (∀ r z, P z → P (φ r * z)) → ∀ z ∈ T.M ⊤, P z := by
  have hfd := e3_fd_atEveryPrime H.gal T.toPre0AtEveryPrime (V := ⊤) isOpen_univ
  have hx : Transcendental (Qb p) T.x :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc (Qb p)) T.KK).injective).2 RatFunc.transcendental_X
  obtain ⟨y, hy, hyf⟩ := e3_fixed_tr (K := Qb p) (curveActionComapInlAtEveryPrime H T hT) T.x hx (finite_orbit_curveActionComapInl_atEveryPrime H T hT hV hMx)
  have hyM : y ∈ T.M ⊤ := fun d hd => by
    have hE : CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl d ∈ T.E := hd.1
    have k := curveAction_eq_act_atEveryPrime H T hT ⟨_, hE⟩ y
    rw [Pre0AtEveryPrime.a, dif_pos hE, ← k]
    exact hyf ⟨d, le_curveActingSubgroup_atEveryPrime H T hT hd.1⟩
  obtain ⟨φ, hφ, hB⟩ := e3_coord (T.M ⊤) y hyM hy
  refine ⟨φ, fun e he r => ?_, hB⟩
  have he' : (e : CrossedProductGroupAtEveryPrime A) = CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl (e : CrossedProductGroupAtEveryPrime A).left := e3_eq_inl_atEveryPrime he
  have hd : CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl (e : CrossedProductGroupAtEveryPrime A).left ∈ curveActingSubgroupAtEveryPrime H T hT := by rw [← he']; exact e.2
  have ee : e = ⟨_, hd⟩ := Subtype.ext he'
  have k := ratFunc_ringHom_ext_const_X ((curveAction₂AtEveryPrime H T hT e : T.KK →+* T.KK).comp (φ : RatFunc (Qb p) →+* T.KK))
    (φ : RatFunc (Qb p) →+* T.KK)
    (fun c => by
      show curveActingHomAtEveryPrime H T hT e (φ _) = φ _
      rw [φ.commutes, (curveActingHom_good_atEveryPrime H T hT e).1]
      congr 1
      show ((((e : CrossedProductGroupAtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p)) c = c
      rw [he]; rfl)
    (by
      show curveAction₂AtEveryPrime H T hT e (φ _) = φ _
      rw [hφ, ee]; exact hyf ⟨_, hd⟩)
  exact congrArg (fun ψ : RatFunc (Qb p) →+* T.KK => ψ r) k

end

end

end AbsoluteGrothendieck.WeakMarkings.U.W82.En

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.W82.En
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.E3
set_option autoImplicit false

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

section
variable (H : enlargementHypothesesAtEveryPrime X A) (T : PreAtEveryPrime A) (hT : T.Tower) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
  (hMx : MxAtEveryPrime T.toPre0AtEveryPrime V)
include H hT hV hMx

omit hV hMx in
theorem curveAction_pow_stabilises_place_atEveryPrime {e : curveActingSubgroupAtEveryPrime H T hT} {O : Place (Qb p) T.KK} (hO : ∀ z, z ∈ O.1 ↔ curveAction₂AtEveryPrime H T hT e z ∈ O.1)
    (n : ℕ) : ∀ z, z ∈ O.1 ↔ curveAction₂AtEveryPrime H T hT (e ^ n) z ∈ O.1 := by
  induction n with
  | zero => intro z; rw [pow_zero, map_one]; rfl
  | succ n ih =>
    intro z
    rw [pow_succ, map_mul]
    exact (hO z).trans (ih _)

theorem exists_pow_left_ne_one_mv_atEveryPrime {e : curveActingSubgroupAtEveryPrime H T hT} (he : (e : CrossedProductGroupAtEveryPrime A).right = 1) {O : Place (Qb p) T.KK}
    (hO : ∀ z, z ∈ O.1 ↔ curveAction₂AtEveryPrime H T hT e z ∈ O.1) (h1 : (e : CrossedProductGroupAtEveryPrime A).left ≠ 1) :
    ∃ n : ℕ, 0 < n ∧ (e : CrossedProductGroupAtEveryPrime A).left ^ n ≠ 1 ∧ T.GaussTowerMapsPlace ((e : CrossedProductGroupAtEveryPrime A).left ^ n) O O := by
  have hf' : (e : CrossedProductGroupAtEveryPrime A) = CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl (e : CrossedProductGroupAtEveryPrime A).left := e3_eq_inl_atEveryPrime he
  obtain ⟨n, hn, hdn⟩ := exists_pow_mem_D_of_inl_mem_atEveryPrime H T hT hV hMx (d := (e : CrossedProductGroupAtEveryPrime A).left) (by rw [← hf']; exact e.2)
  have hE : CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl ((e : CrossedProductGroupAtEveryPrime A).left ^ n) ∈ T.E := hdn
  have hfn : (⟨_, le_curveActingSubgroup_atEveryPrime H T hT hE⟩ : curveActingSubgroupAtEveryPrime H T hT) = e ^ n := Subtype.ext (by
    show CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl ((e : CrossedProductGroupAtEveryPrime A).left ^ n) = (e : CrossedProductGroupAtEveryPrime A) ^ n
    rw [map_pow, ← hf'])
  refine ⟨n, hn, fun k => h1 (eq_one_of_pow_eq_one_surface_atEveryPrime H.gi X hn k), hdn, fun z => ?_⟩
  rw [Pre0AtEveryPrime.a, dif_pos hE, ← curveAction_eq_act_atEveryPrime H T hT ⟨_, hE⟩ z]
  show _ ↔ curveAction₂AtEveryPrime H T hT ⟨_, le_curveActingSubgroup_atEveryPrime H T hT hE⟩ z ∈ O.1
  rw [hfn]
  exact curveAction_pow_stabilises_place_atEveryPrime H T hT hO n z

theorem exists_left_mem_cyc_cusp_of_stabilises_atEveryPrime (O : Place (Qb p) T.KK) : ∃ (c : Fin X.n) (t : X.F), ∀ e : curveActingSubgroupAtEveryPrime H T hT,
    (e : CrossedProductGroupAtEveryPrime A).right = 1 → (∀ z, z ∈ O.1 ↔ curveAction₂AtEveryPrime H T hT e z ∈ O.1) →
      (e : CrossedProductGroupAtEveryPrime A).left ∈ Cyc (t * X.x c * t⁻¹) := by
  obtain ⟨c, t, h0⟩ := exists_cusp_group_containing_stabiliser_atEveryPrime (T := T) O
  refine ⟨c, t, fun e he hO => ?_⟩
  by_cases h1 : (e : CrossedProductGroupAtEveryPrime A).left = 1
  · rw [h1]; exact one_mem _
  obtain ⟨n, -, hu1, hu⟩ := exists_pow_left_ne_one_mv_atEveryPrime H T hT hV hMx he hO h1
  set d := (e : CrossedProductGroupAtEveryPrime A).left
  have hc := h0 _ hu
  have hc2 : d ^ n ∈ Cyc ((d * t) * X.x c * (d * t)⁻¹) := by
    have := e3_cyc_conj_atEveryPrime d hc
    rwa [show d * d ^ n * d⁻¹ = d ^ n by group,
      show d * (t * X.x c * t⁻¹) * d⁻¹ = (d * t) * X.x c * (d * t)⁻¹ by group] at this
  obtain ⟨-, k⟩ := (H.cuspCondition₂ X A ⊤ isOpen_univ).1 c c t (d * t) _ hu1 hc hc2
  have := e3_cyc_conj_atEveryPrime t k
  rwa [show t * (t⁻¹ * (d * t)) * t⁻¹ = d by group] at this

theorem exists_finite_ramified_places_curveAction_atEveryPrime : ∃ S : Finset (Place (Qb p) T.KK), ∀ (O : Place (Qb p) T.KK) (e : curveActingSubgroupAtEveryPrime H T hT),
    (e : CrossedProductGroupAtEveryPrime A).right = 1 → e ≠ 1 → (∀ z, z ∈ O.1 ↔ curveAction₂AtEveryPrime H T hT e z ∈ O.1) →
      ∃ O0 ∈ S, ∃ d : curveActingSubgroupAtEveryPrime H T hT, (d : CrossedProductGroupAtEveryPrime A).right = 1 ∧ ∀ z, z ∈ O0.1 ↔ curveAction₂AtEveryPrime H T hT d z ∈ O.1 := by
  obtain ⟨S, hS⟩ := T.ram
  refine ⟨S, fun O e he he1 hO => ?_⟩
  have h1 : (e : CrossedProductGroupAtEveryPrime A).left ≠ 1 := fun k => he1 (Subtype.ext (by
    rw [e3_eq_inl_atEveryPrime he, k, map_one]; rfl))
  obtain ⟨n, -, hu1, hu⟩ := exists_pow_left_ne_one_mv_atEveryPrime H T hT hV hMx he hO h1
  have hE : CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl ((e : CrossedProductGroupAtEveryPrime A).left ^ n) ∈ T.E := hu.1
  obtain ⟨O0, h0, d0, hd0, hd⟩ := hS O ⟨_, hE⟩ rfl
    (fun k => hu1 (e3_inl_inj_atEveryPrime (by have := congrArg Subtype.val k; simpa using this)))
    (fun z => by have := hu.2 z; rwa [Pre0AtEveryPrime.a, dif_pos hE] at this)
  exact ⟨O0, h0, ⟨d0, le_curveActingSubgroup_atEveryPrime H T hT d0.2⟩, hd0, fun z => by rw [curveAction_eq_act_atEveryPrime]; exact hd z⟩

end

end

end AbsoluteGrothendieck.WeakMarkings.U.W82.En

end
