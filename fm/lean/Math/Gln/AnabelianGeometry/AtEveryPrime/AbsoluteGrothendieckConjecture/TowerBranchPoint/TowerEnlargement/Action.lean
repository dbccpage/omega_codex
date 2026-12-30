import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.TowerEnlargement.Action
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.Compatibility
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.TowerEnlargement.EnlargedGroup


namespace AbsoluteGrothendieck.W82.En
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.E3
set_option autoImplicit false

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

section
variable (H : towerEnlargementHypothesesAtEveryPrime X A) (T : PreAtEveryPrime A) (hT : T.Tower)
include H hT

theorem good_towerEndomorphism_unique_atEveryPrime {f : ArithSemidirectProduct₂AtEveryPrime A} {ψ1 ψ2 : T.KK →+* T.KK} (h1 : e3_Good_atEveryPrime T.toPre0AtEveryPrime f ψ1)
    (h2 : e3_Good_atEveryPrime T.toPre0AtEveryPrime f ψ2) : ψ1 = ψ2 :=
  e3_uniq_atEveryPrime H.gal H.om T hT ψ1 ψ2 (fun s => by rw [h1.1, h2.1])
    (fun V hV w hw w' hw' => by rw [h1.2 V hV w hw w' hw', h2.2 V hV w hw w' hw'])

def enlargedHomAtEveryPrime (f : curveStabiliserAtEveryPrime H T hT) : T.KK →+* T.KK := f.2.choose

theorem enlargedHom_good_atEveryPrime (f : curveStabiliserAtEveryPrime H T hT) : e3_Good_atEveryPrime T.toPre0AtEveryPrime f (enlargedHomAtEveryPrime H T hT f) := f.2.choose_spec

theorem enlargedHom_mul_atEveryPrime (f g : curveStabiliserAtEveryPrime H T hT) : enlargedHomAtEveryPrime H T hT (f * g) = (enlargedHomAtEveryPrime H T hT f).comp (enlargedHomAtEveryPrime H T hT g) :=
  good_towerEndomorphism_unique_atEveryPrime H T hT (enlargedHom_good_atEveryPrime H T hT _) (good_mul_comp₂_atEveryPrime H T (enlargedHom_good_atEveryPrime H T hT f) (enlargedHom_good_atEveryPrime H T hT g))

theorem enlargedHom_one_atEveryPrime : enlargedHomAtEveryPrime H T hT 1 = RingHom.id T.KK :=
  good_towerEndomorphism_unique_atEveryPrime H T hT (enlargedHom_good_atEveryPrime H T hT _) (good_one_id₂_atEveryPrime T.toPre0AtEveryPrime)

def enlargedAutAtEveryPrime (f : curveStabiliserAtEveryPrime H T hT) : RingAut T.KK :=
  RingEquiv.ofRingHom (enlargedHomAtEveryPrime H T hT f) (enlargedHomAtEveryPrime H T hT f⁻¹)
    (by rw [← enlargedHom_mul_atEveryPrime, mul_inv_cancel, enlargedHom_one_atEveryPrime]) (by rw [← enlargedHom_mul_atEveryPrime, inv_mul_cancel, enlargedHom_one_atEveryPrime])

def enlargedActionAtEveryPrime : curveStabiliserAtEveryPrime H T hT →* RingAut T.KK where
  toFun := enlargedAutAtEveryPrime H T hT
  map_one' := by
    ext z; show enlargedHomAtEveryPrime H T hT 1 z = z; rw [enlargedHom_one_atEveryPrime]; rfl
  map_mul' f g := by
    ext z; show enlargedHomAtEveryPrime H T hT (f * g) z = _; rw [enlargedHom_mul_atEveryPrime]; rfl

theorem enlargedAction_apply_atEveryPrime (f : curveStabiliserAtEveryPrime H T hT) (z : T.KK) : enlargedActionAtEveryPrime H T hT f z = enlargedHomAtEveryPrime H T hT f z := rfl

theorem good_tower_act_atEveryPrime (e : T.E) : e3_Good_atEveryPrime T.toPre0AtEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) (T.act e : T.KK →+* T.KK) := by
  have htop : IsOpen ((⊤ : Subgroup X.F) : Set X.F) := isOpen_univ
  have := e3_fd_atEveryPrime H.gal T.toPre0AtEveryPrime htop
  obtain ⟨Dx, hDx, -⟩ := (H.om X A T ⊤ htop).2
  refine ⟨fun s => T.semi e s, fun V hV w hw w' hw' => ?_⟩
  obtain ⟨hV', hwt⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime H.conj T (e : ArithSemidirectProduct₂AtEveryPrime A) hV hw
  obtain ⟨-, hwt'⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime H.conj T (e : ArithSemidirectProduct₂AtEveryPrime A) hV hw'
  show T.act e _ = _
  rw [formRatio₂AtEveryPrime, formRatio₂AtEveryPrime, formOfWeightFunction_conjugateSubgroup_eq_act_mul_atEveryPrime H.gal H.om T e Dx hDx hV hw hV', formOfWeightFunction_conjugateSubgroup_eq_act_mul_atEveryPrime H.gal H.om T e Dx hDx hV hw' hV']
  by_cases hb : formOfWeightFunction₂AtEveryPrime T.toPre0AtEveryPrime V w' = 0
  · rw [hb, div_zero, map_zero, zero_mul, div_zero]
  · have hc : Dx (T.act e T.x) ≠ 0 := by
      intro hc
      apply hb
      have k := formOfWeightFunction_conjugateSubgroup_eq_act_mul_atEveryPrime H.gal H.om T e⁻¹ Dx hDx hV' hwt' (by
        rw [InvMemClass.coe_inv, conjugateSubgroup_inv_conjugateSubgroup₂_atEveryPrime]; exact hV)
      rw [InvMemClass.coe_inv, conjugateSubgroup_inv_conjugateSubgroup₂_atEveryPrime, e3_tr_inv_atEveryPrime, formOfWeightFunction_conjugateSubgroup_eq_act_mul_atEveryPrime H.gal H.om T e Dx hDx hV hw' hV', hc,
        mul_zero, map_zero, zero_mul] at k
      exact k
    rw [mul_div_mul_right _ _ hc, map_div₀]

theorem le_curveStabiliser_atEveryPrime : T.E ≤ curveStabiliserAtEveryPrime H T hT := fun e he => ⟨_, good_tower_act_atEveryPrime H T hT ⟨e, he⟩⟩

theorem enlargedAction_eq_act_atEveryPrime (e : T.E) (z : T.KK) : enlargedActionAtEveryPrime H T hT ⟨e, le_curveStabiliser_atEveryPrime H T hT e.2⟩ z = T.act e z := by
  rw [enlargedAction_apply_atEveryPrime, good_towerEndomorphism_unique_atEveryPrime H T hT (enlargedHom_good_atEveryPrime H T hT _) (good_tower_act_atEveryPrime H T hT e)]; rfl

end

end

end AbsoluteGrothendieck.W82.En
