import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.TowerEnlargement.EnlargedGroup

namespace AbsoluteGrothendieck.W82.En
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.E3
set_option autoImplicit false
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

section
variable (H : towerEnlargementHypotheses X A) (T : Pre A) (hT : T.Tower)
include H hT

theorem good_towerEndomorphism_unique {f : ArithSemidirectProduct₂ A} {ψ1 ψ2 : T.KK →+* T.KK} (h1 : e3_Good T.toPre0 f ψ1)
    (h2 : e3_Good T.toPre0 f ψ2) : ψ1 = ψ2 :=
  e3_uniq H.gal H.om T hT ψ1 ψ2 (fun s => by rw [h1.1, h2.1])
    (fun V hV w hw w' hw' => by rw [h1.2 V hV w hw w' hw', h2.2 V hV w hw w' hw'])

def enlargedHom (f : curveStabiliser H T hT) : T.KK →+* T.KK := f.2.choose

theorem enlargedHom_good (f : curveStabiliser H T hT) : e3_Good T.toPre0 f (enlargedHom H T hT f) := f.2.choose_spec

theorem enlargedHom_mul (f g : curveStabiliser H T hT) : enlargedHom H T hT (f * g) = (enlargedHom H T hT f).comp (enlargedHom H T hT g) :=
  good_towerEndomorphism_unique H T hT (enlargedHom_good H T hT _) (good_mul_comp₂ H T (enlargedHom_good H T hT f) (enlargedHom_good H T hT g))

theorem enlargedHom_one : enlargedHom H T hT 1 = RingHom.id T.KK :=
  good_towerEndomorphism_unique H T hT (enlargedHom_good H T hT _) (good_one_id₂ T.toPre0)

def enlargedAut (f : curveStabiliser H T hT) : RingAut T.KK :=
  RingEquiv.ofRingHom (enlargedHom H T hT f) (enlargedHom H T hT f⁻¹)
    (by rw [← enlargedHom_mul, mul_inv_cancel, enlargedHom_one]) (by rw [← enlargedHom_mul, inv_mul_cancel, enlargedHom_one])

def enlargedAction : curveStabiliser H T hT →* RingAut T.KK where
  toFun := enlargedAut H T hT
  map_one' := by
    ext z; show enlargedHom H T hT 1 z = z; rw [enlargedHom_one]; rfl
  map_mul' f g := by
    ext z; show enlargedHom H T hT (f * g) z = _; rw [enlargedHom_mul]; rfl

theorem enlargedAction_apply (f : curveStabiliser H T hT) (z : T.KK) : enlargedAction H T hT f z = enlargedHom H T hT f z := rfl

theorem good_tower_act (e : T.E) : e3_Good T.toPre0 (e : ArithSemidirectProduct₂ A) (T.act e : T.KK →+* T.KK) := by
  have htop : IsOpen ((⊤ : Subgroup X.F) : Set X.F) := isOpen_univ
  have := e3_fd H.gal T.toPre0 htop
  obtain ⟨Dx, hDx, -⟩ := (H.om X A T ⊤ htop).2
  refine ⟨fun s => T.semi e s, fun V hV w hw w' hw' => ?_⟩
  obtain ⟨hV', hwt⟩ := isOpen_conj_and_conj_form_mem H.conj T (e : ArithSemidirectProduct₂ A) hV hw
  obtain ⟨-, hwt'⟩ := isOpen_conj_and_conj_form_mem H.conj T (e : ArithSemidirectProduct₂ A) hV hw'
  show T.act e _ = _
  rw [formRatio₂, formRatio₂, formOfWeightFunction_conjugateSubgroup_eq_act_mul H.gal H.om T e Dx hDx hV hw hV', formOfWeightFunction_conjugateSubgroup_eq_act_mul H.gal H.om T e Dx hDx hV hw' hV']
  by_cases hb : formOfWeightFunction₂ T.toPre0 V w' = 0
  · rw [hb, div_zero, map_zero, zero_mul, div_zero]
  · have hc : Dx (T.act e T.x) ≠ 0 := by
      intro hc
      apply hb
      have k := formOfWeightFunction_conjugateSubgroup_eq_act_mul H.gal H.om T e⁻¹ Dx hDx hV' hwt' (by
        rw [InvMemClass.coe_inv, conjugateSubgroup_inv_conjugateSubgroup₂]; exact hV)
      rw [InvMemClass.coe_inv, conjugateSubgroup_inv_conjugateSubgroup₂, e3_tr_inv, formOfWeightFunction_conjugateSubgroup_eq_act_mul H.gal H.om T e Dx hDx hV hw' hV', hc,
        mul_zero, map_zero, zero_mul] at k
      exact k
    rw [mul_div_mul_right _ _ hc, map_div₀]

theorem le_curveStabiliser : T.E ≤ curveStabiliser H T hT := fun e he => ⟨_, good_tower_act H T hT ⟨e, he⟩⟩

theorem enlargedAction_eq_act (e : T.E) (z : T.KK) : enlargedAction H T hT ⟨e, le_curveStabiliser H T hT e.2⟩ z = T.act e z := by
  rw [enlargedAction_apply, good_towerEndomorphism_unique H T hT (enlargedHom_good H T hT _) (good_tower_act H T hT e)]; rfl

end
end
end AbsoluteGrothendieck.W82.En
