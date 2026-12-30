import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.FiniteOrbits

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois
noncomputable section

variable {k KK E : Type} [Field k] [Field KK] [Algebra k KK] [Group E]

def fixedFieldOfSet (af : E →* RingAut KK) (S : Set E) (hk : ∀ f ∈ S, ∀ c : k, af f (algebraMap k KK c) = algebraMap k KK c) :
    IntermediateField k KK where
  carrier := {z | ∀ f ∈ S, af f z = z}
  mul_mem' {a b} ha hb f hf := (map_mul (af f) a b).trans (by rw [ha f hf, hb f hf])
  one_mem' f _ := map_one (af f)
  add_mem' {a b} ha hb f hf := (map_add (af f) a b).trans (by rw [ha f hf, hb f hf])
  zero_mem' f _ := map_zero (af f)
  algebraMap_mem' c f hf := hk f hf c
  inv_mem' a ha f hf := (map_inv₀ (af f) a).trans (by rw [ha f hf])

theorem fixF_mem {af : E →* RingAut KK} {S : Set E} {hk : ∀ f ∈ S, ∀ c : k, af f (algebraMap k KK c) = algebraMap k KK c}
    (z : KK) : z ∈ fixedFieldOfSet af S hk ↔ ∀ f ∈ S, af f z = z := Iff.rfl

variable {af : E →* RingAut KK} {S : Set E} {hk : ∀ f ∈ S, ∀ c : k, af f (algebraMap k KK c) = algebraMap k KK c}

theorem action_mem_fixedFieldOfSet (hS : ∀ e : E, ∀ f ∈ S, e⁻¹ * f * e ∈ S) (e : E) (z : fixedFieldOfSet af S hk) :
    af e (z : KK) ∈ fixedFieldOfSet af S hk := fun f hf => by
  have h1 : f * e = e * (e⁻¹ * f * e) := by group
  rw [← ringAutAction_mul_apply₂, h1, ringAutAction_mul_apply₂, z.2 _ (hS e f hf)]

def restrictFixedFieldOfSet (hS : ∀ e : E, ∀ f ∈ S, e⁻¹ * f * e ∈ S) (e : E) : RingAut (fixedFieldOfSet af S hk) where
  toFun z := ⟨af e (z : KK), action_mem_fixedFieldOfSet hS e z⟩
  invFun z := ⟨af e⁻¹ (z : KK), action_mem_fixedFieldOfSet hS e⁻¹ z⟩
  left_inv z := Subtype.ext (ringAutAction_inv_apply_apply af e (z : KK))
  right_inv z := Subtype.ext (by
    show af e (af e⁻¹ (z : KK)) = z
    rw [← ringAutAction_mul_apply₂, mul_inv_cancel, ringAutAction_one_apply])
  map_mul' a b := Subtype.ext (map_mul (af e) (a : KK) b)
  map_add' a b := Subtype.ext (map_add (af e) (a : KK) b)

def fixedFieldOfSetAction (hS : ∀ e : E, ∀ f ∈ S, e⁻¹ * f * e ∈ S) : E →* RingAut (fixedFieldOfSet af S hk) where
  toFun := restrictFixedFieldOfSet hS
  map_one' := RingEquiv.ext fun z => Subtype.ext (ringAutAction_one_apply af (z : KK))
  map_mul' a b := RingEquiv.ext fun z => Subtype.ext (ringAutAction_mul_apply₂ af a b (z : KK))

theorem coe_fixedFieldOfSetAction_apply (hS : ∀ e : E, ∀ f ∈ S, e⁻¹ * f * e ∈ S) (e : E) (z : fixedFieldOfSet af S hk) :
    ((fixedFieldOfSetAction hS e z : fixedFieldOfSet af S hk) : KK) = af e (z : KK) := rfl

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois
