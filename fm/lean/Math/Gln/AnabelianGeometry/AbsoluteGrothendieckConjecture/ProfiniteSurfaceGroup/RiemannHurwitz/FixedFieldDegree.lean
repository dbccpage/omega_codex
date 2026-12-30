import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.RiemannHurwitz.FiniteGroupFixedFields

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.RiemannHurwitz₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section

variable {k : Type} [Field k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {KK : Type} [Field KK] [Algebra k KK] (af : G →* RingAut KK)
  (hk : ∀ (f : G) (s : k), af f (algebraMap k KK s) = algebraMap k KK s)

def subgroupFixedField (H : Subgroup G) : IntermediateField k KK :=
  autSubgroupFixedField (H.map af) (by rintro _ ⟨f, -, rfl⟩ s; exact hk f s)

theorem mem_subgroupFixedField (H : Subgroup G) (z : KK) : z ∈ subgroupFixedField af hk H ↔ ∀ n ∈ H, af n z = z := by
  rw [subgroupFixedField, mem_groupFixedField_iff]
  exact ⟨fun h n hn => h _ ⟨n, hn, rfl⟩, by rintro h _ ⟨n, hn, rfl⟩; exact h n hn⟩

variable {af} {N0 : Subgroup G}

theorem action_mem_subgroupFixedField (hN : N0.Normal) (f : G) (z : KK) (hz : z ∈ subgroupFixedField af hk N0) : af f z ∈ subgroupFixedField af hk N0 := by
  rw [mem_subgroupFixedField] at hz ⊢
  intro n hn
  have h1 := hz _ (hN.conj_mem n hn f⁻¹)
  have h2 : n * f = f * (f⁻¹ * n * f⁻¹⁻¹) := by group
  rw [← RingAut.mul_apply, ← map_mul, h2, map_mul, RingAut.mul_apply, h1]

def restrictSubgroupFixedField (hN : N0.Normal) (f : G) : RingAut (subgroupFixedField af hk N0) where
  toFun z := ⟨af f z, action_mem_subgroupFixedField hk hN f z z.2⟩
  invFun z := ⟨af f⁻¹ z, action_mem_subgroupFixedField hk hN f⁻¹ z z.2⟩
  left_inv z := Subtype.ext (by
    show af f⁻¹ (af f z) = z
    rw [← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl)
  right_inv z := Subtype.ext (by
    show af f (af f⁻¹ z) = z
    rw [← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl)
  map_mul' x y := Subtype.ext (map_mul (af f) (x : KK) y)
  map_add' x y := Subtype.ext (map_add (af f) (x : KK) y)

def subgroupFixedFieldAction (hN : N0.Normal) : G →* RingAut (subgroupFixedField af hk N0) where
  toFun := restrictSubgroupFixedField hk hN
  map_one' := RingEquiv.ext fun z => Subtype.ext (by show af 1 z = z; rw [map_one]; rfl)
  map_mul' a b := RingEquiv.ext fun z => Subtype.ext (by show af (a * b) z = af a (af b z); rw [map_mul]; rfl)

theorem coe_subgroupFixedFieldAction_apply (hN : N0.Normal) (f : G) (z : subgroupFixedField af hk N0) : ((subgroupFixedFieldAction hk hN f z : subgroupFixedField af hk N0) : KK) = af f z := rfl

end

end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.RiemannHurwitz₂
