import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.LatticeReduction.Statements
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFieldsProofs.EfAuto.LatticeOffPlaces
open CategoryTheory MonoidalCategory ArtinAllFields.EF ArtinAllFields.EF.Sh ArtinAllFields.Cx

section defs
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def grp (T₁ T₂ : Set (Pl K)) (J₁ J₂ : Subgroup (GA K N)) : Subgroup (GA K N) where
  carrier := {g | part (T₁ ∪ T₂) g = g ∧ part T₁ g ∈ J₁ ∧ part T₂ g ∈ J₂}
  mul_mem' := fun {a b} ha hb => ⟨by rw [map_mul, ha.1, hb.1], by rw [map_mul]; exact J₁.mul_mem ha.2.1 hb.2.1,
    by rw [map_mul]; exact J₂.mul_mem ha.2.2 hb.2.2⟩
  one_mem' := ⟨map_one _, by rw [map_one]; exact J₁.one_mem, by rw [map_one]; exact J₂.one_mem⟩
  inv_mem' := fun {a} ha => ⟨by rw [map_inv, ha.1], by rw [map_inv]; exact J₁.inv_mem ha.2.1, by rw [map_inv]; exact J₂.inv_mem ha.2.2⟩

variable {T₁ T₂ : Set (Pl K)} {J₁ J₂ : Subgroup (GA K N)}

def p₁ : grp T₁ T₂ J₁ J₂ →* J₁ where
  toFun g := ⟨part T₁ g.1, g.2.2.1⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul (part T₁) a.1 b.1)

def p₂ : grp T₁ T₂ J₁ J₂ →* J₂ where
  toFun g := ⟨part T₂ g.1, g.2.2.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul (part T₂) a.1 b.1)

variable {R : Type} [CommRing R]

def tens (W₁ : Rep.{0} R J₁) (W₂ : Rep.{0} R J₂) : Rep.{0} R (grp T₁ T₂ J₁ J₂) :=
  Rep.of (X := W₁ ⊗[R] W₂)
    { toFun := fun g => TensorProduct.map (W₁.ρ (p₁ g)) (W₂.ρ (p₂ g))
      map_one' := by simp only [map_one, TensorProduct.map_one]
      map_mul' := fun a b => by simp only [map_mul, TensorProduct.map_mul] }
end defs

def CompactInductionTensor : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (R : Type) [CommRing R]
  (T₁ T₂ : Set (Pl K)) (J₁ J₂ : Subgroup (GA K N)), Disjoint T₁ T₂ → IsCompactOpenSubgroupAt T₁ J₁ → IsCompactOpenSubgroupAt T₂ J₂ →
  ∀ (W₁ : Rep.{0} R J₁) (W₂ : Rep.{0} R J₂), IsSmoothRep W₁ → IsSmoothRep W₂ →
  Nonempty ((compactInductionFunctor R T₁ J₁).obj W₁ ⊗ (compactInductionFunctor R T₂ J₂).obj W₂ ≅ (compactInductionFunctor R (T₁ ∪ T₂) (grp T₁ T₂ J₁ J₂)).obj (tens W₁ W₂))

def S1OffLatJ : Prop := CompactInductionTensor → ArtinAllFieldsProofs.EfAuto.AlgebraicModule.S1OffLat

end ArtinAllFieldsProofs.EfAuto.LatticeOffPlaces
