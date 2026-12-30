import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroMaximalIdeal.Statement

namespace PadicSections
namespace G
namespace GenusZeroMaximalIdealLemmas

open PadicSections.G.HE

noncomputable section

variable {K : Type} [Field K]

namespace In

variable (I : In K)

theorem below_act_eq (g : GK K) (v : ValuationSubring (Cl K)) : below (HE.act g v) = below v := by
  ext x
  simp [below, HE.act, ValuationSubring.mem_comap]

theorem below_place_act_eq (g : GK K) (u : I.U) : below (I.pl (I.act g u)) = below (I.pl u) := by
  rw [I.place_act, below_act_eq]

theorem act_inv_act_self (g : GK K) (u : I.U) : I.act g⁻¹ (I.act g u) = u := by
  rw [← I.act_mul, inv_mul_cancel, I.act_one]

theorem act_act_inv_self (g : GK K) (u : I.U) : I.act g (I.act g⁻¹ u) = u := by
  rw [← I.act_mul, mul_inv_cancel, I.act_one]

def transportRingHom (g : GK K) : (I.U → Cl K) →+* (I.U → Cl K) where
  toFun := I.tr g
  map_one' := by funext u; simp [tr]
  map_mul' a b := by funext u; simp [tr]
  map_zero' := by funext u; simp [tr]
  map_add' a b := by funext u; simp [tr]

theorem transportRingHom_apply (g : GK K) (ta : I.U → Cl K) : I.transportRingHom g ta = I.tr g ta := rfl

theorem functionTransport_one (ta : I.U → Cl K) : I.tr 1 ta = ta := by
  funext u; simp [tr, I.act_one]

theorem functionTransport_mul (g h : GK K) (ta : I.U → Cl K) : I.tr (g * h) ta = I.tr g (I.tr h ta) := by
  funext u; simp [tr, mul_inv_rev, I.act_mul]

theorem functionTransport_apply_act (g : GK K) (ta : I.U → Cl K) (u : I.U) : I.tr g ta (I.act g u) = g (ta u) := by
  simp [tr, act_inv_act_self]

end In
end
end GenusZeroMaximalIdealLemmas
end G
end PadicSections

namespace PadicSections
namespace G
namespace GenusZeroMaximalIdealLemmas

open PadicSections.G.HE

noncomputable section

variable {K : Type} [Field K]

namespace In

variable (I : In K)

theorem functionTransport_mem_unionSubring (h3 : I.O3) (g : GK K) {ta : I.U → Cl K} (h : ta ∈ I.UnionSubring) : I.tr g ta ∈ I.UnionSubring := by
  obtain ⟨m, hm⟩ := (I.mem_unionSubring h3).1 h
  exact (I.mem_unionSubring h3).2 ⟨m, h3.2.2 m g ta hm⟩

def unionTransport (h3 : I.O3) (g : GK K) : I.UnionSubring →+* I.UnionSubring :=
  (I.transportRingHom g).restrict I.UnionSubring I.UnionSubring (fun _ h => I.functionTransport_mem_unionSubring h3 g h)

@[simp] theorem coe_unionTransport (h3 : I.O3) (g : GK K) (a : I.UnionSubring) :
    ((I.unionTransport h3 g a : I.UnionSubring) : I.U → Cl K) = I.tr g a := rfl

theorem unionTransport_one (h3 : I.O3) (a : I.UnionSubring) : I.unionTransport h3 1 a = a :=
  Subtype.ext (by simp [functionTransport_one])

theorem unionTransport_mul (h3 : I.O3) (g h : GK K) (a : I.UnionSubring) :
    I.unionTransport h3 (g * h) a = I.unionTransport h3 g (I.unionTransport h3 h a) :=
  Subtype.ext (by simp [functionTransport_mul])

theorem unionTransport_mem_maximalIdeal (h3 : I.O3) (g : GK K) {a : I.UnionSubring} (ha : a ∈ I.mm) : I.unionTransport h3 g a ∈ I.mm := by
  obtain ⟨S, hS, h⟩ := ha
  refine ⟨S, hS, fun u hu => ?_⟩
  simp only [coe_unionTransport, tr]
  rw [h (I.act g⁻¹ u) (by rwa [below_place_act_eq]), map_zero]

def residueFieldGaloisAction₂ (h3 : I.O3) (g : GK K) : I.UnionResidueField →+* I.UnionResidueField :=
  Ideal.Quotient.lift I.mm ((Ideal.Quotient.mk I.mm).comp (I.unionTransport h3 g))
    (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.2 (I.unionTransport_mem_maximalIdeal h3 g ha))

@[simp] theorem residueFieldGaloisAction₂_mk (h3 : I.O3) (g : GK K) (a : I.UnionSubring) :
    I.residueFieldGaloisAction₂ h3 g (Ideal.Quotient.mk I.mm a) = Ideal.Quotient.mk I.mm (I.unionTransport h3 g a) := rfl

@[reducible] def unionResidueFieldMulSemiringAction (h3 : I.O3) : MulSemiringAction (GK K) I.UnionResidueField where
  smul g x := I.residueFieldGaloisAction₂ h3 g x
  one_smul x := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    show I.residueFieldGaloisAction₂ h3 1 _ = _
    rw [residueFieldGaloisAction₂_mk, unionTransport_one]
  mul_smul g h x := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    show I.residueFieldGaloisAction₂ h3 (g * h) _ = I.residueFieldGaloisAction₂ h3 g (I.residueFieldGaloisAction₂ h3 h _)
    rw [residueFieldGaloisAction₂_mk, residueFieldGaloisAction₂_mk, residueFieldGaloisAction₂_mk, unionTransport_mul]
  smul_zero g := map_zero (I.residueFieldGaloisAction₂ h3 g)
  smul_add g := map_add (I.residueFieldGaloisAction₂ h3 g)
  smul_one g := map_one (I.residueFieldGaloisAction₂ h3 g)
  smul_mul g := map_mul (I.residueFieldGaloisAction₂ h3 g)

theorem unionResidueField_smul_def (h3 : I.O3) (g : GK K) (x : I.UnionResidueField) :
    (letI := I.unionResidueFieldMulSemiringAction h3; g • x) = I.residueFieldGaloisAction₂ h3 g x := rfl

end In
end
end GenusZeroMaximalIdealLemmas
end G
end PadicSections
