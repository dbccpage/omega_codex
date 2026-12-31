import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.PicardTorsion

noncomputable section

namespace PadicSections
namespace G

open B

variable {k F : Type} [Field k] [Field F] [Algebra k F] {l : ℕ}

def rootDivisor (f : divisibleDivisorUnits k F l) : HDiv k F := Classical.choose f.2

theorem rootDivisor_spec (f : divisibleDivisorUnits k F l) : IsDivOf k F ((f : Fˣ) : F) (l • rootDivisor f) :=
  Classical.choose_spec f.2

theorem rootDivisor_eq (hex : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) (hl : 0 < l)
    (f : divisibleDivisorUnits k F l) {E : HDiv k F} (hE : IsDivOf k F ((f : Fˣ) : F) (l • E)) :
    rootDivisor f = E :=
  divisor_nsmul_injective hl (PadicSections.K.HyperellipticPrincipalDivisors.div_unique hex (rootDivisor_spec f) hE)

theorem mem_degreeZero_of_isDivOf_nsmul (hdeg : ∀ D ∈ Prin k F, HDiv.deg D = 0) (hl : 0 < l) {f : F} (hf : f ≠ 0)
    {E : HDiv k F} (hE : IsDivOf k F f (l • E)) : E ∈ DegreeZeroDivisors k F := by
  have h := hdeg (l • E) ⟨f, hf, hE⟩
  change degHom k F E = 0
  have h3 : degHom k F (l • E) = 0 := h
  rw [map_nsmul, nsmul_eq_mul] at h3
  have : (l : ℤ) ≠ 0 := by exact_mod_cast hl.ne'
  exact (mul_eq_zero.1 h3).resolve_left this

def rootDivisorClass (hdeg : ∀ D ∈ Prin k F, HDiv.deg D = 0) (hl : 0 < l) (f : divisibleDivisorUnits k F l) :
    PicardZero k F :=
  QuotientAddGroup.mk ⟨rootDivisor f, mem_degreeZero_of_isDivOf_nsmul hdeg hl (f : Fˣ).ne_zero (rootDivisor_spec f)⟩

theorem rootDivisorClass_eq (hex : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
    (hdeg : ∀ D ∈ Prin k F, HDiv.deg D = 0) (hl : 0 < l) (f : divisibleDivisorUnits k F l) {E : HDiv k F}
    (hE : IsDivOf k F ((f : Fˣ) : F) (l • E)) (hE0 : E ∈ DegreeZeroDivisors k F) :
    rootDivisorClass hdeg hl f = QuotientAddGroup.mk ⟨E, hE0⟩ := by
  unfold rootDivisorClass
  congr 1
  exact Subtype.ext (rootDivisor_eq hex hl f hE)

theorem rootDivisorClass_tors (hdeg : ∀ D ∈ Prin k F, HDiv.deg D = 0) (hl : 0 < l) (f : divisibleDivisorUnits k F l) :
    rootDivisorClass hdeg hl f ∈ Pic0Tors k F l := by
  show l • rootDivisorClass hdeg hl f = 0
  unfold rootDivisorClass
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf,
    AddSubgroup.coe_nsmul]
  exact ⟨_, (f : Fˣ).ne_zero, rootDivisor_spec f⟩

def rootDivisorClassHom (hex : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
    (hdeg : ∀ D ∈ Prin k F, HDiv.deg D = 0) (hl : 0 < l) :
    divisibleDivisorUnits k F l →* Multiplicative (Pic0Tors k F l) where
  toFun f := Multiplicative.ofAdd ⟨rootDivisorClass hdeg hl f, rootDivisorClass_tors hdeg hl f⟩
  map_one' := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    show rootDivisorClass hdeg hl 1 = 0
    have h0 : IsDivOf k F (((1 : divisibleDivisorUnits k F l) : Fˣ) : F) (l • (0 : HDiv k F)) := by
      simpa using (isDivOf_one₂ (k := k) (F := F))
    rw [rootDivisorClass_eq hex hdeg hl 1 h0 (zero_mem _)]
    rfl
  map_mul' f g := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    show rootDivisorClass hdeg hl (f * g) = rootDivisorClass hdeg hl f + rootDivisorClass hdeg hl g
    have h0 : IsDivOf k F (((f * g : divisibleDivisorUnits k F l) : Fˣ) : F) (l • (rootDivisor f + rootDivisor g)) := by
      rw [smul_add]; exact PadicSections.K.HyperellipticPrincipalDivisors.div_mul (rootDivisor_spec f) (rootDivisor_spec g)
    rw [rootDivisorClass_eq hex hdeg hl (f * g) h0
      (add_mem (mem_degreeZero_of_isDivOf_nsmul hdeg hl (f : Fˣ).ne_zero (rootDivisor_spec f))
        (mem_degreeZero_of_isDivOf_nsmul hdeg hl (g : Fˣ).ne_zero (rootDivisor_spec g)))]
    rfl

end G
end PadicSections

end
