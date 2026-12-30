import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.KummerPairingStatements

noncomputable section

namespace PadicSections
namespace G
namespace ConstantDivisorClasses

open B V UnramifiedGaloisCover FrobeniusTraceConstantExtension

theorem mk_eq_iff {K F : Type} [Field K] [Field F] [Algebra K F] (a b : DegreeZeroDivisors K F) :
    (QuotientAddGroup.mk a : PicardZero K F) = QuotientAddGroup.mk b ↔
      ((b : HDiv K F) - (a : HDiv K F)) ∈ Prin K F := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_add,
    AddSubgroup.coe_neg, neg_add_eq_sub]

theorem mk_eq_zero_iff {K F : Type} [Field K] [Field F] [Algebra K F] (a : DegreeZeroDivisors K F) :
    (QuotientAddGroup.mk a : PicardZero K F) = 0 ↔ (a : HDiv K F) ∈ Prin K F := by
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]

theorem place_push_comp {Om F : Type} [Field Om] [Field F] [Algebra Om F] (s t u : ConstantPreservingAut₃ Om F)
    (h : ∀ z, u.σ z = s.σ (t.σ z)) (V : HPlace Om F) :
    HPlace.push u V = HPlace.push s (HPlace.push t V) := by
  have hs : ∀ x, u.σ.symm x = t.σ.symm (s.σ.symm x) := by
    intro x
    apply u.σ.injective
    rw [RingEquiv.apply_symm_apply, h, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  apply Subtype.ext
  ext x
  change u.σ.symm x ∈ V.1 ↔ t.σ.symm (s.σ.symm x) ∈ V.1
  rw [hs]

theorem div_push_comp {Om F : Type} [Field Om] [Field F] [Algebra Om F] (s t u : ConstantPreservingAut₃ Om F)
    (h : ∀ z, u.σ z = s.σ (t.σ z)) (D : HDiv Om F) :
    HDiv.push u D = HDiv.push s (HDiv.push t D) := by
  simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  rw [← Finsupp.mapDomain_comp]
  congr 1
  funext V
  exact place_push_comp s t u h V

theorem push_single {Om F : Type} [Field Om] [Field F] [Algebra Om F] (s : ConstantPreservingAut₃ Om F)
    (V : HPlace Om F) (a : ℤ) :
    HDiv.push s (Finsupp.single V a) = Finsupp.single (HPlace.push s V) a := by
  simp [HDiv.push, Finsupp.mapDomain_single]

theorem conDiv_push {k K Om F : Type} [Field k] [Field K] [Algebra k K] [Field Om] [Field F]
    [Algebra Om F] (cP : HPlace k K → HPlace Om F) (s : ConstantPreservingAut₃ Om F)
    (hcP : ∀ P, HPlace.push s (cP P) = cP P) (D : HDiv k K) :
    HDiv.push s (conDiv cP D) = conDiv cP D := by
  simp only [conDiv, HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  rw [← Finsupp.mapDomain_comp]
  congr 1
  funext P
  exact hcP P

theorem conDiv_mem_principal {k K Om F : Type} [Field k] [Field K] [Algebra k K] [Field Om] [Field F]
    [Algebra Om F] [Algebra K F] (cP : HPlace k K → HPlace Om F)
    (hdiv : ∀ (f : K) (D : HDiv k K), f ≠ 0 → IsDivOf k K f D →
      IsDivOf Om F (algebraMap K F f) (conDiv cP D)) {D : HDiv k K} (hD : D ∈ Prin k K) :
    conDiv cP D ∈ Prin Om F := by
  obtain ⟨f, hf, hfD⟩ := hD
  exact ⟨algebraMap K F f, (map_ne_zero (algebraMap K F)).2 hf, hdiv f D hf hfD⟩

end ConstantDivisorClasses
end G
end PadicSections
