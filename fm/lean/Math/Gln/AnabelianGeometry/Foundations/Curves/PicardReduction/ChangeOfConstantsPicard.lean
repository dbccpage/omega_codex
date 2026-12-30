import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.GaloisAction
import Gln.AnabelianGeometry.Foundations.Curves.DivisorLifting.PrincipalDivisors
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.AutomorphismsPreserveDegree

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {K K' Y : Type} [Field K] [Field K'] [Field Y] [Algebra K Y] [Algebra K' Y]

theorem algebraMap_mem_valuationSubring_of_range_eq (hS : Set.range (algebraMap K Y) = Set.range (algebraMap K' Y))
    (V : ValuationSubring Y) (hV : ∀ c : K, algebraMap K Y c ∈ V) (c : K') :
    algebraMap K' Y c ∈ V := by
  have h : algebraMap K' Y c ∈ Set.range (algebraMap K Y) := hS ▸ ⟨c, rfl⟩
  obtain ⟨c0, hc0⟩ := h
  rw [← hc0]
  exact hV c0

def PlaceEquivOfRangeEq (hS : Set.range (algebraMap K Y) = Set.range (algebraMap K' Y)) :
    HPlace K Y ≃ HPlace K' Y where
  toFun V := ⟨V.1, algebraMap_mem_valuationSubring_of_range_eq hS V.1 V.2.1, V.2.2⟩
  invFun V := ⟨V.1, algebraMap_mem_valuationSubring_of_range_eq hS.symm V.1 V.2.1, V.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def DivisorEquivOfRangeEq (hS : Set.range (algebraMap K Y) = Set.range (algebraMap K' Y)) :
    HDiv K Y ≃+ HDiv K' Y :=
  Finsupp.domCongr (PlaceEquivOfRangeEq hS)

theorem divisorEquivOfRangeEq_eq (hS : Set.range (algebraMap K Y) = Set.range (algebraMap K' Y))
    (D : HDiv K Y) : DivisorEquivOfRangeEq hS D = Finsupp.mapDomain (PlaceEquivOfRangeEq hS) D := by
  simp [DivisorEquivOfRangeEq, Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain]

theorem divisorEquivOfRangeEq_mem_principal (hS : Set.range (algebraMap K Y) = Set.range (algebraMap K' Y))
    {D : HDiv K Y} (hD : D ∈ Prin K Y) : DivisorEquivOfRangeEq hS D ∈ Prin K' Y := by
  obtain ⟨f, hf, hfD⟩ := hD
  refine ⟨f, hf, fun V t ht => ?_⟩
  have := hfD ((PlaceEquivOfRangeEq hS).symm V) t ht
  exact this

theorem deg_divisorEquivOfRangeEq (hS : Set.range (algebraMap K Y) = Set.range (algebraMap K' Y))
    (hall : ∀ V : HPlace K Y, V.deg = 1) (hall' : ∀ V : HPlace K' Y, V.deg = 1) (D : HDiv K Y) :
    HDiv.deg (DivisorEquivOfRangeEq hS D) = HDiv.deg D := by
  rw [divisorEquivOfRangeEq_eq]
  exact divisor_deg_mapDomain hall' hall _ D

def DegreeZeroDivisorMapOfRangeEq (hS : Set.range (algebraMap K Y) = Set.range (algebraMap K' Y))
    (hall : ∀ V : HPlace K Y, V.deg = 1) (hall' : ∀ V : HPlace K' Y, V.deg = 1) :
    DegreeZeroDivisors K Y →+ DegreeZeroDivisors K' Y :=
  (((DivisorEquivOfRangeEq hS).toAddMonoidHom).comp (DegreeZeroDivisors K Y).subtype).codRestrict (DegreeZeroDivisors K' Y)
    fun D => by
      change HDiv.deg (DivisorEquivOfRangeEq hS D.1) = 0
      rw [deg_divisorEquivOfRangeEq hS hall hall']
      exact D.2

def PicZeroMapOfRangeEq (hS : Set.range (algebraMap K Y) = Set.range (algebraMap K' Y))
    (hall : ∀ V : HPlace K Y, V.deg = 1) (hall' : ∀ V : HPlace K' Y, V.deg = 1) :
    PicardZero K Y →+ PicardZero K' Y :=
  QuotientAddGroup.map _ _ (DegreeZeroDivisorMapOfRangeEq hS hall hall') fun D hD => by
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf] at *
    exact divisorEquivOfRangeEq_mem_principal hS hD

theorem picZeroMapOfRangeEq_mk (hS : Set.range (algebraMap K Y) = Set.range (algebraMap K' Y))
    (hall : ∀ V : HPlace K Y, V.deg = 1) (hall' : ∀ V : HPlace K' Y, V.deg = 1) (D : DegreeZeroDivisors K Y) :
    PicZeroMapOfRangeEq hS hall hall' (QuotientAddGroup.mk D) =
      QuotientAddGroup.mk (DegreeZeroDivisorMapOfRangeEq hS hall hall' D) := rfl

theorem picZeroMapOfRangeEq_inv (hS : Set.range (algebraMap K Y) = Set.range (algebraMap K' Y))
    (hall : ∀ V : HPlace K Y, V.deg = 1) (hall' : ∀ V : HPlace K' Y, V.deg = 1) (x : PicardZero K Y) :
    PicZeroMapOfRangeEq hS.symm hall' hall (PicZeroMapOfRangeEq hS hall hall' x) = x := by
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    rw [picZeroMapOfRangeEq_mk, picZeroMapOfRangeEq_mk]
    congr 1
    apply Subtype.ext
    ext V
    simp [DegreeZeroDivisorMapOfRangeEq, DivisorEquivOfRangeEq, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
    rfl

theorem divisorEquivOfRangeEq_push (hS : Set.range (algebraMap K Y) = Set.range (algebraMap K' Y))
    (s : ConstantPreservingAut₃ K Y) (s' : ConstantPreservingAut₃ K' Y) (hs : s'.σ = s.σ) (D : HDiv K Y) :
    DivisorEquivOfRangeEq hS (HDiv.push s D) = HDiv.push s' (DivisorEquivOfRangeEq hS D) := by
  rw [divisorEquivOfRangeEq_eq, divisorEquivOfRangeEq_eq]
  simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  congr 1
  funext V
  apply Subtype.ext
  change V.1.comap s.σ.symm.toRingHom = V.1.comap s'.σ.symm.toRingHom
  rw [hs]

theorem picZeroMapOfRangeEq_push (hS : Set.range (algebraMap K Y) = Set.range (algebraMap K' Y))
    (hall : ∀ V : HPlace K Y, V.deg = 1) (hall' : ∀ V : HPlace K' Y, V.deg = 1)
    (s : ConstantPreservingAut₃ K Y) (s' : ConstantPreservingAut₃ K' Y) (hs : s'.σ = s.σ) (x : PicardZero K Y) :
    PicZeroMapOfRangeEq hS hall hall' (PicardZero.push placeDegreeAutInvariant_holds.{0} s x) =
      PicardZero.push placeDegreeAutInvariant_holds.{0} s' (PicZeroMapOfRangeEq hS hall hall' x) := by
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    simp only [PicZeroMapOfRangeEq, PicardZero.push, QuotientAddGroup.map_mk]
    congr 1
    apply Subtype.ext
    exact divisorEquivOfRangeEq_push hS s s' hs D.1

end G
end PadicSections
