import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.FieldTransport.Places
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.FieldTransport.RiemannRochGenus

noncomputable section

namespace PadicSections
namespace G
open B

namespace PicZeroTorsionTransport

open B.UnivA B.UnivB B.UnivC

variable {K F K' F' : Type} [Field K] [Field F] [Algebra K F] [Field K'] [Field F'] [Algebra K' F']
  (eK : K ≃+* K') (eF : F ≃+* F') (h : ∀ c, eF (algebraMap K F c) = algebraMap K' F' (eK c))

def placeEquiv₂ : HPlace K F ≃ HPlace K' F' :=
  Equiv.ofBijective (pmap eK eF h) ⟨pmap_inj eK eF h, pmap_surj eK eF h⟩

def divEquiv : HDiv K F ≃+ HDiv K' F' := Finsupp.domCongr (placeEquiv₂ eK eF h)

theorem divEquiv_apply (D : HDiv K F) (V : HPlace K F) :
    divEquiv eK eF h D (pmap eK eF h V) = D V := by
  have : pmap eK eF h V = placeEquiv₂ eK eF h V := rfl
  rw [this]
  simp [divEquiv, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]

theorem veq_iff (V : HPlace K F) (a b : F') :
    (pmap eK eF h V).1.valuation a = (pmap eK eF h V).1.valuation b ↔
      V.1.valuation (eF.symm a) = V.1.valuation (eF.symm b) := by
  rw [le_antisymm_iff, le_antisymm_iff, vle_iff eK eF h, vle_iff eK eF h]

theorem isDivOf_iff (f : F) (D : HDiv K F) :
    IsDivOf K F f D ↔ IsDivOf K' F' (eF f) (divEquiv eK eF h D) := by
  constructor
  · intro H W t ht
    obtain ⟨V, rfl⟩ := pmap_surj eK eF h W
    rw [divEquiv_apply, ← map_zpow₀ (pmap eK eF h V).1.valuation, veq_iff eK eF h,
      RingEquiv.symm_apply_apply, map_zpow₀ eF.symm, map_zpow₀ V.1.valuation]
    exact H V _ ((isUnif_iff eK eF h V t).1 ht)
  · intro H V t ht
    have ht' : IsUnif (pmap eK eF h V) (eF t) := by
      rw [isUnif_iff eK eF h, RingEquiv.symm_apply_apply]; exact ht
    have := H (pmap eK eF h V) (eF t) ht'
    rw [divEquiv_apply, ← map_zpow₀ (pmap eK eF h V).1.valuation, veq_iff eK eF h,
      RingEquiv.symm_apply_apply, map_zpow₀ eF.symm, RingEquiv.symm_apply_apply,
      map_zpow₀ V.1.valuation] at this
    exact this

theorem mem_prin_iff_divEquiv_mem (D : HDiv K F) : D ∈ Prin K F ↔ divEquiv eK eF h D ∈ Prin K' F' := by
  constructor
  · rintro ⟨f, hf, H⟩
    exact ⟨eF f, by simpa using hf, (isDivOf_iff eK eF h f D).1 H⟩
  · rintro ⟨f', hf, H⟩
    refine ⟨eF.symm f', by simpa using hf, ?_⟩
    rw [isDivOf_iff eK eF h, RingEquiv.apply_symm_apply]
    exact H

theorem deg_eq (D : HDiv K F) : HDiv.deg (divEquiv eK eF h D) = HDiv.deg D := by
  have : divEquiv eK eF h D = D.mapDomain (pmap eK eF h) := by
    simp only [divEquiv, Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain]
    rfl
  rw [this, deg_map]

theorem divEquiv_mem_div0_iff (D : HDiv K F) : divEquiv eK eF h D ∈ DegreeZeroDivisors K' F' ↔ D ∈ DegreeZeroDivisors K F := by
  simp only [DegreeZeroDivisors, AddMonoidHom.mem_ker]
  change HDiv.deg _ = 0 ↔ HDiv.deg _ = 0
  rw [deg_eq]

def div0Equiv : DegreeZeroDivisors K F ≃+ DegreeZeroDivisors K' F' where
  toFun D := ⟨divEquiv eK eF h D.1, (divEquiv_mem_div0_iff eK eF h D.1).2 D.2⟩
  invFun D := ⟨(divEquiv eK eF h).symm D.1,
    (divEquiv_mem_div0_iff eK eF h _).1 (by rw [AddEquiv.apply_symm_apply]; exact D.2)⟩
  left_inv D := Subtype.ext ((divEquiv eK eF h).symm_apply_apply D.1)
  right_inv D := Subtype.ext ((divEquiv eK eF h).apply_symm_apply D.1)
  map_add' D E := Subtype.ext (map_add (divEquiv eK eF h) D.1 E.1)

def pic0Equiv : PicardZero K F ≃+ PicardZero K' F' :=
  QuotientAddGroup.congr _ _ (div0Equiv eK eF h) (by
    ext x
    show x ∈ AddSubgroup.map (div0Equiv eK eF h).toAddMonoidHom _ ↔ _
    rw [AddSubgroup.mem_map_equiv, AddSubgroup.mem_addSubgroupOf,
      AddSubgroup.mem_addSubgroupOf]
    change (divEquiv eK eF h).symm x.1 ∈ Prin K F ↔ _
    rw [mem_prin_iff_divEquiv_mem eK eF h, AddEquiv.apply_symm_apply])

def torsEquiv (n : ℕ) : Pic0Tors K F n ≃+ Pic0Tors K' F' n where
  toFun x := ⟨pic0Equiv eK eF h x.1, by
    change n • _ = 0
    rw [← map_nsmul, show n • x.1 = 0 from x.2, map_zero]⟩
  invFun y := ⟨(pic0Equiv eK eF h).symm y.1, by
    change n • _ = 0
    rw [← map_nsmul, show n • y.1 = 0 from y.2, map_zero]⟩
  left_inv x := Subtype.ext ((pic0Equiv eK eF h).symm_apply_apply x.1)
  right_inv y := Subtype.ext ((pic0Equiv eK eF h).apply_symm_apply y.1)
  map_add' x y := Subtype.ext (map_add (pic0Equiv eK eF h) x.1 y.1)

end PicZeroTorsionTransport

theorem card_pic0Tors_eq_of_ringEquiv {K F K' F' : Type} [Field K] [Field F] [Algebra K F] [Field K'] [Field F']
    [Algebra K' F'] (eK : K ≃+* K') (eF : F ≃+* F')
    (h : ∀ c, eF (algebraMap K F c) = algebraMap K' F' (eK c)) (n : ℕ) :
    Nat.card (Pic0Tors K F n) = Nat.card (Pic0Tors K' F' n) :=
  Nat.card_congr (PicZeroTorsionTransport.torsEquiv eK eF h n).toEquiv

end G
end PadicSections

end
