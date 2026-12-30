import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussRing.Defs

noncomputable section

namespace PadicSections
namespace G
namespace GaussRingResidueMap

open Polynomial

variable {F : Type} [Field F] (u : ValuationSubring F)

def val (f g : Polynomial u) : RatFunc (IsLocalRing.ResidueField u) :=
  algebraMap _ (RatFunc (IsLocalRing.ResidueField u)) (phi u f) /
    algebraMap _ (RatFunc (IsLocalRing.ResidueField u)) (phi u g)

theorem A_ne {q : Polynomial (IsLocalRing.ResidueField u)} (h : q ≠ 0) :
    algebraMap _ (RatFunc (IsLocalRing.ResidueField u)) q ≠ 0 :=
  (map_ne_zero_iff _ (RatFunc.algebraMap_injective _)).mpr h

theorem val_eq {x : RatFunc F} {f g f' g' : Polynomial u} (h : Rep u x f g) (h' : Rep u x f' g') :
    val u f g = val u f' g' := by
  unfold val
  rw [div_eq_div_iff (A_ne u h.1) (A_ne u h'.1), ← map_mul, ← map_mul, ← map_mul, ← map_mul,
    cross u h h']

def gaussResidueFun₂ (x : GaussValuationRing u) : RatFunc (IsLocalRing.ResidueField u) :=
  val u (Classical.choose ((mem_gaussValuationRing_iff_exists_rep u).1 x.2))
    (Classical.choose (Classical.choose_spec ((mem_gaussValuationRing_iff_exists_rep u).1 x.2)))

theorem gaussResidueFun_eq_val_of_rep {x : GaussValuationRing u} {f g : Polynomial u} (h : Rep u x f g) : gaussResidueFun₂ u x = val u f g :=
  val_eq u (Classical.choose_spec (Classical.choose_spec ((mem_gaussValuationRing_iff_exists_rep u).1 x.2))) h

theorem mem_of_rep {x : RatFunc F} {f g : Polynomial u} (h : Rep u x f g) : x ∈ GaussValuationRing u := ⟨f, g, h⟩

def rho : GaussValuationRing u →+* RatFunc (IsLocalRing.ResidueField u) where
  toFun := gaussResidueFun₂ u
  map_one' := by
    have h : Rep u ((1 : GaussValuationRing u) : RatFunc F) 1 1 := by simpa using rep_of u 1
    rw [gaussResidueFun_eq_val_of_rep u h]; simp [val]
  map_mul' x y := by
    obtain ⟨f, g, h⟩ := (mem_gaussValuationRing_iff_exists_rep u).1 x.2
    obtain ⟨f', g', h'⟩ := (mem_gaussValuationRing_iff_exists_rep u).1 y.2
    rw [gaussResidueFun_eq_val_of_rep u h, gaussResidueFun_eq_val_of_rep u h', gaussResidueFun_eq_val_of_rep u (x := x * y) (rep_mul u h h')]
    unfold val; rw [map_mul, map_mul, map_mul, map_mul, mul_div_mul_comm]
  map_zero' := by
    rw [gaussResidueFun_eq_val_of_rep u (x := 0) (rep_zero u)]; simp [val]
  map_add' x y := by
    obtain ⟨f, g, h⟩ := (mem_gaussValuationRing_iff_exists_rep u).1 x.2
    obtain ⟨f', g', h'⟩ := (mem_gaussValuationRing_iff_exists_rep u).1 y.2
    rw [gaussResidueFun_eq_val_of_rep u h, gaussResidueFun_eq_val_of_rep u h', gaussResidueFun_eq_val_of_rep u (x := x + y) (rep_add u h h')]
    unfold val
    rw [div_add_div _ _ (A_ne u h.1) (A_ne u h'.1)]
    simp only [map_add, map_mul]; ring

theorem rho_rep {x : GaussValuationRing u} {f g : Polynomial u} (h : Rep u x f g) : rho u x = val u f g :=
  gaussResidueFun_eq_val_of_rep u h

end GaussRingResidueMap
end G
end PadicSections
