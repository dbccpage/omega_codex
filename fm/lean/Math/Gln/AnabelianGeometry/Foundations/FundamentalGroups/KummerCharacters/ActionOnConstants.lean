import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerInstance.Constants

noncomputable section

namespace PadicSections
namespace G
namespace KummerActionOnConstants

open B

variable {k L : Type} [Field k] [Field L] [Algebra k L] {n r : ℕ}

theorem append_places_injective {Sx : Fin n → HPlace k L} {P : Fin r → HPlace k L} (hS : Function.Injective Sx)
    (hP : Function.Injective P) (hPS : ∀ j i, P j ≠ Sx i) : Function.Injective (Fin.append Sx P) :=
  Fin.append_injective_iff.2 ⟨hS, hP, fun i j h => hPS j i h.symm⟩

theorem sum_single_append_apply {Sx : Fin n → HPlace k L} {P : Fin r → HPlace k L}
    (hinj : Function.Injective (Fin.append Sx P)) (μ : Fin (n + r) → ℤ) (i : Fin (n + r)) :
    (∑ j, Finsupp.single (Fin.append Sx P j) (μ j)) (Fin.append Sx P i) = μ i := by
  classical
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [Finsupp.single_apply, if_neg]
    exact fun h => hj (hinj h)
  · intro h; exact absurd (Finset.mem_univ i) h

theorem append_mem_labelledPlaces (Sx : Fin n → HPlace k L) (P : Fin r → HPlace k L) (i : Fin (n + r)) :
    Fin.append Sx P i ∈ FrattiniFrame.labelledPlaces Sx P := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]; exact Or.inl (Set.mem_range_self j)
  · rw [Fin.append_right]; exact Or.inr (Set.mem_range_self j)

theorem d_out (Sx : Fin n → HPlace k L) (P : Fin r → HPlace k L) (μ : Fin (n + r) → ℤ)
    (V : HPlace k L) (hV : V ∉ FrattiniFrame.labelledPlaces Sx P) :
    (∑ j, Finsupp.single (Fin.append Sx P j) (μ j)) V = 0 := by
  classical
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Finsupp.single_apply, if_neg]
  intro h; exact hV (h ▸ append_mem_labelledPlaces Sx P j)

section gk

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP (HE.Cl K) p]

def constantsRingEquiv₃ (g : HE.GK K) : HR.kF (K := K) p ≃+* HR.kF (K := K) p :=
  RingEquiv.ofBijective
    ({ toFun := CcHypTwoB.gk p g
       map_one' := Subtype.ext (by simp [CcHypTwoB.gk])
       map_mul' := fun a b => Subtype.ext (by simp [CcHypTwoB.gk])
       map_zero' := Subtype.ext (by simp [CcHypTwoB.gk])
       map_add' := fun a b => Subtype.ext (by simp [CcHypTwoB.gk]) } : HR.kF (K := K) p →+* HR.kF (K := K) p)
    ⟨fun a b h => Subtype.ext (g.injective (congrArg Subtype.val h)), CcHypTwoB.gk_surjective₂ p g⟩

theorem gkE_coe (g : HE.GK K) (c : HR.kF (K := K) p) : ((constantsRingEquiv₃ p g c : HR.kF (K := K) p) : HE.Cl K) = g c :=
  rfl

end gk

end KummerActionOnConstants
end G
end PadicSections
