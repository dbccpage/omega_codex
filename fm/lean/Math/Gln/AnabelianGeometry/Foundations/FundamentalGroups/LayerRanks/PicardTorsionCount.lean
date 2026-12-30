import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.BackAndForth.PicardTorsion
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitQuotientMap.RelativeDegree

noncomputable section

namespace PadicSections
namespace G
namespace BoundedGermPicardTorsionCount

open B UltralimitFunctionField

variable {U : Ultrafilter ℕ} {k F A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (F i)]
  [∀ i, Algebra (k i) (F i)] [∀ i, Field (A i)] (io : ∀ i, F i →+* A i)

def upMap : UP U F →+* UP U A :=
  Ideal.quotientMap (eventuallyZeroIdeal U A) (RingHom.pi fun i => (io i).comp (Pi.evalRingHom F i)) (by
    intro f hf
    show ∀ᶠ i in (U : Filter ℕ), (io i) (f i) = 0
    filter_upwards [hf] with i hi
    rw [hi, map_zero])

theorem upMap_mk (w : ∀ i, F i) : upMap io (mk U w) = mk U (fun i => io i (w i)) := rfl

theorem card_eq (X : Type) [Field X] [Algebra (UP U k) X] (Jx : X →+* UP U A)
    (Sfam : IntermediateField (UP U k) (UP U F)) (hS : (Sfam : Set (UP U F)) = BoundedDegreeClasses (k := k) (L := F) U)
    (hR : Set.range Jx = {x | ∃ w : ∀ i, F i, (∃ N : ℕ, ∀ᶠ i in (U : Filter ℕ),
      functionDegree₂ (k i) (F i) (w i) ≤ N) ∧ x = mk U (fun i => io i (w i))})
    (hc : ∀ c : UP U k, Jx (algebraMap (UP U k) X c) = upMap io (algebraMap (UP U k) (UP U F) c))
    (n : ℕ) : Nat.card (Pic0Tors (UP U k) X n) = Nat.card (Pic0Tors (UP U k) Sfam n) := by
  set ψ : Sfam →+* UP U A := (upMap io).comp (algebraMap Sfam (UP U F))
  have hψi : Function.Injective ψ := ψ.injective
  have hJi : Function.Injective Jx := Jx.injective
  have hran : Jx.range = ψ.range := by
    ext x
    rw [RingHom.mem_range, RingHom.mem_range]
    have h1 : (∃ y, Jx y = x) ↔ x ∈ Set.range Jx := Iff.rfl
    rw [h1, hR]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have : mk U w ∈ (Sfam : Set (UP U F)) := by rw [hS]; exact ⟨w, rfl, hw⟩
      exact ⟨⟨mk U w, this⟩, rfl⟩
    · rintro ⟨s, rfl⟩
      have : (s : UP U F) ∈ BoundedDegreeClasses (k := k) (L := F) U := by rw [← hS]; exact s.2
      obtain ⟨w, hw, hb⟩ := this
      refine ⟨w, hb, ?_⟩
      show upMap io (s : UP U F) = _
      rw [← hw]; rfl
  let e1 : X ≃+* Jx.range := RingEquiv.ofBijective Jx.rangeRestrict
    ⟨fun a b h => hJi (congrArg Subtype.val h), Jx.rangeRestrict_surjective⟩
  let e2 : Sfam ≃+* ψ.range := RingEquiv.ofBijective ψ.rangeRestrict
    ⟨fun a b h => hψi (congrArg Subtype.val h), ψ.rangeRestrict_surjective⟩
  let eF : X ≃+* Sfam := e1.trans ((RingEquiv.subringCongr hran).trans e2.symm)
  have hspec : ∀ x : X, ψ (eF x) = Jx x := by
    intro x
    have := congrArg Subtype.val (e2.apply_symm_apply ((RingEquiv.subringCongr hran) (e1 x)))
    exact this
  refine card_pic0Tors_eq_of_ringEquiv (RingEquiv.refl _) eF (fun c => hψi ?_) n
  rw [hspec, hc]
  rfl

end BoundedGermPicardTorsionCount
end G
end PadicSections
