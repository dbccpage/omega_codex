import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.EndomorphismFamilies
import Gln.AnabelianGeometry.Foundations.Families.IdempotentTower.ProjectiveRange
import Gln.AnabelianGeometry.Foundations.Families.IdempotentTower.BasisInduction

noncomputable section

namespace PadicSections
namespace G
namespace CompatibleBases

open TruncatedWittModel

theorem s1_holds : PadicSections.G.IdempotentCornerMaps.S1 := by
  intro W _ p Sg Md hAx hloc Sl e hF hid
  have : IsLocalRing (PowerQuotientRing W p 1) := (hloc 1 le_rfl).2
  have := IdempotentRangeProjective.proj Md hAx 1 (e 1) (hid 1)
  have : Module.Finite (PowerQuotientRing W p 1) (Md.L 1) := (hAx.1 1).2.1
  have : Module.Finite (PowerQuotientRing W p 1) (LinearMap.range (e 1)) :=
    Module.Finite.of_surjective (e 1).rangeRestrict (LinearMap.surjective_rangeRestrict _)
  have : Module.Free (PowerQuotientRing W p 1) (LinearMap.range (e 1)) := Module.free_of_flat_of_isLocalRing
  let rh := Module.finrank (PowerQuotientRing W p 1) (LinearMap.range (e 1))
  let b1 : Module.Basis (Fin rh) (PowerQuotientRing W p 1) (LinearMap.range (e 1)) := Module.finBasis _ _
  have h0 : Subsingleton (PowerQuotientRing W p 0) :=
    Ideal.Quotient.subsingleton_iff.mpr (by rw [pow_zero, Ideal.span_singleton_one])
  have : Subsingleton (LinearMap.range (e 0)) := Module.subsingleton (PowerQuotientRing W p 0) _
  have : Subsingleton (Fin rh →₀ PowerQuotientRing W p 0) := Module.subsingleton (PowerQuotientRing W p 0) _
  let b0 : Module.Basis (Fin rh) (PowerQuotientRing W p 0) (LinearMap.range (e 0)) :=
    Module.Basis.ofRepr (LinearEquiv.ofSubsingleton _ _)
  let seq : ∀ k : ℕ, Module.Basis (Fin rh) (PowerQuotientRing W p (k + 1)) (LinearMap.range (e (k + 1))) :=
    fun k => Nat.rec (motive := fun k =>
        Module.Basis (Fin rh) (PowerQuotientRing W p (k + 1)) (LinearMap.range (e (k + 1)))) b1
      (fun k bk => Classical.choose (BasisInduction.step Md hAx Sl e hF hid (k + 1) (by omega) bk)) k
  have hseq : ∀ k i, Md.ps (k + 1) ((seq (k + 1) i : Md.L (k + 2)) : Md.A (k + 2)) =
      ((seq k i : Md.L (k + 1)) : Md.A (k + 1)) := fun k =>
    Classical.choose_spec (BasisInduction.step Md hAx Sl e hF hid (k + 1) (by omega) (seq k))
  refine ⟨rh, fun κ => match κ with
    | 0 => b0
    | k + 1 => seq k, ?_⟩
  intro κ i
  cases κ with
  | zero =>
    have : Subsingleton (Md.A 0) := Module.subsingleton (PowerQuotientRing W p 0) _
    exact Subsingleton.elim _ _
  | succ k => exact hseq k i

end CompatibleBases
end G
end PadicSections
