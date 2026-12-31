import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.OpenStabilizer
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.MultiplicationStatement

namespace ThetaGeometricPoints.FiniteSetStabilizer

open NumberField Five
variable {K : Fld}

theorem finite_tor (h : Multiplication) (X : AbVar K) {n : ℕ} (hn : n ≠ 0) :
    Finite (nsmulAddMonoidHom (α := Geo X) n).ker :=
  Nat.finite_of_card_ne_zero (by rw [(h K X n hn).2]; positivity)

theorem open_fix {X : AbVar K} {s : Set (Geo X)} (hs : s.Finite) :
    ∃ S : Finset Qb, ∀ g : Gal K, (∀ z ∈ S, g.1 z = z) → ∀ P ∈ s, g • P = P := by
  classical
  choose S hS using fun P : Geo X => exists_open P
  exact ⟨hs.toFinset.biUnion S, fun g hg P hP => hS P g fun z hz =>
    hg z (Finset.mem_biUnion.2 ⟨P, hs.mem_toFinset.2 hP, hz⟩)⟩

variable [NumberField K]
end ThetaGeometricPoints.FiniteSetStabilizer
