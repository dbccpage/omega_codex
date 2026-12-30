import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.ConditionAtP.ExactFunctors
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Inflation.InvariantsFunctor
noncomputable section
namespace ArtinSoluble.R
open DiscreteCohomology Lift Function LinearMap
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {A : Type} [CommRing A] {𝔫 : Ideal A}

@[reducible] def Cplx.act {ι : Type} [Preorder ι] (X : Cplx A D.GK ι) (T : Dir ι) :
    Local.Act D.K.toSubgroup (X.fn T) := ⟨fun E _ _ => (X.tensor E).ρV T, X.coefficientMapLimitH0_action T⟩

namespace Local

theorem exists_trivialOn {V : Fn A} {ι : Type} [Fintype ι] (Φ : V.Frame 𝔫 ι) (AV : Act D.K.toSubgroup V) (n : ℕ)
    (sm : ∀ x, ∃ L : D.Layer, x ∈ Z0 (AV.ρ (A ⧸ 𝔫 ^ n)) L.U) :
    ∃ L : D.Layer, ∀ (E : Type) [AddCommGroup E] [Module A E], Kills (𝔫 ^ n) E → TrivialOn (AV.ρ E) L.U := by
  classical
  choose L hL using fun i => sm (Φ.iso (nil_pow 𝔫 n) (Pi.single i 1))
  refine ⟨Finset.univ.inf L, fun E _ _ k g hg x => ?_⟩
  have k' : Nil 𝔫 E := ⟨n, k⟩
  obtain ⟨y, rfl⟩ := (Φ.iso k').surjective x
  rw [← Finset.univ_sum_single y, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have : Pi.single i (y i) = k.point (y i) ∘ Pi.single i 1 := funext fun j => by by_cases h : j = i <;> simp [h]
  rw [this, ← Φ.nat (nil_pow 𝔫 n), ← AV.nat, hL i g (Finset.inf_le (f := L) hi hg)]


end Local
end ArtinSoluble.R
