import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.ArtinInduction.Defs
import Gln.AnabelianGeometry.Foundations.LFunctions.MackeyFormula.SumRearrangement

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem traceSum_eq_sum_over_places_above {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]
    {H : Subgroup (HE.GK K)} (ka' : Subfield (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H))
    (pi : B.HPlace ka K → Kˣ) (pi' : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) → (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)ˣ)
    (S : Finset (B.HPlace ka K)) (S' : Finset (B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)))
    (ch : Ide ka K →* (PadicAlgCl l)ˣ) (ch' : Ide ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) →* (PadicAlgCl l)ˣ)
    (Yf : HE.GK K → PadicAlgCl l) (E : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) → PadicAlgCl l)
    (r m : ℕ) (hr : 1 ≤ r) (hm : 1 ≤ m) (hdx : ∀ x : B.HPlace ka K, 1 ≤ x.deg)
    (hfinX : ∀ n, {x : B.HPlace ka K | x.deg = n}.Finite)
    (hfinY : ∀ n, {y : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) | y.deg = n}.Finite)
    (hbel : ∀ y : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H), ∃ x : B.HPlace ka K, placeLiesOver₃ x y)
    (hS : ∀ (x : B.HPlace ka K) (y : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)), placeLiesOver₃ x y → (y ∈ S' ↔ x ∈ S))
    (exists_place_above₆ : ∀ x : B.HPlace ka K, {y : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) | placeLiesOver₃ x y}.Finite)
    (hdiv : ∀ (x : B.HPlace ka K) (y : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)), placeLiesOver₃ x y → x.deg ∣ r * y.deg)
    (hY : ∀ x : B.HPlace ka K, x ∉ S → ∀ k : ℕ, 1 ≤ k →
      Yf (frX x ^ k) = ∑ᶠ (y : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)) (_ : placeLiesOver₃ x y ∧ r * y.deg / x.deg ∣ k),
        ((r * y.deg / x.deg : ℕ) : PadicAlgCl l) * E y ^ (k / (r * y.deg / x.deg)))
    (hch : ∀ (x : B.HPlace ka K) (y : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)), placeLiesOver₃ x y → x ∉ S →
      (ch' (piE pi' (Finsupp.single y 1)) : PadicAlgCl l) =
        E y * (ch (piE pi (Finsupp.single x 1)) : PadicAlgCl l) ^ (r * y.deg / x.deg)) :
    tS pi S Yf ch m = (if r ∣ m then (r : PadicAlgCl l) *
      tS pi' S' (fun _ => (1 : PadicAlgCl l)) ch' (m / r) else 0) := by
  let bl : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) → B.HPlace ka K := fun y => Classical.choose (hbel y)
  have hbl : ∀ y, placeLiesOver₃ (bl y) y := fun y => Classical.choose_spec (hbel y)
  have key : ∀ x y, (placeLiesOver₃ x y ↔ bl y = x) := by
    intro x y
    constructor
    · intro h
      apply Subtype.ext
      rw [← hbl y, ← h]
    · rintro rfl
      exact hbl y
  have fX : {x : B.HPlace ka K | x.deg ∣ m}.Finite :=
    ((Set.finite_le_nat m).biUnion fun n _ => hfinX n).subset fun x hx =>
      Set.mem_biUnion (x := x.deg) (Nat.le_of_dvd hm hx) rfl
  have fY : {y : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) | r * y.deg ∣ m}.Finite :=
    ((Set.finite_le_nat m).biUnion fun n _ => hfinY n).subset fun y hy =>
      Set.mem_biUnion (x := y.deg)
        ((Nat.le_mul_of_pos_left _ hr).trans (Nat.le_of_dvd hm hy)) rfl
  have h2 := finsum_mul_deg_dvd_eq_ite (fun y : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) => y ∉ S') (fun y => y.deg) r m hr fY
    (fun y => (ch' (piE pi' (Finsupp.single y 1)) : PadicAlgCl l))
  simp only [tS]
  rw [← h2]
  apply finsum_places_eq_finsum_places_above bl (fun x => x ∉ S) (fun y => y ∉ S') ?_ (fun x => x.deg) (fun y => r * y.deg)
    m ?_ fX fY
  · intro x hx hxm
    have hk : 1 ≤ m / x.deg := Nat.div_pos (Nat.le_of_dvd hm hxm) (hdx x)
    rw [deg_mul_pow_mul_eq_finsum_above x.deg m (fun y => r * y.deg) (fun y => placeLiesOver₃ x y) (hdx x) hm hxm
      (fun y h => hdiv x y h) (exists_place_above₆ x) _ _ E _ (fun y h => hch x y h hx) (hY x hx _ hk)]
    exact finsum_congr fun y => by rw [key x y]
  · intro y
    exact not_congr (hS _ y (hbl y))
  · intro y
    exact hdiv _ y (hbl y)

end FunctionFieldLFunctionRoots
end G
end PadicSections
