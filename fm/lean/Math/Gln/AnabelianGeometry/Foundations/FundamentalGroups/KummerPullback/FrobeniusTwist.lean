import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerPullback.RootsOfUnityConstant

noncomputable section

namespace PadicSections
namespace G
namespace ConstantIsoFrobenius

open ConstantSetClosure

variable {C D : Type} [Field C] [Field D] {p : ℕ}

theorem constIso_map_zero {j : HE.Cl C → HE.Cl D} (hj : HE.ConstIso p j) (hp : p.Prime) : j 0 = 0 := by
  have h := (hj.2.2 0 (kSet_zero hp) 0 (kSet_zero hp)).1
  rw [add_zero] at h
  exact (add_eq_left.mp h.symm)

theorem constIso_map_pow₂ {j : HE.Cl C → HE.Cl D} (hj : HE.ConstIso p j) {y : HE.Cl C}
    (hy : y ∈ HE.kSet (K := C) p) : ∀ m : ℕ, j (y ^ m) = j y ^ m
  | 0 => by simpa using hj.2.1
  | m + 1 => by
    rw [pow_succ, (hj.2.2 _ (kSet_pow hy m) _ hy).2, constIso_map_pow₂ hj hy m, pow_succ]

theorem frob_surj (hp : p.Prime) (k : ℕ) {y : HE.Cl D} (hy : y ∈ HE.kSet (K := D) p) :
    ∃ x ∈ HE.kSet (K := D) p, x ^ (p ^ k) = y := by
  obtain ⟨n, hn, hyn⟩ := hy
  refine ⟨y ^ (p ^ (n * k - k)), kSet_pow ⟨n, hn, hyn⟩ _, ?_⟩
  rw [← pow_mul, ← pow_add, Nat.sub_add_cancel (Nat.le_mul_of_pos_left k hn), iter hyn k]

theorem frob_inj [CharP (HE.Cl D) p] (hp : p.Prime) (k : ℕ) {x y : HE.Cl D}
    (h : x ^ (p ^ k) = y ^ (p ^ k)) : x = y := by
  haveI : Fact p.Prime := ⟨hp⟩
  have := (iterateFrobenius (HE.Cl D) p k).injective
  apply this
  simpa [iterateFrobenius_def] using h

theorem frobeniusTwist_bijOn_kSet [CharP (HE.Cl D) p] (hp : p.Prime) {j : HE.Cl C → HE.Cl D} (hj : HE.ConstIso p j)
    (k : ℕ) :
    Set.BijOn (fun x => j x ^ (p ^ k)) (HE.kSet (K := C) p) (HE.kSet (K := D) p) ∧
    (∀ x ∈ HE.kSet (K := C) p, ∀ x' ∈ HE.kSet (K := C) p,
      j (x + x') ^ (p ^ k) = j x ^ (p ^ k) + j x' ^ (p ^ k) ∧
      j (x * x') ^ (p ^ k) = j x ^ (p ^ k) * j x' ^ (p ^ k)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  refine ⟨⟨fun x hx => kSet_pow (hj.1.mapsTo hx) _, ?_, ?_⟩, ?_⟩
  · intro x hx x' hx' h
    exact hj.1.injOn hx hx' (frob_inj hp k h)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := frob_surj hp k hy
    obtain ⟨z, hz, rfl⟩ := hj.1.surjOn hx
    exact ⟨z, hz, rfl⟩
  · intro x hx x' hx'
    rw [(hj.2.2 x hx x' hx').1, (hj.2.2 x hx x' hx').2, add_pow_char_pow, mul_pow]
    exact ⟨rfl, rfl⟩

end ConstantIsoFrobenius
end G
end PadicSections
