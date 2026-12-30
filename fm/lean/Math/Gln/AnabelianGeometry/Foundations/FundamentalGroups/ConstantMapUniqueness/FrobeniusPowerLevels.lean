import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ConstantMapUniqueness.PowerRelationReduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ConstantMapUniqueness.FiniteLevels
import Gln.AnabelianGeometry.Foundations.FieldTheory.TwistedCharacterData.Rationality

noncomputable section

namespace PadicSections
namespace G
namespace ConstantMapFrobeniusRigidity

open FiniteSubfieldLevels

variable {S R : Type} [Field S] [Field R] {p : ℕ} [Fact p.Prime] [CharP S p] [CharP R p]
  [IsAlgClosed S] [IsAlgClosed R]

variable (p) in
def Good (a : ℕ) (j : S → R) : Prop :=
  (∀ x y, x ∈ lev S p a → y ∈ lev S p a → j x = j y → x = y) ∧
    (∀ x y, x ∈ lev S p a → y ∈ lev S p a → j (x + y) = j x + j y ∧ j (x * y) = j x * j y) ∧
    j 0 = 0 ∧ j 1 = 1

theorem levEquiv (a : ℕ) [NeZero a] {j : S → R} (hj : Good p a j) :
    ∃ e : lev S p a ≃+* lev R p a, ∀ x : lev S p a, ((e x : lev R p a) : R) = j x := by
  obtain ⟨hinj, hop, h0, h1⟩ := hj
  have hpow : ∀ x : S, x ∈ lev S p a → ∀ n : ℕ, j (x ^ n) = j x ^ n := by
    intro x hx n
    induction n with
    | zero => simp [h1]
    | succ n ih => rw [pow_succ, (hop _ _ (pow_mem hx n) hx).2, ih, pow_succ]
  have hmap : ∀ x : lev S p a, j x ∈ lev R p a := fun x =>
    mem_lev.2 (by rw [← hpow x x.2, mem_lev.1 x.2])
  let φ : lev S p a →+* lev R p a :=
    { toFun := fun x => ⟨j x, hmap x⟩
      map_one' := Subtype.ext (by simpa using h1)
      map_mul' := fun x y => Subtype.ext (by simpa using (hop x y x.2 y.2).2)
      map_zero' := Subtype.ext (by simpa using h0)
      map_add' := fun x y => Subtype.ext (by simpa using (hop x y x.2 y.2).1) }
  have hinjφ : Function.Injective φ := fun x y h =>
    Subtype.ext (hinj x y x.2 y.2 (congrArg Subtype.val h))
  have hbij : Function.Bijective φ := hinjφ.bijective_of_nat_card_le (by
    rw [card_lev (R := R) (p := p) (NeZero.ne a), card_lev (R := S) (p := p) (NeZero.ne a)])
  exact ⟨RingEquiv.ofBijective φ hbij, fun x => rfl⟩

theorem levFrob (a : ℕ) [NeZero a] {j1 j2 : S → R} (h1 : Good p a j1) (h2 : Good p a j2) :
    ∃ n < a, ∀ x : S, x ∈ lev S p a → j1 x = j2 x ^ (p ^ n) := by
  obtain ⟨e1, he1⟩ := levEquiv a h1
  obtain ⟨e2, he2⟩ := levEquiv a h2
  obtain ⟨n, hn, hτ⟩ := frob_exists (R := R) a (e2.symm.trans e1)
  refine ⟨n, hn, fun x hx => ?_⟩
  have h3 := hτ (e2 ⟨x, hx⟩)
  simp only [RingEquiv.trans_apply, RingEquiv.symm_apply_apply] at h3
  rw [he1, he2] at h3
  exact h3

theorem levSurj (a : ℕ) [NeZero a] {j : S → R} (hj : Good p a j) {y : R} (hy : y ∈ lev R p a) :
    ∃ x ∈ lev S p a, j x = y := by
  obtain ⟨e, he⟩ := levEquiv a hj
  obtain ⟨x, hx⟩ := e.surjective ⟨y, hy⟩
  exact ⟨x, x.2, by rw [← he]; exact congrArg Subtype.val hx⟩

end ConstantMapFrobeniusRigidity
end G
end PadicSections

namespace PadicSections
namespace G
namespace ConstantMapFrobeniusRigidity

open FiniteSubfieldLevels

theorem goodOf {p : ℕ} [Fact p.Prime] {K0 K' : Type} [Field K0] [Field K'] [CharP (HE.Cl K0) p]
    [CharP (HE.Cl K') p]
    {j : HE.Cl K0 → HE.Cl K'} (hB : Set.BijOn j (HE.kSet (K := K0) p) (HE.kSet (K := K') p))
    (hA : ∀ x ∈ HE.kSet (K := K0) p, ∀ x' ∈ HE.kSet (K := K0) p,
      j (x + x') = j x + j x' ∧ j (x * x') = j x * j x') (a : ℕ) (ha : 1 ≤ a) :
    Good p a j := by
  have hp : p.Prime := Fact.out
  have hK : ∀ x : HE.Cl K0, x ∈ lev (HE.Cl K0) p a → x ∈ HE.kSet (K := K0) p :=
    fun x hx => ⟨a, ha, mem_lev.1 hx⟩
  have z : (0 : HE.Cl K0) ∈ HE.kSet (K := K0) p := ⟨1, le_rfl, by simp [hp.pos.ne']⟩
  have o : (1 : HE.Cl K0) ∈ HE.kSet (K := K0) p := ⟨1, le_rfl, one_pow _⟩
  have j0 : j 0 = 0 := by
    have h := (hA 0 z 0 z).1
    simpa using h
  have j1 : j 1 = 1 := by
    have h := (hA 1 o 1 o).2
    rw [mul_one] at h
    have hne : j 1 ≠ 0 := fun h' => one_ne_zero (hB.injOn o z (h'.trans j0.symm))
    exact (mul_left_cancel₀ hne (h.symm.trans (mul_one _).symm))
  exact ⟨fun x y hx hy h => hB.injOn (hK x hx) (hK y hy) h,
    fun x y hx hy => hA x (hK x hx) y (hK y hy), j0, j1⟩

end ConstantMapFrobeniusRigidity
end G
end PadicSections
