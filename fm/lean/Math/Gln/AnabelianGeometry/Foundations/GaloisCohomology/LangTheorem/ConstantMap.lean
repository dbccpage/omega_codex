import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.LangTheorem.Statements

noncomputable section

namespace PadicSections
namespace G
namespace LangConstantLemmas

variable {C D : Type} [Field C] [Field D] {p : ℕ}

section JMap
variable {j : HE.Cl C → HE.Cl D}
  (hb : Set.BijOn j (HE.kSet (K := C) p) (HE.kSet (K := D) p))
  (hr : ∀ x ∈ HE.kSet (K := C) p, ∀ x' ∈ HE.kSet (K := C) p,
      j (x + x') = j x + j x' ∧ j (x * x') = j x * j x')
include hb hr

theorem constantMap_zero (hp : p.Prime) : j 0 = 0 := by
  have h := (hr 0 (kzero hp) 0 (kzero hp)).1
  rw [add_zero] at h
  exact left_eq_add.1 h

theorem constantMap_ne_aux (hp : p.Prime) {x : HE.Cl C} (hx : x ∈ HE.kSet (K := C) p) (h0 : x ≠ 0) : j x ≠ 0 := by
  intro h1
  exact h0 (hb.injOn hx (kzero hp) (h1.trans (constantMap_zero hb hr hp).symm))

theorem constantMap_one (hp : p.Prime) : j 1 = 1 := by
  have h := (hr 1 one_mem_constants₂ 1 one_mem_constants₂).2
  rw [mul_one] at h
  exact mul_left_cancel₀ (constantMap_ne_aux hb hr hp one_mem_constants₂ one_ne_zero) (h.symm.trans (mul_one _).symm)

theorem constantMap_pow (hp : p.Prime) {x : HE.Cl C} (hx : x ∈ HE.kSet (K := C) p) : ∀ n : ℕ, j (x ^ n) = j x ^ n
  | 0 => by rw [pow_zero, pow_zero]; exact constantMap_one hb hr hp
  | n + 1 => by rw [pow_succ, (hr _ (pow_mem_constants₂ hx n) x hx).2, constantMap_pow hp hx n, pow_succ]

theorem constMap_div (hp : p.Prime) {x y : HE.Cl C} (hx : x ∈ HE.kSet (K := C) p) (hy : y ∈ HE.kSet (K := C) p)
    (hy0 : y ≠ 0) : j (x / y) = j x / j y := by
  have h := (hr _ (div_mem_constants hx hy) y hy).2
  rw [div_mul_cancel₀ _ hy0] at h
  rw [eq_div_iff (constantMap_ne_aux hb hr hp hy hy0), h]

end JMap

theorem compat [Fact p.Prime] {l : ℕ} {K' : Type} [Field K'] [CharP K' p]
    {th : HE.GK K' →* HE.GK (RatFunc (ZMod p))} {a : ProfiniteInteger} (hin : IsGaloisHomToRatFuncDatum p l K' th a)
    (ha : ∀ n : ℕ+, a.1 n = 1) {j : HE.Cl (RatFunc (ZMod p)) → HE.Cl K'}
    (hb : Set.BijOn j (HE.kSet (K := RatFunc (ZMod p)) p) (HE.kSet (K := K') p))
    (hr : ∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, ∀ x' ∈ HE.kSet (K := RatFunc (ZMod p)) p,
      j (x + x') = j x + j x' ∧ j (x * x') = j x * j x')
    (g : HE.GK K') {x : HE.Cl (RatFunc (ZMod p))} (hx : x ∈ HE.kSet (K := RatFunc (ZMod p)) p) :
    j (th g x) = g (j x) := by
  have : CharP (RatFunc (ZMod p)) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (RatFunc (ZMod p))).injective p
  have hp : p.Prime := Fact.out
  obtain ⟨e, he⟩ := automorphismDegreeExists_holds p (RatFunc (ZMod p)) (th g)
  have hg := hin.deg g e he
  obtain ⟨n, hn, hxn⟩ := hx
  let nP : ℕ+ := ⟨n, by omega⟩
  have hjx : j x ∈ HE.kSet (K := K') p := hb.mapsTo ⟨n, hn, hxn⟩
  have hjxn : j x ^ (p ^ (nP : ℕ)) = j x := by
    show j x ^ (p ^ n) = j x
    rw [← constantMap_pow hb hr hp ⟨n, hn, hxn⟩, hxn]
  rw [he nP x ⟨n, hn, hxn⟩ hxn, hg nP (j x) hjx hjxn, constantMap_pow hb hr hp ⟨n, hn, hxn⟩]
  congr 3
  show e.1 nP = a.1 nP * e.1 nP
  rw [ha nP, one_mul]

theorem zz_not_mem_constants [Fact p.Prime] : (HE.ratFuncVariableInClosure (F := ZMod p)) ∉ HE.kSet (K := RatFunc (ZMod p)) p := by
  rintro ⟨n, hn, h⟩
  have h2 : (RatFunc.X : RatFunc (ZMod p)) ^ (p ^ n) = RatFunc.X := by
    apply (algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))).injective
    rw [map_pow]; exact h
  have h3 : (Polynomial.X : Polynomial (ZMod p)) ^ (p ^ n) = Polynomial.X := by
    apply RatFunc.algebraMap_injective (ZMod p)
    rw [map_pow, RatFunc.algebraMap_X]; exact h2
  have h4 := congrArg Polynomial.natDegree h3
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at h4
  have : 2 ≤ p ^ n := le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by omega) p)
  omega

end LangConstantLemmas
end G
end PadicSections
