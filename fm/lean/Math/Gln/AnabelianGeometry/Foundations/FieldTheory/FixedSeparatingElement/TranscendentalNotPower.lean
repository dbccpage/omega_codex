import Mathlib

noncomputable section
namespace PadicSections
namespace G
namespace RatFuncNotPower

open Polynomial IntermediateField

theorem intDegree_pow {k : Type} [Field k] (r : RatFunc k) (hr : r ≠ 0) (n : ℕ) :
    RatFunc.intDegree (r ^ n) = n * RatFunc.intDegree r := by
  induction n with
  | zero => simp [RatFunc.intDegree_one]
  | succ n ih =>
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ hr) hr, ih]
    push_cast; ring

theorem notPow {k L : Type} [Field k] [Field L] [Algebra k L] {c : L} (hc : Transcendental k c)
    {p : ℕ} (hp : 2 ≤ p) (d : L) (hd : d ∈ IntermediateField.adjoin k {c}) (h : d ^ p = c) : False := by
  set e := RatFunc.algEquivOfTranscendental c hc
  set r := e.symm ⟨d, hd⟩
  have hr : r ^ p = RatFunc.X := by
    have h1 : (⟨d, hd⟩ : IntermediateField.adjoin k {c}) ^ p = AdjoinSimple.gen k c :=
      Subtype.ext (by simpa using h)
    rw [← RatFunc.algEquivOfTranscendental_symm_gen c hc, ← h1, map_pow]
  have hr0 : r ≠ 0 := by
    rintro h0
    rw [h0, zero_pow (by omega)] at hr
    exact RatFunc.X_ne_zero hr.symm
  have hd := intDegree_pow r hr0 p
  rw [hr, RatFunc.intDegree_X] at hd
  rcases le_or_gt (RatFunc.intDegree r) 0 with h2 | h2
  · nlinarith
  · nlinarith

end RatFuncNotPower
end G
end PadicSections
