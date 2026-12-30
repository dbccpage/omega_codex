import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Statement

noncomputable section

open Polynomial

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Res

variable {k : Type*} [Field k]

theorem ratDeriv_div_aux (A B : k[X]) (hB : B ≠ 0) :
    ratDeriv (algebraMap k[X] (RatFunc k) A / algebraMap k[X] (RatFunc k) B) =
      algebraMap k[X] (RatFunc k) (derivative A * B - A * derivative B) /
        (algebraMap k[X] (RatFunc k) B) ^ 2 := by
  set g : RatFunc k := algebraMap k[X] (RatFunc k) A / algebraMap k[X] (RatFunc k) B with hg
  have hd : g.denom ≠ 0 := g.denom_ne_zero
  have hB' : algebraMap k[X] (RatFunc k) B ≠ 0 := by simpa using hB
  have hd' : algebraMap k[X] (RatFunc k) g.denom ≠ 0 := by simpa using hd
  have key : g.num * B = A * g.denom := by
    have h1 : algebraMap k[X] (RatFunc k) g.num / algebraMap k[X] (RatFunc k) g.denom =
        algebraMap k[X] (RatFunc k) A / algebraMap k[X] (RatFunc k) B := by
      rw [RatFunc.num_div_denom]
    rw [div_eq_div_iff hd' hB'] at h1
    exact IsFractionRing.injective k[X] (RatFunc k) (by simpa [map_mul] using h1)
  have key' := congrArg derivative key
  simp only [derivative_mul] at key'
  unfold ratDeriv
  rw [div_eq_div_iff (pow_ne_zero _ hd') (pow_ne_zero _ hB')]
  simp only [← map_pow, ← map_mul]
  congr 1
  linear_combination (B * g.denom) * key' + (-(derivative B * g.denom) - B * derivative g.denom) * key

end AbsoluteGrothendieck.ResiduesAndForms.C.Res
