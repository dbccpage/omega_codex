import Gln.GaussianModel.ArthurParameters.Satake.Stalk

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Limit
open Matrix Cartan Satake
variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι}

structure Stalk (E : List C.Node) (y : C.AffWeyl) where
  J : Type
  [fintype : Fintype J]
  deg : J → ℤ
  (P c : J → Satake.Sub E → Frac ι)
  P_mem (j) : P j ∈ (H E).L (deg j)
  c_mem (j) : c j ∈ (H E).L (E.length - deg j)
  supp (j ε) : c j ε ≠ 0 → walk E ε.1 = y
  sum {ε : Satake.Sub E} (ε') : walk E ε.1 = y → ∑ j, P j ε * c j ε' = if ε = ε' then euler E ε.1 else 0

attribute [instance] Stalk.fintype

open Classical in
def stalk (E : List C.Node) (y : C.AffWeyl) : Stalk E y where
  J := {j : Satake.Sub E // walk E j.1 = y}
  deg j := excess j.1
  P j := (stalks E).P j
  c j := (stalks E).c j
  P_mem j := (stalks E).P_mem j
  c_mem j := (stalks E).c_mem j
  supp j ε ne := ((stalks E).supp j ε ne).trans j.2
  sum {ε} ε' e := .trans (Finset.sum_subtype _ (by simp [e]) fun j => (stalks E).P j ε * (stalks E).c j ε').symm ((stalks E).sum ε ε')

theorem Stalk.expand {E : List C.Node} {y} (S : Stalk E y) (v) {ε : Satake.Sub E} (e : walk E ε.1 = y) : ∑ j, integral E (v * S.c j) * S.P j ε = v ε := by
  trans ∑ x, v x / euler E x.1 * ∑ j, S.P j ε * S.c j x
  · simp only [integral_apply, Finset.sum_mul, Finset.mul_sum, Pi.mul_apply]; rw [Finset.sum_comm]; congr! 2; ring
  · simp [S.sum _ e]

end ArthurParameters.Limit
