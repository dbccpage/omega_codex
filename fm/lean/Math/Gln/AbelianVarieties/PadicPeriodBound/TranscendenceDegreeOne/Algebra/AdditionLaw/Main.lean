import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.AdditionLaw.FixedPoints
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.MonomialMoves.CentralMaps

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical Multiplicative
open MumfordTateTateForms.N (mx Tri)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open JetModuleSystems.S JetModuleSystems.Vl MumfordTateTateForms MumfordTateTateForms.LU MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {v : Win c.F} {m m' m'' : SignedMove} {ε : ℤˣ}
namespace Cx
theorem addition_law_for_moves {e s} (i : c.WindowInRange v) (T : Thin v e s) (m m' m'' : SignedMove) (ε : ℤˣ) (D y) (o : m.IsAdmissibleMove δ) (o' : m'.IsAdmissibleMove δ) (o'' : m''.IsAdmissibleMove δ)
    (h : ∀ x ∈ m ++ m', ∀ x' ∈ m ++ m', x.2.2 ≠ x'.2.1) (fr : ∃ x ∈ m', ∀ x' ∈ m, x.2 ≠ x'.2)
    (eq : ∀ᶠ j in c.UU, ∀ B μ, (m''.nil B μ : Matrix (c.LevelRowIndex j) (c.LevelRowIndex j) ℤ) = m.nil B μ + ε • m'.nil B μ) (d₀ : Le' (c := c) 0 (c.wt (Rc.pw v 1) ·) (D ·))
    (d₄ : Le' (c := c) 4 (D ·) (s ·)) : Fam e y → (∀ f ∈ Hat v e m D ∪ Hat v e m' D, f y = y) → ∀ f ∈ Hat v e m'' D, f y = y := by
  have p : ∀ᶠ j in c.UU, 1 ≤ D j := by
    filter_upwards [i.wt, (c.sc_top (show 2 < 8 by omega)).eventually_gt_atTop 0, d₀.nat] with j a b d
    exact le_trans (a.1 ▸ Nat.mul_pos (pow_pos (v j).p.2.pos _) b) d.2
  refine add_of o o' h fr eq p (fun t => ?_) fun t => (move_bijOn_and_commute i T (by rcases t with _ | _ | _ <;> assumption) d₀ d₄).1
  filter_upwards [c.num_rep.choose_spec, p, d₀.nat] with j a b w u q x z z' d r
  rw [show tM v _ j = TT j v _ (StandardIntegerMatrix g) (-StandardIntegerMatrix g) by rw [TT, Matrix.map_neg _ Int.cast_neg, neg_mulVec]; rfl] at r
  exact ((a _ (by omega)).choose_spec.2 u d x q (le_trans (MvPolynomial.le_totalDegree r)
    ((totalDegree_movePolynomial_le_weight _ z z').trans w.2))).choose_spec.2.2.1
end Cx

end TranscendenceDegreeOne.E
