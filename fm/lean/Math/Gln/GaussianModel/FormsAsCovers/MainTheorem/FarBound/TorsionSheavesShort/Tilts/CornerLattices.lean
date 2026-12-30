import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.AveragingHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Formula.CornerLattices

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Short
open Filter Main Diagonal
open Grand.Limit (Divisors IsConvex)
open Boxes (isConvex_add₂ isConvex_smul isConvex_nsmul isConvex_congr)
open scoped NNReal

variable {G : Given} {C : Choices G} {P α J : Type} [Divisors P] [Fintype α] {d : ℕ} [NeZero d] {X : Summit.Model P d} {turn : (α → Cover.Model.Special G.n) → P → P}
  {R : True.Footed C.𝓖 X turn} {H Z V U F u : P → ℝ} {D : Set (P → ℝ)} {K : ℝ} {N : ℕ} {b : Far.Scales.Band P} {g : J → P → ℝ}

theorem IsApt.exists_le (h : IsApt R H Z V D N b g) (le : Z ≤ u) (E : R.map.base.cone) : ∃ k : ℕ, E.1 ≤ k • u := by
  obtain ⟨⟨ν, pos, big⟩, M, k⟩ := And.intro h.cofinal (R.mem_cone.1 E.2).1.exists_le
  exact (exists_nat_ge (M / ν)).imp fun n l => k.trans ((smul_le_smul_of_nonneg_right ((div_le_iff₀ pos).1 l) R.size_nonneg).trans
    (le_of_eq_of_le (by module) (nsmul_le_nsmul_right (big.trans le) n)))

theorem IsApt.exists_axial (h : IsApt R H Z V D N b g) (dim : R.e = R.ready.B.e) (mem : u ∈ R.map.base.cone) (le : Z ≤ u) : ∃ e a, Subquotient₃.IsAxial e X u a := by
  obtain ⟨E, m, cube⟩ := R.flow_over_base.isBase.cube
  obtain ⟨⟨k, big⟩, ⟨v, cv, rfl⟩, pos⟩ := And.intro (h.exists_le le ⟨E, m⟩) (R.mem_cone.1 mem)
  have key {e} {Y : Summit.Model R.Q e} (f : Y.Hom X R.pull) (dim : e = R.ready.B.e) : ∃ a, Subquotient₃.IsAxial e X (R.pull v) a := by
    subst dim
    exact Subquotient₃.exists_isAxial R.ready.B.toFibration f cv pos k.cast_add_one_pos (cube.trans (big.trans ((le_add_of_nonneg_right pos).trans_eq (by module))))
  exact ⟨_, key R.map dim⟩

namespace IsApt.TestCoverData
variable {h : IsApt R H Z V D N b g} {E : Sequence X H Z V D K} {k : List (Far.Scales.LinePolynomialData d b)} {M a δ : ℝ} {m η size : ℝ≥0} {ω : ℝ → ℝ} (S : h.TestCoverData E k M a δ m η size ω)

abbrev scales := h.scales E S.T fun i => ⟨(S.computes i).plain, (S.computes i).γ⟩

instance (i) : Boxes.Faithful (S.L i) := .of (S.keeps i)

theorem finite (i) (a : Deg (E.h i)) : Grand.ParametrisedFamilies.gauge _ (show (Native.free (E.Y i) (S.pos i)).Sub from Free.rows (E.Y i) (S.pos i) a) ⊥ ≠ ⊤ :=
  let ⟨c, c0, le⟩ := Subquotient₃.exists_above (h.isLarge E i) a; have free := Boxes.isFree (E.Y i) (S.pos i)
  ne_top_of_le_ne_top ((free.size (isConvex_smul (E.h i).2 c)).trans_ne (by simp)) (QuaternionForms.Gauge.mono_left _ (free.mono le))

variable (U) in
abbrev lattices (j : Bool) (i : ℕ) := letI p := (convex P).polar (E.h i); letI Γ (D : Deg (E.h i)) := Free.rows (E.Y i) (S.pos i) ↑(D + (1 : ℝ) • p)
  (S.L i).lattice (h.killer E i · |>.1) (U + (2 * d : ℝ) • (4 ^ E.n i : ℝ) • Z) (Γ (d • p)) (cond j Γ (S.rel i) (d • p))

theorem exists_size (cv : IsConvex u) (mem : F ∈ R.map.base.cone) : ∃ B, ∀ i, S.r i * X.vol (u + (4 ^ E.n i : ℕ) • F) ≤ B := by
  obtain ⟨n, le⟩ := h.exists_le le_rfl ⟨F, mem⟩
  obtain ⟨c, l, above⟩ := ((eventually_ge_atTop (n : ℝ)).and (h.large.eventually_le cv)).exists
  have c0 := n.cast_nonneg.trans l
  refine ⟨c ^ d * m, fun i => ?_⟩
  obtain ⟨_, tame, -⟩ := (S.quotient i).tame
  have big : IsConvex ((N : ℝ) • (E.h i).1 + (1 : ℝ) • (E.h i).1) := isConvex_add₂ (isConvex_smul (E.h i).2 _) (isConvex_smul (E.h i).2 _)
  have bound := ENNReal.ofReal_le_coe.1 (((Boxes.isFree (E.Y i) (S.pos i)).size big).ge.trans tame.bounded)
  grw [← bound, mul_left_comm, ← X.vol_smul big c0]
  refine mul_le_mul_of_nonneg_left (Free.vol_mono X (isConvex_add₂ cv (isConvex_nsmul (R.map.base.convex mem) _)) (isConvex_smul big c) ?_) (S.pos i).le
  replace le : F ≤ c • Z := le.trans ((Nat.cast_smul_eq_nsmul ℝ n Z).ge.trans (smul_le_smul_of_nonneg_right l h.nonneg))
  exact (le_add_of_le_of_nonneg (add_le_add above (nsmul_le_nsmul_right le _)) (smul_nonneg (mul_nonneg c0 N.cast_nonneg) (h.isLarge E i).nonneg)).trans_eq (by rw [E.eq]; module)

abbrev stage (dim : R.e = R.ready.B.e) (slow : IsConvex U ∧ 0 ≤ U) (o : ℕ) (mem : F ∈ R.map.base.cone) (j : J) :
    Subquotient₃.Stage J R.map.base H atTop S.L (S.lattices U) fun i => (o : ℝ) • (S.scales.E i).1 + (4 ^ E.n i : ℝ) • F :=
  have cZ := R.map.base.convex h.mem; have cF := R.map.base.convex mem; have less j := R.map.base.convex (h.base j).2.1
  have top i : (d • (convex P).polar (E.h i) + (1 : ℝ) • (convex P).polar (E.h i)).1 = H + (d • H + (4 ^ E.n i : ℝ) • (d + 1) • Z) := by
    change d • (E.h i).1 + (1 : ℝ) • (E.h i).1 = _; rw [E.eq]; module
  have high {u v} (m : u ∈ R.map.base.cone) i (e : H + (d • H + (4 ^ E.n i : ℝ) • u) = v) : IsConvex v ∧ IsLarge v := e ▸ ⟨isConvex_add₂ h.nef (isConvex_add₂ (isConvex_nsmul h.nef d)
    (isConvex_smul (R.map.base.convex m) _)), Subquotient₃.large_add h.large (add_nonneg (nsmul_nonneg h.large.nonneg d) (smul_nonneg (by positivity) (R.mem_cone.1 m).2))⟩
  have rest := add_mem (add_mem (nsmul_mem h.mem (3 * d - 1 + o)) mem) (h.base j).2.1
  have split : (3 * d + 1 + o) • Z + F - g j = Z + ((3 * d - 1 + o) • Z + F + (Z - g j)) := by
    rw [show 3 * d + 1 = 3 * d - 1 + 2 by have := NeZero.pos d; omega]; module
  { Γ i := Free.rows (E.Y i) (S.pos i), Z i := S.rel i (d • (convex P).polar _), ρ := S.r
    top i := ↑(d • (convex P).polar (E.h i) + (1 : ℝ) • (convex P).polar (E.h i))
    O i := U + (2 * d : ℝ) • (4 ^ E.n i : ℝ) • Z, z i j := h.killer E i j, N i := 4 ^ E.n i, b := H, u := d • H + U, β := (3 * d + 1 + o) • Z + F, κ := g j
    free _ := Boxes.isFree .., eq j _ := by cases j <;> rfl
    le i := (S.quotient i).le _
    kills i j := ⟨high (add_mem (nsmul_mem h.mem d) (h.base j).2.1) i (by rw [top, killer]; module),
      le_of_eq_of_le (congrArg (Free.rows _ _) (sub_add_eq_add_sub ..).symm) ((S.quotient i).kills j (d • (convex P).polar _)),
      isConvex_congr (isConvex_add₂ slow.1 (isConvex_smul (isConvex_add₂ (isConvex_smul cZ (o + (2 * d - 1)) (add_nonneg o.cast_nonneg (sub_nonneg.2 (mod_cast by have := NeZero.pos d; omega))))
        (isConvex_add₂ cF (less j))) (4 ^ E.n i))) (by dsimp only [killer]; module)⟩
    nonneg i j := (h.small E S.T (fun i => ⟨(S.computes i).plain, (S.computes i).γ⟩) i j).1
    room i := isConvex_add₂ (isConvex_add₂ (isConvex_smul (h.convex_base E i) _) (isConvex_smul cF _)) (isConvex_add₂ slow.1 (isConvex_smul (h.convex_base E i) _))
    mem _ := ⟨j, by dsimp only [killer]; module⟩
    one _ := Nat.one_le_pow _ _ four_pos
    deep := tendsto_atTop_mono (fun i => (E.late i).trans (Nat.lt_pow_self (by simp)).le) tendsto_id
    first := ⟨h.nef, h.large⟩
    slow := ⟨isConvex_add₂ (isConvex_nsmul h.nef d) slow.1, add_nonneg (nsmul_nonneg h.large.nonneg d) slow.2⟩
    above i := ⟨by rw [top, add_sub_cancel_left]; exact isConvex_add₂ (isConvex_nsmul h.nef d) (isConvex_smul (isConvex_nsmul cZ _) _), (high (nsmul_mem h.mem _) i (top i).symm).2⟩
    degree i := by rw [top]; dsimp only; module
    size x x0 := (S.exists_size (isConvex_add₂ h.nef (isConvex_add₂ (isConvex_add₂ (isConvex_nsmul h.nef d) slow.1) (isConvex_smul h.nef x))) (add_mem (nsmul_mem h.mem (3 * d + 1 + o)) mem)).imp
      fun _ l => .of_forall fun i => by rw [← add_assoc]; exact l i
    axial := split ▸ have le := le_add_of_nonneg_right (a := Z) (R.mem_cone.1 rest).2; ⟨h.exists_axial dim (add_mem h.mem rest) le, h.exists_le le⟩
    killer := ⟨h.thin.1.trans (h.base j).1.1, isConvex_congr (isConvex_add₂ (isConvex_add₂ (isConvex_smul cZ (3 * d + o + (1 - (N : ℝ)⁻¹)) (add_nonneg (by positivity) (sub_nonneg.2 N.cast_inv_le_one))) cF)
      (h.base j).2.2.1), 1, by rw [one_smul, split]; exact le_add_of_le_of_nonneg (h.base j).1.2 (R.mem_cone.1 rest).2⟩ }

end IsApt.TestCoverData

end FormsAsCovers.Summit.Far.Short
