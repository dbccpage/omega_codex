import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Pieces.Basic
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Selection.Main
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Twists.Main
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Tame.Main
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Model.Basic

open Gaussian Discrete Discrete.PartitionProfile Matrix ValuedModule MetricLattice PlaceModule
  RankModule NumberField IsDedekindDomain Products Filter Topology
open Fintype (card)
open scoped NNReal

noncomputable section

namespace ExactProducts

variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]

variable (K) in
theorem exists_good : ∃ X : Family K, X.Good ∧ 0 < nu X.J := by
  obtain ⟨J, Δ, h⟩ := Gaussian.exists_isLocalDegreeFamily K
  refine ⟨⟨J, Δ, ⟨h.toIsConvexDegree, h.homogeneous, h.pairDegree_zero_le⟩, h.isConvexDegree,
    h.hasOrderGE, h.le⟩, fun P _ _ _ _ _ u p => h.sum_defect_le P u.bordered_mulVec_surjective p, ?_⟩
  have pos := Real.log_pos one_lt_two
  have variance : siteVariance coin = 4 := by
    simp [coin, siteVariance, Real.sq_sqrt (show 0 ≤ 4 / Real.log 2 by positivity), pos.ne',
      -Real.sqrt_div, -Real.sqrt_div']
  have raise := h.raise (1 : Matrix Unit Unit K).bordered_mulVec_surjective
    (Sum.elim (fun _ => frame 1 (coin, 1)) fun _ => (0, -7)) 7
  have labels : (Prod.map id (· + (7 : ℝ)) ∘ Sum.elim (fun _ : Unit => frame 1 (coin, 1))
      fun _ : Unit => ((0 : PartitionProfile), (-7 : ℝ))) =
        Sum.elim (fun _ => frame 1 (coin, 8)) fun _ => 0 := by
    funext i
    rcases i with i | i
    · simp [frame]
      norm_num
    · simp
  rw [labels] at raise
  have lower := h.le_pairDegree_sub 1 coin variance
  simp only [pairDegree, nu, Prod.mk_zero_zero, Fintype.card_unique, Nat.cast_one] at *
  linarith [Real.exp_pos (-7)]

namespace Family

variable {X : Family K} (tame : X.Tame) (w : PositivePrimitiveFormula (𝓞 K) ProfileWithHeight ι)
include tame

theorem Tame.mass_rayAt (𝔭 s) : mass (X.rayAt 𝔭 w) s = mass (X.ray w) s := by
  simp only [mass, tame.dim_rayAt]

variable (pos : ∀ s, 0 < mass (X.ray w) s)
include pos

def Tame.part (s : Bool) : Family K where
  J := ExactProducts.part X.thin.toIsConvexDegree (X.ray w) s
  Δ 𝔭 := ExactProducts.part (X.convex 𝔭) (X.rayAt 𝔭 w) s
  thin :=
    { toIsConvexDegree := isConvexDegree_part _ _ X.tail s (pos s)
      homogeneous hv c hc p := by
        simp only [ExactProducts.part, X.piece_homogeneous w s (pos s) hv c hc, mul_div_assoc]
      pairDegree_zero_le g a := (tail_part _ _ X.tail pos s g a).trans_eq (one_mul _) }
  convex 𝔭 := isConvexDegree_part _ _ (X.tailAt 𝔭) s (tame.mass_rayAt w 𝔭 s ▸ pos s)
  hasOrderGE 𝔭 a := hasOrderGE_part _ _ s (X.hasOrderGE 𝔭 a)
  le 𝔭 _ _ _ _ _ hv p := by
    simp only [ExactProducts.part, tame.mass_rayAt]
    exact div_le_div_of_nonneg_right (tame.piece_le w s (pos s) 𝔭 hv p) (pos s).le

theorem Tame.tame_part (s : Bool) : (tame.part w pos s).Tame := by
  obtain ⟨C, hC⟩ := tame.defect_piece_le w s (pos s)
  refine ⟨C / mass (X.ray w) s, fun P _ κ _ _ v hv p => le_of_mul_le_mul_left ?_ (pos s)⟩
  have ne := (pos s).ne'
  calc _ = defectOf (piece X.thin.toIsConvexDegree (X.ray w) s)
        (fun 𝔭 => piece (X.convex 𝔭) (X.rayAt 𝔭 w) s) P v p := by
        simp only [defect, defectOf, Tame.part, ExactProducts.part, tame.mass_rayAt, Finset.mul_sum]
        exact Finset.sum_congr rfl fun 𝔭 _ => by field_simp
    _ ≤ _ := (hC P hv p).trans_eq (by field_simp)

theorem Tame.splits : mass (X.ray w) true / card ι ∈ Set.Ioo (0 : ℝ) 1 ∧
    X.Splits (mass (X.ray w) true / card ι) (tame.part w pos true) (tame.part w pos false) := by
  have sum : mass (X.ray w) true + mass (X.ray w) false = card ι := by simp [mass]
  have h₁ := pos true
  have h₂ := pos false
  have total : (0 : ℝ) < card ι := by linarith
  have mean (a b : ℝ) : mass (X.ray w) true / card ι * (a / mass (X.ray w) true) +
      (1 - mass (X.ray w) true / card ι) * (b / mass (X.ray w) false) = (a + b) / card ι := by
    rw [show 1 - mass (X.ray w) true / card ι = mass (X.ray w) false / card ι by
      field_simp; linarith]
    field_simp
  refine ⟨⟨by positivity, (div_lt_one total).2 (by linarith)⟩, fun τ => ?_⟩
  cases τ with
  | nu =>
    have pair (p) := (mean _ _).trans ((div_eq_iff total.ne').2
      ((pairDegree_piece_add X.thin.toIsConvexDegree (X.ray w) X.tail pos p).trans (mul_comm ..)))
    have e₁ := pair (frame 1 (coin, 1))
    have e₈ := pair (frame 1 (coin, 8))
    simp only [coord, nu, Tame.part, pairDegree, ExactProducts.part] at e₁ e₈ ⊢
    linarith
  | glob v hv p =>
    exact (mean _ _).trans_le ((div_le_iff₀' total).2 (piece_add_piece_le _ _ hv p))
  | loc 𝔭 v hv p =>
    simp only [coord, Tame.part, ExactProducts.part, tame.mass_rayAt]
    exact (mean _ _).trans_le ((div_le_iff₀' total).2 (piece_add_piece_le _ _ hv p))

theorem Tame.coord_part (rigid : X.Rigid) (s : Bool) : (tame.part w pos s).coord = X.coord := by
  obtain ⟨h₁, h₂⟩ := rigid _ (tame.splits w pos).1 _ _ (tame.tame_part w pos true)
    (tame.tame_part w pos false) (tame.splits w pos).2
  cases s
  exacts [h₂, h₁]

omit tame pos in
theorem Good.isProduct (good : X.Good) (nu_pos : 0 < nu X.J) (rigid : X.Rigid) : X.IsProduct := by
  have tame := good.tame
  refine ⟨good, nu_pos, fun w => ?_, fun 𝔭 _ _ w => ?_⟩
  all_goals
    by_cases! pos : ∀ s, 0 < mass (X.ray w) s
  · refine rayLaw_of_piece_eq _ _ fun s _ _ _ _ v hv p => ?_
    exact ((div_eq_iff (pos s).ne').1 (congrFun (tame.coord_part w pos rigid s) (.glob v hv p))).trans
      (mul_comm ..)
  · exact pos.elim (rayLaw_of_mass_nonpos _ _)
  · refine rayLaw_of_piece_eq _ _ fun s _ _ _ _ v hv p => ?_
    exact ((div_eq_iff (tame.mass_rayAt w 𝔭 s ▸ pos s).ne').1
      (congrFun (tame.coord_part w pos rigid s) (.loc 𝔭 v hv p))).trans (mul_comm ..)
  · exact pos.elim fun s hs => rayLaw_of_mass_nonpos _ _ s (tame.mass_rayAt w 𝔭 s ▸ hs)

end Family

theorem exists_model (K : Type) [Field K] [NumberField K] :
    ∃ A : AdelicModel K, DimensionsMultiply A.action ∧ (∀ 𝔭, LengthsMultiply (A.lattices 𝔭)) ∧
      (∀ (n : ℕ) 𝔭 ξ ζ a b,
        letI V θ c := (A.lattices 𝔭).lattice ((A.filtration (.ofCoeffs θ)).step c) n
        V (ξ + ζ) (a + b) ∈ Set.uIcc (V ξ a) (V ζ b)) ∧
      ∃ η : A.toGaussianModel.Definable → ℝ, η 0 = 0 ∧ (∀ S T, η (S + T) = η S + η T) ∧
        (∀ (g : LocalPerm) S, η (g • S) = η S) ∧
        ∀ S T x, GlobalLattices.IsBuiltFrom A.lattices (Set.range A.toGaussianModel.step)
          (GaussianModel.Definable.sub T) (GaussianModel.Definable.sub S) x → η T ≤ η S + x := by
  obtain ⟨X₀, good₀, pos⟩ := exists_good K
  obtain ⟨X, good, le, rigid⟩ := exists_rigid (repair K) X₀ good₀
  exact (good.isProduct (pos.trans_le le) rigid).hasProductModel

end ExactProducts
