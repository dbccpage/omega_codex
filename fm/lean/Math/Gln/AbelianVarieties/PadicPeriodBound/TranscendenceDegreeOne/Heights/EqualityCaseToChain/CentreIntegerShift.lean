import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.EqualityCaseToChain
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Branches.SumOfCopies
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.BlocksOfMeans
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.ShiftsInReading
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Parts.Part03

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt X TE
open JetTheory (NameSampleSpace Ren coord iv nm)
open HadamardCones (IsometryFamily)
open MumfordTateTateForms.LU.S (Tiny jt)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
namespace FN
section
variable {b : Base} {R : ℕ → Type} [∀ j, CommRing (R j)] {S : UltrafilterModuleSystem b R CoverAuxTypeFamily} {ι κ ν : ExponentialSizeIndexSets b} {x x' : S.X (ι.mul ν)} {y y' : (∀ j, ν.ι j) → S.X ι}
theorem eq_of_pieces_eventually_eq (a : S.IsDirectSumOfPieces x y) (a' : S.IsDirectSumOfPieces x' y') (e : ∀ᶠ q in most ν, y q = y' q) : x = x' :=
  dist_le_zero.1 (((pl S).le x x' y y' 0 a a').1 (e.mono fun _ e => by simp [e]))
theorem gr_const (d : ℕ → ℕ) (r : ℕ → Ren) (z : S.X ι) : S.gr (fun j _ => d j) (fun j _ => r j) z = S.ren r z := by
  have := (lw S).grading_rename_compat (ι := ι) 0 1 r 1 z (fb _)
  rw [renaming_one_apply₂, (lw S).gr_zero] at this
  rw [this]
  exact congrFun ((lw S).gr_congr _ _ _ _ (.of_forall fun j => ⟨by simp, by simp⟩) (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl) z
theorem piece_graded (a : S.IsDirectSumOfPieces x y) (ρ : RenamingFamily ν) : S.IsDirectSumOfPieces (S.gr (ι := ι.mul ν) (fun _ x => equivFin _ x.2) (fun j x => ρ j x.2) x) fun q => S.ren (fun j => ρ j (q j)) (y q) := by
  have := (pl S).gr (fun _ x => equivFin _ x.2) (fun j x => ρ j x.2) x y (fun j _ _ e => congrArg (ρ j) ((equivFin _).injective (Fin.ext e))) a
  simpa only [gr_const] using this
theorem pieces_mean (a : S.IsDirectSumOfPieces x y) (r : ℕ × ℕ → ℕ → Ren) (h h') : S.IsDirectSumOfPieces ((IsometryFamily.of (fun i => S.ren (r i)) h).av x) fun q => (IsometryFamily.of (fun i => S.ren (r i)) h').av (y q) := by
  have e : ∀ (ι : ExponentialSizeIndexSets b) h, IsometryFamily.of (fun i => S.ren (ι := ι) (r i)) h = IsometryFamily.of (fun i : ℕ => S.ren (r i.unpair)) fun _ => h _ := fun ι h => by
    simp only [IsometryFamily.of]
    congr 1
    exact (Nat.surjective_unpair.range_comp fun i => S.ren (ι := ι) (r i)).symm
  rw [e _ h, e _ h']
  exact (blocks_of_fixed_points_and_means _ _ _ S _ _ x y a).2 _ _ _
theorem pieces_permute (a : S.IsDirectSumOfPieces x y) (t : ∀ j, ν.ι j → Equiv.Perm (ι.ι j)) :
    S.IsDirectSumOfPieces (S.op (ι := ι.mul ν) (κ := ι.mul ν) (fun j => mx _ fun x => (t j x.2 x.1, x.2)) x) fun q => om S (fun j => t j (q j)) (y q) := by
  have e : (fun j => mx (R j) fun x : (ι.mul ν).ι j => (t j x.2 x.1, x.2)) = blockDiagonalFamily fun j q => mx (R j) (t j q) := by
    funext j; ext ⟨a, q⟩ ⟨a', q'⟩
    by_cases h : q = q' <;> simp [mx, blockDiagonal_apply, h]
  rw [e]
  exact (pl S).op _ x y a (((lw S).qi_bd _).2 (.of_forall fun _ => .equiv _))
theorem spread_matrix_admissible : S.AsymptoticMatrixCondition (ι := ((one b).mul ν).mul ι) (κ := ι.mul ν) fun _ => mx _ fun x => (x.2, x.1.2) :=
  UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (ι := ((one b).mul ν).mul ι) (κ := ι.mul ν) fun _ => ⟨fun x => (x.2, x.1.2), fun y => (((), y.2), y.1), fun _ => rfl, fun _ => rfl⟩
theorem spread_isometry : Iso (renamedCopies S (ι := ι) (ν := ν) 1) := have a := ((lw S).op_iso _ (spread_matrix_admissible (ι := ι) (ν := ν))).1; have a' := (lw S).cp_iso (ι := (one b).mul ν) (ν := ι) 1
  .of (a.1.comp a'.1) fun r z => (congrArg _ (a'.2.1 r z)).trans (a.2.1 r _)
theorem rename_spread_eq (r) (z) : S.ren r (renamedCopies S (ι := ι) (ν := ν) 1 z) = renamedCopies S 1 (S.ren r z) := by
  have a := (lw S).rename_copies_rename₂ (ν := ι) 1 r 1 z
  have a' := (lw S).rename_copies_rename₂ (ν := ι) 1 1 r z
  rw [renaming_one_apply₂] at a a'
  rw [renamedCopies, renamedCopies, (lw S).rename_operator_comm _ _ spread_matrix_admissible, a, a']; simp
end
theorem pos_of {X Y : Type} [MetricSpace X] [Hadamard X] [HCone X] [MetricSpace Y] [Hadamard Y] [HCone Y] {u h : X} {u' h' : Y} (p : 0 ≤ ip u h) (e : nrm h' = nrm h)
    (d : ∀ i : ℕ, dist ((i + 1 : ℝ≥0)⁻¹ • u') h' ≤ dist ((i + 1 : ℝ≥0)⁻¹ • u) h) : 0 ≤ ip u' h' := by
  have t := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (-nrm u ^ 2 / 2)
  rw [zero_mul] at t
  refine le_of_tendsto' t fun i => ?_
  have a := pow_le_pow_left₀ dist_nonneg (d i) 2
  rw [dist_sq_eq, dist_sq_eq, coneInner_smul_left, coneInner_smul_left, nrm_smul, nrm_smul, e] at a
  have z : (((i + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = 1 / (i + 1) := by simp
  rw [z] at a
  have s : (0 : ℝ) < 1 / (i + 1) := by positivity
  generalize (1 / (i + 1) : ℝ) = r at *
  refine le_of_mul_le_mul_left ?_ s
  nlinarith [mul_nonneg s.le p, sq_nonneg (r * nrm u')]

section
variable {V T : Type} [CommRing T]
def sf (s : V → ℕ) : PolynomialsIn V →ₐ[ℤ] PolynomialsIn V := MvPolynomial.aeval fun u => .X u - .C (s u : ℤ)
theorem coeff_jet_eq_aeval_hasseDeriv (a : V → T) (g : PolynomialsIn V) (α) : (jt a g).coeff α = MvPolynomial.aeval a (MumfordTateTateForms.AS.hd α g) := by
  rw [MumfordTateTateForms.AS.hd, ← AlgHom.coe_toRingHom, ← MvPolynomial.coeff_map, jt]
  refine congrArg (fun P : MvPolynomial V T => P.coeff α) ?_
  induction g using MvPolynomial.induction_on <;> simp [*]
theorem jet_natShift (a : V → T) (s : V → ℕ) (g : PolynomialsIn V) : jt (fun u => a u + s u) (sf s g) = jt a g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [jt, sf]
  | add p q a b => simp_all [jt, sf]
  | mul_X p i h =>
    simp only [jt, sf, map_mul, MvPolynomial.aeval_X] at h ⊢
    rw [h]; simp [add_right_comm]
theorem order_smul_natShift [Fintype V] {a : V → T} {o d g} (h : Ord a o d g) (s : V → ℕ) (m : ℤ) : Ord (fun u => a u + s u) o d (m • sf s g) := fun α l z => by
  have := h α l z
  rw [← coeff_jet_eq_aeval_hasseDeriv] at this ⊢
  rw [jt, map_zsmul, ← jt, jet_natShift, MvPolynomial.coeff_smul, this, _root_.smul_zero]
theorem degreeOf_natShift_eq_zero (s : V → ℕ) {g : PolynomialsIn V} {u} (h : g.degreeOf u = 0) : (sf s g).degreeOf u = 0 := by
  have v : ∀ P : PolynomialsIn V, P.degreeOf u = 0 ↔ u ∉ P.vars := fun P => by simp [MvPolynomial.degreeOf, MvPolynomial.vars_def]
  rw [v] at h ⊢
  intro m
  obtain ⟨i, a, e⟩ := MvPolynomial.mem_vars_bind₁ _ g m
  have := MvPolynomial.vars_sub_subset (.X i) e
  simp only [MvPolynomial.vars_X, MvPolynomial.vars_C, Finset.union_empty, Finset.mem_singleton] at this
  exact h (this ▸ a)
end
section
variable {n p : ℕ} [Fact p.Prime] {K V : Type} [Field K] [NumberField K] [Fintype V] {io : K →+* ℂ_[p]} {W : V → MvPowerSeries (Fin n) ℂ_[p]} (s : V → ℕ)
theorem coeff_natCast_mvPowerSeries (β : Fin n →₀ ℕ) (m : ℕ) : MvPowerSeries.coeff β (m : MvPowerSeries (Fin n) ℂ_[p]) = ((if β = 0 then m else 0 : ℕ) : ℂ_[p]) := by
  rw [← map_natCast MvPowerSeries.C, MvPowerSeries.coeff_C]; split_ifs <;> simp
theorem inc_add {L} (h : InC io L W) : InC (n := n) io L fun u => W u + (s u : MvPowerSeries (Fin n) ℂ_[p]) := fun u β => by
  rw [map_add, coeff_natCast_mvPowerSeries]
  refine ⟨add_mem (s := io.range.topologicalClosure) (h u β).1 (natCast_mem _ _), (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h u β).2 ?_)⟩
  exact (IsUltrametricDist.norm_natCast_le_one _ _).trans (one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).pos))
theorem nr_add {r e a} (h : Nr' io r e W a) : Nr' io r e (fun u => W u + s u) fun u => a u + s u := fun u β l => by
  convert h u β l using 2
  rw [map_add, coeff_natCast_mvPowerSeries, MvPolynomial.coeff_add, ← map_natCast MvPolynomial.C, MvPolynomial.coeff_C, map_add]
  by_cases e : β = 0 <;> simp [e, eq_comm]
end
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax}
def sv (s : Ax → ℕ) : c.V → ℕ := Sum.elim 0 s
theorem centre_shift_eq_shift_by_vector (s : Ax → ℕ) (F : PolynomialsIn c.V) : auxiliaryTransform s F = sf (sv s) F := by
  unfold auxiliaryTransform sf
  congr 2; funext u; cases u <;> simp [sv]
theorem lo_low {σ : Type} [Fintype σ] {M : ℕ → ℕ} {R : Nam c.V σ} (h : ∀ᶠ j in c.UU, c.κ j ^ 8 ≤ M j ∧ ∀ ω x, Low (c.κ j ^ 7) (R j ω x)) : c.toRc.Lo M R := fun C => by
  filter_upwards [h, c.κ_top.eventually_ge_atTop C, c.Q_top.eventually_ge_atTop 2] with j h a q ω x
  have e : c.κ j ^ 7 * C ≤ M j := (Nat.mul_le_mul_left _ a).trans h.1
  refine ⟨(Nat.mul_le_mul_right _ (h.2 ω x).1).trans e, fun α => (pow_le_pow_left₀ (abs_nonneg _) ((h.2 ω x).2 α) C).trans ?_⟩
  rw [← pow_mul]
  exact (pow_le_pow_right₀ one_le_two e).trans (pow_le_pow_left₀ zero_le_two (by exact_mod_cast q) _)
theorem littleO_of_eventually_le {f r : ℕ → ℝ} (h : ∀ᶠ j in c.UU, 0 ≤ f j ∧ f j * c.κ j ≤ r j) : Lil c.b f r := by
  have t := (tendsto_natCast_atTop_atTop (R := ℝ)).comp c.κ_top
  refine squeeze_zero' (h.mono fun j h => div_nonneg h.1 ((mul_nonneg h.1 (Nat.cast_nonneg _)).trans h.2)) ?_ t.inv_tendsto_atTop
  filter_upwards [h, t.eventually_gt_atTop 0] with j h a
  refine div_le_of_le_mul₀ ((mul_nonneg h.1 a.le).trans h.2) (inv_nonneg.2 a.le) ?_
  exact (le_inv_mul_iff₀' a).2 h.2
def cz (z : Cen c.toRc c.V (Fin n)) (s : ℕ → c.V → ℕ) (h : ∀ᶠ j in c.UU, 0 < c.Q₀ j ∧ ∀ u, s j u * c.Q₀ j ≤ c.Q j) : Cen c.toRc c.V (Fin n) where
  N := z.N
  a j u := z.a j u + .C (z.N j * s j u)
  C := z.C + 1
  ok := (z.ok.and h).mono fun j ⟨aa, q, hh⟩ => have a := aa; have h := hh; ⟨a.1, fun u => ⟨by
    refine (Nat.mul_le_mul_right _ ((MvPolynomial.totalDegree_add _ _).trans (max_le le_rfl ?_))).trans ((a.2 u).1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _, fun x m t => by
    have q' : (0 : ℝ) < c.Q₀ j := Nat.cast_pos.2 q
    have e : (s j u : ℝ) + 1 ≤ Real.exp (c.Q j / c.Q₀ j) := (add_le_add_left ((le_div_iff₀ q').2 (by exact_mod_cast h u)) 1).trans (Real.add_one_le_exp _)
    have n := (a.2 u).2 _ (Set.mem_insert _ _) t
    have E := Real.exp_pos (z.C * c.Q j / c.Q₀ j)
    have s0 : (0 : ℝ) ≤ s j u := Nat.cast_nonneg _
    rw [Nat.cast_succ, add_mul, add_div, one_mul, Real.exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left e E.le)
    rcases m with rfl | ⟨β, rfl⟩
    · nlinarith
    · have := (a.2 u).2 _ (Set.mem_insert_of_mem _ ⟨β, rfl⟩) t
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C]
      split_ifs
      · simp only [map_add, map_mul, map_natCast]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_natCast]; nlinarith
      · rw [add_zero]; nlinarith⟩⟩
theorem centre_add_natShift_eq (z : Cen c.toRc c.V (Fin n)) : ∀ᶠ j in c.UU, ∀ t : c.V → ℕ, (fun u => (.C (z.N j : K)⁻¹ * (z.a j u + .C (z.N j * t u)).map (algebraMap _ _) : MvPolynomial (Fin n) K)) =
    fun u => z.w j u + t u := z.ok.mono fun j a t => funext fun u => by
  have : (z.N j : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 a.1
  rw [map_add, mul_add, MvPolynomial.map_C, ← map_mul, map_mul (algebraMap _ K), inv_mul_cancel_left₀ this, map_natCast, map_natCast]; rfl

end FN
end TranscendenceDegreeOne.E
