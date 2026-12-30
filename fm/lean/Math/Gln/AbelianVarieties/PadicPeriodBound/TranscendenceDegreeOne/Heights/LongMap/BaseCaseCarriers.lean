import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.LongMap
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.SmallerModulus
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.FullContainment

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Ca
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems HadamardCones
open JetModuleSystems MumfordTateTateForms.LG Classical Cx Function
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type}
  [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
variable {v : Win c.F} {N N' M M' R R' s s' μ μ' : ℕ → ℕ} {i a i' a' x x' : ℕ} {e e' : BoxSides c.b c.V} {h h' : c.IntegralMapPair}
theorem one_add_mul_one_add_commutator {S : Type} [Ring S] {a b d : S} (p : d * b = a) (q : a * b = 0) (r : a * d = 0) (t : b * d = 0) : (1 + d) * (1 + b) = (1 + a) * (1 + b) * (1 + d) := by
  simp only [mul_add, add_mul, mul_one, one_mul, p, q, r, t, zero_mul]; abel
theorem eventually_both_mul_both (u : IntegralMapPairCondition h) (u' : IntegralMapPairCondition h') : ∀ᶠ j in c.UU, both v K h' j * both v K h j = both v K (h * h') j := (u.and u').mono fun j a => by
  simp only [both, ← mul_kronecker_mul, Pi.mul_apply, lin_mul, affineActionMatrix_mul, permutationMatrix_mul_of_isUnit (lin_unit (a.1 _).1) (lin_unit (a.2 _).1)]
variable (c) in
abbrev ar (i a x i' a' x' : ℕ) (t : LetterRow g δ → LetterRow g δ → ℤ) : c.IntegralMapPair := fun _ _ => 1 + arr ⟨i, a, x⟩ ⟨i', a', x'⟩ t
theorem arrow_bound_of_abs_le (o : x ≠ x') {t : LetterRow g δ → LetterRow g δ → ℤ} (m : ℕ) (b : ∀ r r', |t r r'| ≤ m) : IsSmallMatrixFamily (ar c i a x i' a' x' t) := sl_nil (by
  filter_upwards [c.J_top.eventually_gt_atTop (x + x'), bd_one (c := c), c.Q_top.eventually_gt_atTop m] with j l q p u
  refine ⟨arrowMatrix_mul_arrowMatrix_eq_zero (by omega : x < _) (by omega : x' < _) o.symm, fun r r' => lt_of_le_of_lt (show _ ≤ (m : ℤ) by rw [arr]; split_ifs <;> simp [b]) (lt_of_lt_of_le ?_ (q u).1)⟩
  exact_mod_cast p.trans_le (Nat.le_self_pow (by have := c.CE; omega) _))
variable (z : CarrierHypotheses v)
include z
theorem k1_ev {σ : Type} [Fintype σ] {ν} {p : σ → LetterRow g δ × ℕ} {B} (i : Injective p) (q : ∀ᶠ j in c.UU, N j = N' j) : kw v N ν p B = kw v N' ν p B :=
  congrArg₂ (· ⊞₂ ·) (point_congr_of_eventually_eq small_cell₂ (q.mono fun j q => funext₂ fun ω α => by simp only [ce, tf, q]))
    (xa_congr z.H z.I (small_rows_atomShift sl_one (inj i)) (small_rows_atomShift sl_one (inj i)) (q.mono fun j q => ⟨rfl, funext₂ fun α ω => by simp only [ng, tf, q]⟩))
theorem arrangement_fixed (d : IsPowerInCellRange (c := c) N) (q : ∀ᶠ j in c.UU, μ j ∣ N j) (o : x ≠ x') (m : ℕ) : ∀ t : LetterRow g δ → LetterRow g δ → ℤ, (∀ r r', |t r r'| ≤ (m + 1 : ℕ)) →
    CarriesTo v (ar c i a x i' a' x' t) (k1 v N μ i' a' x' True ⊞₂ k1 v N μ i a x True) (k1 v N μ i' a' x' True ⊞₂ k1 v N μ i a x True) := by
  have j₁ := sum_elim_injective_of_ne (p1_inj (g := g) (δ := δ) (i := i') (a := a')) (p1_inj (i := i) (a := a)) fun _ _ => o.symm
  have one : ∀ t : LetterRow g δ → LetterRow g δ → ℤ, (∀ r r', |t r r'| ≤ (1 : ℕ)) → CarriesTo v (ar c i a x i' a' x' t) (k1 v N μ i' a' x' True ⊞₂ k1 v N μ i a x True) (k1 v N μ i' a' x' True ⊞₂ k1 v N μ i a x True) := fun t b => by
    rw [← (rowCarrier_sum_elim_and_inner_eq_zero (N := N) (ν := fun _ => μ) (ν' := fun _ => μ) (B := fun _ => True) (B' := fun _ => True) z.H z.I j₁).1]
    refine (z.Mo.to1 _ _ (arrow_bound_of_abs_le o 1 b).1).trans (congrArg _ ((carrierMove_carrier_one z.H z.I z.Mo (arrow_bound_of_abs_le o 1 b) (inj j₁)).trans (cellPoint_one_add_eq z.H z.I ⟨d, ?_⟩ (inj j₁))))
    filter_upwards [q, bd_one (c := c), c.J_top.eventually_gt_atTop (x + x')] with j q u l
    have w : ∀ r r', |(arr ⟨i, a, x⟩ ⟨i', a', x'⟩ t : RowCopyMatrix g δ (c.J j)) r r'| ≤ 1 := fun r r' => by
      rw [arr]; split_ifs
      exacts [b _ _, by simp]
    refine ⟨arrowMatrix_mul_arrowMatrix_eq_zero (by omega : x < _) (by omega : x' < _) o.symm, fun r r' => (w r r').trans_lt (by linarith [(u true).2]), fun α => ⟨by cases α <;> exact q, fun y p =>
      ⟨.inr ⟨y.1, (arrowMatrix_support p).2.1⟩, Prod.ext rfl (arrowMatrix_support p).2.2.2.symm, (mul_le_of_le_one_left (Nat.cast_nonneg _) (w _ _)).trans (by cases α <;> exact le_rfl), fun _ => trivial⟩⟩⟩
  induction m with
  | zero => exact one
  | succ m ih =>
    intro t b
    have b₁ : ∀ r r', |(t r r').sign| ≤ (1 : ℕ) := fun r r' => by rcases lt_trichotomy (t r r') 0 with p | p | p <;> simp [p, Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos]
    have b₂ : ∀ r r', |t r r' - (t r r').sign| ≤ (m + 1 : ℕ) := fun r r' => by
      have := abs_le.1 (b r r')
      rcases lt_trichotomy (t r r') 0 with p | p | p
      exacts [by rw [Int.sign_eq_neg_one_of_neg p, abs_le]; omega, by rw [p, abs_le]; simp; omega, by rw [Int.sign_eq_one_of_pos p, abs_le]; omega]
    have u₁ := (arrow_bound_of_abs_le (c := c) (i := i) (a := a) (i' := i') (a' := a') o _ b₁).1
    have u₂ := (arrow_bound_of_abs_le (c := c) (i := i) (a := a) (i' := i') (a' := a') o _ b₂).1
    refine (congrFun (opc (operator_laws.qi_mul _ _ (q_both u₂) (q_both u₁)) ?_) _).symm.trans ((operator_laws.op_mul _ _ (q_both u₂) (q_both u₁) _).trans
      ((congrArg _ (one _ b₁)).trans (ih _ b₂)))
    filter_upwards [eventually_both_mul_both (v := v) u₁ u₂, c.J_top.eventually_gt_atTop (x + x')] with j p l
    have : ((1 + arr ⟨i, a, x⟩ ⟨i', a', x'⟩ fun r r' => (t r r').sign) * (1 + arr ⟨i, a, x⟩ ⟨i', a', x'⟩ fun r r' => t r r' - (t r r').sign) : RowCopyMatrix g δ (c.J j)) =
        1 + arr ⟨i, a, x⟩ ⟨i', a', x'⟩ t := by
      rw [mul_add, mul_one, add_mul, one_mul, arrowMatrix_mul_arrowMatrix_eq_zero (by omega : x < _) (by omega : x' < _) o.symm, add_zero, add_assoc]
      congr 1; ext r r'; simp only [arr, Matrix.add_apply]; split_ifs <;> simp
    rw [p]; simp only [both, Pi.mul_apply, this]
omit z
variable [Fact l.Prime] (H : TwoLevelData v)
abbrev TwoLevelData.tg (x x' : ℕ) := epsilon (IsConstantInFlatFrames v H.s.z H.o (H.s.bA v ℂ (pat true 0 δ x x')))
abbrev TwoLevelData.TransformOnJets (h : c.IntegralMapPair) : H.Y → H.Y := c.S.op (ι := JetIndexSet (P v) H.o) (κ := JetIndexSet (P v) H.o) fun j => both v K h j ⊗ₖ 1
structure TwoLevelData.IsPatternTable (t : LetterRow g δ → LetterRow g δ → ℤ) : Prop where
  eq : ∀ x x' j, (pat (c := c) true 0 δ x x' j).at H.s.e = .lin (ar c 0 δ x (2 * δ) (2 * δ) x' t true j)
  cov : ∀ x x', x ≠ x' → Cx.Cov (pat (c := c) true 0 δ x x') ∧ IsConstantInFlatFrames v H.s.z H.o (H.s.bA v ℂ (pat true 0 δ x x')) (H.tg x x')
  val : ∀ y, Fam H.e' y → c.bk.Val H.Ψ y (H.r y)
  tm : ∀ h y, Cx.Cen h → Fam H.e' y → H.r (Tm v H.e' h y) = H.TransformOnJets h (H.r y)
variable {H} {t : LetterRow g δ → LetterRow g δ → ℤ} (j : H.IsPatternTable t) (S : Sds (c := c) v)
include j S
theorem TwoLevelData.IsPatternTable.ba (R : Type) [CommRing R] (x x') : H.s.bA v R (pat true 0 δ x x') = both v R (ar c 0 δ x (2 * δ) (2 * δ) x' t) :=
  (congrArg (bA v R) (funext (j.eq x x'))).trans (S.inducedMatrix_linear R _)
theorem TwoLevelData.IsPatternTable.shear_commutation_relation {y : ℕ} (n : x ≠ x') (n' : x ≠ y) (n'' : x' ≠ y) (w : H.Y) :
    H.G true 0 δ x y (H.TransformOnJets (sh c {x'} (fun _ => y) 1) w) = H.TransformOnJets (sh c {x'} (fun _ => y) 1) (H.G true 0 δ x y (H.G true 0 δ x x' w)) := by
  have a := (j.cov _ _ n).2
  have b := (j.cov _ _ n').2
  have ce := sh_cen (X := {x'}) (f := fun _ => y) (boundedMultiplier_one (c := c)) fun _ _ => n''.symm
  have d := S.cen _ H.s.mem H.o _ ce
  have qa := quasiInvertible_of_isUnit (a.mono fun _ a => a.1)
  have qb := quasiInvertible_of_isUnit (b.mono fun _ a => a.1)
  have qd := quasiInvertible_of_isUnit (d.mono fun _ a => a.1)
  refine (op_op_eq_of_mul_eq qb qd qd (operator_laws.qi_mul _ _ qb qa) (S.uniq _ _ _ _ _ _ (S.mul _ _ _ _ _ _ b d) (S.mul _ _ _ _ _ _ d (S.mul _ _ _ _ _ _ b a)) ?_) w).trans
    (congrArg _ (operator_laws.op_mul _ _ qb qa w))
  filter_upwards [ce.1, c.J_top.eventually_gt_atTop (x + x' + y)] with i u l
  have p : ∀ y' < c.J i, x ≠ y' → IsUnit (ar c 0 δ x (2 * δ) (2 * δ) y' t true i) := fun y' l' o =>
    IsNilpotent.isUnit_one_add ⟨2, by rw [sq, arrowMatrix_mul_arrowMatrix_eq_zero (by omega : x < _) l' o.symm]⟩
  have E : ∀ h h' : c.IntegralMapPair, IsUnit (h true i) → IsUnit (h' true i) → both v ℂ h' i * both v ℂ h i = both v ℂ (h * h') i := fun h h' a a' => by
    simp only [both, ← mul_kronecker_mul, Pi.mul_apply, lin_mul, affineActionMatrix_mul, permutationMatrix_mul_of_isUnit (lin_unit a) (lin_unit a')]
  have px := p x' (by omega) n
  have py := p y (by omega) n'
  have : ∀ b, sh c {x'} (fun _ => y) 1 b i * ar c 0 δ x (2 * δ) (2 * δ) y t b i = ar c 0 δ x (2 * δ) (2 * δ) x' t b i * ar c 0 δ x (2 * δ) (2 * δ) y t b i * sh c {x'} (fun _ => y) 1 b i := fun b => by
    simp only [sh, Pi.one_apply, one_smul]
    exact one_add_mul_one_add_commutator (shiftMatrix_singleton_mul_arrowMatrix (by omega) (by omega)) (arrowMatrix_mul_arrowMatrix_eq_zero (by omega : x < _) (by omega : y < _) n'.symm) (arrowMatrix_mul_shiftMatrix_eq_zero (by omega : x < _) n) (arrowMatrix_mul_shiftMatrix_eq_zero (by omega : x < _) n)
  simp only [Pi.mul_apply, j.ba S]
  rw [E _ _ (u true).1 py, E _ _ px py, E _ _ (px.mul py) (u true).1]
  simp only [both, Pi.mul_apply, this]
theorem TwoLevelData.IsPatternTable.car (n : x ≠ x') {w} (m : w ∈ CarrierDomain v H.e' H.u' H.M') (o : CarriesTo v (ar c 0 δ x (2 * δ) (2 * δ) x' t) w w) : H.G true 0 δ x x' (H.r (H.hi w)) = H.r (H.hi w) := by
  have k := isCarrier_carrier m
  have := S.car H.s _ _ _ _ _ _ _ _ w w _ _ _ _ (j.cov _ _ n).1 H.L'.1 H.L'.l0.2.2 H.jet.1 H.jet.2 H.le.2.1 H.le.2.2 (j.cov _ _ n).2 k k (j.val _ k.1.1) (j.val _ k.1.1)
  rw [j.ba S, o, dist_self] at this
  exact dist_le_zero.1 this

end TranscendenceDegreeOne.E.Ca
