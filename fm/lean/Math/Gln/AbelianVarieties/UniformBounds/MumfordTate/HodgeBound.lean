import Gln.AbelianVarieties.UniformBounds.LatticeMarkingStatements
import Gln.ZilberPink.Siegel.WeaklySpecial.ComplexStructure
import Gln.ZilberPink.Siegel.WeaklySpecial.WeightedComparison
import Gln.ZilberPink.SiegelEffective.EffectiveSizes.SiegelQuadraticForm

set_option autoImplicit false
noncomputable section
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace AbelianUniformBounds.P.MumfordTateHodgeBound
open Matrix
open SiegelZilberPink (Pt Mat SymplecticIndex siegel cx ComparableToWeights)
open Fintype (card)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem intCastMatrix_apply {α β R : Type} [Ring R] (a : Matrix α β ℤ) (i : α) (k : β) : zc R a i k = (a i k : R) := rfl
theorem mul_bd {α β : Type} {p : Matrix α κ ℤ} {q : Matrix κ β ℤ} {A B Y : ℕ} (hp : ∀ i j, |p i j| ≤ A) (hq : ∀ i j, |q i j| ≤ B) (hY : card κ ≤ Y) (i : α) (j : β) :
    |(p * q) i j| ≤ (Y * (A * B) : ℕ) := by
  rw [mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((A : ℤ) * B) fun k _ => ?_).trans ?_)
  · rw [abs_mul]
    exact mul_le_mul (hp i k) (hq k j) (abs_nonneg _) (Int.natCast_nonneg _)
  · rw [Finset.card_univ, nsmul_eq_mul]
    exact_mod_cast Nat.mul_le_mul_right _ hY
theorem abs_mul_mul_apply_le_pow_five {p : Matrix ι κ ℤ} {q : Matrix κ κ ℤ} {r : Matrix κ ι ℤ} {Y : ℕ} (hp : ∀ i j, |p i j| ≤ Y) (hq : ∀ i j, |q i j| ≤ Y) (hr : ∀ i j, |r i j| ≤ Y)
    (hY : card κ ≤ Y) (i j : ι) : |(p * q * r) i j| ≤ (Y ^ 5 : ℕ) := (mul_bd (mul_bd hp hq hY) hr hY i j).trans_eq (by push_cast; ring)

theorem span_small (W : Submodule ℚ (Matrix ι ι ℚ)) {Y Z : ℕ} (h : W ≤ Submodule.span ℚ {x | x ∈ W ∧ ∃ z : Matrix ι ι ℤ, x = zc ℚ z ∧ ∀ i j, |z i j| ≤ Y})
    (h1 : Y ≤ Z) (h2 : card ι * card ι * Y ≤ Z) : Small Z {a | zc ℚ a ∈ W} := fun a m => by
  obtain ⟨f, hf, sp, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ {x | x ∈ W ∧ ∃ z : Matrix ι ι ℤ, x = zc ℚ z ∧ ∀ i j, |z i j| ≤ Y}
  have rk := (Submodule.span ℚ {x | x ∈ W ∧ ∃ z : Matrix ι ι ℤ, x = zc ℚ z ∧ ∀ i j, |z i j| ≤ Y}).finrank_le
  rw [Module.finrank_matrix, Module.finrank_self, mul_one] at rk
  obtain ⟨q, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (sp.ge (h m))
  have fw := fun i => (hf i).1
  choose z ez bz using fun i => (hf i).2
  have k : zc ℚ (a - ∑ l, ⌊q l⌋ • z l) = ∑ l, Int.fract (q l) • f l := by
    ext i j
    have := congrFun (congrFun e i) j
    simp only [Matrix.sum_apply, Matrix.smul_apply, ez, intCastMatrix_apply, smul_eq_mul, Matrix.sub_apply, Int.fract, sub_mul, Finset.sum_sub_distrib] at this ⊢
    push_cast
    rw [this]
  rw [← sub_add_cancel a (∑ l, ⌊q l⌋ • z l)]
  refine AddSubgroup.add_mem _ (AddSubgroup.subset_closure ?_) (AddSubgroup.sum_mem _ fun l _ => AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure ?_) _)
  swap
  · exact ⟨show zc ℚ (z l) ∈ W from ez l ▸ fw l, fun i j => (bz l i j).trans (Nat.cast_le.2 h1)⟩
  refine ⟨?_, fun i j => ?_⟩
  · show zc ℚ _ ∈ W
    rw [k]
    exact W.sum_mem fun l _ => W.smul_mem _ (fw l)
  have : |zc ℚ (a - ∑ l, ⌊q l⌋ • z l) i j| ≤ Z := by
    rw [k, Matrix.sum_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (Y : ℚ) fun l _ => ?_).trans ?_)
    · rw [Matrix.smul_apply, smul_eq_mul, abs_mul, ez, intCastMatrix_apply, abs_of_nonneg (Int.fract_nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le).trans (by exact_mod_cast bz l i j)
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact_mod_cast (Nat.mul_le_mul_right Y rk).trans h2
  rw [intCastMatrix_apply] at this
  exact_mod_cast this

theorem pull {j : Matrix ι ι ℝ} {j' : Matrix κ κ ℝ} {a : Matrix κ ι ℤ} {a' : Matrix ι κ ℤ} {δ : ℕ} {E : Matrix κ κ ℤ} (δ0 : 0 < δ) (e : a' * a = δ • 1)
    (c : zc ℝ a * j = j' * zc ℝ a) (h : Inv 1 (Sys.bare j') E) : Inv 1 (Sys.bare j) (aᵀ * E * a) := by
  obtain ⟨jj, ⟨sk, pd⟩, -⟩ := h
  have d : (δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 δ0.ne'
  have e' : zc ℝ a' * zc ℝ a = (δ : ℝ) • 1 := by
    rw [← intCastMatrix_mul₃, e]
    ext i k
    rw [intCastMatrix_apply, Matrix.smul_apply, Matrix.smul_apply, one_apply, one_apply]
    split_ifs <;> simp
  refine ⟨smul_right_injective _ d ?_, ⟨?_, ?_⟩, fun s => by simp [Sys.bare]⟩
  · have : zc ℝ a' * zc ℝ a * (j * j) = zc ℝ a' * zc ℝ a * -1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ j, c, Matrix.mul_assoc j', c, ← Matrix.mul_assoc j', show j' * j' = -1 from jj]
      simp
    rw [e', Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul] at this
    exact this
  · simp only [transpose_mul, transpose_transpose, sk, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  · have := pd.conjTranspose_mul_mul_same (B := zc ℝ a) fun x y k => smul_right_injective _ d (by
      simpa only [mulVec_mulVec, e', smul_mulVec, one_mulVec] using congrArg (zc ℝ a' *ᵥ ·) k)
    refine (congrArg PosDef ?_).mp this
    show _ * (j'ᵀ * zc ℝ E) * _ = jᵀ * zc ℝ (aᵀ * E * a)
    rw [intCastMatrix_mul₃, intCastMatrix_mul₃, conjTranspose_eq_transpose_of_trivial, show zc ℝ aᵀ = (zc ℝ a)ᵀ from rfl]
    simp only [← Matrix.mul_assoc, ← transpose_mul, c]

variable {h : ℕ} {τ : Pt h}
theorem neg_transpose_mul_neg_J_eq_quadraticForm (m : τ ∈ siegel h) : (-cx τ)ᵀ * zc ℝ (-J (Fin h) ℤ) = SiegelZilberPink.qf τ := by
  have : zc ℝ (J (Fin h) ℤ) = J (Fin h) ℝ := by ext (i | i) (k | k) <;> simp [J, one_apply, apply_ite]
  rw [intCastMatrix_neg₃, this, transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  exact eq_neg_of_add_eq_zero_left ((SiegelZilberPink.L1_holds h).1 τ m).2.1
theorem inv0 (m : τ ∈ siegel h) : Inv 1 (Sys.bare (-cx τ)) (-J (Fin h) ℤ) :=
  ⟨(neg_mul_neg (cx τ) (cx τ)).trans ((SiegelZilberPink.L1_holds h).1 τ m).1, ⟨by rw [transpose_neg, J_transpose],
    (congrArg PosDef (neg_transpose_mul_neg_J_eq_quadraticForm m)).mpr ((SiegelZilberPink.L1_holds h).1 τ m).2.2.1⟩, fun s => by simp [Sys.bare]⟩
theorem hodge_eq : hodge (-cx τ) = SiegelZilberPink.mt τ := congrArg sInf (Set.ext fun 𝔥 => Submodule.neg_mem_iff (SiegelZilberPink.rs 𝔥) (x := cx τ))
theorem J_bd (i k : SymplecticIndex h) : |(-J (Fin h) ℤ) i k| ≤ 1 := by
  rcases i with i | i <;> rcases k with k | k <;> simp [J, one_apply] <;> split_ifs <;> simp
theorem le_powerBound (k R X : ℕ) : R ≤ pw k R X :=
  (SiegelEffective.le_E k R).trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (Nat.le_add_left 2 X) _))
end AbelianUniformBounds.P.MumfordTateHodgeBound

open Matrix AbelianUniformBounds.P.MumfordTateHodgeBound Fintype in
theorem AbelianUniformBounds.P.hdg (red : AbelianUniformBounds.PolarizedLatticeReduction) (prj : AbelianUniformBounds.HomProjectionBound) (sml : AbelianUniformBounds.SmallHomomorphismSpan) (gen : AbelianUniformBounds.InjectiveElementOfSpan) (hpr : AbelianUniformBounds.HodgeIsogenyTransport) (num : AbelianUniformBounds.NumericalBounds₂) : AbelianUniformBounds.SmallHodgeAlgebra := by
  intro ι _ _ h R X τ j ⟨big, sc⟩ ⟨a, b, ba, aj, bj⟩ core
  obtain ⟨-, rR, hR⟩ := sc h le_rfl
  have m := core.1.1
  have c2 : card (SiegelZilberPink.SymplecticIndex h) = h + h := by simp
  have c1 : card ι ≤ card (SiegelZilberPink.SymplecticIndex h) := by
    rw [← rank_one (R := ℤ) (n := ι), ← ba]
    exact (rank_mul_le_right b a).trans a.rank_le_card_height
  obtain ⟨γ, ⟨j₁, ρ₁⟩, E₁, w, g1, g2, i1, wt⟩ := red Unit ι (.bare j) 1 ⟨_, pull one_pos (ba.trans (one_smul _ _).symm) aj (inv0 m)⟩
  obtain rfl : ρ₁ = 1 := MonoidHom.ext fun _ => ρ₁.map_one
  replace g1 : zc ℝ γ.1 * j₁ = j * zc ℝ γ.1 := g1.1
  replace g2 : zc ℝ γ⁻¹.1 * j = j₁ * zc ℝ γ⁻¹.1 := g2.1
  have ba' : γ⁻¹.1 * b * (a * γ.1) = 1 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc b, ba, Matrix.one_mul, Units.inv_mul]
  have aj' : zc ℝ (a * γ.1) * j₁ = -SiegelZilberPink.cx τ * zc ℝ (a * γ.1) := by rw [intCastMatrix_mul₃, Matrix.mul_assoc, g1, ← Matrix.mul_assoc, aj, Matrix.mul_assoc]
  obtain ⟨N, hN, -, pr⟩ := (prj ι h R X τ j₁ big hR ⟨_, _, ba', aj', by
    rw [intCastMatrix_mul₃, Matrix.mul_assoc, bj, ← Matrix.mul_assoc, g2, Matrix.mul_assoc]⟩ m).2 core
  have r0 : (0 : ℝ) < SiegelZilberPink.N.red h := Nat.cast_pos.2 (SiegelZilberPink.N.red_pos h)
  obtain ⟨c', cE, c0, s4⟩ := SiegelZilberPink.siegel_quadratic_form_comparable_of_reduced h (1 / SiegelZilberPink.N.red h) (one_div_pos.2 r0) R big (by omega) (by rw [one_div, inv_inv]; exact Nat.cast_le.2 rR)
  have f0 : (0 : ℝ) < 1 / (card ι + 1).factorial := one_div_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _))
  have m0 := lt_min f0 c0
  have s5 := (s4 τ core.1).1
  rw [← neg_transpose_mul_neg_J_eq_quadraticForm m] at s5
  have fE : (card ι + 1).factorial ≤ SiegelEffective.E 2 R :=
    SiegelEffective.up (SiegelEffective.step0 big (SiegelEffective.Le.fact (SiegelEffective.Le.add (SiegelEffective.Le.atom (by omega)) SiegelEffective.Le.num)))
  have sm := sml Unit ι (SiegelZilberPink.SymplecticIndex h) (.bare j₁) (.bare (-SiegelZilberPink.cx τ)) (SiegelEffective.E 2 R) N _ 1 E₁ _ w _ ⊥ (big.E 2) (SiegelEffective.up0 2 (by omega)) m0 (by
      rcases min_choice (1 / ((card ι + 1).factorial : ℝ)) c' with e | e <;> rw [e]
      · rw [one_div, inv_inv]; exact Nat.cast_le.2 fE
      · exact cE) i1 (inv0 m) ((SiegelZilberPink.S3_holds ι ι _ _ _ f0 wt).1 _ m0 (min_le_left _ _))
    ((SiegelZilberPink.S3_holds _ ι _ _ _ c0 s5).1 _ m0 (min_le_right _ _)) pr
  obtain ⟨a₁, u₁, δ, -, a₁', δ0, e₁, bd⟩ := gen ι (SiegelZilberPink.SymplecticIndex h) R _ _ big (by omega) sm
    ⟨a * γ.1, ⟨aj', fun s _ => by simp [Sys.bare]⟩, 1, one_pos, _, ba'.trans (one_smul _ _).symm⟩
  have y0 : pw 1 R (pw 12 (SiegelEffective.E 2 R) N) ≤ pw 16 R X := num.1 1 15 16 R _ X big (by omega) (by omega) (by
    rw [pw, SiegelEffective.E_E]
    exact num.1 14 4 15 R N X big (by omega) (by omega) hN)
  have y1 := le_powerBound 16 R X
  have y2 := (num.2.1 16 R X big).1
  have y3 : pw 16 R X ^ 8 ≤ pw 17 R X := ((num.2.1 0 R _ big).2.2 8 (le_trans (by norm_num) big)).2.1.trans (num.1 1 16 17 R _ X big (by omega) (by omega) le_rfl)
  have y4 : pw 17 R X ^ card ι ≤ pw 24 R X := ((num.2.1 0 R _ big).2.2 _ (by omega)).2.1.trans (num.1 1 17 24 R _ X big (by omega) (by omega) le_rfl)
  have y5 : pw 17 R X ≤ pw 24 R X := num.1 17 0 24 R X X big (by omega) (by omega) (num.2.1 0 R X big).1
  have b1 : ∀ i k, |a₁ i k| ≤ pw 16 R X := fun i k => (bd i k).1.trans (Nat.cast_le.2 y0)
  have b2 : ∀ i k, |a₁' i k| ≤ pw 16 R X := fun i k => (bd k i).2.trans (Nat.cast_le.2 y0)
  generalize pw 16 R X = Y at y1 y2 y3 b1 b2
  have Y1 : 1 ≤ Y := le_trans (by norm_num) (le_trans big y1)
  have cY : card (SiegelZilberPink.SymplecticIndex h) ≤ Y := by omega
  have nY : card ι ≤ Y := by omega
  have p : ∀ k ≤ 8, Y ^ k ≤ pw 17 R X := fun k l => (Nat.pow_le_pow_right Y1 l).trans y3
  have bE := abs_mul_mul_apply_le_pow_five (p := a₁ᵀ) (fun i k => b1 k i) (fun i k => (J_bd i k).trans (Nat.one_le_cast.2 Y1)) b1 cY
  refine ⟨γ, j₁, _, g1, (pull δ0 e₁ u₁.1 (inv0 m)).2.1, span_small (hodge j₁).toSubmodule (Y := Y ^ 5) (fun y my => ?_) ((p 5 (by omega)).trans y5) ?_,
    fun i k => (bE i k).trans (Nat.cast_le.2 ((p 5 (by omega)).trans y5)), (le_abs_self _).trans ((det_le (abv := AbsoluteValue.abs) bE).trans ?_)⟩
  · have H := hpr ι (SiegelZilberPink.SymplecticIndex h) j₁ _ a₁ a₁' δ δ0 e₁ u₁.1
    obtain ⟨x, mx, rfl⟩ := (H y).1 my
    replace mx : x ∈ Submodule.span ℚ _ := core.2 ((hodge_eq (τ := τ)).le mx)
    clear my
    induction mx using Submodule.span_induction with
    | mem x k =>
      obtain ⟨k, z, rfl, bz⟩ := k
      refine Submodule.subset_span ⟨(H _).2 ⟨_, (hodge_eq (τ := τ)).ge k, rfl⟩, a₁' * z * a₁, by rw [intCastMatrix_mul₃, intCastMatrix_mul₃]; rfl,
        abs_mul_mul_apply_le_pow_five b2 (fun i k => le_trans ?_ (Nat.cast_le.2 y2)) b1 cY⟩
      exact_mod_cast bz i k
    | zero => rw [Matrix.mul_zero, Matrix.zero_mul]; exact zero_mem _
    | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul]; exact add_mem hx hy
    | smul q x _ hx => rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ _ hx
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul nY nY)).trans (((show _ = Y ^ 7 by ring).trans_le (p 7 (by omega))).trans y5)
  · rw [nsmul_eq_mul]
    have : (card ι).factorial * (Y ^ 5) ^ card ι ≤ pw 24 R X := by
      refine le_trans ?_ ((Nat.pow_le_pow_left (p 6 (by omega)) _).trans y4)
      rw [pow_succ' Y 5, mul_pow]
      exact Nat.mul_le_mul_right _ ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left nY _))
    exact_mod_cast this
