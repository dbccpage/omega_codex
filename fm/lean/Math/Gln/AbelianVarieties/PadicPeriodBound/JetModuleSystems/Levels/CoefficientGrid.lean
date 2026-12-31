import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Levels.SingleMatrix
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PolynomialValues.GenericModuleLaws
import Mathlib.Combinatorics.Nullstellensatz

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open MumfordTateTateForms.N (mx Tri)
open PP ValLat Classical PeriodBoundGradedLattices.Gd
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Vl

section
variable {k I ι κ ν : Type} [Field k] [Fintype I] [DecidableEq I] [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq ν] [DecidableEq ι] [DecidableEq κ] {M : FiniteLengthSystem.{0} k}
def pts (p : ν → I → k) : PolynomialModuleStructure I k ν := (diagonalAlgHom k).comp (Pi.algHom _ _ fun q => aeval (p q))
omit [DecidableEq ι] [DecidableEq κ] [Fintype I] [DecidableEq I] in
theorem val_pts (p : ν → I → k) (θ : Matrix κ ι (MvPolynomial I k)) (x : M.Sub ι) : Val θ x (pts p) = Sub.pi fun q => (x.map (θ.map (aeval (p q))) : M.Sub κ) := by
  rw [← pi_bd]; exact congrArg (Sub.map · _) (by ext; simp [atM, pts, blockDiagonal_apply, diagonal_apply])
theorem cyc_pts [CharZero k] (N : I → ℕ) : ∃ s : Matrix ((κ × ExponentBox₅ N) × Unit) (κ × ExponentBox₅ N) k, s * cyc κ N (pts fun (a : ExponentBox₅ N) i => ((a i : ℕ) : k)) (fun _ (_ : Unit) => 1) = (1 : Matrix ((κ × ExponentBox₅ N) × Unit) _ k) := by
  obtain ⟨g, e⟩ := (cyc κ N (pts fun (a : ExponentBox₅ N) i => ((a i : ℕ) : k)) (fun _ (_ : Unit) => 1)).toLin'.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun z h => funext fun y => by
      have : ∑ e : ExponentBox₅ N, monomial (mon e) (z ((y.1.1, e), ())) = 0 := by
        refine eq_zero_of_eval_zero_at_prod_finset _ (fun i => (Finset.range (N i)).image (↑)) (fun i => ?_) fun c m => ?_
        · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
          exact (degreeOf_sum_le _ _ _).trans_lt ((Finset.sup_lt_iff (y.1.2 i).pos).2 fun e _ => by
            by_cases u : z ((y.1.1, e), ()) = 0
            · simpa [u] using (e i).pos
            · rw [degreeOf_monomial_eq _ _ u]; exact (e i).2)
        · choose a l m using fun i => Finset.mem_image.1 (m i)
          have := congrFun h (y.1.1, fun i => ⟨a i, Finset.mem_range.1 (l i)⟩)
          simpa [toLin'_apply, mulVec, dotProduct, cyc, pts, Fintype.sum_prod_type, m, eval_monomial, aeval_monomial, mul_comm] using this
      simpa [coeff_sum, coeff_monomial, mon_inj] using congrArg (·.coeff (mon y.1.2)) this)
  exact ⟨LinearMap.toMatrix' g, toLin'.injective (by rw [toLin'_mul, toLin'_toMatrix', e, toLin'_one])⟩
theorem rank_line [CharZero k] (θ T : Matrix ι ι k) : ∃ c ≤ card ι, θ.rank ≤ (c • θ + T).rank := by
  obtain ⟨L, L', D, e⟩ := Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal θ
  have p := (TransvectionStruct.det_toMatrix_prod L).symm.subst (motive := IsUnit) isUnit_one
  have p' := (TransvectionStruct.det_toMatrix_prod L').symm.subst (motive := IsUnit) isUnit_one
  generalize (L.map TransvectionStruct.toMatrix).prod = P at e p; generalize (L'.map TransvectionStruct.toMatrix).prod = P' at e p'
  let A : Matrix {i // D i ≠ 0} {i // D i ≠ 0} k := fun a c => -((D a)⁻¹ * (P * T * P') a c)
  obtain ⟨c, l, n⟩ : ∃ c ≤ card ι, A.charpoly.eval (c : k) ≠ 0 := by
    by_contra! h
    refine A.charpoly_monic.ne_zero (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun i : Fin (card ι + 1) => ((i : ℕ) : k))
      (fun _ _ u => Fin.ext (Nat.cast_injective u)) (fun i => h _ (Nat.lt_succ_iff.1 i.2)) ?_)
    rw [charpoly_natDegree_eq_dim, card_fin]; exact Nat.lt_succ_iff.2 (card_subtype_le _)
  refine ⟨c, l, ?_⟩
  rw [← rank_mul_eq_right_of_isUnit_det P θ p, ← rank_mul_eq_left_of_isUnit_det P' _ p', e, rank_diagonal,
    ← rank_of_isUnit (scalar _ (c : k) - A) ((isUnit_iff_isUnit_det _).2 (eval_charpoly A c ▸ n).isUnit),
    show scalar _ (c : k) - A = (diagonal fun a => (D a.1)⁻¹) * ((mx k Subtype.val)ᵀ * ((P * (c • θ + T) * P') * mx k Subtype.val : Matrix ι _ k)) by
      rw [transpose_mul_mul_eq_submatrix, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, e]
      ext a a'
      simp only [Matrix.sub_apply, scalar_apply, diagonal_mul, submatrix_apply, Matrix.add_apply, Matrix.smul_apply, A, diagonal_apply, Subtype.val_inj]
      rw [nsmul_eq_mul]; split_ifs
      · rw [mul_add, mul_left_comm, inv_mul_cancel₀ a.2]; ring
      · ring]
  exact (rank_mul_le_right _ _).trans ((rank_mul_le_right _ _).trans ((rank_mul_le_left _ _).trans ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))))
end
variable {b : Base} {k G : ℕ → Type} [∀ j, Field (k j)] [∀ j, Group (G j)] {ι κ : ExponentialSizeIndexSets b} {S : UltrafilterModuleSystem b k G}
namespace UltrafilterModuleSystem
theorem grid_le {j} [CharZero (k j)] {I ι κ : Type} [Fintype I] [Fintype ι] [Fintype κ] (t : I → Matrix κ ι (k j)) {N : ℕ} (p : 0 < N) (x : (S.M j).Sub ι)
    (y : (S.M j).Sub κ) : ∃ a : I → Fin N, ∀ c : I → k j,
      lg (x.map (∑ i, c i • t i) ⊔ y : (S.M j).Sub κ) ≤ lg (x.map (∑ i, (a i : ℕ) • t i) ⊔ y : (S.M j).Sub κ) + card I / N * card κ := by
  have : NeZero N := ⟨p.ne'⟩
  let f := fun c : I → k j => lg (x.map (∑ i, c i • t i) ⊔ y : (S.M j).Sub κ)
  obtain ⟨a, -, m⟩ := Finset.exists_max_image Finset.univ (fun a : I → Fin N => f fun i => (a i : ℕ)) Finset.univ_nonempty
  refine ⟨a, fun c => ?_⟩
  let θ : Matrix κ (ι ⊕ κ) (MvPolynomial I (k j)) := fromCols (.of fun a' a => ∑ i, C (t i a' a) * .X i) 1
  have v : ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (p : ν → I → k j), lg (Val θ (x.oplus y : (S.M j).Sub _) (pts p)) = ∑ q, f (p q) := fun ν _ _ p => by
    rw [val_cols, val_pts, val_pts, ← Sub.pi_sup, length_pi₂]
    refine Finset.sum_congr rfl fun q _ => congrArg lg (congrArg₂ _ (congrArg (Sub.map · x) ?_) ?_)
    · ext; simp [Matrix.sum_apply, mul_comm]
    · rw [Matrix.map_one _ (map_zero _) (map_one _), Sub.map_one]
  have d : ∀ i s v, (θ i s).degreeOf v ≤ (fun _ => 1 : I → ℕ) v := by
    rintro i (s | s) v
    · exact (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun u _ => (degreeOf_C_mul_le _ _ _).trans (by rw [degreeOf_X]; split_ifs <;> simp))
    · simp only [θ, fromCols_apply_inr, one_apply]; split_ifs <;> simp [degreeOf_one]
  have l : (fun _ => N - 1) + (fun _ => 1) ≤ fun _ : I => N := fun _ => by simp only [Pi.add_apply]; omega
  have A := val_le (ψ := pts fun _ : Unit => c) (x := x.oplus y) (S.a j) d l
  obtain ⟨s, e⟩ := cyc_pts (k := k j) (κ := κ) fun _ : I => N
  have B := sub_length_mono (cyc_le (ψ := pts fun (a : ExponentBox₅ fun _ : I => N) i => ((a i : ℕ) : k j)) (x := x.oplus y) d l fun _ (_ : Unit) => 1)
  rw [length_map_of_leftInverse e, length_copies_eq_card_mul, v] at B
  replace B := (A.trans B).trans (Finset.sum_le_card_nsmul _ _ _ fun a _ => m a (Finset.mem_univ _))
  rw [v] at B
  have q : (0 : ℝ) < N := Nat.cast_pos.2 p
  have r := one_add_mul_le_pow (a := -(1 / N : ℝ)) (by have := div_le_one_of_le₀ (Nat.one_le_cast.2 p) q.le; linarith) (card I)
  rw [show 1 + -(1 / N : ℝ) = (N - 1) / N by field_simp; ring, div_pow, le_div_iff₀ (by positivity)] at r
  simp only [Finset.prod_const, Finset.card_univ, Nat.cast_pow, Nat.cast_pred p, Finset.univ_unique, Finset.sum_singleton, nsmul_eq_mul, card_pi, card_fin] at B
  have z : (1 + card I * -(1 / N : ℝ)) * f c ≤ f fun i => (a i : ℕ) :=
    le_of_mul_le_mul_left (by nlinarith [mul_le_mul_of_nonneg_right r (sub_length_nonneg _ : 0 ≤ f c)]) (pow_pos q (card I))
  have w := mul_le_mul_of_nonneg_left (sub_length_le_card (S.mass j) _ : f c ≤ card κ) (by positivity : (0 : ℝ) ≤ card I / N)
  simp only [f, Nat.cast_smul_eq_nsmul, div_eq_mul_inv] at z w ⊢
  linarith
theorem grid {I : ℕ → Type} [∀ j, Fintype (I j)] (t : ∀ j, I j → Matrix (ι.ι j) (ι.ι j) (k j)) {θ : Mat k ι ι} {N : ℕ → ℕ} {x} (z : ∀ j, CharZero (k j)) (q : S.AsymptoticMatrixCondition θ)
    (l : Tendsto (fun j => (card (I j) : ℝ) / N j) b.U (𝓝 0)) (p : ∀ j, 0 < N j) (h : ∀ c : ∀ j, I j → Fin (N j), ∃ (c₀ : ℕ → ℕ) (s : Mat k ι ι),
      (∀ j, s j = c₀ j • θ j + ∑ i, (c j i : ℕ) • t j i) ∧ S.AsymptoticMatrixCondition s ∧ S.op s x = S.op θ x) : S.Into (RenamingMatrixPairSets.of fun j => Set.range (t j)) x (S.op θ x) := by
  refine (all (fun j => Submodule.span _ (Set.range (t j))) ⊥ q (fun j γ m => by rw [Subgroup.mem_bot.1 m]; exact ⟨.one_left _, fun _ _ => .one_left _⟩)
    (fun γ => by simp only [fun j => Subgroup.mem_bot.1 (γ j).2]; exact op_one' x) fun T => le_of_rep fun r => ?_).span
    (.of_forall fun j s m => Submodule.subset_span ⟨s, Submodule.subset_span m, 1, one_mem _, (mul_one _).symm⟩)
  obtain ⟨s, e⟩ := (S.U ι).surj (x.step r)
  obtain ⟨s', e'⟩ := (S.U ι).surj ((S.op θ x).step r)
  choose a m using fun j => grid_le (t j) (p j) (S.e (s j)) (S.e (s' j))
  obtain ⟨c₀, u, f, g, g'⟩ := h a
  have o := (((g' ▸ MatrixCarriesInto.op g x).add ((MatrixCarriesInto.op q x).smul fun j => -c₀ j)).congr (t' := fun j => ∑ i, (a j i : ℕ) • t j i)
    (.of_forall fun j => by rw [f, neg_smul, Nat.cast_smul_eq_nsmul]; abel)).rep .rfl e.le
  rw [← e'] at o ⊢
  refine ⟨s, e.ge, S.cls_le_iff.2 (((S.cls_le_iff.1 o).add (g := fun j => card (I j) / N j * card (ι.ι j))
    (l.congr fun j => (mul_div_cancel_right₀ _ (ι.pos j).ne').symm)).of_le (.of_forall fun j => ⟨sub_nonneg.2 (sub_length_mono le_sup_right), ?_⟩))⟩
  obtain ⟨c, w⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (T j).2
  rw [S.e_mp, S.e_mp, ← w]; linarith [m j c]
end UltrafilterModuleSystem

end JetModuleSystems
