import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SubstitutionMatrices.WeightPreserving
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SeriesMatrices.OperatorAlgebra

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MumfordTateTateForms.AH
open JetTheory (NameSampleSpace Ren coord iv nm FZ finsetBoxSum sN Loc)
open MumfordTateTateForms.V (UniversalCover₂)
open MumfordTateTateForms.N (mx)
open PeriodBoundJetGap (Fld)
open MvPolynomial Vl Module
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option backward.isDefEq.respectTransparency false
namespace Lg
section
variable {V : Type} [Fintype V] [DecidableEq V] {n : V → ℕ} (e : V → ℕ)
def JetBoxIndexCondition (a : ExponentBox₅ n) : Prop := ∃ v, n v ≤ a v + e v
theorem card_box_edge_le (p : ∀ v, 0 < n v) : (card {a : ExponentBox₅ n // JetBoxIndexCondition e a} : ℝ) ≤ (∑ v, (e v : ℝ) / n v) * card (ExponentBox₅ n) := by
  have : card {a : ExponentBox₅ n // JetBoxIndexCondition e a} ≤ ∑ v, card {a : Unit × ExponentBox₅ n // n v ≤ a.2 v + e v} :=
    (Fintype.card_le_of_injective (α := {a : ExponentBox₅ n // JetBoxIndexCondition e a}) (β := Σ v, {a : Unit × ExponentBox₅ n // n v ≤ a.2 v + e v}) (fun a => ⟨a.2.choose, ((), a.1), a.2.choose_spec⟩)
      fun a a' h => Subtype.ext (congrArg (fun s => s.2.1.2) h)).trans_eq card_sigma
  refine (Nat.cast_le.2 this).trans ?_
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.2 (p v))]
  exact_mod_cast (card_edge v (e v)).trans_eq (by simp)
variable (n) in
def TaylorShiftJetMatrix (p : MvPolynomial V ℤ) : Matrix (ExponentBox₅ n) (ExponentBox₅ n) (MvPolynomial V ℤ) := J _ n (sh p)
theorem mulMatrix_lex_triangular (p : MvPolynomial V ℤ) : MumfordTateTateForms.N.Tri lex lex (TaylorShiftJetMatrix n p) (scalar _ p) := fun c a => ⟨fun l => by_contra fun z => (lex_le (le_of_coeff z).1).not_gt l, by
  simp only [lex_inj, scalar_apply, diagonal_apply]
  split_ifs with h
  · rw [h, TaylorShiftJetMatrix, J_apply, coeff_mul_monomial', if_pos le_rfl, tsub_self, sh_zero, mul_one]
  · rfl⟩
variable {e}
theorem mulMatrix_mul_binomial_sub_mem {p : MvPolynomial V ℤ} {I : Ideal (MvPolynomial V ℤ)} (h : ∀ v, p.degreeOf v ≤ e v ∨ X v ^ e v ∈ I) {m} {c a : ExponentBox₅ m} (hc : ∀ v, c v + e v < n v)
    (ha : ∀ v, a v + e v < n v) : ∑ d, bin ℤ n m c d * C ((p * monomial (mon a) 1).coeff (mon d)) - (TaylorShiftJetMatrix m p * bin ℤ m m) c a ∈ I := by
  have := box_sum (e := n) (I.mkQ.restrictScalars ℤ ∘ₗ (lcoeff _ (mon c)).restrictScalars ℤ ∘ₗ (sh (V := V) (k := ℤ)).toLinearMap) (p * monomial (mon a) 1) fun s z =>
    or_iff_not_imp_left.2 fun u => by
      obtain ⟨v, u⟩ := not_forall.1 u
      have l := le_of_coeff z
      have d := monomial_le_degreeOf v (mem_support_iff.2 l.2)
      have := hc v
      have := ha v
      simp only [Finsupp.tsub_apply, mon_apply] at d
      refine (Submodule.Quotient.mk_eq_zero _).2 (I.mem_of_dvd ?_ ((h v).resolve_left (by omega)))
      change _ ∣ (sh (monomial s 1)).coeff (mon c)
      rw [sh_mon, X_pow_eq_monomial]
      exact monomial_dvd_monomial.2 ⟨.inr (Finsupp.single_le_iff.2 (by simp; omega)), one_dvd _⟩
  rw [mul_apply]
  refine (Submodule.Quotient.eq _).1 ?_
  simp only [TaylorShiftJetMatrix, J_apply, bin, cut_sum (s := mon c) (e := m) _ _ fun v => (c v).2, ← map_mul]
  refine Eq.trans ?_ this
  simp only [← map_zsmul, ← map_sum, LinearMap.comp_apply, LinearMap.restrictScalars_apply, Submodule.mkQ_apply]
  simp [mul_comm]
end
theorem one_kronecker_mapMatrix {R α β γ : Type} [CommRing R] [DecidableEq γ] (f : α → β) : (1 : Matrix γ γ R) ⊗ₖ mx R f = mx R (Prod.map id f) := by
  ext y z; by_cases h : y.1 = z.1 <;> by_cases h' : y.2 = f z.2 <;> simp [mx, Matrix.one_apply, Prod.ext_iff, h, h']
section
variable {R ι α : Type} [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype α] (c : Matrix α α R) (F : ι → ι → Matrix α α R) (y z : ι × α)
theorem blkL : ((1 : Matrix ι ι R) ⊗ₖ c * of fun y z : ι × α => F y.1 z.1 y.2 z.2) y z = (c * F y.1 z.1) y.2 z.2 := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
theorem blkR : ((of fun y z : ι × α => F y.1 z.1 y.2 z.2) * (1 : Matrix ι ι R) ⊗ₖ c) y z = (F y.1 z.1 * c) y.2 z.2 := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
end
theorem rank_edge {k σ : Type} [Field k] [Fintype σ] {t : Matrix σ σ k} (E : σ → Prop) (h : ∀ y z, ¬E y → ¬E z → t y z = 0) : (t.rank : ℝ) ≤ 2 * card {a // E a} := by
  have := rank_le_cod (θ := t) (U := zc k E) (U' := LinearMap.range (mx k (Subtype.val : {a // E a} → σ)).mulVecLin) fun x hx =>
    ⟨fun a => (t *ᵥ x) a, funext fun y => by
      by_cases u : E y
      · exact (Finset.sum_eq_single ⟨y, u⟩ (fun a _ n => by simp [mx, show y ≠ a.1 from fun e => n (Subtype.ext e.symm)]) (by simp)).trans (by simp [mx])
      · exact (Finset.sum_eq_zero fun a _ => by simp [mx, show y ≠ a.1 from fun e => u (e ▸ a.2)]).trans (Finset.sum_eq_zero fun z _ => by
          by_cases u' : E z
          · rw [mem_zeroCoordinates_iff.1 hx z u', mul_zero]
          · exact mul_eq_zero_of_left (h y z u u') _).symm⟩
  have l := (Nat.cast_le (α := ℝ)).2 (LinearMap.finrank_range_le (mx k (Subtype.val : {a // E a} → σ)).mulVecLin)
  rw [finrank_pi] at l
  linarith [codim_zeroCoordinates_le_card (k := k) E]
variable {b : Base} {F k : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (k j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} (S : Sys W b k) {ι μ ν κ : ExponentialSizeIndexSets b}
theorem negligible_two_mul_card_of_tendsto_zero {g : ℕ → ℝ} (h : Tendsto g b.U (𝓝 0)) : ι.Lil fun j => 2 * g j * card (ι.ι j) :=
  Tendsto.congr (fun j => (mul_div_cancel_right₀ _ (ι.pos j).ne').symm) (by simpa using h.const_mul 2)
theorem op_fixed_auxMatrix {c : Mat k μ ν} (q : IsQuasiIsomorphism₂ c) (x : S.X ι) :
    S.op (ι := ι.mul ν) (κ := ι.mul μ) (fun j => (1 : Matrix (ι.ι j) (ι.ι j) (k j)) ⊗ₖ c j) (S.cp 1 x) = S.cp 1 x :=
  (S.copies_operator_compat 1 1 _ c .one q (.of_forall fun _ _ _ _ => rfl) x).trans (by rw [S.op_one])
theorem operator_kronecker_copies {t : Mat k μ ι} (q : IsQuasiIsomorphism₂ t) (ρ : RenamingFamily ν) (x : S.X ι) :
    S.op (ι := ι.mul ν) (κ := μ.mul ν) (fun j => t j ⊗ₖ (1 : Matrix (ν.ι j) (ν.ι j) (k j))) (S.cp ρ x) = S.cp ρ (S.op t x) :=
  S.copies_operator_compat ρ ρ t _ q .one (.of_forall fun _ _ _ h => by rw [not_not.1 (mt one_apply_ne h)]) x
theorem fix_iff (e : ∀ j, μ.ι j × ν.ι j ≃ κ.ι j) {t : Mat k (ι.mul μ) (ι.mul μ)} {t' : Mat k (ι.mul κ) (ι.mul κ)} (q : IsQuasiIsomorphism₂ t)
    (h : ∀ᶠ j in (b.U : Filter ℕ), ∀ i i' y z, t' j (i, e j y) (i', e j z) = if y.2 = z.2 then t j (i, y.1) (i', z.1) else 0) (x : S.X ι) :
    IsQuasiIsomorphism₂ t' ∧ (S.op t' (S.cp 1 x) = S.cp 1 x ↔ S.op t (S.cp 1 x) = S.cp 1 x) := by
  let E := fun j => (Equiv.prodAssoc (ι.ι j) _ _).trans ((Equiv.refl _).prodCongr (e j))
  have p := IsQuasiIsomorphism₂.equiv (k := k) (ι := (ι.mul μ).mul ν) (κ := ι.mul κ) E
  have a : S.op (ι := (ι.mul μ).mul ν) (κ := ι.mul κ) (fun j => mx _ (E j)) (S.cp 1 (S.cp 1 x)) = S.cp 1 x := by
    have p' := IsQuasiIsomorphism₂.equiv (k := k) (ι := μ.mul ν) e
    have := op_fixed_auxMatrix S p' x
    rw [show (1 : RenamingFamily (μ.mul ν)) = fun j q => (1 : RenamingFamily ν) j q.2 * (1 : RenamingFamily μ) j q.1 from funext₂ fun _ _ => (mul_one _).symm, ← S.cp_cp] at this
    refine Eq.trans (congrFun (congrArg _ (funext fun j => ?_)) _) ((S.op_mul _ _ (IsQuasiIsomorphism₂.one.kron p')
      (IsQuasiIsomorphism₂.equiv (ι := (ι.mul μ).mul ν) (κ := ι.mul (μ.mul ν)) fun _ => Equiv.prodAssoc _ _ _) _).trans this)
    rw [one_kronecker_mapMatrix, functionMatrix_mul]; rfl
  have n : IsNearMatrix (ι := (ι.mul μ).mul ν) (κ := ι.mul κ) (fun j => mx _ (E j) * t j ⊗ₖ (1 : Matrix (ν.ι j) (ν.ι j) (k j))) fun j => t' j * mx _ (E j) :=
    .of_eq (h.mono fun j h => by
      refine (permMatrix_mul_eq_submatrix _ _).trans (Eq.trans (Matrix.ext fun y z => ?_) (mul_functionMatrix _ _).symm)
      obtain ⟨y, rfl⟩ := (E j).surjective y
      refine Eq.trans ?_ (h y.1.1 z.1.1 (y.1.2, y.2) (z.1.2, z.2)).symm
      rw [submatrix_apply, Equiv.symm_apply_apply, kroneckerMap_apply, one_apply, mul_boole]; rfl)
  have q' := (IsQuasiIsomorphism₂.of_mul ((p.mul (q.kron .one)).nr n) p.sim).1
  refine ⟨q', ?_⟩
  rw [← a, ← op_comm S p (q.kron .one) q' p n, operator_kronecker_copies S q, (op_bij S p).1.eq_iff, (S.cp_iso _).1.injective.eq_iff]
end Lg
open Lg
theorem jets_to_all_modules : SpecStmt := fun {b F k _ _ W} S V _ _ ι ν e θ x ψ ⟨n, μ, en, t, lim, ht, q, f⟩ h qψ => by
  let B : (∀ j, ι.ι j → ι.ι j → Matrix (ExponentBox₅ (n j)) (ExponentBox₅ (n j)) (MvPolynomial (V j) ℤ)) → Mat k (ι.mul (μ.mul ν)) (ι.mul (μ.mul ν)) :=
    fun Θ j y z => thr (ψ j) ((Θ j y.1 z.1).submatrix (en j) (en j)) y.2 z.2
  obtain ⟨q₁, f₁⟩ := fix_iff S (κ := μ.mul ν) (fun _ => .refl _) (t' := B fun j i i' => (J ℤ _ (θ j i i')).map C) q (ht.mono fun j h i i' y z => by
    simp [B, thr, h, J_apply, ← diagonal_intCast, diagonal_apply]) x
  obtain ⟨q₀, f₀⟩ := fix_iff S (κ := μ.mul ν) (fun _ => .prodComm _ _) (t' := B fun j i i' => scalar _ (θ j i i')) qψ (.of_forall fun j i i' y z => by
    by_cases u : y.2 = z.2 <;> simp [B, thr, atZ, u]) x
  have tri : ∀ j, MumfordTateTateForms.N.Tri (fun y => lex (en j y.2.1)) (fun y => lex (en j y.2.1)) (B (fun j i i' => TaylorShiftJetMatrix _ (θ j i i')) j) (B (fun j i i' => scalar _ (θ j i i')) j) :=
    fun j y z => have := mulMatrix_lex_triangular (θ j y.1 z.1) (en j y.2.1) (en j z.2.1)
      ⟨fun l => by simp [B, thr, this.1 l], by simp only [B, thr, submatrix_apply, this.2]; split_ifs <;> simp⟩
  have q₂ := q₀.tri (.of_forall tri)
  have qc : IsQuasiIsomorphism₂ (ι := μ.mul ν) (κ := μ.mul ν) fun j => thr (ψ j) ((bin ℤ (n j) (n j)).submatrix (en j) (en j)) :=
    .unit (.of_forall fun j => isUnit_blockSubst _ ((isUnit_iff_isUnit_det _).2 (by rw [det_submatrix_equiv_self]; exact bin_unit)))
  have := op_comm S (IsQuasiIsomorphism₂.one.kron qc) q₁ q₂ (IsQuasiIsomorphism₂.one.kron qc) (ExponentialSizeIndexSets.Lil.of_le (g := fun j => 2 * (∑ v, (e j v : ℝ) / n j v) * card ((ι.mul (μ.mul ν)).ι j))
    (negligible_two_mul_card_of_tendsto_zero lim) (h.mono fun j h => ⟨Nat.cast_nonneg _, (rank_edge (fun y => JetBoxIndexCondition (e j) (en j y.2.1)) fun y z hy hz => ?_).trans ?_⟩)) (S.cp 1 x)
  · rw [f₁.2 f, op_fixed_auxMatrix S qc] at this
    have g := S.grading_copies_compat (ι := ι) (ν := μ.mul ν) 0 (fun j y => lex (en j y.2.1)) 1 1 1 1 (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (by simp) (fun _ _ _ => rfl) x
    have o := S.gr_op _ _ 1 1 _ _ (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) q₂ q₀ (.of_forall fun j => ⟨tri j, fun _ _ _ => rfl⟩) (S.cp 1 x)
    rw [← this, g, S.gr_zero] at o
    exact f₀.1 o.symm
  · have := mulMatrix_mul_binomial_sub_mem (I := RingHom.ker (ψ j)) (fun v => (h v).imp (fun a => a y.1 z.1) fun a => (map_pow _ _ _).trans a)
      (fun v => not_le.1 fun a => hy ⟨v, a⟩) fun v => not_le.1 fun a => hz ⟨v, a⟩
    refine sub_eq_zero.2 ((blkL _ (fun i i' => thr (ψ j) (((J ℤ _ (θ j i i')).map C).submatrix (en j) (en j))) y z).trans (Eq.trans ?_ 
      (blkR _ (fun i i' => thr (ψ j) ((TaylorShiftJetMatrix _ (θ j i i')).submatrix (en j) (en j))) y z).symm))
    rw [← blockSubst_mul, ← blockSubst_mul, submatrix_mul_equiv, submatrix_mul_equiv]
    exact Matrix.ext_iff.2 ((RingHom.sub_mem_ker_iff _).1 this) _ _
  · have := card_box_edge_le (e j) fun v => (en j (Classical.arbitrary _) v).pos
    rw [card_congr (β := ι.ι j × {a // JetBoxIndexCondition (e j) a} × ν.ι j) ⟨fun y => (y.1.1, ⟨_, y.2⟩, y.1.2.2), fun y => ⟨(y.1, (en j).symm y.2.1, y.2.2), by simpa using y.2.1.2⟩,
      fun y => Subtype.ext (Prod.ext rfl (Prod.ext ((en j).symm_apply_apply _) rfl)), fun y => Prod.ext rfl (Prod.ext (Subtype.ext ((en j).apply_symm_apply _)) rfl)⟩]
    simp only [card_prod, Nat.cast_mul, card_congr (en j)]
    nlinarith [mul_le_mul_of_nonneg_left this (mul_pos (ι.pos j) (ν.pos j)).le]

end JetModuleSystems.S
