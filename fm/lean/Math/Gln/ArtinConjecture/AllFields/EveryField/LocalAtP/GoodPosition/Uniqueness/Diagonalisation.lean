import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.Uniqueness.OrdinaryCharacters
open scoped Matrix
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.GoodPositionUniqueness
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk ArtinSoluble.L.Blk.Sen
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {C S ν : Type}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [CommRing S] [Algebra C S]
  [Fintype ν] [DecidableEq ν] (F : Frame K) {V : MatRep K.fixingSubgroup ν C} {h : ν → ℤ} {i j : ν} {k : ℕ}
  {σ : Emb p K} {P Q : Matrix ν ν (Per p C)} {c : K.fixingSubgroup → Matrix ν ν C}

variable (C σ k) in
structure Quo where
  R : Type
  [ring : CommRing R] [action : MulSemiringAction (weil K) R]
  π : Per p C →+* R
  surj : Function.Surjective π
  ker : ∀ x, F.ell C σ ^ k ∣ x ↔ π x = 0
  act : ∀ (w : weil K) x, π (w.1 • x) = w • π x
attribute [instance] Quo.ring Quo.action

variable (C σ k) in
theorem nonempty_quo (hp : p ≠ 2) : Nonempty (Quo C F k σ) := by
  obtain ⟨R, _, π, s, e⟩ : ∃ (R : Type) (_ : CommRing R) (π : Per p C →+* R), Function.Surjective π ∧ ∀ x, F.ell C σ ^ k ∣ x ↔ π x = 0 :=
    ⟨_, _, Ideal.Quotient.mk (.span {F.ell C σ ^ k}), Ideal.Quotient.mk_surjective, fun _ => (Ideal.Quotient.eq_zero_iff_dvd ..).symm⟩
  have this (w : weil K) : ∃ φ : R →+* R, ∀ x, φ (π x) = π (w.1 • x) :=
    ⟨_, π.liftOfSurjective_comp_apply s ⟨π.comp (MulSemiringAction.toRingHom _ _ w.1), fun x z =>
      (e _).1 (dvd_act ((eig_ell C F σ hp).pow k) w ((e x).2 z))⟩⟩
  choose φ hφ using this
  let _ : MulSemiringAction (weil K) R := .compHom (M := R →+* R) R
    ⟨⟨φ, RingHom.ext (s.forall.2 (by simp [hφ]))⟩, fun v w => RingHom.ext (s.forall.2 (by simp [hφ, mul_smul]))⟩
  exact ⟨R, π, s, e, fun w x => (hφ w x).symm⟩

variable (V h σ k P Q) in
structure IsDiag : Prop where
  inv : P * Q = 1
  col : ∀ j i w, F.ell C σ ^ k ∣ ∑ a, V (weilToGalois w) i a • w.1 • P a j - V (weilToGalois w) j j • P i j
  triP : Low h 0 P ∧ ∀ i, P i i = 1
  triQ : Low h 0 Q ∧ ∀ i, Q i i = 1

theorem exists_col (o : IsOrd V h) (hp : p ≠ 2) (σ) (k : ℕ) (j) (d : ℤ) (le : h j ≤ d) : ∃ x : ν → Per p C,
    (∀ i, h i ≤ h j → x i = if i = j then 1 else 0) ∧
    ∀ i, h i ≤ d → ∀ w, F.ell C σ ^ k ∣ ∑ a, V (weilToGalois w) i a • w.1 • x a - V (weilToGalois w) j j • x i := by
  induction d, le using Int.le_induction with
  | base =>
    refine ⟨fun i => if i = j then 1 else 0, fun _ _ => rfl, fun i l w => ?_⟩
    by_cases n : i = j
    · simp [n]
    · simp [n, o.tri _ i j (l.lt_of_ne ((inj o).ne n))]
  | succ d le ih =>
    obtain ⟨x, t, e⟩ := ih
    by_cases! ex : ∀ b, h b ≠ d + 1
    · exact ⟨x, t, fun i _ => e i (by have := ex i; omega)⟩
    obtain ⟨b, hb⟩ := ex
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ContinuousWeilRep K C ν, ∀ w x i, ∑ a, V (weilToGalois w) i a • w.1 • x a = tw ρ w x i := ⟨.comp ⟨V, o.cont⟩ weilToGalois, fun _ _ _ => rfl⟩
    have cV (i j) : Continuous fun w => V (weilToGalois w) i j := (o.cont.comp (map_continuous weilToGalois)).matrix_elem i j
    obtain ⟨z, hz⟩ := triv_pos (n := k) (f := fun w => ∑ a, V (weilToGalois w) b a • w.1 • x a - V (weilToGalois w) j j • x b) F hp
      ((continuous_finsetSum _ fun a _ => (cV b a).smul (continuous_subtype_val.smul continuous_const)).sub ((cV j j).smul continuous_const))
      (pos_ratio (i := b) (j := j) o (by omega) σ) fun v w => by
        have E := hρ v (tw ρ w x - V (weilToGalois w) j j • x) b
        rw [Fintype.sum_eq_add_sum_compl b, ← eq_sub_iff_add_eq'] at E
        refine (Finset.dvd_sum fun a m => ?_).trans (E.trans ?_).dvd
        · obtain l | l := ((inj o).ne (show a ≠ b by simpa using m)).lt_or_gt
          · rw [Algebra.smul_def]; exact (dvd_act ((eig_ell C F σ hp).pow k) v (by simpa [hρ] using e a (by omega) w)).mul_left _
          · simp [o.tri _ _ _ l]
        · simp only [hρ]
          simp only [tw_mul, diagonalCharacter_apply, map_mul weilToGalois, diag_mul o, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply]
          generalize v.1 • (_ - _ : Per p C) = y
          module
    refine ⟨fun i => x i - if i = b then z else 0, fun i l => by simpa [show i ≠ b by rintro rfl; omega] using t i l, fun i l w => ?_⟩
    simp only [smul_sub, smul_ite, smul_zero, Finset.sum_sub_distrib, Fintype.sum_ite_eq']
    rw [sub_sub_sub_comm]
    obtain rfl | n := eq_or_ne i b
    · simpa [diagonalCharacter_apply] using hz w
    · have := (inj o).ne n
      simpa [n, o.tri _ i b (by omega)] using e i (by omega) w

theorem exists_diag (o : IsOrd V h) (hp : p ≠ 2) (k σ) : ∃ P Q, IsDiag F V h k σ P Q := by
  obtain ⟨d, le⟩ := Finite.exists_le h
  choose x t e using fun j => exists_col F o hp σ k j d (le j)
  have a : Low h 0 (.of fun i j => x j i) := fun i j l => (t j i (by omega)).trans (if_neg (by rintro rfl; omega))
  have b (i) := (t i i le_rfl).trans (if_pos rfl)
  obtain ⟨Q, m, q⟩ := a.exists_inv (inj o) b
  exact ⟨_, Q, m, fun j i => e j i (le i), ⟨a, b⟩, q⟩

variable (P Q c) in
def tc (w : weil K) : Matrix ν ν (Per p C) := Q * (c (weilToGalois w)).map (algebraMap C _) * w.1 • P

namespace Quo
variable {F} (q : Quo C F k σ)

def ι : C →+* q.R := q.π.comp (algebraMap C _)
theorem π_cst (a : C) : q.π (algebraMap C _ a) = q.ι a := rfl
theorem π_smul (a : C) (x) : q.π (a • x) = q.ι a * q.π x := by rw [Algebra.smul_def, map_mul, π_cst]

theorem triv {α β : Kˣ →ₜ* Cˣ} {f} : Triv (F.ell C σ ^ k) α β f ↔ Cob (fun w => q.ι (α (recip w))) (fun w => q.ι (β (recip w))) fun w => q.π (f w) := by
  simp only [Triv, Cob, q.surj.exists, q.ker, map_sub, sub_eq_zero, π_smul, q.act]

theorem proj_transformedCocycle (w a b) : q.π (tc P Q c w a b) = (Q.map q.π * (c (weilToGalois w)).map q.ι * w • P.map q.π) a b := by
  simp only [tc, Matrix.mul_apply, map_sum, map_mul, Matrix.map_apply, Matrix.smul_apply, q.act, π_cst]

theorem diag (D : IsDiag F V h k σ P Q) : Diag (fun w => (V (weilToGalois w)).map q.ι) (fun w i => q.ι (V (weilToGalois w) i i)) (P.map q.π) (Q.map q.π) :=
  ⟨by rw [← Matrix.map_mul, D.inv]; simp, fun w => Matrix.ext fun i j => by
    rw [Matrix.mul_diagonal, mul_comm, Matrix.mul_apply]
    simpa only [q.ker, map_sub, sub_eq_zero, map_sum, π_smul, q.act, Matrix.map_apply, Matrix.smul_apply] using D.col j i w⟩

theorem unit {x} (c : IsCoprime (F.ell C σ) x) : IsUnit (q.π x) := by
  rw [← isCoprime_zero_left, ← (q.ker _).1 dvd_rfl]; exact c.pow_left.map _

open Classical in
theorem lk_dvd_ell_pow (hp : p ≠ 2) (n : ℕ) : q.π (lk C F fun _ => n) ∣ q.π (F.ell C σ) ^ n := by
  rw [lk, Fintype.prod_eq_mul_prod_compl σ, map_mul, map_pow, IsUnit.mul_right_dvd]
  exact q.unit (.prod_right fun τ m => (F.isCoprime_ell hp τ (by simpa using m)).symm.pow_right)
end Quo

namespace IsDiag
variable {F} (D : IsDiag F V h k σ P Q)
include D

theorem mono {n} (le : n ≤ k) : IsDiag F V h n σ P Q := { D with col := fun j i w => (pow_dvd_pow _ le).trans (D.col j i w) }

variable (o : IsOrd V h)
include o

theorem tc_eq_algebraMap_of_low {d w} (l : Low h d (c (weilToGalois w))) (le : h i ≤ h j + d) : tc P Q c w i j = algebraMap C _ (c (weilToGalois w) i j) := by
  have a : Low h d ((c (weilToGalois w)).map (algebraMap C (Per p C))) := fun i j t => by simp [l i j t]
  rw [tc, Low.right (inj o) (fun i j t => by simp [D.triP.1 i j t]) (fun i j t => by rw [D.triQ.1.left (inj o) a t.le, a i j t, mul_zero]) le,
    D.triQ.1.left (inj o) a le]
  simp [D.triP.2, D.triQ.2]

variable (hp : p ≠ 2)
include hp

theorem cob_iff : (∃ Z : Matrix ν ν (Per p C), ∀ w i j,
    F.ell C σ ^ k ∣ algebraMap C _ (c (weilToGalois w) i j) - ∑ a, (V (weilToGalois w) i a • w.1 • Z a j - V (weilToGalois w) a j • Z i a)) ↔
      ∀ a b, Triv (F.ell C σ ^ k) (ch o a) (ch o b) (tc P Q c · a b) := by
  obtain ⟨q⟩ := nonempty_quo C F k σ hp
  have s : Function.Surjective fun Z : Matrix ν ν _ => Z.map q.π := q.surj.comp_left.comp_left
  simp only [q.triv, diagonalCharacter_apply, q.proj_transformedCocycle]
  rw [← (q.diag D).cob_iff, s.exists]
  simp only [← Matrix.ext_iff, q.ker, Finset.sum_sub_distrib, map_sub, sub_eq_zero, map_sum, q.π_smul, q.π_cst, q.act, Matrix.map_apply,
    Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, mul_comm (q.π _)]

theorem pos (ct : Continuous c) (mul : ∀ g g', c (g * g') = V g * c g' + c g * V g') (l : h j < h i) :
    Triv (F.ell C σ ^ k) (ch o i) (ch o j) (tc P Q c · i j) := by
  obtain ⟨q⟩ := nonempty_quo C F k σ hp
  have fix (w : weil K) (a) : w • q.ι a = q.ι a := by rw [← q.π_cst, ← q.act, smul_algebraMap]
  refine triv_pos F hp (((continuous_const.matrix_mul ((ct.comp (map_continuous weilToGalois)).matrix_map (continuous_algebraMap C _))).matrix_mul
    (continuous_subtype_val.smul continuous_const)).matrix_elem i j) (pos_ratio o l σ) fun v w => ?_
  simpa only [q.ker, map_sub, sub_eq_zero, map_add, q.π_smul, q.act, q.proj_transformedCocycle, diagonalCharacter_apply, fix] using
    (q.diag D).transformed_cocycle_entry_mul (c := fun w => (c (weilToGalois w)).map q.ι) (v := v) (w := w) (by ext; simp [mul, Matrix.mul_apply, fix]) i j

theorem coprime (k0 : 0 < k) {x : ν → Per p C}
    (e : ∀ w a, ∑ b, V (weilToGalois w) a b • w.1 • x b = (V (weilToGalois w) j j * nrm C w ^ (h i - h j)) • x a) (v : ∃ a, val F σ (x a) ≠ 0) :
    IsCoprime (F.ell C σ) ((Q *ᵥ x) i) := by
  obtain ⟨q⟩ := nonempty_quo C F k σ hp
  obtain ⟨a, v⟩ : ∃ a, val F σ ((Q *ᵥ x) a) ≠ 0 := by
    contrapose! v
    intro a
    rw [← Matrix.one_mulVec x, ← D.inv, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]; simp [v]
  obtain ⟨z, y, t, E⟩ := coprime_of_val (δ := ch o a / (ch o j * xz C fun _ => h i - h j)) F hp (fun w => (dvd_pow_self _ k0.ne').trans (by
    rw [← dvd_smul ((ch o j * xz C fun _ => h i - h j : Kˣ →ₜ* Cˣ) (recip w)), smul_twistedCoboundary_div, BlockBundleRank.mul_val, diagonalCharacter_apply, diagonalCharacter_apply, xz_nrm, q.ker, map_sub, sub_eq_zero]
    have r (b) := congr($((q.diag D).row w) a b)
    simp only [Matrix.diagonal_mul] at r
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply] at r
    simp only [Matrix.mulVec, dotProduct, Finset.smul_sum, ← mul_smul_comm (_ * _ : C), ← e]
    simp only [map_sum, map_mul, q.π_smul, smul_mul', q.act, Finset.mul_sum, ← mul_assoc, r, Finset.sum_mul]
    exact Finset.sum_comm)) v.isUnit
  have := char0 p C
  rw [wt_div, wt_mul, weight_diagonalCharacter, weight_diagonalCharacter, wt_xz] at z
  obtain rfl : a = i := inj o (by simpa [sub_eq_zero] using z)
  exact ⟨-t, y, by linear_combination E⟩

end IsDiag
end ArtinAllFields.EF.LocalAtP.GoodPositionUniqueness
