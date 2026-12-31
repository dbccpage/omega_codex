import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.Defs
open scoped Matrix
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.LocalAtP.CriticalPoints₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk ArtinSoluble.L.Blk.Sen
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {C R S ν ι n n' : Type}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [CommRing S] [Algebra C S]
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
  [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
variable (F : Frame K) {A : weil K → Matrix ν ν (Per p R)} {γ χ : Kˣ →ₜ* Rˣ} {h : ν → ℤ} {δ : ν → Kˣ →ₜ* Rˣ}

theorem mul_val (u) : ((γ * χ) u : R) = γ u * χ u := rfl
theorem inv_app (u) : γ⁻¹ u = (γ u)⁻¹ := rfl
theorem xz_const (k : ℕ) (u : Kˣ) : (xz R (fun _ : Emb p K => (k : ℤ)) u : R) = algebraMap _ R (mono (p := p) 1 u) ^ k := by
  simp [xz_apply, mono, Finset.prod_pow]
theorem xz_nat (k j : Emb p K → ℕ) : xz R (fun σ => ((k + j) σ : ℕ)) = xz R (k ·) * xz R (j ·) := by rw [← xz_add]; simp

theorem avoids_div {m : Emb p K → ℤ} {κ κ'} (a : Avoids γ κ') (e : ∀ u, κ' u = κ u * mono m u) : Avoids (γ / xz R m) κ := by
  refine eq_top_iff.2 (a.ge.trans (Ideal.span_le.2 ?_))
  rintro _ ⟨u, rfl⟩
  refine Ideal.mem_of_dvd _ ⟨xz R m u, ?_⟩ (Ideal.subset_span ⟨u, rfl⟩)
  beta_reduce
  rw [sub_mul, ← mul_val, div_mul_cancel, e, xz_apply, map_mul]

theorem act_mulVec (w : Weil p) (X : Matrix n ν (Per p R)) (x) : w • (X *ᵥ x) = (w • X) *ᵥ (w • x) := by
  ext; simp [Matrix.mulVec, dotProduct, Finset.smul_sum]

variable (A γ) in
def dv (w : weil K) : Module.End R (ν → Per p R) :=
  (γ (recip w) : R) • ((A w).mulVecLin.restrictScalars R ∘ₗ DistribSMul.toLinearMap R _ w.1) - 1
theorem vectorCoboundary_apply (w x) : dv A γ w x = (γ (recip w) : R) • (A w *ᵥ (w.1 • x)) - x := rfl

theorem vectorCoboundary_eq_zero_iff {w x} : dv A γ⁻¹ w x = 0 ↔ A w *ᵥ (w.1 • x) = (γ (recip w) : R) • x := by
  rw [vectorCoboundary_apply, sub_eq_zero]; exact inv_smul_eq_iff (g := γ (recip w))

theorem dv_smul_of_eig {X} (e : Eig χ X) (w x) : dv A γ w (X • x) = X • dv A (γ * χ) w x := by
  have : w.1 • X • x = (χ (recip w) : R) • X • w.1 • x := by ext; simp [e.smul]
  rw [vectorCoboundary_apply, vectorCoboundary_apply, this, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_sub, smul_smul, mul_val, smul_comm]

variable (A h δ) in
structure Tri : Prop where
  cont : Continuous A
  mul : ∀ v w, A (v * w) = A v * v.1 • A w
  inj : h.Injective
  tri : ∀ w i j, h i < h j → A w i j = 0
  diag : ∀ w i, A w i i = algebraMap R _ (δ i (recip w))
  dom : ∀ i j, h j < h i → (∀ σ, Pos (δ i / δ j) σ) ∧ AvoidsH2Collisions (δ i / δ j) ∧ ∀ m, Avoids (δ i / δ j) (mono m)

namespace Tri
variable (T : Tri A h δ)
include T
theorem vectorCoboundary_mul (v w x) : dv A γ (v * w) x = dv A γ v x + dv A γ w x + dv A γ v (dv A γ w x) := by
  simp only [vectorCoboundary_apply, T.mul, map_mul, Units.val_mul, Subgroup.coe_mul, smul_sub, Matrix.mulVec_sub, smul_comm v.1 (_ : R),
    act_mulVec, ← Matrix.mulVec_mulVec, mul_smul, Matrix.mulVec_smul _ (_ : R)]
  abel

theorem lead {i} {z : ν → Per p R} (e : ∀ l, h l < h i → z l = 0) (w) : dv A γ w z i = dd (δ i * γ) w (z i) := by
  rw [vectorCoboundary_apply, characterCoboundary_apply, Pi.sub_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Fintype.sum_eq_single i]
  · rw [T.diag, ← Algebra.smul_def, smul_smul, mul_comm]; rfl
  · intro l ne
    obtain k | k := (T.inj.ne ne).lt_or_gt
    · simp [e l k]
    · simp [T.tri _ _ _ k]

theorem dual : Tri (fun w : weil K => (w.1 • A w⁻¹)ᵀ) (-h) δ⁻¹ where
  cont := continuous_matrix fun i j => continuous_subtype_val.smul ((T.cont.comp continuous_inv).matrix_elem j i)
  mul v w := by ext; simp [T.mul, Matrix.mul_apply, Finset.smul_sum, mul_smul, mul_comm]
  inj := neg_injective.comp T.inj
  tri w i j k := by simp [T.tri _ j i (by simpa using k)]
  diag w i := by simp [T.diag, inv_app, smul_algebraMap]
  dom i j k := by rw [Pi.inv_apply, Pi.inv_apply, inv_div_inv]; exact T.dom j i (by simpa using k)
end Tri

variable [HasQuad K] (hp : p ≠ 2)
include hp

theorem kill {k j : Emb p K → ℕ} (o : AvoidsH2Collisions γ) (a : ∀ m, Avoids γ (mono m)) (pos : ∀ σ, 0 < j σ ∧ wt ⇑(γ / xz R (k ·)) σ = j σ) {c}
    (hc : c ∈ Z1 (ofChar (γ / xz R (k ·)))) : ∃ y, ∀ w, dd (γ / xz R (k ·) / xz R (j ·)) w y = lk R F j * c w () := by
  have s : Shift j (γ / xz R (k ·)) (γ / xz R (k ·) / xz R (j ·)) := shift_iff.2 (div_mul_cancel ..).symm
  obtain ⟨b, hb⟩ := F.exists_basis_exp hp (δ := γ / xz R (k ·)) (fun σ => ⟨_, pos σ⟩)
    (fun m hm => avoids_div (o (m + fun σ => (k σ : ℤ)) fun σ => by have := hm σ; simp; omega) fun u => by
      simp [mono, zpow_add₀, Finset.prod_mul_distrib]; ring)
    fun m => avoids_div (a (m + fun σ => (k σ : ℤ))) fun u => by simp [mono, zpow_add₀, Finset.prod_mul_distrib]
  have : F.shift s = 0 := b.ext fun σ => by rw [hb]; exact shift_exp_zero F hp s (pos σ).2 le_rfl
  exact (shift_eq_zero F hp s hc).1 (by rw [this]; rfl)

theorem eq_zero_of_twistedCoboundary_eq_zero {m : Emb p K → ℤ} (a : ∀ m, Avoids γ (mono m)) {z} (e : ∀ w, dd (γ / xz R m) w z = 0) : z = 0 := by
  have : AvoidsH0Collisions (γ / xz R m) := fun k _ => avoids_div (a (k + m)) fun u => by simp [mono, zpow_add₀, Finset.prod_mul_distrib]
  exact congrFun (this.cob_injective hp (a₁ := fun _ => z) (a₂ := 0) (by ext w; simp [cob_char, e])) ()

namespace Tri
variable (T : Tri A h δ)
include T

theorem sharp (j : ν) (N : ℤ) (le : h j ≤ N) : ∃ (i : ν) (k : Emb p K → ℕ) (x : ν → Per p R), h i ≤ N ∧ (∀ σ, wt ⇑(δ i / δ j) σ = k σ) ∧
    x j = lk R F k ∧ (∀ l, h l < h j → x l = 0) ∧ ∀ w l, h l ≤ N → dv A ((δ j)⁻¹ / xz R (k ·)) w x l = 0 := by
  induction N, le using Int.le_induction with
  | base =>
    have z (l) (k : h l < h j) : (Pi.single j 1 : ν → Per p R) l = 0 := Pi.single_eq_of_ne (ne_of_apply_ne h k.ne) _
    refine ⟨j, 0, Pi.single j 1, le_rfl, fun σ => by rw [div_self', wt_one]; simp, by simp [lk], z, fun w l k => ?_⟩
    rw [T.lead fun a b => z a (b.trans_le k)]
    obtain rfl | ne := eq_or_ne l j
    · simp [characterCoboundary_apply, xz]
    · simp [ne]
  | succ N le ih =>
    obtain ⟨i, k, x, hi, hk, xj, low, eq⟩ := ih
    by_cases! ex : ∀ a, h a ≠ N + 1
    · exact ⟨i, k, x, by omega, hk, xj, low, fun w l _ => eq w l (by have := ex l; omega)⟩
    obtain ⟨a, ha⟩ := ex
    choose q q0 hq using (T.dom a i (by omega)).1
    obtain ⟨-, o, av⟩ := T.dom a j (by omega)
    have E : δ a * ((δ j)⁻¹ / xz R (k ·)) = δ a / δ j / xz R (k ·) := by simp only [div_eq_mul_inv, mul_assoc]
    obtain ⟨y, hy⟩ := kill F hp (k := k) (j := q) o av (fun σ => ⟨q0 σ, by simp only [← hq, wt_div, wt_xz, Int.cast_natCast, ← hk]; ring⟩)
      (c := fun w _ => dv A ((δ j)⁻¹ / xz R (k ·)) w x a) <| mem_oneCocycles_ofChar.2 ⟨(continuous_apply a).comp <|
        ((Units.continuous_val.comp ((map_continuous _).comp recip.continuous)).smul
          (T.cont.matrix_mulVec (continuous_subtype_val.smul continuous_const))).sub continuous_const, fun v w => by
        rw [T.vectorCoboundary_mul, Pi.add_apply, Pi.add_apply, T.lead (z := dv A _ w x) fun l _ => eq w l (by omega), E, characterCoboundary_apply]; abel⟩
    have z (l) (k : h l ≤ N) : (Pi.single a y : ν → Per p R) l = 0 := Pi.single_eq_of_ne (ne_of_apply_ne h (by omega)) _
    refine ⟨a, k + q, lk R F q • x - Pi.single a y, ha.le, fun σ => ?_, ?_, fun l k => ?_, fun w l hl => ?_⟩
    · simp only [Pi.add_apply, Nat.cast_add, ← hq, ← hk, wt_div]; ring
    · simp [z j le, xj, ellMonomial_add, mul_comm]
    · simp [z l (by omega), low l k]
    rw [map_sub, dv_smul_of_eig (eigen_ellMonomial R F q hp), xz_nat, ← div_div, div_mul_cancel, Pi.sub_apply,
      T.lead (z := Pi.single a y) fun b _ => z b (by omega)]
    obtain rfl | ne := eq_or_ne l a
    · rw [← mul_div_assoc, E, Pi.single_eq_same, hy]; exact sub_self _
    · simp [ne, eq w l (by have := T.inj.ne ne; omega)]

variable {κ : ℕ} (bd : ∀ i j (σ : Emb p K) (k : ℕ), wt ⇑(δ i / δ j) σ = k → k ≤ κ)
include bd

theorem col (j : ν) : ∃ x : ν → Per p R, x j = lk R F (fun _ => κ) ∧ (∀ l, h l < h j → x l = 0) ∧
    ∀ w, A w *ᵥ (w.1 • x) = (algebraMap _ R (mono 1 (recip w)) ^ κ * δ j (recip w)) • x := by
  obtain ⟨N, hN⟩ := Finite.exists_le h
  obtain ⟨i, k, x, -, hk, xj, low, eq⟩ := T.sharp F hp j N (hN j)
  obtain ⟨q, hq⟩ := exists_add_of_le (show k ≤ fun _ => κ from fun σ => bd _ _ _ _ (hk σ))
  refine ⟨lk R F q • x, by simp [hq, xj, ellMonomial_add, mul_comm], fun l k => by simp [low l k], fun w => ?_⟩
  have := xz_nat (R := R) k q
  rw [← hq] at this
  rw [← xz_const, ← mul_val, ← vectorCoboundary_eq_zero_iff, dv_smul_of_eig (eigen_ellMonomial R F q hp), this,
    show (xz R (k ·) * xz R (q ·) * δ j)⁻¹ * xz R (q ·) = (δ j)⁻¹ / xz R (k ·) by rw [mul_comm (xz R _), div_eq_mul_inv]; group]
  ext l; simp [eq w l (hN l)]

theorem row (i : ν) : ∃ y : ν → Per p R, y i = lk R F (fun _ => κ) ∧ (∀ l, h i < h l → y l = 0) ∧
    ∀ w, (δ i (recip w) : R) • w.1 • y = algebraMap _ R (mono 1 (recip w)) ^ κ • (y ᵥ* A w) := by
  obtain ⟨y, a, b, c⟩ := T.dual.col F hp (κ := κ) (fun i j => by rw [Pi.inv_apply, Pi.inv_apply, inv_div_inv]; exact bd j i) i
  refine ⟨y, a, fun l k => b l (by simpa), fun w => ?_⟩
  have := c w⁻¹
  rw [Matrix.transpose_smul, ← act_mulVec, inv_inv, Matrix.mulVec_transpose, Subgroup.coe_inv, inv_smul_eq_iff, smul_comm] at this
  rw [this, smul_smul _ _ (w.1 • y), ← xz_const, ← xz_const]
  simp [inv_app]

end Tri
end ArtinAllFields.EF.LocalAtP.CriticalPoints₂
