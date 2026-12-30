import Gln.AbelianVarieties.PadicPeriodBound.GradedLattices.RowScalingBound
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.AffineAction.AffineMaps
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.AffineAction.SizeBounds
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.MonomialMatrices.Laws
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.InducedFiniteLevel


open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundGradedLattices
open AbcFoundations HCone HeightLimitLattices
universe u v
open MumfordTateTateForms MumfordTateTateForms.Q
namespace Da
section
variable {G σ Q S S' : Type} [Group G] [CommRing S] [CommRing S']
open Classical in
theorem translationKronecker_kronecker_apply (k : G) (t : Matrix σ σ S) (c : Matrix Q Q S) (x y) :
    kr S k (t ⊗ₖ c) x y = if x.1 * k⁻¹ = y.1 then t x.2.1 y.2.1 * c x.2.2 y.2.2 else 0 := by
  simp [kr, rightTranslationMatrix₂]
theorem translationKronecker_kronecker_map (f : S →+* S') (k : G) (t : Matrix σ σ S) (c : Matrix Q Q S) :
    (kr S k (t ⊗ₖ c)).map f = kr S' k (t.map f ⊗ₖ c.map f) := by
  ext x y; simp only [map_apply, translationKronecker_kronecker_apply]; split_ifs <;> simp
theorem translationKronecker_kronecker_sum {I : Type} (s : Finset I) (k : G) (t : Matrix σ σ S) (c : I → Matrix Q Q S) :
    kr S k (t ⊗ₖ ∑ i ∈ s, c i) = ∑ i ∈ s, kr S k (t ⊗ₖ c i) := by
  ext x y; simp only [Matrix.sum_apply, translationKronecker_kronecker_apply]; split_ifs <;> simp [Finset.mul_sum]
theorem translationKronecker_kronecker_smul (z : S) (k : G) (t : Matrix σ σ S) (c : Matrix Q Q S) : kr S k (t ⊗ₖ (z • c)) = z • kr S k (t ⊗ₖ c) := by
  ext x y; simp only [Matrix.smul_apply, translationKronecker_kronecker_apply]; split_ifs <;> simp [mul_left_comm]
def ep (G σ : Type) (π : Equiv.Perm Q) : Equiv.Perm (G × σ × Q) := (Equiv.refl G).prodCongr ((Equiv.refl σ).prodCongr π)
theorem translationKronecker_kronecker_submatrix (π : Equiv.Perm Q) (k : G) (t : Matrix σ σ S) (c : Matrix Q Q S) :
    (kr S k (t ⊗ₖ c)).submatrix (ep G σ π) (ep G σ π) = kr S k (t ⊗ₖ c.submatrix π π) := rfl
variable [Fintype G] [Fintype σ] [Fintype Q]
theorem k3_mul (k k' : G) (t t' : Matrix σ σ S) (c c' : Matrix Q Q S) :
    kr S k (t ⊗ₖ c) * kr S k' (t' ⊗ₖ c') = kr S (k' * k) ((t * t') ⊗ₖ (c * c')) := by
  rw [Ca.permKronecker_mul, Matrix.mul_kronecker_mul]
variable [DecidableEq σ] [DecidableEq Q]
omit [Fintype G] [Fintype σ] [Fintype Q] in
theorem translationKronecker_kronecker_one [DecidableEq (G × σ × Q)] : kr S (1 : G) ((1 : Matrix σ σ S) ⊗ₖ (1 : Matrix Q Q S)) = 1 := by
  rw [one_kronecker_one, Ca.permKronecker_one]
def bk (S σ : Type) [CommRing S] [DecidableEq σ] (k : Q → G) : Matrix (G × σ × Q) (G × σ × Q) S :=
  ∑ q, kr S (k q) ((1 : Matrix σ σ S) ⊗ₖ single q q 1)
omit [Fintype G] [Fintype σ] in
theorem block_regular_matrix_apply (d : Q → G) (x y) : bk S σ d x y = kr S (d x.2.2) ((1 : Matrix σ σ S) ⊗ₖ (1 : Matrix Q Q S)) x y := by
  rw [bk, Matrix.sum_apply, Finset.sum_eq_single x.2.2]
  · rw [translationKronecker_kronecker_apply, translationKronecker_kronecker_apply]; simp [single, one_apply]
  · intro q _ h; simp [translationKronecker_kronecker_apply, single, h]
  · simp
omit [Fintype G] [Fintype σ] in
theorem fibrewiseTranslation_apply (d : Q → G) (x y) : bk S σ d x y = kr S (d y.2.2) ((1 : Matrix σ σ S) ⊗ₖ (1 : Matrix Q Q S)) x y := by
  rw [block_regular_matrix_apply]
  by_cases h : x.2.2 = y.2.2
  · rw [h]
  · rw [translationKronecker_kronecker_apply, translationKronecker_kronecker_apply]; simp [one_apply_ne h]
omit [Fintype G] [Fintype σ] in
theorem block_regular_matrix_map (f : S →+* S') (d : Q → G) : (bk S σ d).map f = bk S' σ d := by
  ext x y
  rw [map_apply, block_regular_matrix_apply, block_regular_matrix_apply, ← map_apply (f := f), translationKronecker_kronecker_map, Matrix.map_one _ f.map_zero f.map_one,
    Matrix.map_one _ f.map_zero f.map_one]
omit [Fintype G] [Fintype σ] in
theorem block_regular_matrix_submatrix_perm (π : Equiv.Perm Q) (d : Q → G) : (bk S σ d).submatrix (ep G σ π) (ep G σ π) = bk S σ (d ∘ π) := by
  ext x y
  rw [submatrix_apply, block_regular_matrix_apply, block_regular_matrix_apply]
  exact congrFun (congrFun ((translationKronecker_kronecker_submatrix π _ 1 1).trans (by rw [submatrix_one_equiv]; rfl)) x) y
theorem slide {d d' : Q → G} {k k' : G} (t : Matrix σ σ S) {c : Matrix Q Q S} (h : ∀ q q', c q q' ≠ 0 → k * d q = d' q' * k') :
    bk S σ d * kr S k (t ⊗ₖ c) = kr S k' (t ⊗ₖ c) * bk S σ d' := by
  ext x y
  have a := congrFun (congrFun (k3_mul (d x.2.2) k 1 t 1 c) x) y
  have b := congrFun (congrFun (k3_mul k' (d' y.2.2) t 1 c 1) x) y
  rw [Matrix.mul_apply] at a b ⊢
  rw [Matrix.mul_apply]
  simp only [block_regular_matrix_apply d, fibrewiseTranslation_apply d', a, b, one_mul, mul_one]
  by_cases e : c x.2.2 y.2.2 = 0
  · simp [translationKronecker_kronecker_apply, e]
  · rw [h _ _ e]
theorem slide_one {d d' : Q → G} {k k' : G} (t : Matrix σ σ S) (h : ∀ q, k * d q = d' q * k') :
    bk S σ d * kr S k (t ⊗ₖ 1) = kr S k' (t ⊗ₖ 1) * bk S σ d' :=
  slide t fun q q' e => by
    by_cases o : q = q'
    exacts [o ▸ h q, absurd (one_apply_ne o) e]
theorem block_regular_matrix_mul (d d' : Q → G) : bk S σ d * bk S σ d' = bk S σ (d' * d) := by
  ext x y
  have a := congrFun (congrFun (k3_mul (d x.2.2) (d' y.2.2) (1 : Matrix σ σ S) 1 (1 : Matrix Q Q S) 1) x) y
  rw [Matrix.mul_apply] at a ⊢
  simp only [block_regular_matrix_apply d, fibrewiseTranslation_apply d', a, one_mul, block_regular_matrix_apply (d' * d)]
  by_cases h : x.2.2 = y.2.2
  · rw [h]; rfl
  · rw [translationKronecker_kronecker_apply, translationKronecker_kronecker_apply]; simp [one_apply_ne h]
omit [Fintype G] [Fintype σ] in
theorem fibrewiseTranslation_const (k : G) : bk S σ (fun _ : Q => k) = kr S k (1 ⊗ₖ 1) := Matrix.ext fun _ _ => block_regular_matrix_apply _ _ _
theorem block_regular_matrix_mul_inv [DecidableEq (G × σ × Q)] (d : Q → G) : bk S σ d * bk S σ d⁻¹ = 1 ∧ bk S σ d⁻¹ * bk S σ d = 1 := by
  rw [block_regular_matrix_mul, block_regular_matrix_mul, inv_mul_cancel, mul_inv_cancel, and_self]
  exact (fibrewiseTranslation_const 1).trans translationKronecker_kronecker_one
end

section
variable {F S : Type} [Fintype F] [CommRing S] (m : ℕ)
theorem toeplitz_mul₃ (A B : Matrix F F (PowerSeries S)) : toeplitzJetMatrix m (A * B) = toeplitzJetMatrix m A * toeplitzJetMatrix m B := by
  ext ⟨a, i⟩ ⟨b, k⟩
  simp only [toeplitzJetMatrix, Matrix.mul_apply, Fintype.sum_prod_type, map_sum, PowerSeries.coeff_mul]
  split_ifs with h
  · refine Finset.sum_congr rfl fun c _ => ?_
    simp only [ite_mul, mul_ite, zero_mul, mul_zero, ← ite_and]
    rw [← Finset.sum_filter]
    have h' : (k : ℕ) ≤ i := h
    symm
    refine Finset.sum_bij (fun l _ => ((i : ℕ) - l, (l : ℕ) - k)) (fun l hl => ?_) (fun l hl l' hl' e => ?_) (fun p hp => ?_) fun _ _ => rfl
    · simp only [Finset.mem_filter, Fin.le_def] at hl
      exact Finset.HasAntidiagonal.mem_antidiagonal.2 (by dsimp only; omega)
    · simp only [Finset.mem_filter, Fin.le_def, Prod.mk.injEq] at hl hl' e; exact Fin.ext (by omega)
    · replace hp := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      refine ⟨⟨k + p.2, by omega⟩, by simp only [Finset.mem_filter, Fin.le_def, Finset.mem_univ, true_and]; omega, Prod.ext ?_ ?_⟩ <;>
        dsimp only <;> omega
  · refine (Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun l _ => ?_).symm
    split_ifs with a b
    exacts [absurd (b.trans a) h, mul_zero _, zero_mul _, zero_mul _]
omit [Fintype F] in
theorem toeplitz_map_C (A : Matrix F F S) : toeplitzJetMatrix m (A.map PowerSeries.C) = A ⊗ₖ 1 := by
  ext ⟨a, i⟩ ⟨b, k⟩
  simp only [toeplitzJetMatrix, map_apply, PowerSeries.coeff_C, kroneckerMap_apply, one_apply, Fin.le_def, Fin.ext_iff]
  split_ifs <;> first | omega | simp
theorem eventually_complexBoundedOn_toeplitz {C : ℝ} (hC : 0 ≤ C) (A : Matrix F F (PowerSeries ℂ)) (h : ∀ a b, Cv C (A a b)) :
    ∀ᶠ m : ℕ in atTop, CBdOn ((C + 3) * m) (toeplitzJetMatrix m A) 0 := by
  choose c hc using fun p : F × F => h p.1 p.2 (C + 1) (by linarith)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (∑ p, |c p|), eventually_ge_atTop (card F)] with m h₁ h₂
  have e := Real.add_one_le_exp (m : ℝ)
  have h₃ : (card F : ℝ) ≤ m := by exact_mod_cast h₂
  have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
  rw [show (C + 3) * m = (m + m) + (m + m * C) by ring]
  refine Gr.complexBoundedOn_of_entries_le ?_ fun x y => ?_
  · rw [card_prod, card_fin, Real.exp_add, Nat.cast_mul]
    exact mul_le_mul (by linarith) (by linarith) m0 (by positivity)
  · rw [toeplitzJetMatrix]
    split_ifs
    · refine (hc (x.1, y.1) _).trans ?_
      rw [Real.exp_add, Real.exp_nat_mul]
      refine mul_le_mul ?_ ((pow_le_pow_right₀ (by linarith) (by omega)).trans
        (pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp C) m)) (by positivity) (by positivity)
      have := Finset.single_le_sum (f := fun p => |c p|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (x.1, y.1))
      linarith [le_abs_self (c (x.1, y.1))]
    · simpa using (Real.exp_pos _).le
theorem complexBoundedOn_submatrix {F' : Type} [Fintype F'] (e : F' ≃ F) {h} {t b : Matrix F F ℂ} (H : CBdOn h t b) :
    CBdOn h (t.submatrix e e) (b.submatrix e e) := fun v hv => by
  rw [submatrix_mulVec_equiv] at hv ⊢
  have := H (v ∘ e.symm) (funext fun x => by simpa using congrFun hv (e.symm x))
  rw [← e.sum_comp, ← e.sum_comp fun g => ‖(v ∘ e.symm) g‖ ^ 2] at this
  simpa using this
end

section
variable {G σ Q : Type} [Group G] (m : ℕ)
def ea (G σ Q : Type) (m : ℕ) : G × σ × Q × Fin m ≃ (G × σ × Q) × Fin m :=
  ⟨fun x => ((x.1, x.2.1, x.2.2.1), x.2.2.2), fun x => (x.1.1, x.1.2.1, x.1.2.2, x.2), fun _ => rfl, fun _ => rfl⟩
def Ψ (A : Matrix (G × σ × Q) (G × σ × Q) (PowerSeries ℂ)) : Matrix (G × σ × Q × Fin m) (G × σ × Q × Fin m) ℂ :=
  (toeplitzJetMatrix m A).submatrix (ea G σ Q m) (ea G σ Q m)
theorem Ψ_k3 (k : G) (t : Matrix σ σ ℂ) (c : Matrix Q Q (PowerSeries ℂ)) :
    Ψ m (kr _ k (t.map PowerSeries.C ⊗ₖ c)) = kr ℂ k (t ⊗ₖ toeplitzJetMatrix m c) := by
  ext x y
  simp only [Ψ, submatrix_apply, toeplitzJetMatrix, translationKronecker_kronecker_apply, ea, Equiv.coe_fn_mk, map_apply]
  split_ifs <;> simp
theorem translationKronecker_kronecker_assoc (k : G) (t : Matrix σ σ ℂ) (c : Matrix Q Q ℂ) (s : Matrix (Fin m) (Fin m) ℂ) :
    (kr ℂ k (t ⊗ₖ c) ⊗ₖ s).submatrix (ea G σ Q m) (ea G σ Q m) = kr ℂ k (t ⊗ₖ (c ⊗ₖ s)) := by
  ext x y
  simp only [submatrix_apply, kroneckerMap_apply, translationKronecker_kronecker_apply, ea, Equiv.coe_fn_mk]
  split_ifs <;> simp [mul_assoc]
omit [Group G] in
theorem Ψ_sum {I : Type} (s : Finset I) (A : I → Matrix (G × σ × Q) (G × σ × Q) (PowerSeries ℂ)) :
    Ψ m (∑ i ∈ s, A i) = ∑ i ∈ s, Ψ m (A i) := by
  ext x y
  simp only [Ψ, submatrix_apply, toeplitzJetMatrix, Matrix.sum_apply]
  split_ifs <;> simp
omit [Group G] in
theorem Ψ_tri (A : Matrix (G × σ × Q) (G × σ × Q) (PowerSeries ℂ)) : Tri (fun a => (a.2.2.2 : ℕ)) (Ψ m A)
    ((A.map PowerSeries.constantCoeff ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)).submatrix (ea G σ Q m) (ea G σ Q m)) := fun x y => by
  simp only [Ψ, submatrix_apply, toeplitzJetMatrix, kroneckerMap_apply, ea, Equiv.coe_fn_mk, map_apply, one_apply, Fin.le_def, Fin.ext_iff]
  refine ⟨fun h => if_neg h.not_ge, ?_⟩
  by_cases h : (x.2.2.2 : ℕ) = y.2.2.2 <;> simp [h]
variable [Fintype G] [Fintype σ] [Fintype Q] [DecidableEq σ] [DecidableEq Q]
omit [Group G] [DecidableEq σ] [DecidableEq Q] in
theorem Ψ_mul (A B : Matrix (G × σ × Q) (G × σ × Q) (PowerSeries ℂ)) : Ψ m (A * B) = Ψ m A * Ψ m B := by
  rw [Ψ, toeplitz_mul₃, Ψ, Ψ, submatrix_mul_equiv]
omit [Fintype G] [Fintype σ] [Fintype Q] [DecidableEq σ] in
theorem Ψ_k1 (k : G) (t : Matrix σ σ ℂ) : Ψ m (kr _ k (t.map PowerSeries.C ⊗ₖ (1 : Matrix Q Q _))) = kr ℂ k (t ⊗ₖ 1) := by
  rw [Ψ_k3, ← Matrix.map_one (PowerSeries.C (R := ℂ)) (map_zero _) (map_one _), toeplitz_map_C, one_kronecker_one]
omit [Fintype G] [Fintype σ] in
theorem psi_block_eq_block (d : Q → G) : Ψ m (bk _ σ d) = blk fun q : Q × Fin m => d q.1 := by
  ext x y
  refine Eq.trans ?_ (block_regular_matrix_apply _ x y).symm
  rw [← Ψ_k1, Matrix.map_one _ (map_zero _) (map_one _)]
  simp only [Ψ, submatrix_apply, toeplitzJetMatrix, block_regular_matrix_apply]
  rfl
variable [DecidableEq (G × σ × Q)] [DecidableEq (G × σ × Q × Fin m)]
def ΨH : Matrix (G × σ × Q) (G × σ × Q) (PowerSeries ℂ) →* Matrix (G × σ × Q × Fin m) (G × σ × Q × Fin m) ℂ where
  toFun := Ψ m
  map_one' := by
    have := Ψ_k1 (Q := Q) m (1 : G) (1 : Matrix σ σ ℂ)
    rwa [Matrix.map_one _ (map_zero _) (map_one _), translationKronecker_kronecker_one, translationKronecker_kronecker_one] at this
  map_mul' := Ψ_mul m
end
theorem Ψ_two {G σ Q : Type} [Group G] [Fintype G] [Fintype σ] [Fintype Q] [DecidableEq σ] [DecidableEq Q] [DecidableEq G] {C : ℝ}
    (hC : 0 ≤ C) {O : Type} [CommRing O] (f : O →+* PowerSeries ℂ) (hf : ∀ x, Cv C (f x)) {A : Matrix (G × σ × Q) (G × σ × Q) O}
    (h : IsUnit A) : ∀ᶠ m : ℕ in atTop, Two ((C + 3) * m) (Ψ m (A.map f)) := by
  obtain ⟨B, hB⟩ := h.exists_left_inv
  filter_upwards [eventually_complexBoundedOn_toeplitz hC (A.map f) fun _ _ => hf _, eventually_complexBoundedOn_toeplitz hC (B.map f) fun _ _ => hf _] with m a b
  refine ⟨complexBoundedOn_submatrix _ a, Ψ m (B.map f), ?_, complexBoundedOn_submatrix _ b⟩
  rw [← Ψ_mul, ← Matrix.map_mul, hB, Matrix.map_one _ f.map_zero f.map_one]
  exact (ΨH m).map_one

theorem exists_lagrange_expansion_shear {R C : Type} (C' : Type) [Fintype R] [DecidableEq R] [Fintype C] [Fintype C'] (T : ℕ) {r r' : R} (e : r ≠ r')
    (c : PowerSeries ℂ) : ∃ l : ℕ → PowerSeries ℂ, (Aff.lin (1 + single r r' c) : Aff R C _).tau C' T =
      ∑ a ∈ Finset.range (T + 1), l a • (intCastMatrix₂ ℂ ((Aff.sh (C := C) e (a : ℤ)).1.tau C' T)).map PowerSeries.C := by
  have hT := tauStatement_holds.1 R C C' T
  obtain ⟨X, -, -, -, -, hX⟩ := hT.jet 1 (fun _ => single r r' 1) (fun _ _ => single_mul_single_of_ne _ _ _ _ e.symm _)
    fun _ x y => by rw [single, of_apply]; split_ifs <;> simp
  let P := (Aff.lin (1 + single r r' Polynomial.X) : Aff R C (Polynomial ℂ)).tau C' T
  have mp : ∀ {S : Type} [CommRing S] (f : Polynomial ℂ →+* S),
      (Aff.lin (1 + single r r' (f .X)) : Aff R C S).tau C' T = P.map f := fun f => by
    rw [← hT.map, lin_map, Matrix.map_add _ f.map_add, Matrix.map_one _ f.map_zero f.map_one, Matrix.map_single]
  have dg : ∀ x y, (P x y).degree < (T + 1 : ℕ) := fun x y => by
    have : P x y = ∑ d : Mon (Fin 1) T, Polynomial.monomial (d.1 0) (intCastMatrix₂ ℂ (X d.1) x y / (d.1 0).factorial) :=
      Polynomial.funext fun α => by
        have a := congrFun (congrFun (mp (Polynomial.evalRingHom α)) x) y
        have b := congrFun (congrFun (hX fun _ => α) x) y
        have c : (∑ _i : Fin 1, α • intCastMatrix₂ ℂ (single r r' (1 : ℤ))) = single r r' α := by
          ext i k; simp [intCastMatrix₂, single]
        rw [c] at b
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X, map_apply] at a
        rw [← a, b, Polynomial.eval_finset_sum, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun d _ => ?_
        simp only [Finset.univ_unique, Finset.prod_singleton, Matrix.smul_apply, smul_eq_mul, Polynomial.eval_monomial,
          Fin.default_eq_zero]
        ring
    rw [this]
    refine (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun d _ =>
      (Polynomial.degree_monomial_le _ _).trans_lt ?_)
    exact_mod_cast Nat.lt_succ_of_le ((Finsupp.le_degree 0 d.1).trans d.2)
  refine ⟨fun a => Polynomial.aeval c (Lagrange.basis (Finset.range (T + 1)) (fun a : ℕ => (a : ℂ)) a), ?_⟩
  ext1 x y
  have a := congrFun (congrFun (mp (Polynomial.aeval c).toRingHom) x) y
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X, map_apply] at a
  rw [a, Lagrange.eq_interpolate (f := P x y) (s := Finset.range (T + 1)) (v := fun a : ℕ => (a : ℂ)) Nat.cast_injective.injOn
    (by rw [Finset.card_range]; exact dg x y), Lagrange.interpolate_apply, map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have b := congrFun (congrFun (mp (Polynomial.evalRingHom (i : ℂ))) x) y
  have d := congrFun (congrFun (hT.map (Int.castRingHom ℂ) (Aff.sh (C := C) e (i : ℤ)).1) x) y
  rw [Setup.map_sh, Int.cast_natCast] at d
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X, map_apply] at b
  rw [map_mul, Polynomial.aeval_C, ← b, mul_comm]
  exact congrArg (fun z => _ * PowerSeries.C z) d
end Da
end PeriodBoundGradedLattices
