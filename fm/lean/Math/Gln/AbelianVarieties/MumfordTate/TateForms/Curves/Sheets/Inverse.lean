import Gln.AbelianVarieties.MumfordTate.TateForms.Curves.Sheets.Defs

noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG

section oInvMAux
variable {K : Type} [CommRing K] {n : ℕ}

def oInvMMon {o : Fin n → ℕ} (m : ∀ i, Fin (o i)) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)

theorem boxExponent_apply₂ {o : Fin n → ℕ} (m : ∀ i, Fin (o i)) (i : Fin n) : oInvMMon m i = m i := by
  simp [oInvMMon]

theorem boxExponent_inj {o : Fin n → ℕ} {m m' : ∀ i, Fin (o i)} : oInvMMon m = oInvMMon m' ↔ m = m' := by
  constructor
  · intro h; funext i; exact Fin.ext (by simpa [boxExponent_apply₂] using DFunLike.congr_fun h i)
  · rintro rfl; rfl

theorem exists_boxExponent_eq_of_le {o : Fin n → ℕ} (m : ∀ i, Fin (o i)) (γ : Fin n →₀ ℕ) (h : γ ≤ oInvMMon m) :
    ∃ m' : ∀ i, Fin (o i), oInvMMon m' = γ :=
  ⟨fun i => ⟨γ i, lt_of_le_of_lt (Finsupp.le_def.1 h i) (by rw [boxExponent_apply₂]; exact (m i).2)⟩,
    by ext i; simp [boxExponent_apply₂]⟩

theorem prod_X_pow_eq_monomial_boxExponent (o : Fin n → ℕ) (m : ∀ i, Fin (o i)) :
    (∏ i, (MvPowerSeries.X i : MvPowerSeries (Fin n) K) ^ (m i : ℕ)) = MvPowerSeries.monomial (oInvMMon m) 1 := by
  have key : ∀ s : Finset (Fin n), (∏ i ∈ s, (MvPowerSeries.X i : MvPowerSeries (Fin n) K) ^ (m i : ℕ)) =
      MvPowerSeries.monomial (∑ i ∈ s, Finsupp.single i (m i : ℕ)) 1 := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp [MvPowerSeries.monomial_zero_eq_C_apply]
    · intro a s ha ih
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPowerSeries.X_pow_eq,
        MvPowerSeries.monomial_mul_monomial, one_mul]
  rw [key, ← Finsupp.univ_sum_single (oInvMMon m)]
  simp only [boxExponent_apply₂]

theorem coeff_boxExponent_mul_eq_sum (o : Fin n → ℕ) (A H : MvPowerSeries (Fin n) K) (m'' : ∀ i, Fin (o i)) :
    MvPowerSeries.coeff (oInvMMon m'') (A * H) = ∑ m : ∀ i, Fin (o i),
      MvPowerSeries.coeff (oInvMMon m'') (A * MvPowerSeries.monomial (oInvMMon m) 1) *
        MvPowerSeries.coeff (oInvMMon m) H := by
  classical
  obtain ⟨HB, hHB⟩ : ∃ HB : MvPowerSeries (Fin n) K, HB = ∑ m : ∀ i, Fin (o i),
      MvPowerSeries.monomial (oInvMMon m) (MvPowerSeries.coeff (oInvMMon m) H) := ⟨_, rfl⟩
  have hB : ∀ m' : ∀ i, Fin (o i), MvPowerSeries.coeff (oInvMMon m') HB = MvPowerSeries.coeff (oInvMMon m') H := by
    intro m'
    rw [hHB, map_sum]
    simp only [MvPowerSeries.coeff_monomial, boxExponent_inj]
    simp
  have h0 : MvPowerSeries.coeff (oInvMMon m'') (A * (H - HB)) = 0 := by
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun q hq => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    obtain ⟨m', hm'⟩ := exists_boxExponent_eq_of_le m'' q.2 (by rw [← hq]; exact le_add_self)
    rw [← hm', map_sub, hB, sub_self, mul_zero]
  have hs : A * H = A * (H - HB) + A * HB := by ring
  rw [hs, map_add, h0, zero_add, hHB, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPowerSeries.coeff_mul_monomial, MvPowerSeries.coeff_mul_monomial]
  split_ifs <;> simp

def sheetMatrixEntry (o : Fin n → ℕ) (x : Fin n → K) (m E : ∀ i, Fin (o i)) : K :=
  ∏ i, ((E i : ℕ).choose (m i) : K) * x i ^ ((E i : ℕ) - m i)

def sheetReverseMatrixEntry (o : Fin n → ℕ) (x : Fin n → K) (E m : ∀ i, Fin (o i)) : K :=
  ∏ i, ((m i : ℕ).choose (E i) : K) * (-x i) ^ ((m i : ℕ) - E i)

def sheetScalarCoeff (x : K) (E E2 j : ℕ) : K := (j.choose E : K) * (-x) ^ (j - E) * ((E2.choose j : K) * x ^ (E2 - j))

theorem C_add_X_pow_eq_sum_fin_choose (x : K) (i : Fin n) (o E : ℕ) (hE : E < o) :
    (MvPowerSeries.C x + MvPowerSeries.X i : MvPowerSeries (Fin n) K) ^ E =
      ∑ j : Fin o, MvPowerSeries.C ((E.choose j : K) * x ^ (E - j)) * MvPowerSeries.X i ^ (j : ℕ) := by
  have e1 : (∑ j : Fin o, MvPowerSeries.C ((E.choose j : K) * x ^ (E - j)) *
      (MvPowerSeries.X i : MvPowerSeries (Fin n) K) ^ (j : ℕ)) =
      ∑ j ∈ Finset.range o, MvPowerSeries.C ((E.choose j : K) * x ^ (E - j)) *
        (MvPowerSeries.X i : MvPowerSeries (Fin n) K) ^ j :=
    Fin.sum_univ_eq_sum_range (fun j => MvPowerSeries.C ((E.choose j : K) * x ^ (E - j)) *
      (MvPowerSeries.X i : MvPowerSeries (Fin n) K) ^ j) o
  rw [e1, ← Finset.sum_subset (Finset.range_subset_range.2 (by omega : E + 1 ≤ o)) (fun j _ hj => by
      rw [Finset.mem_range, not_lt] at hj
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, map_zero, zero_mul]),
    add_comm (MvPowerSeries.C x) (MvPowerSeries.X i), add_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_mul, map_pow, map_natCast]
  ring

theorem prod_C_add_X_pow_eq_sum_monomial_boxExponent (o : Fin n → ℕ) (x : Fin n → K) (E : ∀ i, Fin (o i)) :
    (∏ i, (MvPowerSeries.C (x i) + MvPowerSeries.X i : MvPowerSeries (Fin n) K) ^ (E i : ℕ)) =
      ∑ m : ∀ i, Fin (o i), MvPowerSeries.monomial (oInvMMon m) (sheetMatrixEntry o x m E) := by
  rw [Finset.prod_congr rfl (fun i _ => C_add_X_pow_eq_sum_fin_choose (x i) i (o i) (E i) (E i).2), Fintype.prod_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.prod_mul_distrib, ← map_prod, prod_X_pow_eq_monomial_boxExponent, ← MvPowerSeries.monomial_zero_eq_C_apply,
    MvPowerSeries.monomial_mul_monomial, zero_add, mul_one, sheetMatrixEntry]

theorem coeff_boxExponent_prod_C_add_X_pow (o : Fin n → ℕ) (x : Fin n → K) (m E : ∀ i, Fin (o i)) :
    MvPowerSeries.coeff (oInvMMon m)
      (∏ i, (MvPowerSeries.C (x i) + MvPowerSeries.X i : MvPowerSeries (Fin n) K) ^ (E i : ℕ)) = sheetMatrixEntry o x m E := by
  classical
  rw [prod_C_add_X_pow_eq_sum_monomial_boxExponent, map_sum]
  simp only [MvPowerSeries.coeff_monomial, boxExponent_inj]
  simp

theorem sum_binomial_inversion_term_eq_ite (x : K) (o : ℕ) (E E2 : Fin o) :
    ∑ j : Fin o, sheetScalarCoeff x E E2 j = if E = E2 then 1 else 0 := by
  have key : ((Polynomial.X : Polynomial K) ^ (E2 : ℕ)).coeff (E : ℕ) =
      ∑ j ∈ Finset.range ((E2 : ℕ) + 1), sheetScalarCoeff x E E2 j := by
    have hX : (Polynomial.X : Polynomial K) = (Polynomial.X + Polynomial.C (-x)) + Polynomial.C x := by
      rw [map_neg]; ring
    rw [hX, add_pow, Polynomial.finset_sum_coeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_pow, ← map_natCast Polynomial.C, mul_assoc, ← map_mul, Polynomial.coeff_mul_C,
      Polynomial.coeff_X_add_C_pow, sheetScalarCoeff]
    ring
  have e1 : ∑ j : Fin o, sheetScalarCoeff x E E2 j = ∑ j ∈ Finset.range o, sheetScalarCoeff x E E2 j :=
    Fin.sum_univ_eq_sum_range (fun j => sheetScalarCoeff x E E2 j) o
  have hE2 := E2.2
  rw [e1, ← Finset.sum_subset (Finset.range_subset_range.2 (by omega : (E2 : ℕ) + 1 ≤ o)) (fun j _ hj => by
      rw [Finset.mem_range, not_lt] at hj
      rw [sheetScalarCoeff, Nat.choose_eq_zero_of_lt (by omega : (E2 : ℕ) < j), Nat.cast_zero, zero_mul, mul_zero]),
    ← key, Polynomial.coeff_X_pow]
  by_cases h : E = E2
  · subst h; simp
  · rw [if_neg h, if_neg (fun h' => h (Fin.ext h'))]

theorem binomialShift_inverse_mul_eq_ite (o : Fin n → ℕ) (x : Fin n → K) (E E2 : ∀ i, Fin (o i)) :
    ∑ m, sheetReverseMatrixEntry o x E m * sheetMatrixEntry o x m E2 = if E = E2 then 1 else 0 := by
  have h1 : ∀ m : ∀ i, Fin (o i), sheetReverseMatrixEntry o x E m * sheetMatrixEntry o x m E2 = ∏ i, sheetScalarCoeff (x i) (E i) (E2 i) (m i) := by
    intro m; simp only [sheetReverseMatrixEntry, sheetMatrixEntry, sheetScalarCoeff, ← Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl fun m _ => h1 m]
  rw [show (∑ m : ∀ i, Fin (o i), ∏ i, sheetScalarCoeff (x i) (E i) (E2 i) (m i)) =
      ∏ i, ∑ j : Fin (o i), sheetScalarCoeff (x i) (E i) (E2 i) j from
    (Fintype.prod_sum (fun i (j : Fin (o i)) => sheetScalarCoeff (x i) (E i) (E2 i) j)).symm]
  simp only [sum_binomial_inversion_term_eq_ite, Fintype.prod_boole]
  by_cases h : E = E2
  · subst h; simp
  · rw [if_neg h, if_neg (fun h' => h (funext h'))]

theorem inverse_mul_shiftedCoeffMatrix_eq_one {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (o : Fin n → ℕ)
    (x : Fin n → K) (T : Matrix ι κ (MvPowerSeries (Fin n) K)) (T' : Matrix κ ι (MvPowerSeries (Fin n) K))
    (hT : T' * T = 1) :
    (Matrix.of fun (z : κ × ∀ i, Fin (o i)) (y : (∀ i, Fin (o i)) × ι) => ∑ m'', sheetReverseMatrixEntry o x z.2 m'' *
        MvPowerSeries.coeff (oInvMMon m'') (T' z.1 y.2 * MvPowerSeries.monomial (oInvMMon y.1) 1)) *
      (Matrix.of fun (y : (∀ i, Fin (o i)) × ι) (z : κ × ∀ i, Fin (o i)) =>
        MvPowerSeries.coeff (oInvMMon y.1)
          (T y.2 z.1 * ∏ i, (MvPowerSeries.C (x i) + MvPowerSeries.X i) ^ (z.2 i : ℕ))) = 1 := by
  ext ⟨z, E⟩ ⟨z2, E2⟩
  have h1 : ∀ m'' : ∀ i, Fin (o i), ∑ y : (∀ i, Fin (o i)) × ι,
      MvPowerSeries.coeff (oInvMMon m'') (T' z y.2 * MvPowerSeries.monomial (oInvMMon y.1) 1) *
        MvPowerSeries.coeff (oInvMMon y.1)
          (T y.2 z2 * ∏ i, (MvPowerSeries.C (x i) + MvPowerSeries.X i) ^ (E2 i : ℕ)) =
      if z = z2 then sheetMatrixEntry o x m'' E2 else 0 := by
    intro m''
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    dsimp only
    rw [Finset.sum_congr rfl fun y2 _ => (coeff_boxExponent_mul_eq_sum o (T' z y2) _ m'').symm, ← map_sum]
    rw [show (∑ y2, T' z y2 * (T y2 z2 * ∏ i, (MvPowerSeries.C (x i) + MvPowerSeries.X i) ^ (E2 i : ℕ))) =
        (T' * T) z z2 * ∏ i, (MvPowerSeries.C (x i) + MvPowerSeries.X i) ^ (E2 i : ℕ) by
      rw [Matrix.mul_apply, Finset.sum_mul]; simp only [mul_assoc]]
    rw [hT, Matrix.one_apply]
    split_ifs
    · rw [one_mul, coeff_boxExponent_prod_C_add_X_pow]
    · rw [zero_mul, map_zero]
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.of_apply, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, h1]
  by_cases hz : z = z2
  · subst hz
    have h2 : ∀ m'' : ∀ i, Fin (o i), sheetReverseMatrixEntry o x E m'' * (if z = z then sheetMatrixEntry o x m'' E2 else 0) =
        sheetReverseMatrixEntry o x E m'' * sheetMatrixEntry o x m'' E2 := fun m'' => by rw [if_pos rfl]
    rw [Finset.sum_congr rfl fun m'' _ => h2 m'', binomialShift_inverse_mul_eq_ite]
    by_cases hE : E = E2
    · subst hE; simp
    · rw [if_neg hE, if_neg (fun h => hE (congrArg Prod.snd h))]
  · rw [if_neg (fun h => hz (congrArg Prod.fst h))]
    simp [hz]

end oInvMAux

section oInvMBd
variable {n p : ℕ} [Fact p.Prime] (k : IntermediateField ℚ_[p] ℂ_[p])

theorem coeffBounded_nonneg {R : ℝ} {f : PadicPowerSeries n p} (h : OBd k R f) : 0 ≤ R := (norm_nonneg _).trans (h 0).2

theorem coeffBounded_mul {R R' : ℝ} {f g : PadicPowerSeries n p} (hf : OBd k R f) (hg : OBd k R' g) : OBd k (R * R') (f * g) := by
  classical
  intro β
  rw [MvPowerSeries.coeff_mul]
  refine ⟨sum_mem fun q _ => mul_mem (hf q.1).1 (hg q.2).1, ?_⟩
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (coeffBounded_nonneg k hf) (coeffBounded_nonneg k hg)) fun q _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hf q.1).2 (hg q.2).2 (norm_nonneg _) (coeffBounded_nonneg k hf)

theorem coeffBounded_one_one : OBd k 1 (1 : PadicPowerSeries n p) := by
  classical
  intro β
  rw [MvPowerSeries.coeff_one]
  split_ifs
  · exact ⟨one_mem _, by simp⟩
  · exact ⟨zero_mem _, by simp⟩

theorem coeffBounded_one_zero : OBd k 1 (0 : PadicPowerSeries n p) := fun β => by simp [zero_mem]

theorem coeffBounded_neg {R : ℝ} {f : PadicPowerSeries n p} (h : OBd k R f) : OBd k R (-f) := fun β => by
  rw [map_neg, norm_neg]; exact ⟨neg_mem (h β).1, (h β).2⟩

theorem coeffBounded_one_pow {f : PadicPowerSeries n p} (h : OBd k 1 f) (j : ℕ) : OBd k 1 (f ^ j) := by
  induction j with
  | zero => rw [pow_zero]; exact coeffBounded_one_one k
  | succ j ih =>
    rw [pow_succ]
    have := coeffBounded_mul k ih h
    rwa [one_mul] at this

theorem coeffBounded_prod {ι : Type} (s : Finset ι) (K : ι → ℝ) (f : ι → PadicPowerSeries n p) (h : ∀ u ∈ s, OBd k (K u) (f u)) :
    OBd k (∏ u ∈ s, K u) (∏ u ∈ s, f u) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _; simpa using coeffBounded_one_one k
  · intro a s ha ih h
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact coeffBounded_mul k (h a (Finset.mem_insert_self a s)) (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

theorem coeff_mul_mem_and_norm_le_geometric {R K0 : ℝ} (hR : 1 ≤ R) {f g : PadicPowerSeries n p}
    (hf : ∀ β, MvPowerSeries.coeff β f ∈ k ∧ ‖MvPowerSeries.coeff β f‖ ≤ R ^ (β.degree + 1)) (hg : OBd k K0 g) :
    ∀ β, MvPowerSeries.coeff β (f * g) ∈ k ∧ ‖MvPowerSeries.coeff β (f * g)‖ ≤ R ^ (β.degree + 1) * K0 := by
  classical
  intro β
  rw [MvPowerSeries.coeff_mul]
  refine ⟨sum_mem fun q _ => mul_mem (hf q.1).1 (hg q.2).1, ?_⟩
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (pow_nonneg (by linarith) _) (coeffBounded_nonneg k hg)) fun q hq => ?_
  rw [norm_mul]
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  have hd : q.1.degree ≤ β.degree := by rw [← hq, map_add]; exact Nat.le_add_right _ _
  exact mul_le_mul ((hf q.1).2.trans (pow_le_pow_right₀ hR (by omega))) (hg q.2).2 (norm_nonneg _)
    (pow_nonneg (by linarith) _)

theorem inverseEntry_mem_and_norm_le {o : Fin n → ℕ} (x : Fin n → ℂ_[p]) (hx : ∀ i, x i ∈ k ∧ ‖x i‖ ≤ 1) {R P0 : ℝ}
    (hR : 1 ≤ R) (hP0 : 0 ≤ P0) (F : PadicPowerSeries n p)
    (hF : ∀ β, MvPowerSeries.coeff β F ∈ k ∧ ‖MvPowerSeries.coeff β F‖ ≤ R ^ (β.degree + 1) * P0)
    (E m : ∀ i, Fin (o i)) :
    (∑ m'', sheetReverseMatrixEntry o x E m'' * MvPowerSeries.coeff (oInvMMon m'') (F * MvPowerSeries.monomial (oInvMMon m) 1)) ∈ k ∧
    ‖∑ m'', sheetReverseMatrixEntry o x E m'' * MvPowerSeries.coeff (oInvMMon m'') (F * MvPowerSeries.monomial (oInvMMon m) 1)‖ ≤
      R ^ (∑ i, o i + 1) * P0 := by
  have hB0 : 0 ≤ R ^ (∑ i, o i + 1) * P0 := mul_nonneg (pow_nonneg (by linarith) _) hP0
  have hT : ∀ m'' : ∀ i, Fin (o i), sheetReverseMatrixEntry o x E m'' ∈ k ∧ ‖sheetReverseMatrixEntry o x E m''‖ ≤ 1 := by
    intro m''
    refine ⟨prod_mem fun i _ => mul_mem (natCast_mem k _) (pow_mem (neg_mem (hx i).1) _), ?_⟩
    rw [sheetReverseMatrixEntry, norm_prod]
    refine Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => ?_
    rw [norm_mul, norm_pow, norm_neg]
    exact mul_le_one₀ (IsUltrametricDist.norm_natCast_le_one _ _) (pow_nonneg (norm_nonneg _) _)
      (pow_le_one₀ (norm_nonneg _) (hx i).2)
  have hC : ∀ m'' : ∀ i, Fin (o i),
      MvPowerSeries.coeff (oInvMMon m'') (F * MvPowerSeries.monomial (oInvMMon m) 1) ∈ k ∧
      ‖MvPowerSeries.coeff (oInvMMon m'') (F * MvPowerSeries.monomial (oInvMMon m) 1)‖ ≤ R ^ (∑ i, o i + 1) * P0 := by
    intro m''
    rw [MvPowerSeries.coeff_mul_monomial]
    split_ifs
    · rw [mul_one]
      refine ⟨(hF _).1, (hF _).2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR ?_) hP0)⟩
      rw [Finsupp.degree_eq_sum]
      refine Nat.add_le_add_right (Finset.sum_le_sum fun i _ => ?_) 1
      rw [Finsupp.tsub_apply, boxExponent_apply₂, boxExponent_apply₂]
      have := (m'' i).2
      omega
    · exact ⟨zero_mem _, by rw [norm_zero]; exact hB0⟩
  refine ⟨sum_mem fun m'' _ => mul_mem (hT m'').1 (hC m'').1, ?_⟩
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB0 fun m'' _ => ?_
  rw [norm_mul]
  calc _ ≤ 1 * (R ^ (∑ i, o i + 1) * P0) := mul_le_mul (hT m'').2 (hC m'').2 (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

end oInvMBd

theorem oInv (h : SheetInverseFirstPart) (h' : SheetInverseNumerators) : SheetInverseStatement := by
  intro n p _ k G Ax _ _ _ _ d N o a e b α x w M R ho ha hR hb hα hx hw hM hMR
  obtain rfl : o = fun i => e (.inl i) := funext ho
  obtain rfl : a = fun u => e (.inr u) := funext ha
  obtain ⟨b', hb'1, hb'2⟩ := h n p k G b M R hR hb hM hMR
  choose V hV1 hV2 using fun u => h' n p k (e (.inr u)) N (w u) (hw u)
  obtain ⟨T, hT⟩ : ∃ T : Matrix ((G × ∀ u, Fin (e (.inr u))) × Fin d) ((G × Fin d) × ∀ u, Fin (e (.inr u))) (PadicPowerSeries n p),
      T = Matrix.of fun y z => b y.1.1 z.1.1 * (if (y.2 : ℕ) = 0 ∨ y.2 = z.1.2 then α ^ ((z.1.2 : ℕ) - y.2) else 0) *
        ∏ u, (w u + ((y.1.2 u : ℕ) : PadicPowerSeries n p)) ^ (z.2 u : ℕ) := ⟨_, rfl⟩
  obtain ⟨T', hT'⟩ : ∃ T' : Matrix ((G × Fin d) × ∀ u, Fin (e (.inr u))) ((G × ∀ u, Fin (e (.inr u))) × Fin d) (PadicPowerSeries n p),
      T' = Matrix.of fun z y => b' z.1.1 y.1.1 *
        (if z.1.2 = y.2 then 1 else if (z.1.2 : ℕ) = 0 then -α ^ (y.2 : ℕ) else 0) *
        ∏ u, V u (z.2 u) (y.1.2 u) := ⟨_, rfl⟩
  have hU : ∀ s s2 : Fin d, ∑ s' : Fin d,
      (if s = s' then (1 : PadicPowerSeries n p) else if (s : ℕ) = 0 then -α ^ (s' : ℕ) else 0) *
        (if (s' : ℕ) = 0 ∨ s' = s2 then α ^ ((s2 : ℕ) - s') else 0) = if s = s2 then 1 else 0 := by
    intro s s2
    by_cases hs : (s : ℕ) = 0
    · have hz : ∀ s' : Fin d, s' ≠ s → ¬ (s' : ℕ) = 0 := fun s' hne h0 => hne (Fin.ext (by omega))
      by_cases hss : s = s2
      · subst hss
        rw [Finset.sum_eq_single s (fun s' _ hne => by simp [Ne.symm hne, hz s' hne, hne]) (by simp)]
        simp
      · rw [Finset.sum_eq_add s s2 hss (fun s' _ hne => by simp [Ne.symm hne.1, hz s' hne.1, hne.2, hne.1])
          (by simp) (by simp)]
        simp [hss, hs, hz s2 (Ne.symm hss)]
    · simp only [hs, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, false_or]
      split_ifs with h1
      · subst h1; simp
      · rfl
  have hW : ∀ E E2 : ∀ u, Fin (e (.inr u)), ∑ c : ∀ u, Fin (e (.inr u)),
      (∏ u, V u (E u) (c u)) * ∏ u, (w u + ((c u : ℕ) : PadicPowerSeries n p)) ^ (E2 u : ℕ) = if E = E2 then 1 else 0 := by
    intro E E2
    have h1 : ∀ u (j j2 : Fin (e (.inr u))), ∑ c : Fin (e (.inr u)),
        V u j c * (w u + ((c : ℕ) : PadicPowerSeries n p)) ^ (j2 : ℕ) = if j = j2 then 1 else 0 := by
      intro u j j2
      have := congrFun (congrFun (hV1 u) j) j2
      rw [Matrix.mul_apply, Matrix.one_apply] at this
      simpa only [Matrix.of_apply] using this
    rw [show (∑ c : ∀ u, Fin (e (.inr u)), (∏ u, V u (E u) (c u)) * ∏ u, (w u + ((c u : ℕ) : PadicPowerSeries n p)) ^ (E2 u : ℕ)) =
        ∏ u, ∑ j : Fin (e (.inr u)), V u (E u) j * (w u + ((j : ℕ) : PadicPowerSeries n p)) ^ (E2 u : ℕ) by
      rw [Fintype.prod_sum]; exact Finset.sum_congr rfl fun c _ => (Finset.prod_mul_distrib).symm]
    simp only [h1, Fintype.prod_boole]
    by_cases hE : E = E2
    · subst hE; simp
    · rw [if_neg hE, if_neg (fun h2 => hE (funext h2))]
  have hb2 : ∀ a0 a2 : G, ∑ σ, b' a0 σ * b σ a2 = if a0 = a2 then 1 else 0 := by
    intro a0 a2; rw [← Matrix.mul_apply, hb'1, Matrix.one_apply]
  have hTT : T' * T = 1 := by
    ext ⟨⟨a0, s⟩, E⟩ ⟨⟨a2, s2⟩, E2⟩
    have key : ∀ σ (c : ∀ u, Fin (e (.inr u))) (s' : Fin d),
        T' ((a0, s), E) ((σ, c), s') * T ((σ, c), s') ((a2, s2), E2) =
        b' a0 σ * b σ a2 * ((if s = s' then (1 : PadicPowerSeries n p) else if (s : ℕ) = 0 then -α ^ (s' : ℕ) else 0) *
          (if (s' : ℕ) = 0 ∨ s' = s2 then α ^ ((s2 : ℕ) - s') else 0)) *
        ((∏ u, V u (E u) (c u)) * ∏ u, (w u + ((c u : ℕ) : PadicPowerSeries n p)) ^ (E2 u : ℕ)) := by
      intro σ c s'; rw [hT, hT']; simp only [Matrix.of_apply]; ring
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [key, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hb2, hU, hW]
    simp only [Prod.mk.injEq]
    by_cases h1 : a0 = a2 <;> by_cases h2 : s = s2 <;> by_cases h3 : E = E2 <;> simp [h1, h2, h3]
  have hT'b : ∀ z y β, MvPowerSeries.coeff β (T' z y) ∈ k ∧
      ‖MvPowerSeries.coeff β (T' z y)‖ ≤ R ^ (β.degree + 1) * ((p : ℝ) ^ ∑ u, (N + 1) * e (.inr u)) := by
    intro z y
    rw [hT', Matrix.of_apply, mul_assoc]
    refine coeff_mul_mem_and_norm_le_geometric k hR (hb'2 _ _) ?_
    have hUp : OBd k 1 (if z.1.2 = y.2 then (1 : PadicPowerSeries n p) else if (z.1.2 : ℕ) = 0 then -α ^ (y.2 : ℕ) else 0) := by
      split_ifs
      · exact coeffBounded_one_one k
      · exact coeffBounded_neg k (coeffBounded_one_pow k hα _)
      · exact coeffBounded_one_zero k
    have hWp := coeffBounded_prod k Finset.univ (fun u => (p : ℝ) ^ ((N + 1) * e (.inr u)))
      (fun u => V u (z.2 u) (y.1.2 u)) fun u _ => hV2 u _ _
    rw [Finset.prod_pow_eq_pow_sum] at hWp
    simpa only [one_mul] using coeffBounded_mul k hUp hWp
  obtain ⟨φ, hφ⟩ : ∃ φ : (((∀ i, Fin (e (.inl i))) × G × ∀ u, Fin (e (.inr u))) × Fin d) ≃
      ((∀ i, Fin (e (.inl i))) × ((G × ∀ u, Fin (e (.inr u))) × Fin d)),
      ∀ y, φ y = (y.1.1, ((y.1.2.1, y.1.2.2), y.2)) :=
    ⟨{ toFun := fun y => (y.1.1, ((y.1.2.1, y.1.2.2), y.2))
       invFun := fun q => ((q.1, q.2.1.1, q.2.1.2), q.2.2)
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl }, fun _ => rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ((G × Fin d) × ∀ v, Fin (e v)) ≃
      (((G × Fin d) × ∀ u, Fin (e (.inr u))) × ∀ i, Fin (e (.inl i))),
      ∀ z, ψ z = ((z.1, fun u => z.2 (.inr u)), fun i => z.2 (.inl i)) :=
    ⟨{ toFun := fun z => ((z.1, fun u => z.2 (.inr u)), fun i => z.2 (.inl i))
       invFun := fun q => (q.1.1, (Equiv.sumPiEquivProdPi (fun v => Fin (e v))).symm (q.2, q.1.2))
       left_inv := fun z => Prod.ext rfl ((Equiv.sumPiEquivProdPi (fun v => Fin (e v))).symm_apply_apply z.2)
       right_inv := fun _ => rfl }, fun _ => rfl⟩
  obtain ⟨Jb, hJb⟩ : ∃ Jb : Matrix ((∀ i, Fin (e (.inl i))) × ((G × ∀ u, Fin (e (.inr u))) × Fin d))
      (((G × Fin d) × ∀ u, Fin (e (.inr u))) × ∀ i, Fin (e (.inl i))) ℂ_[p],
      Jb = Matrix.of fun y z => MvPowerSeries.coeff (oInvMMon y.1)
        (T y.2 z.1 * ∏ i, (MvPowerSeries.C (x i) + MvPowerSeries.X i) ^ (z.2 i : ℕ)) := ⟨_, rfl⟩
  obtain ⟨J'b, hJ'b⟩ : ∃ J'b : Matrix (((G × Fin d) × ∀ u, Fin (e (.inr u))) × ∀ i, Fin (e (.inl i)))
      ((∀ i, Fin (e (.inl i))) × ((G × ∀ u, Fin (e (.inr u))) × Fin d)) ℂ_[p],
      J'b = Matrix.of fun z y => ∑ m'', sheetReverseMatrixEntry (fun i => e (.inl i)) x z.2 m'' *
        MvPowerSeries.coeff (oInvMMon m'') (T' z.1 y.2 * MvPowerSeries.monomial (oInvMMon y.1) 1) := ⟨_, rfl⟩
  have norms_le_uniformBound : J'b * Jb = 1 := by rw [hJb, hJ'b]; exact inverse_mul_shiftedCoeffMatrix_eq_one (fun i => e (.inl i)) x T T' hTT
  have hJ : oJ d (fun i => e (.inl i)) (fun u => e (.inr u)) e b α x w = Jb.submatrix φ ψ := by
    ext ⟨⟨m, σ, c⟩, s'⟩ ⟨⟨a0, s⟩, E⟩
    rw [Matrix.submatrix_apply, hφ, hψ, hJb, hT]
    simp only [oJ, Matrix.of_apply, oInvMMon]
    split_ifs with hc
    · congr 1; ring
    · simp
  refine ⟨J'b.submatrix ψ φ, ?_, ?_⟩
  · rw [hJ, Matrix.submatrix_mul_equiv, norms_le_uniformBound, Matrix.submatrix_one_equiv]
  · intro z y
    have := inverseEntry_mem_and_norm_le k x hx hR (by positivity) (T' (ψ z).1 (φ y).2) (hT'b _ _) (ψ z).2 (φ y).1
    rw [Matrix.submatrix_apply, hJ'b, Matrix.of_apply]
    exact this

end MumfordTateTateForms.LU
