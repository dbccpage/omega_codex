import Gln.ArtinConjecture.GaloisFields.Statements.SymmetricSpaceMinors.QuadraticConjugation
set_option autoImplicit false
open Matrix ArtinGalois.KA
noncomputable section
namespace ArtinGaloisProofs.ka1
variable {F k : Type} [Field F] [Field k] [Algebra F k] {N : ℕ}

lemma bar_mul (c : Conj F k) {m n o : Type} [Fintype n] (A : Matrix m n k) (B : Matrix n o k) :
    bar c (A * B) = bar c A * bar c B := by
  simp [bar, Matrix.map_mul]

lemma bar_one (c : Conj F k) : bar c (1 : Matrix (Fin N) (Fin N) k) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

lemma bar_bar (c : Conj F k) {m n : Type} (A : Matrix m n k) : bar c (bar c A) = A := by
  ext i j; simp [bar, c.inv]

lemma bar_apply (c : Conj F k) {m n : Type} (A : Matrix m n k) (i : m) (j : n) : bar c A i j = c.σ (A i j) := rfl

lemma unitri_mul {u w : Matrix (Fin N) (Fin N) k} (hu : IsUpperUnitriangular₆ u) (hw : IsUpperUnitriangular₆ w) : IsUpperUnitriangular₆ (u * w) := by
  constructor
  · intro i
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [hu.1 i, hw.1 i]
    · intro l _ hl
      rcases lt_or_gt_of_ne hl with h | h
      · simp [hu.2 i l h]
      · simp [hw.2 l i h]
    · simp
  · intro i j hji
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    rcases lt_or_ge l i with h | h
    · simp [hu.2 i l h]
    · have : j < l := lt_of_lt_of_le hji h
      simp [hw.2 l j this]

lemma unitri_mul_sup {u w : Matrix (Fin N) (Fin N) k} (hu : IsUpperUnitriangular₆ u) (hw : IsUpperUnitriangular₆ w) (i j : Fin N)
    (h : i.val + 1 = j.val) : (u * w) i j = u i j + w i j := by
  rw [Matrix.mul_apply]
  have hij : i ≠ j := fun e => by subst e; omega
  rw [Finset.sum_eq_add i j hij]
  · rw [hu.1 i, hw.1 j]; ring
  · intro l _ hl
    rcases lt_or_gt_of_ne hl.1 with h1 | h1
    · simp [hu.2 i l h1]
    · have : j < l := by
        have := hl.2
        rw [Fin.lt_def] at h1 ⊢
        have : l.val ≠ j.val := fun e => this (Fin.ext e)
        omega
      simp [hw.2 l j this]
  · simp
  · simp

lemma superdiagonalSum_mul₃ {u w : Matrix (Fin N) (Fin N) k} (hu : IsUpperUnitriangular₆ u) (hw : IsUpperUnitriangular₆ w) :
    superdiagonalSum (u * w) = superdiagonalSum u + superdiagonalSum w := by
  unfold superdiagonalSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  split_ifs with h
  · exact unitri_mul_sup hu hw i j h
  · simp

lemma superdiagonalSum_one₁₀ : superdiagonalSum (1 : Matrix (Fin N) (Fin N) k) = 0 := by
  unfold superdiagonalSum
  apply Finset.sum_eq_zero; intro i _
  apply Finset.sum_eq_zero; intro j _
  split_ifs with h
  · rw [Matrix.one_apply_ne]; intro e; subst e; omega
  · rfl

lemma superdiagonalSum_add (A B : Matrix (Fin N) (Fin N) k) : superdiagonalSum (A + B) = superdiagonalSum A + superdiagonalSum B := by
  unfold superdiagonalSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  split_ifs <;> simp

lemma superdiagonalSum_single (p q : Fin N) (x : k) :
    superdiagonalSum (of fun a b => if a = p ∧ b = q then x else 0) = if p.val + 1 = q.val then x else 0 := by
  unfold superdiagonalSum
  rw [Finset.sum_eq_single p, Finset.sum_eq_single q]
  · simp
  · intro b _ hb; simp [hb]
  · simp
  · intro b _ hb
    apply Finset.sum_eq_zero; intro j _; simp [hb]
  · simp

def IsUnitriangularInversePair (u v : Matrix (Fin N) (Fin N) k) : Prop := IsUpperUnitriangular₆ u ∧ IsUpperUnitriangular₆ v ∧ v * u = 1 ∧ u * v = 1

lemma unitri_one : IsUpperUnitriangular₆ (1 : Matrix (Fin N) (Fin N) k) :=
  ⟨fun i => by simp, fun i j h => by rw [Matrix.one_apply_ne]; exact (ne_of_lt h).symm⟩

lemma UP_one : IsUnitriangularInversePair (1 : Matrix (Fin N) (Fin N) k) 1 := ⟨unitri_one, unitri_one, by simp, by simp⟩

lemma UP_comp {u v u' v' : Matrix (Fin N) (Fin N) k} (h1 : IsUnitriangularInversePair u v) (h2 : IsUnitriangularInversePair u' v') :
    IsUnitriangularInversePair (u * u') (v' * v) := by
  refine ⟨unitri_mul h1.1 h2.1, unitri_mul h2.2.1 h1.2.1, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc v, h1.2.2.1, Matrix.one_mul, h2.2.2.1]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc u', h2.2.2.2, Matrix.one_mul, h1.2.2.2]

lemma act_comp (c : Conj F k) (u v u' v' s : Matrix (Fin N) (Fin N) k) :
    v' * (v * s * bar c u) * bar c u' = (v' * v) * s * bar c (u * u') := by
  rw [bar_mul]; simp only [Matrix.mul_assoc]

lemma bar_UP (c : Conj F k) {u v : Matrix (Fin N) (Fin N) k} (hp : IsUnitriangularInversePair u v) : bar c u * bar c v = 1 := by
  rw [← bar_mul, hp.2.2.2, bar_one]

lemma mem_symmetricSpace_twistedConj (c : Conj F k) {s u v : Matrix (Fin N) (Fin N) k} (hs : InSymmetricSpace c s) (hp : IsUnitriangularInversePair u v) :
    InSymmetricSpace c (v * s * bar c u) := by
  unfold InSymmetricSpace at *
  rw [bar_mul, bar_mul, bar_bar]
  have h := bar_UP c hp
  calc v * s * bar c u * (bar c v * bar c s * u)
      = v * (s * (bar c u * bar c v) * bar c s) * u := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h, Matrix.mul_one, hs, Matrix.mul_one, hp.2.2.1]

lemma contributionIdeal_act (c : Conj F k) {s u v : Matrix (Fin N) (Fin N) k} (hs : IsRelevantOrbit c s) (hp : IsUnitriangularInversePair u v) :
    IsRelevantOrbit c (v * s * bar c u) := by
  intro u' v' z hu' hvu hz heq
  have key := hs (u * u' * v) (u * v' * v) z (unitri_mul (unitri_mul hp.1 hu') hp.2.1) ?_ hz ?_
  · rw [superdiagonalSum_mul₃ (unitri_mul hp.1 hu') hp.2.1, superdiagonalSum_mul₃ hp.1 hu'] at key
    have h0 : superdiagonalSum u + superdiagonalSum v = 0 := by rw [← superdiagonalSum_mul₃ hp.1 hp.2.1, hp.2.2.2, superdiagonalSum_one₁₀]
    have : superdiagonalSum u' = superdiagonalSum u + superdiagonalSum u' + superdiagonalSum v := by linear_combination -h0
    rw [this]; exact key
  · calc u * v' * v * (u * u' * v) = u * (v' * (v * u) * u') * v := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hp.2.2.1, Matrix.mul_one, hvu, Matrix.mul_one, hp.2.2.2]
  · rw [bar_mul, bar_mul]
    have hb := bar_UP c hp
    calc u * v' * v * s * (bar c u * bar c u' * bar c v)
        = u * (v' * (v * s * bar c u) * bar c u') * bar c v := by simp only [Matrix.mul_assoc]
      _ = u * (z • (v * s * bar c u)) * bar c v := by rw [heq]
      _ = z • ((u * v) * s * (bar c u * bar c v)) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
      _ = z • s := by rw [hp.2.2.2, hb, Matrix.one_mul, Matrix.mul_one]

lemma isUnitriangularInversePair_vecMulVec (a b : Fin N → k) (hab : ∀ i j, a i * b j ≠ 0 → i < j) :
    IsUnitriangularInversePair (1 + vecMulVec a b) (1 - vecMulVec a b) := by
  have hdot : ∑ l, b l * a l = 0 := by
    apply Finset.sum_eq_zero; intro l _
    by_contra h; exact lt_irrefl l (hab l l (by rwa [mul_comm]))
  have hsq : vecMulVec a b * vecMulVec a b = 0 := by
    ext i j
    simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.zero_apply]
    calc ∑ l, a i * b l * (a l * b j) = a i * (∑ l, b l * a l) * b j := by
          rw [Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro l _; ring
      _ = 0 := by rw [hdot]; ring
  have hu : ∀ (e : k), e = 1 ∨ e = -1 → IsUpperUnitriangular₆ (1 + e • vecMulVec a b) := by
    intro e _
    constructor
    · intro i
      have : a i * b i = 0 := by by_contra h; exact lt_irrefl i (hab i i h)
      simp [vecMulVec_apply, this]
    · intro i j hji
      have : a i * b j = 0 := by by_contra h; exact lt_asymm hji (hab i j h)
      simp [vecMulVec_apply, this, Matrix.one_apply_ne (ne_of_lt hji).symm]
  refine ⟨by simpa using hu 1 (Or.inl rfl), by simpa [sub_eq_add_neg] using hu (-1) (Or.inr rfl), ?_, ?_⟩
  · rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, hsq]; abel
  · rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hsq]; abel

lemma rankOne_twistedConj_apply (c : Conj F k) (a b : Fin N → k) (s : Matrix (Fin N) (Fin N) k) (i j : Fin N) :
    ((1 - vecMulVec a b) * s * bar c (1 + vecMulVec a b) : Matrix (Fin N) (Fin N) k) i j =
      s i j - a i * (∑ l, b l * s l j) + (∑ l, s i l * c.σ (a l)) * c.σ (b j)
        - a i * (∑ l, b l * (∑ l', s l l' * c.σ (a l'))) * c.σ (b j) := by
  have hb : bar c (1 + vecMulVec a b) = 1 + vecMulVec (fun l => c.σ (a l)) (fun l => c.σ (b l)) := by
    rw [bar, Matrix.map_add _ (map_add c.σ), Matrix.map_one _ (map_zero _) (map_one _)]
    congr 1; ext i j; simp [vecMulVec_apply]
  rw [hb]
  have e : (1 - vecMulVec a b) * s * (1 + vecMulVec (fun l => c.σ (a l)) (fun l => c.σ (b l))) =
      s - vecMulVec a b * s + s * vecMulVec (fun l => c.σ (a l)) (fun l => c.σ (b l))
        - vecMulVec a b * (s * vecMulVec (fun l => c.σ (a l)) (fun l => c.σ (b l))) := by noncomm_ring
  rw [e]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, vecMulVec_apply]
  congr 1
  · congr 1
    · congr 1; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro l _; ring
    · rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro l _; ring
  · rw [Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro l _
    simp only [Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro l' _; ring

end ArtinGaloisProofs.ka1
