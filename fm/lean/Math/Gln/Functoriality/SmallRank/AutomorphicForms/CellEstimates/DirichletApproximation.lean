import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.GaussExpansion
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.Lemmas
section
open Matrix
noncomputable section
namespace CellEstimates

def Bd {m k : Type} (A : Matrix m k ℝ) (x : ℝ) : Prop := ∀ i j, |A i j| ≤ x

section
variable {m k l : Type}
theorem Bd.mono {A : Matrix m k ℝ} {x y : ℝ} (h : Bd A x) (hxy : x ≤ y) : Bd A y :=
  fun i j => (h i j).trans hxy
theorem Bd.transpose {A : Matrix m k ℝ} {x : ℝ} (h : Bd A x) : Bd Aᵀ x := fun i j => h j i
theorem Bd.mul [Fintype k] {A : Matrix m k ℝ} {B : Matrix k l ℝ} {x y : ℝ} (hA : Bd A x)
    (hB : Bd B y) : Bd (A * B) (Fintype.card k * x * y) := by
  intro i j
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ t ∈ (Finset.univ : Finset k), |A i t * B t j| ≤ x * y := fun t _ => by
    rw [abs_mul]
    exact mul_le_mul (hA i t) (hB t j) (abs_nonneg _) ((abs_nonneg _).trans (hA i t))
  refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
  simp [mul_assoc]
theorem Bd.mulVec [Fintype k] {A : Matrix m k ℝ} {z : k → ℝ} {x y : ℝ} (hA : Bd A x)
    (hz : ∀ j, |z j| ≤ y) (i : m) : |(A *ᵥ z) i| ≤ Fintype.card k * x * y :=
  Bd.mul (l := Unit) (B := Matrix.of fun j _ => z j) hA (fun j _ => hz j) i ()
theorem Bd.submatrix {m' k' : Type} {A : Matrix m k ℝ} {x : ℝ} (h : Bd A x) (r : m' → m)
    (s : k' → k) : Bd (A.submatrix r s) x := fun _ _ => h _ _
theorem Bd.det_le [Fintype m] [DecidableEq m] {A : Matrix m m ℝ} {x : ℝ} (h : Bd A x) :
    |A.det| ≤ (Fintype.card m).factorial * x ^ Fintype.card m := by
  have := Matrix.det_le (abv := AbsoluteValue.abs) (A := A) (x := x) h
  simpa using this
theorem mnorm_nonneg [Fintype m] (A : Matrix m m ℝ) : 0 ≤ entrySupNorm A := norm_nonneg _
theorem entries_bounded_entrySupNorm [Fintype m] (A : Matrix m m ℝ) : Bd A (entrySupNorm A) := fun i j => by
  have h1 := norm_le_pi_norm (fun i j => A i j : m → m → ℝ) i
  have h2 := norm_le_pi_norm (fun j => A i j : m → ℝ) j
  exact h2.trans h1
theorem Bd.mnorm_le [Fintype m] {A : Matrix m m ℝ} {x : ℝ} (h : Bd A x) (hx : 0 ≤ x) :
    entrySupNorm A ≤ x :=
  (pi_norm_le_iff_of_nonneg hx).2 fun i => (pi_norm_le_iff_of_nonneg hx).2 fun j => h i j

theorem bd_of_mul_transpose [Fintype k] {A : Matrix m k ℝ} {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ i, (A * Aᵀ) i i ≤ x ^ 2) : Bd A x := fun i j => by
  refine abs_le_of_sq_le_sq' ?_ hx |> abs_le.2
  refine le_trans ?_ (h i)
  rw [Matrix.mul_apply, sq]
  exact Finset.single_le_sum (f := fun t => A i t * Aᵀ t i) (fun t _ => mul_self_nonneg _)
    (Finset.mem_univ j)

theorem exists_frame [Fintype m] [DecidableEq m] [Fintype k] {R : Matrix m k ℝ}
    (h : (R * Rᵀ).PosDef) : ∃ (L : Matrix m m ℝ) (Q : Matrix m k ℝ), L.det ≠ 0 ∧ R = L * Q ∧
      Q * Qᵀ = 1 ∧ L * Lᵀ = R * Rᵀ ∧ Bd Q 1 := by
  open scoped MatrixOrder in
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.posSemidef.nonneg
  have hB' : Bᵀ * Bᵀᵀ = R * Rᵀ := by rw [hB]; rfl
  have hd : (Bᵀ).det ≠ 0 := by
    intro h0
    have := h.det_pos
    rw [← hB', det_mul, h0] at this
    simp at this
  have hu : IsUnit (Bᵀ).det := isUnit_iff_ne_zero.2 hd
  have hQ : ((Bᵀ)⁻¹ * R) * ((Bᵀ)⁻¹ * R)ᵀ = 1 := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc R, ← hB', Matrix.mul_assoc,
      ← transpose_mul, nonsing_inv_mul _ hu, transpose_one, Matrix.mul_one, nonsing_inv_mul _ hu]
  refine ⟨Bᵀ, (Bᵀ)⁻¹ * R, hd, ?_, hQ, hB', ?_⟩
  · rw [← Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.one_mul]
  · exact bd_of_mul_transpose zero_le_one fun i => by rw [hQ]; simp

theorem abs_det_eq_sqrt [Fintype m] [DecidableEq m] (L : Matrix m m ℝ) :
    |L.det| = √(L * Lᵀ).det := by
  rw [det_mul, det_transpose, Real.sqrt_mul_self_eq_abs]

theorem inv_mul_transpose [Fintype m] [DecidableEq m] (L : Matrix m m ℝ) :
    (L * Lᵀ)⁻¹ = (L⁻¹)ᵀ * L⁻¹ := by
  rw [Matrix.mul_inv_rev, transpose_nonsing_inv]

theorem abs_le_sqrt_quad [Fintype m] [DecidableEq m] (L : Matrix m m ℝ) (y : m → ℝ) (i : m) :
    |(L⁻¹ *ᵥ y) i| ≤ √(y ⬝ᵥ (L * Lᵀ)⁻¹ *ᵥ y) := by
  rw [inv_mul_transpose, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  refine Real.abs_le_sqrt ?_
  rw [sq]
  exact Finset.single_le_sum (f := fun t => (L⁻¹ *ᵥ y) t * (L⁻¹ *ᵥ y) t)
    (fun t _ => mul_self_nonneg _) (Finset.mem_univ i)

theorem abs_det_mul_le [Fintype m] [DecidableEq m] [Fintype k] {R : Matrix m k ℝ}
    (h : (R * Rᵀ).PosDef) {B : Matrix k m ℝ} {x : ℝ} (hB : Bd B x) :
    |(R * B).det| ≤ (Fintype.card m).factorial * (Fintype.card k * x) ^ Fintype.card m *
      √(R * Rᵀ).det := by
  obtain ⟨L, Q, -, hR, -, hL, hQ⟩ := exists_frame h
  rw [← hL, ← abs_det_eq_sqrt, hR, Matrix.mul_assoc, det_mul, abs_mul, mul_comm]
  have := (hQ.mul hB).det_le
  rw [mul_one] at this
  exact mul_le_mul_of_nonneg_right this (abs_nonneg _)

theorem abs_le_of_factor [Fintype m] [DecidableEq m] [Fintype k] {R W : Matrix m k ℝ}
    {c : Matrix m m ℝ} (h : (R * Rᵀ).PosDef) (hc : c.det ≠ 0) (hR : R = c * W) {x : ℝ}
    (hW : Bd W x) (y : m → ℝ) (i : m) :
    |y i| ≤ Fintype.card m * (Fintype.card k * x) * √((c *ᵥ y) ⬝ᵥ (R * Rᵀ)⁻¹ *ᵥ (c *ᵥ y)) := by
  obtain ⟨L, Q, hd, hLQ, hQQ, hL, hQ⟩ := exists_frame h
  have h1 : L = c * (W * Qᵀ) := by
    rw [← Matrix.mul_assoc, ← hR, hLQ, Matrix.mul_assoc, hQQ, Matrix.mul_one]
  have h2 : y = (W * Qᵀ) *ᵥ (L⁻¹ *ᵥ (c *ᵥ y)) := by
    have hu : IsUnit c.det := isUnit_iff_ne_zero.2 hc
    have h3 : W * Qᵀ = c⁻¹ * L := by
      rw [h1, ← Matrix.mul_assoc c⁻¹, nonsing_inv_mul _ hu, Matrix.one_mul]
    rw [h3, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc c⁻¹,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hd), Matrix.mul_one, nonsing_inv_mul _ hu, one_mulVec]
  have h4 := (hW.mul hQ.transpose).mulVec (abs_le_sqrt_quad L (c *ᵥ y)) i
  rw [← h2, hL, mul_one] at h4
  exact h4

theorem bd_gram_inv [Fintype m] [DecidableEq m] [Fintype k] {R₀ R : Matrix m k ℝ}
    {h' : Matrix k k ℝ} (h₀ : (R₀ * R₀ᵀ).PosDef) (h : (R * Rᵀ).PosDef) (hR : R₀ = R * h')
    {x y : ℝ} (hx : 0 ≤ x) (hG : Bd (R₀ * R₀ᵀ)⁻¹ (x ^ 2)) (hh : Bd h' y) :
    Bd (R * Rᵀ)⁻¹ (Fintype.card m *
      (Fintype.card m * (Fintype.card k * (Fintype.card k * y)) * x) ^ 2) := by
  obtain ⟨L, Q, hd, hLQ, hQQ, hL, hQ⟩ := exists_frame h
  obtain ⟨L₀, Q₀, hd₀, hLQ₀, hQQ₀, hL₀, hQ₀⟩ := exists_frame h₀
  have hb : Bd (L₀⁻¹)ᵀ x := bd_of_mul_transpose hx fun i => by
    rw [transpose_transpose, ← inv_mul_transpose, hL₀]
    exact (le_abs_self _).trans (hG i i)
  have h1 : L₀ = L * (Q * h' * Q₀ᵀ) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hLQ, ← hR, hLQ₀, Matrix.mul_assoc, hQQ₀,
      Matrix.mul_one]
  have h2 : L⁻¹ = Q * h' * Q₀ᵀ * L₀⁻¹ := by
    have : L⁻¹ * L₀ = Q * h' * Q₀ᵀ := by
      rw [h1, ← Matrix.mul_assoc L⁻¹, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hd), Matrix.one_mul]
    rw [← this, Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hd₀), Matrix.mul_one]
  have h3 := ((hQ.mul hh).mul hQ₀.transpose).mul hb.transpose
  rw [transpose_transpose, ← h2] at h3
  have h4 := h3.transpose.mul h3
  rw [← inv_mul_transpose, hL] at h4
  exact h4.mono (le_of_eq (by ring))

theorem posDef_of_minor [Fintype m] [DecidableEq m] [Fintype k] {R : Matrix m k ℝ}
    {B : Matrix k m ℝ} (h : (R * B).det ≠ 0) : (R * Rᵀ).PosDef := by
  refine PosDef.mul_conjTranspose_self R fun x y hxy => ?_
  have h1 : x ᵥ* (R * B) = y ᵥ* (R * B) := by
    rw [← vecMul_vecMul, ← vecMul_vecMul]; exact congrArg (· ᵥ* B) hxy
  exact vecMul_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h)) h1
end
end CellEstimates
end
end
section
open NumberField Matrix
noncomputable section
namespace CellEstimates
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem entrySupNorm_le_gnorm (g : ArchimedeanComponent₃ F n) (σ : RPl F) :
    entrySupNorm (g σ) ≤ gnorm g ∧ entrySupNorm (g σ)⁻¹ ≤ gnorm g :=
  max_le_iff.1 (le_ciSup (f := fun σ => max (entrySupNorm (g σ)) (entrySupNorm (g σ)⁻¹))
    (Finite.bddAbove_range _) σ)
theorem entries_bounded_gnorm (g : ArchimedeanComponent₃ F n) (σ : RPl F) : Bd (g σ) (gnorm g) :=
  (entries_bounded_entrySupNorm _).mono (entrySupNorm_le_gnorm g σ).1
theorem inv_gnorm (g : ArchimedeanComponent₃ F n) (σ : RPl F) : Bd (g σ)⁻¹ (gnorm g) :=
  (entries_bounded_entrySupNorm _).mono (entrySupNorm_le_gnorm g σ).2
omit [NumberField F] in
theorem gnorm_nonneg (g : ArchimedeanComponent₃ F n) : 0 ≤ gnorm g :=
  Real.iSup_nonneg fun _ => le_max_of_le_left (mnorm_nonneg _)

theorem gnorm_lower [IsTotallyReal F] (hn : 1 ≤ n) (g : ArchimedeanComponent₃ F n) (hg : ∀ σ, (g σ).det ≠ 0) :
    (2 * n : ℝ)⁻¹ ≤ gnorm g := by
  obtain ⟨σ⟩ : Nonempty (RPl F) := inferInstance
  have h := (entries_bounded_gnorm g σ).mul (inv_gnorm g σ) (Sum.inl ⟨0, hn⟩) (Sum.inl ⟨0, hn⟩)
  rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hg σ))] at h
  simp only [one_apply_eq, abs_one, Fintype.card_sum, Fintype.card_fin, Nat.cast_add] at h
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 := gnorm_nonneg g
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  by_contra hc
  push Not at hc
  nlinarith

def scaledBottomRows (c c' : Matrix (Fin n) (Fin n) F) (T : ℕ) (σ : RPl F) :
    Matrix (Fin n) (Fin n ⊕ Fin n) ℝ := fromCols ((T : ℝ) • c.map σ) ((T : ℝ)⁻¹ • c'.map σ)

variable (c c' : Matrix (Fin n) (Fin n) F)
omit [NumberField F] in
theorem det_submatrix_scaledBottomRows {T : ℕ} (hT : 1 ≤ T) (σ : RPl F) (s : Fin n → Fin n ⊕ Fin n) :
    ((scaledBottomRows c c' T σ).submatrix id s).det * (T : ℝ) ^ n =
      σ (minor c c' s) * (T : ℝ) ^ (2 * leftColumnCount s) := by
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  have h1 : (scaledBottomRows c c' T σ).submatrix id s = Matrix.of fun i j =>
      (if (s j).isLeft then (T : ℝ) else (T : ℝ)⁻¹) *
        (σ.mapMatrix ((fromCols c c').submatrix id s)) i j := by
    ext i j
    rcases h : s j with a | a <;> simp [scaledBottomRows, h]
  have h2 : (∏ j, if (s j).isLeft then (T : ℝ) else (T : ℝ)⁻¹) * (T : ℝ) ^ n =
      (T : ℝ) ^ (2 * leftColumnCount s) := by
    have : (T : ℝ) ^ n = ∏ _j : Fin n, (T : ℝ) := by simp
    rw [this, ← Finset.prod_mul_distrib, leftColumnCount, pow_mul, ← Finset.prod_const, Finset.prod_filter]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs
    · ring
    · exact inv_mul_cancel₀ hT0
  rw [h1, det_mul_row, ← RingHom.map_det, minor, ← h2]
  ring

omit [NumberField F] in
theorem scaledBottomRows_eq_lastRows_mul_inv (T : ℕ) {g : ArchimedeanComponent₃ F n} (hg : ∀ σ, (g σ).det ≠ 0) (σ : RPl F) :
    scaledBottomRows c c' T σ = lastRows c c' T g σ * (g σ)⁻¹ := by
  rw [lastRows, Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hg σ)), Matrix.mul_one]
  rfl

omit [NumberField F] in
theorem submatrix_scaledBottomRows (T : ℕ) {g : ArchimedeanComponent₃ F n} (hg : ∀ σ, (g σ).det ≠ 0) (σ : RPl F)
    (s : Fin n → Fin n ⊕ Fin n) :
    (scaledBottomRows c c' T σ).submatrix id s = lastRows c c' T g σ * ((g σ)⁻¹).submatrix id s := by
  rw [scaledBottomRows_eq_lastRows_mul_inv c c' T hg]; rfl

variable {c c'}
omit [NumberField F] in
theorem gram_posDef (hr : ∃ s, minor c c' s ≠ 0) {T : ℕ} (hT : 1 ≤ T) {g : ArchimedeanComponent₃ F n}
    (hg : ∀ σ, (g σ).det ≠ 0) (σ : RPl F) : (gram c c' T g σ).PosDef := by
  obtain ⟨s, hs⟩ := hr
  refine posDef_of_minor (B := ((g σ)⁻¹).submatrix id s) ?_
  rw [← submatrix_scaledBottomRows c c' T hg]
  intro h0
  have := det_submatrix_scaledBottomRows c c' hT σ s
  rw [h0, zero_mul] at this
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  exact mul_ne_zero ((map_ne_zero σ).2 hs) (pow_ne_zero _ hT0) this.symm

theorem minor_le_gram (hr : ∃ s, minor c c' s ≠ 0) {T : ℕ} (hT : 1 ≤ T) {g : ArchimedeanComponent₃ F n}
    (hg : ∀ σ, (g σ).det ≠ 0) (σ : RPl F) (s : Fin n → Fin n ⊕ Fin n) :
    |σ (minor c c' s)| * (T : ℝ) ^ (2 * leftColumnCount s) ≤
      (n.factorial * (2 * n) ^ n) * gnorm g ^ n * (T : ℝ) ^ n * √(gram c c' T g σ).det := by
  have h := abs_det_mul_le (gram_posDef hr hT hg σ) ((inv_gnorm g σ).submatrix id s)
  rw [← submatrix_scaledBottomRows c c' T hg] at h
  have h2 := congrArg abs (det_submatrix_scaledBottomRows c c' hT σ s)
  rw [abs_mul, abs_mul, abs_of_nonneg (a := (T : ℝ) ^ n) (by positivity),
    abs_of_nonneg (a := (T : ℝ) ^ (2 * leftColumnCount s)) (by positivity)] at h2
  rw [← h2]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans (le_of_eq ?_)
  simp only [Fintype.card_fin, Fintype.card_sum, Nat.cast_add, gram]
  rw [← two_mul, mul_pow]; ring

theorem htA_le_htT [IsTotallyReal F] (hr : ∃ s, minor c c' s ≠ 0) {T : ℕ} (hT : 1 ≤ T)
    {g : ArchimedeanComponent₃ F n} (hg : ∀ σ, (g σ).det ≠ 0) :
    htA c c' T ≤ (n.factorial * (2 * n) ^ n) ^ Module.finrank ℚ F *
      gnorm g ^ (n * Module.finrank ℚ F) * (T : ℝ) ^ (n * Module.finrank ℚ F) * htT c c' T g := by
  have h0 := gnorm_nonneg g
  refine (Finset.prod_le_prod₀ (fun σ _ => Real.iSup_nonneg fun s => by positivity)
    fun σ _ => Real.iSup_le (minor_le_gram hr hT hg σ) (by positivity)).trans (le_of_eq ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_realPlaces_eq_finrank₂, htT, mul_pow,
    mul_pow, ← pow_mul, ← pow_mul]

variable (c c')
theorem htB_mul [IsTotallyReal F] {T : ℕ} (hT : 1 ≤ T) :
    htB c c' T * (T : ℝ) ^ (2 * n * Module.finrank ℚ F) = htA c c' T := by
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  rw [pow_mul, ← card_realPlaces_eq_finrank₂, ← Finset.card_univ, ← Finset.prod_const, htB, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [Real.iSup_mul_of_nonneg (by positivity)]
  refine iSup_congr fun s => ?_
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ hT0, ← zpow_natCast]
  congr 2
  push_cast; ring

omit [NumberField F] in
theorem abs_minor_mul_pow_le_iSup (T : ℕ) (σ : RPl F) (s : Fin n → Fin n ⊕ Fin n) :
    |σ (minor c c' s)| * (T : ℝ) ^ (2 * leftColumnCount s) ≤
      ⨆ s, |σ (minor c c' s)| * (T : ℝ) ^ (2 * leftColumnCount s) :=
  le_ciSup (f := fun s => |σ (minor c c' s)| * (T : ℝ) ^ (2 * leftColumnCount s)) (Finite.bddAbove_range _) s

theorem prod_abs_minor_le_height (s : Fin n → Fin n ⊕ Fin n) : ∏ σ : RPl F, |σ (minor c c' s)| ≤ htH c c' :=
  Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun σ _ =>
    le_ciSup (f := fun s => |σ (minor c c' s)|) (Finite.bddAbove_range _) s

theorem minorHeight_le_scaledMinorHeight {T : ℕ} (hT : 1 ≤ T) : htH c c' ≤ htA c c' T := by
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  refine Finset.prod_le_prod₀ (fun σ _ => Real.iSup_nonneg fun s => abs_nonneg _) fun σ _ =>
    Real.iSup_le (fun s => le_trans ?_ (abs_minor_mul_pow_le_iSup c c' T σ s))
      (Real.iSup_nonneg fun s => by positivity)
  exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hT1)

theorem prod_le_htA [IsTotallyReal F] (T : ℕ) (s : Fin n → Fin n ⊕ Fin n) :
    (∏ σ : RPl F, |σ (minor c c' s)|) * (T : ℝ) ^ (2 * leftColumnCount s * Module.finrank ℚ F) ≤
      htA c c' T := by
  rw [pow_mul, ← card_realPlaces_eq_finrank₂, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun σ _ => abs_minor_mul_pow_le_iSup c c' T σ s

omit [NumberField F] in
theorem minor_inl : minor c c' Sum.inl = c.det := rfl
theorem leftColumnCount_inl : leftColumnCount (Sum.inl : Fin n → Fin n ⊕ Fin n) = n := by simp [leftColumnCount]

theorem mixed_le_htA [IsTotallyReal F] (T : ℕ) (σ : RPl F) (s : Fin n → Fin n ⊕ Fin n) :
    |σ (minor c c' s)| * (T : ℝ) ^ (2 * leftColumnCount s) * (htδ c * (T : ℝ) ^ (2 * n * Module.finrank ℚ F)) ≤
      htA c c' T * (|σ c.det| * (T : ℝ) ^ (2 * n)) := by
  classical
  rw [pow_mul _ (2 * n), ← card_realPlaces_eq_finrank₂, ← Finset.card_univ, ← Finset.prod_const, htδ,
    ← Finset.prod_mul_distrib, htA, ← Finset.mul_prod_erase _ _ (Finset.mem_univ σ),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ σ)]
  refine le_trans (le_of_eq (mul_assoc _ _ _).symm) (le_trans ?_ (le_of_eq (mul_right_comm _ _ _)))
  refine mul_le_mul (mul_le_mul_of_nonneg_right (abs_minor_mul_pow_le_iSup c c' T σ s) (by positivity))
    (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun τ _ => ?_)
    (Finset.prod_nonneg fun _ _ => by positivity)
    (mul_nonneg (Real.iSup_nonneg fun s => by positivity) (by positivity))
  have := abs_minor_mul_pow_le_iSup c c' T τ Sum.inl
  rwa [minor_inl, leftColumnCount_inl] at this
end CellEstimates
end
end
section
open NumberField Matrix
noncomputable section
namespace CellEstimates
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {c c' : Matrix (Fin n) (Fin n) F}

theorem szCont : StSzCont := by
  intro F _ _ n P _ pa
  refine ⟨?_, fun p => gnorm_nonneg _⟩
  have hm : Continuous (entrySupNorm : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ → ℝ) :=
    continuous_norm.comp (f := fun A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ =>
      (fun i j => A i j : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℝ)) continuous_id
  have hσ : ∀ σ, Continuous fun p => pa.g p σ := fun σ => (continuous_apply σ).comp pa.g_cont
  have hi : ∀ σ, Continuous fun p => (pa.g p σ)⁻¹ := fun σ => continuous_iff_continuousAt.2 fun p =>
    ContinuousAt.comp (f := fun p => pa.g p σ) (continuousAt_matrix_inv _ (by
      rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (pa.g_unit p σ))) (hσ σ).continuousAt
  have he : (fun p => gnorm (pa.g p)) = fun p =>
      ‖(fun σ => max (entrySupNorm (pa.g p σ)) (entrySupNorm (pa.g p σ)⁻¹) : RPl F → ℝ)‖ := by
    funext p
    refine le_antisymm (Real.iSup_le (fun σ => (le_abs_self _).trans (norm_le_pi_norm
      (fun σ => max (entrySupNorm (pa.g p σ)) (entrySupNorm (pa.g p σ)⁻¹) : RPl F → ℝ) σ)) (norm_nonneg _)) ?_
    refine (pi_norm_le_iff_of_nonneg (gnorm_nonneg _)).2 fun σ => ?_
    rw [Real.norm_of_nonneg (le_max_of_le_left (mnorm_nonneg _))]
    exact max_le_iff.2 (entrySupNorm_le_gnorm _ σ)
  have hg : Continuous fun p => gnorm (pa.g p) := by
    rw [he]
    exact (continuous_pi fun σ => (hm.comp (hσ σ)).max (hm.comp (hi σ))).norm
  exact (hg.add pa.u_cont).add (pa.u_cont.inv₀ fun p => (pa.u_pos p).ne')

omit [NumberField F] in
theorem minor_update (s : Fin n → Fin n ⊕ Fin n) (i : Fin n) (t : Fin n ⊕ Fin n) :
    minor c c' (Function.update s i t) =
      cramer ((fromCols c c').submatrix id s) (fun k => fromCols c c' k t) i := by
  rw [cramer_apply, minor]
  congr 1
  ext k j
  rw [updateCol_apply]
  by_cases h : j = i
  · simp [h]
  · simp [h]

omit [NumberField F] in
theorem exists_minor_left (hr : ∃ s, minor c c' s ≠ 0) (hc : c ≠ 0) :
    ∃ s, minor c c' s ≠ 0 ∧ 1 ≤ leftColumnCount s := by
  obtain ⟨s, hs⟩ := hr
  by_contra h
  apply hc
  ext k j
  have h0 : cramer ((fromCols c c').submatrix id s) (fun k => fromCols c c' k (Sum.inl j)) = 0 := by
    funext i
    rw [← minor_update]
    by_contra hne
    exact h ⟨_, hne, Finset.card_pos.2 ⟨i, by simp⟩⟩
  have h1 := mulVec_cramer ((fromCols c c').submatrix id s) (fun k => fromCols c c' k (Sum.inl j))
  rw [h0, mulVec_zero] at h1
  have h2 := congrFun h1 k
  simp only [Pi.zero_apply, fromCols_apply_inl, Pi.smul_apply, smul_eq_mul] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left hs

omit [NumberField F] in
theorem det_mul_beta (hc : c.det ≠ 0) (i j : Fin n) :
    c.det * (c⁻¹ * c') i j = minor c c' (Function.update Sum.inl i (Sum.inr j)) := by
  rw [minor_update]
  exact congrFun (det_smul_inv_mulVec_eq_cramer c (fun k => c' k j) (isUnit_iff_ne_zero.2 hc)) i

theorem leftColumnCount_update (i j : Fin n) :
    leftColumnCount (Function.update Sum.inl i (Sum.inr j) : Fin n → Fin n ⊕ Fin n) + 1 = n := by
  have : (Finset.univ.filter fun k => ((Function.update Sum.inl i (Sum.inr j) :
      Fin n → Fin n ⊕ Fin n) k).isLeft) = Finset.univ.erase i := by
    ext k
    by_cases h : k = i
    · simp [h]
    · simp [h]
  rw [leftColumnCount, this, Finset.card_erase_add_one (Finset.mem_univ i)]
  simp

theorem beta_le [IsTotallyReal F] (hc : c.det ≠ 0) {T : ℕ} (hT : 1 ≤ T) (σ : RPl F) (i j : Fin n) :
    |σ ((c⁻¹ * c') i j)| / (T : ℝ) ^ 2 * htδ c ≤ htB c c' T := by
  have h := mixed_le_htA c c' T σ (Function.update Sum.inl i (Sum.inr j))
  rw [← det_mul_beta hc, ← htB_mul c c' hT, map_mul, abs_mul] at h
  have hn := leftColumnCount_update i j
  generalize leftColumnCount (Function.update Sum.inl i (Sum.inr j) : Fin n → Fin n ⊕ Fin n) = k at h hn
  have hT0 : (0 : ℝ) < T := by positivity
  have hd : 0 < |σ c.det| := abs_pos.2 ((map_ne_zero σ).2 hc)
  have e : (T : ℝ) ^ (2 * n) = (T : ℝ) ^ (2 * k) * T ^ 2 := by rw [← pow_add, ← hn]; rfl
  rw [e] at h
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right (a := |σ c.det| * (T : ℝ) ^ (2 * k) *
    (T : ℝ) ^ (2 * n * Module.finrank ℚ F)) ?_ (by positivity)
  linarith

omit [NumberField F] in
theorem beta_symm (hs : (c * c'ᵀ).IsSymm) (hc : c.det ≠ 0) : (c⁻¹ * c').IsSymm := by
  have hu : IsUnit c.det := isUnit_iff_ne_zero.2 hc
  have h1 : c' * cᵀ = c * c'ᵀ := by simpa [IsSymm, transpose_mul] using hs
  have h2 : c⁻¹ * (c' * cᵀ) * (c⁻¹)ᵀ = c⁻¹ * (c * c'ᵀ) * (c⁻¹)ᵀ := by rw [h1]
  rw [← Matrix.mul_assoc, Matrix.mul_assoc _ cᵀ, ← transpose_mul, nonsing_inv_mul _ hu,
    transpose_one, Matrix.mul_one, ← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul] at h2
  rw [IsSymm, transpose_mul, h2]

theorem bd_lastRows {σ : RPl F} {x : ℝ} (hx : ∀ i j, |σ (c i j)| ≤ x ∧ |σ (c' i j)| ≤ x) {T : ℕ}
    (hT : 1 ≤ T) (g : ArchimedeanComponent₃ F n) : Bd (lastRows c c' T g σ) (2 * n * (x * T) * gnorm g) := by
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have h : Bd (scaledBottomRows c c' T σ) (x * T) := by
    rintro i (j | j)
    · simp only [scaledBottomRows, fromCols_apply_inl, Matrix.smul_apply, map_apply, smul_eq_mul, abs_mul,
        Nat.abs_cast]
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hx i j).1 (by positivity)
    · simp only [scaledBottomRows, fromCols_apply_inr, Matrix.smul_apply, map_apply, smul_eq_mul, abs_mul, abs_inv,
        Nat.abs_cast]
      rw [mul_comm]
      exact mul_le_mul (hx i j).2 ((inv_le_one_of_one_le₀ hT1).trans hT1) (by positivity)
        ((abs_nonneg _).trans (hx i j).2)
  refine (h.mul (entries_bounded_gnorm g σ)).mono (le_of_eq ?_)
  simp [two_mul]

theorem bd_gram_inv' (hr : ∃ s, minor c c' s ≠ 0) {σ : RPl F} {x : ℝ} (hx : 0 ≤ x)
    (h₀ : entrySupNorm (gram c c' 1 (fun _ => 1) σ)⁻¹ ≤ x ^ 2) {T : ℕ} (hT : 1 ≤ T) {g : ArchimedeanComponent₃ F n}
    (hg : ∀ σ, (g σ).det ≠ 0) :
    Bd (gram c c' T g σ)⁻¹ (n * (n * (2 * n * (2 * n * (gnorm g * T))) * x) ^ 2) := by
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  have hb : Bd ((g σ)⁻¹ * diagonal (Sum.elim (fun _ => (T : ℝ)⁻¹) fun _ => (T : ℝ)))
      (gnorm g * T) := by
    intro i j
    rw [mul_diagonal, abs_mul]
    refine mul_le_mul (inv_gnorm g σ i j) ?_ (abs_nonneg _) (gnorm_nonneg g)
    rcases j with j | j
    · simpa using (inv_le_one_of_one_le₀ hT1).trans hT1
    · simp
  have := bd_gram_inv (gram_posDef hr le_rfl (g := fun _ => 1) (by simp) σ) (gram_posDef hr hT hg σ)
    (by
      rw [← Matrix.mul_assoc, ← scaledBottomRows_eq_lastRows_mul_inv c c' T hg]
      ext i j
      rcases j with j | j <;> simp [lastRows, scaledBottomRows, mul_diagonal] <;> field_simp)
    hx ((entries_bounded_entrySupNorm _).mono h₀) hb
  simpa [two_mul, gram] using this

theorem y_le_realPlaceEuclideanNorm (hr : ∃ s, minor c c' s ≠ 0) {σ : RPl F} {x : ℝ}
    (hx : ∀ i j, |σ (c i j)| ≤ x ∧ |σ (c' i j)| ≤ x) {T : ℕ} (hT : 1 ≤ T) {g : ArchimedeanComponent₃ F n}
    (hg : ∀ σ, (g σ).det ≠ 0) (y : Fin n → F) (i : Fin n) :
    |σ (y i)| ≤ n * (2 * n * (2 * n * (x * T) * gnorm g)) * realPlaceEuclideanNorm c c' T g y σ := by
  have := abs_le_of_factor (c := 1) (gram_posDef hr hT hg σ) (by simp) (Matrix.one_mul _).symm
    (bd_lastRows hx hT g) (fun i => σ (y i)) i
  simpa [two_mul, gram, realPlaceEuclideanNorm] using this

theorem y_le_realPlaceEuclideanNorm_B (hc : c.det ≠ 0) {σ : RPl F} {T : ℕ} (hT : 1 ≤ T) {z : ℝ} (hz : 1 ≤ z)
    (hβ : ∀ i j, |σ ((c⁻¹ * c') i j)| / (T : ℝ) ^ 2 ≤ z) {g : ArchimedeanComponent₃ F n}
    (hg : ∀ σ, (g σ).det ≠ 0) (y : Fin n → F) (i : Fin n) :
    |σ (y i)| ≤ n * (2 * n * (2 * n * (T * z) * gnorm g)) * realPlaceEuclideanNorm c c' T g (-(c *ᵥ y)) σ := by
  have hT0 : (0 : ℝ) < T := by positivity
  have hb : Bd (fromCols ((T : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
      ((T : ℝ)⁻¹ • (c⁻¹ * c').map σ)) (T * z) := by
    rintro i (j | j)
    · simp only [fromCols_apply_inl, Matrix.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ hz) hT0.le
      rw [one_apply]; split_ifs <;> simp
    · simp only [fromCols_apply_inr, Matrix.smul_apply, map_apply, smul_eq_mul, abs_mul, abs_inv,
        Nat.abs_cast]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hβ i j) hT0.le)
      field_simp
  have hd : (c.map σ).det ≠ 0 := by
    have := RingHom.map_det σ c
    rw [RingHom.mapMatrix_apply] at this
    rw [← this]; exact (map_ne_zero σ).2 hc
  have := abs_le_of_factor (c := c.map σ) (gram_posDef ⟨Sum.inl, hc⟩ hT hg σ) hd (by
      rw [← Matrix.mul_assoc, mul_fromCols, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
        ← Matrix.map_mul, ← Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hc),
        Matrix.one_mul, lastRows])
    (hb.mul (entries_bounded_gnorm g σ)) (fun i => -σ (y i)) i
  have e : (c.map σ *ᵥ fun i => -σ (y i)) = fun i => σ ((-(c *ᵥ y)) i) := by
    funext k
    simp [mulVec, dotProduct, map_sum]
  rw [e, abs_neg] at this
  simpa [two_mul, gram, realPlaceEuclideanNorm] using this
end CellEstimates
end
end
section
open NumberField Matrix
noncomputable section
namespace CellEstimates
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {c c' : Matrix (Fin n) (Fin n) F}
  {S : Finset (FinitePrime F)} {e : 𝓞 F}

def Clears (e : 𝓞 F) (c c' : Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ i j, (∃ a : 𝓞 F, (a : F) = e * c i j) ∧ ∃ a : 𝓞 F, (a : F) = e * c' i j

omit [NumberField F] in
theorem Clears.minor_int (h : Clears e c c') (s : Fin n → Fin n ⊕ Fin n) :
    ∃ a : 𝓞 F, (a : F) = (e : F) ^ n * minor c c' s := by
  have : ∀ i j, ∃ a : 𝓞 F, (a : F) = e * (fromCols c c').submatrix id s i j := fun i j => by
    rcases hs : s j with t | t
    · simpa [hs] using (h i t).1
    · simpa [hs] using (h i t).2
  choose M hM using this
  refine ⟨(Matrix.of M).det, ?_⟩
  have h1 : (algebraMap (𝓞 F) F).mapMatrix (Matrix.of M) = (e : F) • (fromCols c c').submatrix id s := by
    ext i j; exact hM i j
  rw [RingOfIntegers.coe_eq_algebraMap, RingHom.map_det, h1, det_smul, Fintype.card_fin, minor]

omit [NumberField F] in
theorem Clears.one (h : Clears e c c') : Clears e c 1 := fun i j => ⟨(h i j).1, by
  rw [one_apply]; split_ifs
  · exact ⟨e, by simp⟩
  · exact ⟨0, by simp⟩⟩

theorem nrm_of_eq [IsTotallyReal F] {a : 𝓞 F} {x : F} (h : (a : F) = (e : F) ^ n * x) :
    nrm a = nrm e ^ n * ∏ σ : RPl F, |σ x| := by
  rw [nrm_eq_prod, nrm_eq_prod, h, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  simp [abs_mul, abs_pow]

omit [NumberField F] in
theorem ne_zero_of_eq (he : e ≠ 0) {a : 𝓞 F} {x : F} (h : (a : F) = (e : F) ^ n * x) (hx : x ≠ 0) :
    a ≠ 0 := by
  rintro rfl
  exact mul_ne_zero (pow_ne_zero _ (RingOfIntegers.coe_ne_zero_iff.2 he)) hx (by simpa using h.symm)

theorem Clears.prod_ge [IsTotallyReal F] (h : Clears e c c') (he : e ≠ 0)
    {s : Fin n → Fin n ⊕ Fin n} (hs : minor c c' s ≠ 0) :
    (nrm e ^ n)⁻¹ ≤ ∏ σ : RPl F, |σ (minor c c' s)| := by
  obtain ⟨a, ha⟩ := h.minor_int s
  have := one_le_nrm (ne_zero_of_eq he ha hs)
  rw [nrm_of_eq ha] at this
  rwa [inv_le_iff_one_le_mul₀' (pow_pos (nrm_pos he) _)]

theorem Clears.exists_den [IsTotallyReal F] (h : Clears e c c') (he : e ≠ 0) (hc : c.det ≠ 0) :
    ∃ a : 𝓞 F, a ≠ 0 ∧ nrm a = nrm e ^ n * htδ c ∧
      ∀ i j, ∃ b : 𝓞 F, (b : F) = a * (c⁻¹ * c') i j := by
  obtain ⟨a, ha⟩ := h.minor_int Sum.inl
  rw [minor_inl] at ha
  refine ⟨a, ne_zero_of_eq he ha hc, nrm_of_eq ha, fun i j => ?_⟩
  rw [ha, mul_assoc, det_mul_beta hc]
  exact h.minor_int _

theorem Clears.den [IsTotallyReal F] (h : Clears e c c') (he : e ≠ 0) (hc : c.det ≠ 0) :
    den S (c⁻¹ * c') ≠ ⊥ ∧ (Ideal.absNorm (den S (c⁻¹ * c')) : ℝ) ≤ nrm e ^ n * htδ c := by
  obtain ⟨a, ha, hn, hb⟩ := h.exists_den he hc
  have hm : a ∈ CellEstimates.den S (c⁻¹ * c') := fun i j => by
    obtain ⟨b, hb⟩ := hb i j
    rw [← hb]; exact coe_ringOfIntegers_mem_sIntegerRing b
  exact ⟨fun h0 => ha (by simpa [h0] using hm), hn ▸ absNorm_le_nrm ha hm⟩

theorem inv_absValue_le_norm [IsTotallyReal F] (v : FinitePrime F) {a : 𝓞 F} (ha : a ≠ 0) :
    (finitePlaceAbs₂ v (a : F))⁻¹ ≤ nrm a := by
  have h0 : (a : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 ha
  have h := product_formula {v} h0
  rw [← nrm_eq_prod, Finset.prod_singleton] at h
  rw [inv_le_iff_one_le_mul₀ (finitePlaceAbs₂_pos v h0), ← h]
  exact mul_le_of_le_one_right (mul_nonneg (nrm_nonneg _) (finitePlaceAbs₂_nonneg _ _))
    (finiteAbsOutside_le_one (coe_ringOfIntegers_mem_sIntegerRing a) h0)

theorem Clears.absValue_inv_mul_entry_le [IsTotallyReal F] (h : Clears e c c') (he : e ≠ 0) (hc : c.det ≠ 0)
    (v : FinitePrime F) (i j : Fin n) : finitePlaceAbs₂ v ((c⁻¹ * c') i j) ≤ nrm e ^ n * htδ c := by
  obtain ⟨a, ha, hn, hb⟩ := h.exists_den he hc
  obtain ⟨b, hb⟩ := hb i j
  have h0 : (a : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 ha
  have : (c⁻¹ * c') i j = (a : F)⁻¹ * b := by rw [hb]; field_simp
  rw [this, finitePlaceAbs₂_mul, finitePlaceAbs₂_inv, ← hn]
  exact (mul_le_of_le_one_right (inv_nonneg.2 (finitePlaceAbs₂_nonneg _ _)) (finitePlaceAbs₂_int_le_one v b)).trans
    (inv_absValue_le_norm v ha)

theorem Clears.abs_finite_det [IsTotallyReal F] (h : Clears e c c') (he : PrimeTo S e) (hc : c.det ≠ 0) :
    (finiteAbsOutside S c.det)⁻¹ ≤ htδ c := by
  obtain ⟨a, ha⟩ := h.minor_int Sum.inl
  rw [minor_inl] at ha
  rw [← eq_inv_of_mul_eq_one_left (product_formula S hc)]
  refine mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => finitePlaceAbs₂_nonneg _ _) fun v hv => ?_)
  have := finitePlaceAbs₂_int_le_one v a
  rwa [ha, finitePlaceAbs₂_mul, finitePlaceAbs₂_pow, he.absValue_eq_one_of_primeTo hv, one_pow, one_mul] at this

theorem summable_minorHeight_rpow_neg [IsTotallyReal F] {𝓛 : Type} (fr : Frames S n 𝓛) {c₀ : ℝ} (h₀ : 0 < c₀)
    (hH : ∀ L, c₀ ≤ htH (fr.c L) (fr.c' L)) :
    Summable fun L => htH (fr.c L) (fr.c' L) ^ (-(2 * n ^ 2 * Module.finrank ℚ F + 1 : ℝ)) := by
  set t : ℝ := 2 * n ^ 2 * Module.finrank ℚ F + 1 with ht
  have ht0 : 0 < t := by positivity
  obtain ⟨C, -, hC⟩ := tsum_lattice_le (F := F) (Fin n × (Fin n ⊕ Fin n)) (t := t) (by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum, ht]; push_cast; nlinarith)
  set m := Ideal.absNorm (Ideal.span {fr.e₁})
  have hm : 1 ≤ m := by
    have := one_le_nrm fr.e₁_prime.1
    rw [nrm_eq_absNorm] at this; exact_mod_cast this
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {fr.e₁}))
  have hk' : (k : F) * fr.e₁ = m := by
    have := congrArg (algebraMap (𝓞 F) F) hk
    rwa [map_mul, map_natCast] at this
  let φ : 𝓛 → {y : Fin n × (Fin n ⊕ Fin n) → F // ∀ i, ∃ a : 𝓞 F, (a : F) = m * y i} := fun L =>
    ⟨fun i => fromCols (fr.c L) (fr.c' L) i.1 i.2, by
      rintro ⟨i, j | j⟩
      · obtain ⟨a, ha⟩ := (fr.int L i j).1
        exact ⟨k * a, by simp [ha, ← hk', mul_assoc]⟩
      · obtain ⟨a, ha⟩ := (fr.int L i j).2
        exact ⟨k * a, by simp [ha, ← hk', mul_assoc]⟩⟩
  have hφ : Function.Injective φ := fun L L' h => fr.inj (by
    have h' := congrArg Subtype.val h
    refine Prod.ext ?_ ?_
    · ext i j; exact congrFun h' (i, Sum.inl j)
    · ext i j; exact congrFun h' (i, Sum.inr j))
  set K : ℝ := c₀⁻¹ + m * |fr.Cfr|
  have hK : 0 < K := by positivity
  refine Summable.of_nonneg_of_le (fun L => Real.rpow_nonneg (h₀.le.trans (hH L)) _) (fun L => ?_)
    ((((hC m hm).1).comp_injective hφ).mul_left (K ^ t))
  have hp : 0 < htH (fr.c L) (fr.c' L) := h₀.trans_le (hH L)
  have h1 : ‖(fun i (σ : RPl F) => σ ((φ L).1 i) : Fin n × (Fin n ⊕ Fin n) → RPl F → ℝ)‖ ≤
      |fr.Cfr| * htH (fr.c L) (fr.c' L) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun σ =>
        le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self _) hp.le)
    rcases i with ⟨i, j | j⟩
    · exact (fr.red₁ L σ i j).1
    · exact (fr.red₁ L σ i j).2
  have h2 : 1 ≤ c₀⁻¹ * htH (fr.c L) (fr.c' L) := by
    rw [inv_mul_eq_div, one_le_div h₀]; exact hH L
  have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) m)
  have h4 := Real.rpow_le_rpow_of_nonpos (z := -t) (by positivity)
    (show 1 + m * ‖(fun i (σ : RPl F) => σ ((φ L).1 i) : Fin n × (Fin n ⊕ Fin n) → RPl F → ℝ)‖ ≤
      K * htH (fr.c L) (fr.c' L) by simp only [K]; nlinarith) (by linarith)
  rw [Real.mul_rpow hK.le hp.le] at h4
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hK.le t))
  rw [← mul_assoc, ← Real.rpow_add hK]; simp
end CellEstimates
end
end
section
open NumberField Matrix
noncomputable section
namespace CellEstimates

theorem lemma41 : StLemma41 := by
  intro F _ _ _ S n 𝓛 fr hn
  have hcl : ∀ L, Clears fr.e₁ (fr.c L) (fr.c' L) := fr.int
  have he := fr.e₁_prime.1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨E, hE⟩ : ∃ E, E = nrm fr.e₁ ^ n := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := hE ▸ one_le_pow₀ (one_le_nrm he)
  have hE0 : 0 < E := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = |fr.Cfr| := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := hx ▸ abs_nonneg _
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (n.factorial * (2 * n) ^ n) ^ Module.finrank ℚ F := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨C, hC1, hCK, hCE, hCx, hCE'⟩ : ∃ C : ℝ, 1 ≤ C ∧ K ≤ C ∧ E ≤ C ∧ 4 * n ^ 4 * x ≤ C ∧
      4 * n ^ 4 * E ≤ C := by
    have h1 : 0 ≤ 4 * (n : ℝ) ^ 4 * x := by positivity
    have h2 : 0 ≤ 4 * (n : ℝ) ^ 4 * E := by positivity
    exact ⟨1 + K + E + 4 * n ^ 4 * x + 4 * n ^ 4 * E, by linarith, by linarith, by linarith,
      by linarith, by linarith⟩
  have h34 : (n : ℝ) ^ 3 ≤ n ^ 4 := pow_le_pow_right₀ hn1 (by norm_num)
  have hmin : ∀ L s, minor (fr.c L) (fr.c' L) s ≠ 0 →
      E⁻¹ ≤ ∏ σ : RPl F, |σ (minor (fr.c L) (fr.c' L) s)| := fun L s hs =>
    hE ▸ (hcl L).prod_ge he hs
  have hH : ∀ L, E⁻¹ ≤ htH (fr.c L) (fr.c' L) := fun L => by
    obtain ⟨s, hs⟩ := fr.rank L
    exact (hmin L s hs).trans (prod_abs_minor_le_height _ _ s)
  have hH0 : ∀ L, 0 < htH (fr.c L) (fr.c' L) := fun L => (inv_pos.2 hE0).trans_le (hH L)
  have hδ : ∀ L, (fr.c L).det ≠ 0 → E⁻¹ ≤ htδ (fr.c L) := fun L h => hmin L Sum.inl h
  have hδ0 : ∀ L, 0 ≤ htδ (fr.c L) := fun L => Finset.prod_nonneg fun _ _ => abs_nonneg _
  have hδB : ∀ L T, 1 ≤ T → htδ (fr.c L) ≤ htB (fr.c L) (fr.c' L) T := fun L T hT => by
    have h := prod_le_htA (fr.c L) (fr.c' L) T Sum.inl
    rw [leftColumnCount_inl, ← htB_mul _ _ hT] at h
    exact le_of_mul_le_mul_right h (by positivity)
  have hred : ∀ L (σ : RPl F) i j, |σ (fr.c L i j)| ≤ x * htH (fr.c L) (fr.c' L) ∧
      |σ (fr.c' L i j)| ≤ x * htH (fr.c L) (fr.c' L) := fun L σ i j => by
    have : fr.Cfr * htH (fr.c L) (fr.c' L) ≤ x * htH (fr.c L) (fr.c' L) :=
      mul_le_mul_of_nonneg_right (hx ▸ le_abs_self _) (hH0 L).le
    exact ⟨(fr.red₁ L σ i j).1.trans this, (fr.red₁ L σ i j).2.trans this⟩
  have hβ : ∀ L (T : ℕ) (σ : RPl F) i j, 1 ≤ T → (fr.c L).det ≠ 0 →
      |σ (((fr.c L)⁻¹ * fr.c' L) i j)| / (T : ℝ) ^ 2 ≤ E * htB (fr.c L) (fr.c' L) T := by
    intro L T σ i j hT hc
    rw [← inv_mul_le_iff₀ hE0, mul_comm]
    exact (mul_le_mul_of_nonneg_left (hδ L hc) (by positivity)).trans (beta_le hc hT σ i j)
  have hyn : ∀ L T (g : ArchimedeanComponent₃ F n) y σ, 0 ≤ realPlaceEuclideanNorm (fr.c L) (fr.c' L) T g y σ :=
    fun _ _ _ _ _ => Real.sqrt_nonneg _
  have hTn : ∀ L T (g : ArchimedeanComponent₃ F n), 0 ≤ htT (fr.c L) (fr.c' L) T g :=
    fun _ _ _ => Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
  have hAT : ∀ L (T : ℕ) (g : ArchimedeanComponent₃ F n), 1 ≤ T → (∀ σ, (g σ).det ≠ 0) →
      htA (fr.c L) (fr.c' L) T ≤ C * gnorm g ^ (n * Module.finrank ℚ F) *
        (T : ℝ) ^ (n * Module.finrank ℚ F) * htT (fr.c L) (fr.c' L) T g := by
    intro L T g hT hg
    refine (htA_le_htT (fr.rank L) hT hg).trans ?_
    have := gnorm_nonneg g
    have := hTn L T g
    rw [← hK]; gcongr
  refine ⟨min E⁻¹ (2 * n : ℝ)⁻¹, C,
    { c₀_pos := lt_min (inv_pos.2 hE0) (by positivity)
      one_le_C := hC1
      gnorm_ge := fun g hg => (min_le_right _ _).trans (gnorm_lower hn g hg)
      H_ge := fun L => (min_le_left _ _).trans (hH L)
      H_le_A := fun L T hT => minorHeight_le_scaledMinorHeight _ _ hT
      A_ge := ?_
      H_le_B := fun L T hT => (minorHeight_le_scaledMinorHeight _ _ hT).trans (htB_mul _ _ hT).ge
      δ_ge := fun L h => (min_le_left _ _).trans (hδ L h)
      δ_le_B := hδB
      δ_le_H := fun L => prod_abs_minor_le_height (fr.c L) (fr.c' L) Sum.inl
      gram_pos := fun L T g σ hT hg => gram_posDef (fr.rank L) hT hg σ
      A_le_T := hAT
      B_le_T := ?_
      gram_le := ?_
      y_le := ?_
      summable := summable_minorHeight_rpow_neg fr (inv_pos.2 hE0) hH
      β_symm := fun L h => beta_symm (fr.symm L) h
      den_ne := fun L h => ((hcl L).den he h).1
      den_le := fun L h => ((hcl L).den he h).2.trans
        (mul_le_mul_of_nonneg_right (hE ▸ hCE) (hδ0 L))
      abs_finite_det := fun L h => ⟨finiteAbsOutside_pos h, ((hcl L).abs_finite_det fr.e₁_prime h).trans
        (le_mul_of_one_le_left (hδ0 L) hC1)⟩
      at_S := fun L h v _ i j => ⟨((hcl L).absValue_inv_mul_entry_le he h v i j).trans
          (mul_le_mul_of_nonneg_right (hE ▸ hCE) (hδ0 L)), ?_⟩
      β_le := fun L T σ i j hT h => (hβ L T σ i j hT h).trans
        (mul_le_mul_of_nonneg_right hCE ((hδ0 L).trans (hδB L T hT)))
      y_le_B := ?_ }⟩
  · intro L T hT hL
    obtain ⟨s, hs, h1⟩ := exists_minor_left (fr.rank L) (fr.ne_X L hL)
    refine le_trans ?_ (prod_le_htA _ _ T s)
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
    exact mul_le_mul ((min_le_left _ _).trans (hmin L s hs))
      (pow_le_pow_right₀ hT1 (Nat.mul_le_mul_right _ (by omega))) (by positivity)
      (Finset.prod_nonneg fun _ _ => abs_nonneg _)
  · intro L T g hT hg
    have h := hAT L T g hT hg
    rw [← htB_mul _ _ hT, mul_assoc 2, two_mul, pow_add, ← mul_assoc, mul_right_comm (C * _)] at h
    exact le_of_mul_le_mul_right h (by positivity)
  · intro L T g σ hT hg
    have hg0 := gnorm_nonneg g
    have hh := (hH0 L).le
    have hb := bd_lastRows (hred L σ) hT g
    have h1 := hb.mul hb.transpose
    have h2 := bd_gram_inv' (fr.rank L) (σ := σ) (mul_nonneg hx0 hh)
      ((fr.red₂ L σ).trans (le_of_eq (by rw [hx, mul_pow, mul_pow, sq_abs]))) hT hg
    have h3 : (4 * n ^ 4 * x * htH (fr.c L) (fr.c' L) * T * gnorm g) ^ 2 ≤
        (C * htH (fr.c L) (fr.c' L) * T * gnorm g) ^ 2 := by gcongr
    obtain ⟨w, hw⟩ : ∃ w, w = (x * htH (fr.c L) (fr.c' L) * T * gnorm g) ^ 2 := ⟨_, rfl⟩
    have hw0 : 0 ≤ w := hw ▸ sq_nonneg _
    have h4 : (4 * n ^ 4 * x * htH (fr.c L) (fr.c' L) * T * gnorm g) ^ 2 = 16 * n ^ 8 * w := by
      rw [hw]; ring
    have h38 : (n : ℝ) ^ 3 ≤ n ^ 8 := pow_le_pow_right₀ hn1 (by norm_num)
    have h78 : (n : ℝ) ^ 7 ≤ n ^ 8 := pow_le_pow_right₀ hn1 (by norm_num)
    have h3p : (0 : ℝ) ≤ n ^ 3 := by positivity
    constructor
    · refine (Bd.mono h1 (le_trans ?_ (h4.ge.trans h3))).mnorm_le (sq_nonneg _)
      refine le_trans (le_of_eq (b := 8 * n ^ 3 * w) ?_)
        (mul_le_mul_of_nonneg_right (by linarith) hw0)
      simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, hw]; ring
    · refine (Bd.mono h2 (le_trans ?_ (h4.ge.trans h3))).mnorm_le (sq_nonneg _)
      refine le_trans (le_of_eq (b := 16 * n ^ 7 * w) ?_)
        (mul_le_mul_of_nonneg_right (by linarith) hw0)
      rw [hw]; ring
  · intro L T g y σ i hT hg
    have hg0 := gnorm_nonneg g
    have hh := (hH0 L).le
    refine (y_le_realPlaceEuclideanNorm (fr.rank L) (hred L σ) hT hg y i).trans
      (mul_le_mul_of_nonneg_right ?_ (hyn _ _ _ _ _))
    have h1 : 4 * n ^ 3 * x ≤ C := le_trans (by gcongr) hCx
    refine le_trans (le_of_eq (b := 4 * n ^ 3 * x * htH (fr.c L) (fr.c' L) * T * gnorm g)
      (by ring)) (by gcongr)
  · have := (hcl L).one.absValue_inv_mul_entry_le he h v i j
    rw [Matrix.mul_one] at this
    exact this.trans (mul_le_mul_of_nonneg_right (hE ▸ hCE) (hδ0 L))
  · intro L T g y σ i hT hg hc
    have hg0 := gnorm_nonneg g
    have hB0 := (hδ0 L).trans (hδB L T hT)
    have hz : 1 ≤ E * htB (fr.c L) (fr.c' L) T := by
      rw [← inv_mul_le_iff₀ hE0, mul_one]; exact (hδ L hc).trans (hδB L T hT)
    have h := y_le_realPlaceEuclideanNorm_B hc hT hz (fun i j => hβ L T σ i j hT hc) hg y i
    have hT0 : (0 : ℝ) < T := by positivity
    have h1 : 4 * n ^ 3 * E ≤ C := le_trans (by gcongr) hCE'
    have := hyn L T g (-(fr.c L *ᵥ y)) σ
    rw [div_le_iff₀ hT0]
    refine h.trans (le_trans (le_of_eq (b := 4 * n ^ 3 * E * htB (fr.c L) (fr.c' L) T * gnorm g *
      realPlaceEuclideanNorm (fr.c L) (fr.c' L) T g (-(fr.c L *ᵥ y)) σ * T) (by ring)) (by gcongr))
end CellEstimates
end
end
section
open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
noncomputable section
namespace CellEstimates
variable {F : Type} [Field F] [NumberField F]

theorem dir_prod [IsTotallyReal F] (x : 𝓞 F) : ∏ w : InfinitePlace F, w (x : F) = nrm x := by
  have h := prod_eq_abs_norm (x : F)
  simp only [IsTotallyReal.mult_eq, pow_one] at h
  rw [h, ← Algebra.coe_norm_int, nrm]
  simp

theorem dir_card [IsTotallyReal F] :
    (Fintype.card (InfinitePlace F) : ℝ) = Module.finrank ℚ F := by
  have h := sum_mult_eq (K := F)
  simp only [IsTotallyReal.mult_eq, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h
  exact_mod_cast h

omit [NumberField F] in
theorem dir_nrm_unit (u : (𝓞 F)ˣ) (x : 𝓞 F) : nrm ((u : 𝓞 F) * x) = nrm x := by
  have h : IsUnit (Algebra.norm ℤ (u : 𝓞 F)) := u.isUnit.map _
  rcases Int.isUnit_iff.1 h with h | h <;> simp [nrm, h]

open Classical in
theorem dir_lattice : ∃ R : ℝ, 0 ≤ R ∧ ∀ x : logSpace F, ∃ u : (𝓞 F)ˣ,
    ‖x + logEmbedding F (Additive.ofMul u)‖ ≤ R := by
  classical
  let b := (basisUnitLattice F).ofZLatticeBasis ℝ (unitLattice F)
  refine ⟨∑ i, ‖b i‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun x => ?_⟩
  have hm : (-(ZSpan.floor b x : logSpace F)) ∈ unitLattice F := by
    rw [← (basisUnitLattice F).ofZLatticeBasis_span ℝ]
    exact neg_mem (ZSpan.floor b x).2
  obtain ⟨u, -, hu⟩ := hm
  refine ⟨u.toMul, ?_⟩
  have : logEmbedding F (Additive.ofMul u.toMul) = -(ZSpan.floor b x : logSpace F) := hu
  rw [this, ← sub_eq_add_neg]
  exact ZSpan.norm_fract_le b x

theorem dir_log [IsTotallyReal F] : ∃ R : ℝ, 0 ≤ R ∧ ∀ D : 𝓞 F, D ≠ 0 → ∃ u : (𝓞 F)ˣ,
    ∀ w : InfinitePlace F, |Real.log (w (((u : 𝓞 F) * D : 𝓞 F) : F)) -
      Real.log (nrm D) / Module.finrank ℚ F| ≤ R := by
  classical
  obtain ⟨R, hR, h⟩ := dir_lattice (F := F)
  refine ⟨R + Fintype.card {w : InfinitePlace F // w ≠ w₀} * R, by positivity, fun D hD => ?_⟩
  obtain ⟨u, hu⟩ := h fun w => Real.log (w.1 (D : F)) - Real.log (nrm D) / Module.finrank ℚ F
  refine ⟨u, ?_⟩
  set f : InfinitePlace F → ℝ := fun w => Real.log (w (((u : 𝓞 F) * D : 𝓞 F) : F)) -
      Real.log (nrm D) / Module.finrank ℚ F with hf
  have hDF : (D : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 hD
  have huF : ((u : 𝓞 F) : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 u.ne_zero
  have huD : (((u : 𝓞 F) * D : 𝓞 F) : F) ≠ 0 :=
    RingOfIntegers.coe_ne_zero_iff.2 (mul_ne_zero u.ne_zero hD)
  have h1 : ∀ w : {w : InfinitePlace F // w ≠ w₀}, |f w.1| ≤ R := by
    intro w
    have := (norm_le_pi_norm _ w).trans hu
    rw [Pi.add_apply, logEmbedding_component, IsTotallyReal.mult_eq, Real.norm_eq_abs] at this
    have e : w.1 (((u : 𝓞 F) * D : 𝓞 F) : F) = w.1 ((u : 𝓞 F) : F) * w.1 (D : F) := by
      rw [← map_mul]; simp
    refine le_of_eq_of_le (congrArg _ ?_) this
    simp only [hf]
    rw [e, Real.log_mul (pos_iff.2 huF).ne' (pos_iff.2 hDF).ne']
    simp only [Nat.cast_one, one_mul]
    change _ = _ + Real.log (w.1 ((u : 𝓞 F) : F))
    ring
  have hd : (Module.finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have h2 : ∑ w, f w = 0 := by
    simp only [hf, Finset.sum_sub_distrib]
    rw [← Real.log_prod fun w _ => (pos_iff.2 huD).ne', dir_prod, dir_nrm_unit,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, dir_card]
    field_simp
    ring
  intro w
  change |f w| ≤ _
  by_cases hw : w = w₀
  · subst hw
    rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀] at h2
    have : f w₀ = -∑ w : {w : InfinitePlace F // w ≠ w₀}, f w.1 := by linarith
    rw [this, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ R fun w _ => h1 w).trans ?_
    rw [nsmul_eq_mul, Finset.card_univ]
    linarith
  · have := h1 ⟨w, hw⟩
    have h3 : (0 : ℝ) ≤ Fintype.card {w : InfinitePlace F // w ≠ w₀} * R := by positivity
    linarith

theorem dirichlet : StDirichlet := by
  intro F _ _ _
  obtain ⟨R, hR, h⟩ := dir_log (F := F)
  refine ⟨Real.exp R, Real.one_le_exp hR, fun D hD => ?_⟩
  obtain ⟨u, hu⟩ := h D hD
  refine ⟨u, fun σ => ?_⟩
  have huD : (((u : 𝓞 F) * D : 𝓞 F) : F) ≠ 0 :=
    RingOfIntegers.coe_ne_zero_iff.2 (mul_ne_zero u.ne_zero hD)
  have h1 := hu (InfinitePlace.mk (Complex.ofRealHom.comp σ))
  have e : ∀ x : F, InfinitePlace.mk (Complex.ofRealHom.comp σ) x = |σ x| := fun x => by
    rw [InfinitePlace.apply]; simp
  have hpos : 0 < |σ (((u : 𝓞 F) * D : 𝓞 F) : F)| := by
    rw [← e]; exact pos_iff.2 huD
  have hN : 0 < nrm D := by
    rw [← dir_prod]
    exact Finset.prod_pos fun w _ => pos_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 hD)
  rw [e, abs_le] at h1
  rw [dir_nrm_unit, Real.rpow_def_of_pos hN, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_log hpos, Real.exp_le_exp, Real.exp_le_exp, ← div_eq_mul_inv]
  constructor <;> linarith [h1.1, h1.2]
end CellEstimates
end
end
