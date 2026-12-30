import Gln.AbelianVarieties.MumfordTate.TateForms.Lattices.IntegralFrames.ShortSystemProjection

open Matrix

namespace MumfordTateTateForms

variable {n : ℕ}

theorem exists_short_symplectic_pair_orthogonal {E v : Mat ℤ n} {H B K : ℝ} (hE : Eᵀ = -E) (hU : IsUnit E)
    (hv : v.det ≠ 0) (hH : 0 ≤ H) (hM : ∀ i j, |((vᵀ * E * v) i j : ℝ)| ≤ H) (hB0 : 0 ≤ B)
    {e f : ℕ → Fin n → ℤ} {k : ℕ} (hs : isSymplecticSystem E e f k) (hk : k + k < n)
    (hB : ∀ i < k, columnCoordinateSize v (e i) ≤ B ∧ columnCoordinateSize v (f i) ≤ B)
    (hK : (n : ℝ) * (1 + 2 * k * H * B ^ 2) ≤ K) :
    ∃ a b : Fin n → ℤ, (∀ j < k, integerMatrixBilinForm E a (e j) = 0 ∧ integerMatrixBilinForm E a (f j) = 0 ∧
      integerMatrixBilinForm E b (e j) = 0 ∧ integerMatrixBilinForm E b (f j) = 0) ∧ integerMatrixBilinForm E a b = 1 ∧
      columnCoordinateSize v a ≤ K ∧ columnCoordinateSize v b ≤ (n + n) * (1 + (n + n) * (H * K * K)) * K := by
  have hfac : 0 ≤ 1 + 2 * (k : ℝ) * H * B ^ 2 := by
    have : 0 ≤ 2 * (k : ℝ) * H * B ^ 2 :=
      mul_nonneg (mul_nonneg (by positivity) hH) (by positivity)
    linarith
  have hKj : ∀ j, columnCoordinateSize v (symplecticComplementProjection E e f k (shortGenerators₂ v j)) ≤ K := fun j =>
    (columnCoordinateSize_complementProjection_le hv hM hH hB0 hB _).trans
      ((mul_le_mul_of_nonneg_right (columnCoordinateSize_shortGenerators_le hv j) hfac).trans hK)
  have hK0 : 0 ≤ K := (columnCoordinateSize_nonneg v _).trans (hKj (Sum.inl ⟨0, by omega⟩))
  obtain ⟨j, hj⟩ : ∃ j, symplecticComplementProjection E e f k (shortGenerators₂ v j) ≠ 0 := by
    obtain ⟨x, hx⟩ := exists_symplecticComplementProjection_ne_zero (E := E) (e := e) (f := f) hk
    by_contra hall
    push_neg at hall
    apply hx
    obtain ⟨c, hc⟩ : ∃ c : Fin n ⊕ Fin n → ℤ, x = ∑ j, c j • shortGenerators₂ v j := ⟨_, eq_sum_smul_shortGenerators v x⟩
    rw [hc, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_zsmul, hall j, smul_zero]
  generalize hγdef : symplecticComplementProjection E e f k (shortGenerators₂ v j) = γ at hj
  obtain ⟨d, hdS⟩ : ∃ d : ℤ, Submodule.span ℤ {d} = Submodule.span ℤ (Set.range γ) :=
    ⟨_, Submodule.IsPrincipal.span_singleton_generator _⟩
  have hdiv : ∀ p, ∃ t : ℤ, t • d = γ p := fun p => by
    have hp : γ p ∈ Submodule.span ℤ (Set.range γ) := Submodule.subset_span ⟨p, rfl⟩
    rw [← hdS] at hp
    exact Submodule.mem_span_singleton.mp hp
  choose a ha using hdiv
  have hdmem : d ∈ Submodule.span ℤ (Set.range γ) := by
    rw [← hdS]
    exact Submodule.mem_span_singleton_self d
  obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hdmem
  have hd0 : d ≠ 0 := by
    intro h0
    apply hj
    funext p
    rw [← ha p, h0, smul_zero]
    rfl
  have hγ : γ = d • a := by
    funext p
    rw [← ha p, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  have hprim : y ⬝ᵥ a = 1 := by
    have h1 : (y ⬝ᵥ a) * d = 1 * d := by
      calc (y ⬝ᵥ a) * d = ∑ i, y i • γ i := by
            rw [dotProduct, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by rw [← ha i, smul_eq_mul, smul_eq_mul]; ring
        _ = d := hy
        _ = 1 * d := (one_mul d).symm
    exact mul_right_cancel₀ hd0 h1
  have haW : ∀ j' < k, integerMatrixBilinForm E a (e j') = 0 ∧ integerMatrixBilinForm E a (f j') = 0 := fun j' hj' => by
    obtain ⟨h1, h2⟩ := symplecticComplementProjection_orthogonal hE hs (shortGenerators₂ v j) hj'
    rw [hγdef, hγ, map_zsmul, LinearMap.smul_apply, smul_eq_mul] at h1 h2
    exact ⟨(mul_eq_zero.mp h1).resolve_left hd0, (mul_eq_zero.mp h2).resolve_left hd0⟩
  have hNa : columnCoordinateSize v a ≤ K := by
    have h1 : columnCoordinateSize v γ = |(d : ℝ)| * columnCoordinateSize v a := by rw [hγ, columnCoordinateSize_zsmul]
    have h2 : (1 : ℝ) ≤ |(d : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hd0
    have h3 : columnCoordinateSize v γ ≤ K := by
      rw [← hγdef]
      exact hKj j
    nlinarith [columnCoordinateSize_nonneg v a]
  have hdet : IsUnit E.det := (Matrix.isUnit_iff_isUnit_det E).mp hU
  have hf0 : integerMatrixBilinForm E a (E⁻¹ *ᵥ y) = 1 := by
    rw [integerMatrixBilinForm_apply, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec, dotProduct_comm, hprim]
  obtain ⟨c, hc⟩ : ∃ c : Fin n ⊕ Fin n → ℤ, E⁻¹ *ᵥ y = ∑ j, c j • shortGenerators₂ v j :=
    ⟨_, eq_sum_smul_shortGenerators v _⟩
  let al : Fin n ⊕ Fin n → ℤ := fun j => integerMatrixBilinForm E a (symplecticComplementProjection E e f k (shortGenerators₂ v j))
  have hcal : ∑ j, c j * al j = 1 := by
    calc ∑ j, c j * al j = integerMatrixBilinForm E a (∑ j, c j • symplecticComplementProjection E e f k (shortGenerators₂ v j)) := by
          rw [integerMatrixBilinForm_sum_right]
      _ = integerMatrixBilinForm E a (symplecticComplementProjection E e f k (E⁻¹ *ᵥ y)) := by
          rw [hc, map_sum (symplecticComplementProjection E e f k)]
          congr 1
          exact Finset.sum_congr rfl fun j _ => (map_zsmul (symplecticComplementProjection E e f k) (c j) (shortGenerators₂ v j)).symm
      _ = integerMatrixBilinForm E a (E⁻¹ *ᵥ y) := integerMatrixBilinForm_complementProjection_right haW _
      _ = 1 := hf0
  obtain ⟨c', hc'sum, hc'bd⟩ := exists_bounded_bezout_coefficients al c hcal
  refine ⟨a, ∑ j, c' j • symplecticComplementProjection E e f k (shortGenerators₂ v j), fun l hl => ⟨(haW l hl).1, (haW l hl).2,
    ?_, ?_⟩, ?_, hNa, ?_⟩
  · rw [integerMatrixBilinForm_sum_left]
    exact Finset.sum_eq_zero fun j _ => by rw [(symplecticComplementProjection_orthogonal hE hs _ hl).1, mul_zero]
  · rw [integerMatrixBilinForm_sum_left]
    exact Finset.sum_eq_zero fun j _ => by rw [(symplecticComplementProjection_orthogonal hE hs _ hl).2, mul_zero]
  · rw [integerMatrixBilinForm_sum_right]
    exact hc'sum
  · have hal : ∀ i, |(al i : ℝ)| ≤ H * K * K := fun i =>
      (abs_integerMatrixBilinForm_le hv hM a (symplecticComplementProjection E e f k (shortGenerators₂ v i))).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hNa hH) (hKj i) (columnCoordinateSize_nonneg _ _)
          (mul_nonneg hH hK0))
    have hsal : ∑ i, |(al i : ℝ)| ≤ (n + n) * (H * K * K) := by
      calc ∑ i, |(al i : ℝ)| ≤ ∑ _i : Fin n ⊕ Fin n, H * K * K :=
            Finset.sum_le_sum fun i _ => hal i
        _ = (n + n) * (H * K * K) := by simp
    have hcR : ∀ j, |(c' j : ℝ)| ≤ 1 + (n + n) * (H * K * K) := fun j => by
      have h1 := hc'bd j
      have h2 : ((|c' j| : ℤ) : ℝ) ≤ ((1 + ∑ i, |al i| : ℤ) : ℝ) := by exact_mod_cast h1
      push_cast at h2
      linarith
    have hL : 0 ≤ 1 + (n + n) * (H * K * K) := by
      have : 0 ≤ (n + n : ℝ) * (H * K * K) :=
        mul_nonneg (by positivity) (mul_nonneg (mul_nonneg hH hK0) hK0)
      linarith
    calc columnCoordinateSize v (∑ j, c' j • symplecticComplementProjection E e f k (shortGenerators₂ v j))
        ≤ ∑ j, columnCoordinateSize v (c' j • symplecticComplementProjection E e f k (shortGenerators₂ v j)) := columnCoordinateSize_sum_le _ _ _
      _ ≤ ∑ _j : Fin n ⊕ Fin n, (1 + (n + n) * (H * K * K)) * K :=
          Finset.sum_le_sum fun j _ => by
            rw [columnCoordinateSize_zsmul]
            exact mul_le_mul (hcR j) (hKj j) (columnCoordinateSize_nonneg _ _) hL
      _ = (n + n) * (1 + (n + n) * (H * K * K)) * K := by
          simp
          ring

end MumfordTateTateForms
