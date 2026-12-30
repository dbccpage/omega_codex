import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Relations.Cyclotomic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Large
open Matrix Polynomial Family ProP.Count

variable {g r p : ℕ} {Ω : Mat g ℂ} {φ γ : Mat (g + g) ℤ}

theorem exists_polynomial [Fact p.Prime] {R : Summand Ω r} (h : R.IsCyclotomic p) :
    ∃ (φ : Mat (g + g) ℤ) (P : ℚ[X]) (q : ℂ[X]), IsHom Ω Ω φ ∧ Irreducible P ∧
      aeval (φ.map (Int.cast : ℤ → ℂ)) P = 0 ∧ R.incl * R.proj = aeval (φ.map (Int.cast : ℤ → ℂ)) q := by
  obtain ⟨φ, a, N, ζ, -, hN, hφ, hζ, kills, left, right⟩ := h
  have ne : (N : ℂ) ≠ 0 := mod_cast hN.ne'
  have root := hζ.isRoot_cyclotomic (NeZero.pos _)
  have simple : (cyclotomic (p ^ a) ℂ /ₘ (X - C ζ)).eval ζ ≠ 0 := by
    have := (separable_cyclotomic (p ^ a) ℂ).aeval_derivative_ne_zero root
    rw [← divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative _ ζ] at this
    simpa using this
  obtain ⟨q, hq⟩ : ∃ q : ℂ[X], R.incl * R.proj = aeval ((N : ℂ)⁻¹ • φ.map (Int.cast : ℤ → ℂ)) q :=
    ⟨_, Relations.idempotent_eq R (by rwa [mul_divByMonic_eq_iff_isRoot.2 root]) simple
      (by simp [left, smul_smul, ne]) fun x hx => (right x).1 (by rw [mul_smul, ← hx, smul_mulVec, smul_inv_smul₀ ne])⟩
  have : Invertible (N : ℚ)⁻¹ := invertibleOfNonzero (by positivity)
  refine ⟨φ, _, q.comp ((N : ℂ)⁻¹ • X), hφ,
    (cyclotomic.irreducible_rat (NeZero.pos (p ^ a))).map (algEquivCMulXAddC (N : ℚ)⁻¹ 0), ?_, by simp [aeval_comp, hq]⟩
  rw [← map_cyclotomic _ (algebraMap ℚ ℂ), aeval_map_algebraMap, inv_natCast_smul_eq ℂ ℚ] at kills
  rw [algEquivCMulXAddC_apply, ← comp_eq_aeval, aeval_comp, C_mul']
  simpa using kills

theorem semiconjBy_aeval {k A : Type} [CommRing k] [Ring A] [Algebra k A] {w x y : A} (h : SemiconjBy w x y)
    (q : k[X]) : SemiconjBy w (aeval x q) (aeval y q) := by
  simp only [SemiconjBy, aeval_eq_sum_range, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    (h.pow_right _).eq]

theorem isHom_of_mul_eq_smul (hφ : IsHom Ω Ω φ) {P : ℚ[X]} (irreducible : Irreducible P)
    (kills : aeval (φ.map (Int.cast : ℤ → ℂ)) P = 0) {q : ℂ[X]} (ne : aeval (φ.map (Int.cast : ℤ → ℂ)) q ≠ 0) {c : ℂ}
    (h : γ.map (Int.cast : ℤ → ℂ) * aeval (φ.map (Int.cast : ℤ → ℂ)) q = c • aeval (φ.map (Int.cast : ℤ → ℂ)) q) :
    IsHom Ω Ω γ := by
  obtain ⟨A, hA⟩ := hφ
  set x := φ.map (Int.cast : ℤ → ℂ)
  obtain ⟨a, b, entry⟩ : ∃ a b, aeval x q a b ≠ 0 := by simpa [← Matrix.ext_iff] using ne
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℚ entry
  let L : Mat (g + g) ℂ →ₗ[ℚ] Mat (g + g) ℂ := (Algebra.linearMap ℚ ℂ ∘ₗ f).mapMatrix
  have mul (δ : Mat (g + g) ℤ) (Y) : L (δ.map Int.cast * Y) = δ.map Int.cast * L Y := by
    ext a b
    simp only [L, LinearMap.mapMatrix_apply, map_apply, mul_apply, ← zsmul_eq_mul, map_sum, map_zsmul]
  have rational (q : ℂ[X]) : ∃ s : ℚ[X], L (aeval x q) = aeval x s := by
    induction q using Polynomial.induction_on with
    | C c => exact ⟨C (f c), by ext a b; by_cases e : a = b <;> simp [L, algebraMap_matrix_apply, e]⟩
    | add _ _ hq hq' =>
      obtain ⟨⟨s, hs⟩, s', hs'⟩ := And.intro hq hq'
      exact ⟨s + s', by simp only [map_add, hs, hs']⟩
    | monomial n c hq =>
      obtain ⟨s, hs⟩ := hq
      exact ⟨X * s, by rw [pow_succ', mul_left_comm, map_mul, aeval_X, mul, hs, map_mul, aeval_X]⟩
  obtain ⟨s, hs⟩ := rational q
  obtain ⟨s', hs'⟩ := rational (c • q)
  rw [map_smul, ← h, mul, hs] at hs'
  obtain ⟨u, v, e⟩ := (irreducible.coprime_iff_not_dvd (n := s)).2 fun dvd => hf <| by
    simpa [L] using congrFun₂ (hs.trans (aeval_eq_zero_of_dvd_aeval_eq_zero dvd kills)) a b
  have inverse : aeval x s * aeval x v = 1 := by simpa [kills, mul_comm v] using congrArg (aeval x) e
  have : γ.map Int.cast = aeval x (s' * v) := by rw [map_mul, ← hs', mul_assoc, inverse, mul_one]
  have power (n : ℕ) : periods Ω * x ^ n = A ^ n * periods Ω := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hA, pow_succ, Matrix.mul_assoc]
  exact ⟨aeval A (s' * v), by
    simp only [this, aeval_eq_sum_range, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, power]⟩

end MainClauses.AnabelianReciprocity.ProP.Index.Large
