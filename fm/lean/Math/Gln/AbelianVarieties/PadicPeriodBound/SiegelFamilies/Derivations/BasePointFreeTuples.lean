import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Derivations.HeatEquation
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Endomorphisms.PulledBackDerivative

open Complex Matrix Polynomial
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
namespace Q
variable {g : ℕ}
abbrev HalfPeriodMatrix (g : ℕ) := Matrix (Fin g) (Fin (g + g)) ℂ
abbrev cm : Mx g ℤ →+* Mx g ℂ := (Int.castRingHom ℂ).mapMatrix
def FactorMatrixRelation (P M : HalfPeriodMatrix g) (B : Mx g ℤ) : Prop := Pᵀ * M - Mᵀ * P = (2 * Real.pi * I : ℂ) • cm B
def adj (φ : Mx g ℤ) : Mx g ℤ := -(StandardAlternatingMatrix₂ ℤ g * φᵀ * StandardAlternatingMatrix₂ ℤ g)
def ComplexLinearIntegralMatrices (P : HalfPeriodMatrix g) : Subring (Mx g ℤ) where
  carrier := {φ | ∃ a : Mat ℂ g, P * cm φ = a * P}
  mul_mem' := fun ⟨a, h⟩ ⟨b, k⟩ => ⟨a * b, by rw [map_mul, ← Matrix.mul_assoc, h, Matrix.mul_assoc, k, Matrix.mul_assoc]⟩
  one_mem' := ⟨1, by rw [map_one, Matrix.mul_one, Matrix.one_mul]⟩
  add_mem' := fun ⟨a, h⟩ ⟨b, k⟩ => ⟨a + b, by rw [map_add, Matrix.mul_add, h, k, Matrix.add_mul]⟩
  zero_mem' := ⟨0, by rw [map_zero, Matrix.mul_zero, Matrix.zero_mul]⟩
  neg_mem' := fun ⟨a, h⟩ => ⟨-a, by rw [map_neg, Matrix.mul_neg, h, Matrix.neg_mul]⟩
variable {P η M M' : HalfPeriodMatrix g} {f f' : (Fin g → ℂ) → ℂ} {φ B B' : Mx g ℤ} {a : Mat ℂ g}

theorem transpose_standardRiemannForm_eq_neg (S : Type) [CommRing S] : (StandardAlternatingMatrix₂ S g)ᵀ = -StandardAlternatingMatrix₂ S g := by
  ext i j
  obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;> obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j <;>
    simp only [StandardAlternatingMatrix₂, transpose_apply, Matrix.neg_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply] <;> simp [one_apply, eq_comm]
theorem complexify_standardRiemannForm : cm (StandardAlternatingMatrix₂ ℤ g) = StandardAlternatingMatrix₂ ℂ g := symplecticForm_map_intCast
theorem complexify_matrix_transpose (φ : Mx g ℤ) : cm φᵀ = (cm φ)ᵀ := rfl
theorem uEadj (φ : Mx g ℤ) : StandardAlternatingMatrix₂ ℤ g * adj φ = φᵀ * StandardAlternatingMatrix₂ ℤ g := by
  rw [adj, mul_neg, ← mul_assoc, ← mul_assoc, symplecticForm_mul_self_eq_neg_one, neg_mul, neg_mul, neg_neg, one_mul]

theorem FactorMatrixRelation.inv (h : FactorMatrixRelation P η (StandardAlternatingMatrix₂ ℤ g)) : ∃ R S : Matrix (Fin (g + g)) (Fin g) ℂ, R * P + S * η = 1 ∧ P * R = 1 ∧ ∀ (φ : Mx g ℤ) (a : Mat ℂ g), P * cm φ = a * P → P * cm (adj φ) = (η * cm φ * S)ᵀ * P := by
  rw [FactorMatrixRelation, complexify_standardRiemannForm] at h
  have c0 : (2 * Real.pi * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  generalize (2 * Real.pi * I : ℂ) = c at h c0
  have h' : ηᵀ * P = Pᵀ * η - c • StandardAlternatingMatrix₂ ℂ g := by rw [← h, sub_sub_cancel]
  have e : (c⁻¹ • (StandardAlternatingMatrix₂ ℂ g * ηᵀ)) * P + (-c⁻¹ • (StandardAlternatingMatrix₂ ℂ g * Pᵀ)) * η = 1 := by
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, h', Matrix.mul_sub, Matrix.mul_smul, symplecticForm_mul_self_eq_neg_one,
      smul_sub, inv_smul_smul₀ c0, neg_smul]
    abel
  have k := e
  rw [← fromCols_mul_fromRows, fromCols_mul_fromRows_eq_one_comm finSumFinEquiv.symm, fromRows_mul_fromCols, ← fromBlocks_one,
    fromBlocks_inj] at k
  refine ⟨_, _, e, k.1, fun φ a u => ?_⟩
  have z : P * (StandardAlternatingMatrix₂ ℂ g * Pᵀ) = 0 := by
    have := k.2.1
    rwa [Matrix.mul_smul, smul_eq_zero_iff_right (neg_ne_zero.2 (inv_ne_zero c0))] at this
  have u' : (cm φ)ᵀ * (Pᵀ * η) = Pᵀ * (aᵀ * η) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, ← transpose_mul, u]
  have z' : P * (StandardAlternatingMatrix₂ ℂ g * (Pᵀ * (aᵀ * η))) = 0 := by
    rw [← Matrix.mul_assoc (StandardAlternatingMatrix₂ ℂ g), ← Matrix.mul_assoc, z, Matrix.zero_mul]
  rw [adj, map_neg, map_mul, map_mul, complexify_standardRiemannForm, complexify_matrix_transpose]
  simp only [transpose_mul, transpose_smul, transpose_transpose, transpose_standardRiemannForm_eq_neg, Matrix.mul_assoc, Matrix.smul_mul, h', Matrix.mul_sub, u',
    Matrix.neg_mul, Matrix.mul_neg, z', Matrix.mul_smul, neg_smul, smul_neg, neg_neg, neg_zero, zero_sub, inv_smul_smul₀ c0, transpose_neg]

variable {K₀ : IntermediateField ℚ ℂ} {n l : ℕ} {Φ : Raw K₀ n g} {Z : Lin n g} {c : Fin g → ℕ} {z : Fin n → ℂ}
theorem lm_of (hZ : Std Φ Z c) (h : Φ.Fam l) (hz : z ∈ Φ.T) : FactorMatrixRelation (Φ.P z) (Φ.η z) (StandardAlternatingMatrix₂ ℤ g) := by
  ext i j
  have := leg h hz (Pi.single i 1) (Pi.single j 1)
  rw [hZ.E_eq] at this
  simpa [IntMatrixBilinearForm, Pi.single_apply, dotProduct, mul_apply, mul_comm] using this

theorem ucone (W : AddSubmonoid ℤ[X]) (h0 : ∀ q, q ^ 2 ∈ W) (h1 : ∀ q, X * q ^ 2 ∈ W) {p : ℤ[X]} (hp : p.Monic) : ∃ N : ℕ, p + N ∈ W := by
  have h : ∀ d q, X ^ d * q ^ 2 ∈ W := fun d q => by
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' d
    · convert h0 (X ^ k * q) using 1; ring
    · convert h1 (X ^ k * q) using 1; ring
  have h' : ∀ d (b : ℤ), 0 ≤ b → C b * X ^ d ∈ W := fun d b hb => by
    lift b to ℕ using hb
    simpa using nsmul_mem (h d 1) b
  have k : ∀ (e : ℕ → ℤ) (d : ℕ) (b : ℤ), ∃ N : ℕ, X ^ (d + 1) + (∑ j ∈ Finset.range d, C (e j) * X ^ j + C b * X ^ d) + (N : ℤ[X]) ∈ W := by
    intro e d
    induction d with
    | zero =>
      refine fun b => ⟨b.natAbs, ?_⟩
      convert add_mem (h 1 1) (h' 0 (b + b.natAbs) (by omega)) using 1
      rw [map_add, map_natCast, Finset.sum_range_zero]; ring
    | succ d ih =>
      intro b
      obtain ⟨N, hN⟩ := ih (e d - (|b| + 1) ^ 2)
      refine ⟨N, ?_⟩
      convert add_mem (add_mem (h d (X - C (|b| + 1))) (h' (d + 1) (2 * (|b| + 1) + b - 1) (by linarith [neg_abs_le b, abs_nonneg b]))) hN using 1
      simp only [Finset.sum_range_succ, map_sub, map_add, map_mul, map_pow, map_one, map_ofNat]
      ring
  have e := hp.as_sum
  rcases hd : p.natDegree with _ | d
  · exact ⟨0, by simpa [hp.natDegree_eq_zero.1 hd] using h0 1⟩
  · rw [hd, Finset.sum_range_succ] at e
    rw [e]
    exact k _ _ _

def IsEntireWithFactor (P M : HalfPeriodMatrix g) (f : (Fin g → ℂ) → ℂ) : Prop := Differentiable ℂ f ∧ ∀ (m : Fin (g + g) → ℤ) v,
  f (v + P *ᵥ zc (4 • m)) = exp ((M *ᵥ zc (4 • m)) ⬝ᵥ (v + P *ᵥ zc (2 • m))) * f v
theorem IsEntireWithFactor.mul (h : IsEntireWithFactor P M f) (h' : IsEntireWithFactor P M' f') : IsEntireWithFactor P (M + M') (f * f') := ⟨h.1.mul h'.1, fun m v => by
  rw [Pi.mul_apply, Pi.mul_apply, h.2, h'.2, add_mulVec, add_dotProduct, exp_add]; ring⟩
theorem IsEntireWithFactor.pull (h : IsEntireWithFactor P M f) (k : P * cm φ = a * P) : IsEntireWithFactor P (aᵀ * M * cm φ) fun v => f (a *ᵥ v) := by
  refine ⟨h.1.comp (LinearMap.toContinuousLinearMap a.mulVecLin).differentiable, fun m v => ?_⟩
  have zz : ∀ r : ℕ, cm φ *ᵥ zc (r • m) = zc (r • φ *ᵥ m) := fun r => by
    funext i; simp [zc, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
  have av : ∀ r : ℕ, a *ᵥ (v + P *ᵥ zc (r • m)) = a *ᵥ v + P *ᵥ zc (r • φ *ᵥ m) := fun r => by
    rw [mulVec_add, mulVec_mulVec, ← k, ← mulVec_mulVec, zz]
  show f _ = _ * f _
  rw [av, h.2, ← av, ← mulVec_mulVec, ← mulVec_mulVec, zz, mulVec_transpose, ← dotProduct_mulVec]
theorem mem_thetaSpace_iff_hasType {e : ℕ} : f ∈ Th Φ z e ↔ IsEntireWithFactor (Φ.P z) ((e : ℂ) • Φ.η z) f := by
  simp only [Th, IsEntireWithFactor, Set.mem_setOf_eq, smul_mulVec, smul_dotProduct, smul_eq_mul]
theorem FactorMatrixRelation.add (h : FactorMatrixRelation P M B) (h' : FactorMatrixRelation P M' B') : FactorMatrixRelation P (M + M') (B + B') := by
  rw [FactorMatrixRelation, map_add, smul_add, ← h, ← h', transpose_add, Matrix.mul_add, Matrix.add_mul]; abel
theorem FactorMatrixRelation.pull (h : FactorMatrixRelation P M B) (k : P * cm φ = a * P) : FactorMatrixRelation P (aᵀ * M * cm φ) (φᵀ * B * φ) := by
  have k' : Pᵀ * (aᵀ * (M * cm φ)) = (cm φ)ᵀ * (Pᵀ * (M * cm φ)) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc (cm φ)ᵀ, ← transpose_mul, ← transpose_mul, k]
  rw [FactorMatrixRelation, map_mul, map_mul, complexify_matrix_transpose, ← Matrix.smul_mul, ← Matrix.mul_smul, ← h]
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul, k', k]
theorem FactorMatrixRelation.nat (h : FactorMatrixRelation P M B) (e : ℕ) : FactorMatrixRelation P ((e : ℂ) • M) (B * e) := by
  rw [FactorMatrixRelation, transpose_smul, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, h, smul_comm, ← nsmul_eq_mul', map_nsmul, Nat.cast_smul_eq_nsmul]
theorem FactorMatrixRelation.triv {R : Matrix (Fin (g + g)) (Fin g) ℂ} (r : P * R = 1) (h : FactorMatrixRelation P M B) (h' : FactorMatrixRelation P M' B) : ∃ e, IsEntireWithFactor P (M' - M) e ∧ ∀ v, e v ≠ 0 := by
  have d : Pᵀ * (M' - M) = (M' - M)ᵀ * P := by
    rw [transpose_sub, Matrix.mul_sub, Matrix.sub_mul, sub_eq_sub_iff_sub_eq_sub, h, h']
  generalize M' - M = D at d
  have e : D = (D * R)ᵀ * P := by
    rw [transpose_mul, Matrix.mul_assoc, ← d, ← Matrix.mul_assoc, ← transpose_mul, r, transpose_one, Matrix.one_mul]
  have s : (D * R)ᵀ = D * R := by
    conv_rhs => rw [e, Matrix.mul_assoc, r, Matrix.mul_one]
  rw [s] at e
  generalize D * R = S at e s
  refine ⟨fun v => exp ((S *ᵥ v) ⬝ᵥ v / 2), ⟨by simp only [mulVec, dotProduct]; fun_prop, fun m v => ?_⟩, fun _ => exp_ne_zero _⟩
  have e2 : zc (4 • m) = (2 : ℂ) • zc (2 • m) := by funext j; simp [zc]; ring
  rw [e, ← mulVec_mulVec, e2, mulVec_smul, ← exp_add]
  generalize P *ᵥ zc (2 • m) = w
  have t : (S *ᵥ v) ⬝ᵥ w = (S *ᵥ w) ⬝ᵥ v := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, s]
  simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, t]
  congr 1
  ring

def Sec (P : HalfPeriodMatrix g) (B : Mx g ℤ) : Prop := ∃ (M : HalfPeriodMatrix g) (τ : Type) (_ : Finite τ) (F : τ → (Fin g → ℂ) → ℂ),
  FactorMatrixRelation P M B ∧ (∀ t, IsEntireWithFactor P M (F t)) ∧ ∀ v, ∃ t, F t v ≠ 0
theorem Sec.zero : Sec P 0 :=
  ⟨0, Unit, inferInstance, 1, by simp [FactorMatrixRelation], fun _ => ⟨differentiable_const _, by simp⟩, fun _ => ⟨(), one_ne_zero⟩⟩
theorem Sec.add (h : Sec P B) (h' : Sec P B') : Sec P (B + B') := by
  obtain ⟨M, τ, _, F, h1, h2, h3⟩ := h
  obtain ⟨M', τ', _, F', k1, k2, k3⟩ := h'
  refine ⟨M + M', τ × τ', inferInstance, fun t => F t.1 * F' t.2, h1.add k1, fun t => (h2 _).mul (k2 _), fun v => ?_⟩
  obtain ⟨t, x⟩ := h3 v
  obtain ⟨t', y⟩ := k3 v
  exact ⟨(t, t'), mul_ne_zero x y⟩
theorem Sec.pull (h : Sec P B) (k : φ ∈ ComplexLinearIntegralMatrices P) : Sec P (φᵀ * B * φ) := by
  obtain ⟨M, τ, i, F, h1, h2, h3⟩ := h
  obtain ⟨a, k⟩ := k
  exact ⟨_, τ, i, fun t v => F t (a *ᵥ v), h1.pull k, fun t => (h2 t).pull k, fun v => h3 _⟩
theorem Sec.big (h : Sec P (StandardAlternatingMatrix₂ ℤ g)) (k : φ ∈ ComplexLinearIntegralMatrices P) (k' : adj φ ∈ ComplexLinearIntegralMatrices P) : ∃ r, Sec P (StandardAlternatingMatrix₂ ℤ g * ((2 ^ r : ℕ) : Mx g ℤ) - φᵀ * StandardAlternatingMatrix₂ ℤ g * φ) := by
  have es : φᵀ * StandardAlternatingMatrix₂ ℤ g * φ = StandardAlternatingMatrix₂ ℤ g * (adj φ * φ) := by rw [← mul_assoc, uEadj]
  have ks := mul_mem k' k
  have sy : SemiconjBy (StandardAlternatingMatrix₂ ℤ g) (adj φ * φ) (adj φ * φ)ᵀ := by
    have := congrArg transpose es
    rw [transpose_mul, transpose_mul, transpose_transpose, transpose_mul, transpose_standardRiemannForm_eq_neg, neg_mul, mul_neg, mul_neg, neg_inj, ← mul_assoc, es] at this
    exact this
  rw [es]
  generalize adj φ * φ = s at es ks sy
  have q : ∀ q : ℤ[X], aeval s q ∈ ComplexLinearIntegralMatrices P ∧ (aeval s q)ᵀ * StandardAlternatingMatrix₂ ℤ g = StandardAlternatingMatrix₂ ℤ g * aeval s q := fun q => by
    induction q using Polynomial.induction_on' with
    | add p q a b => rw [map_add, transpose_add, add_mul, mul_add, a.2, b.2]; exact ⟨add_mem a.1 b.1, rfl⟩
    | monomial d b =>
      rw [aeval_monomial, ← Algebra.smul_def, transpose_smul, transpose_pow, smul_mul_assoc, mul_smul_comm, (sy.pow_right d).eq]
      exact ⟨zsmul_mem (pow_mem ks d) b, rfl⟩
  let W : AddSubmonoid ℤ[X] :=
    { carrier := {q | Sec P (StandardAlternatingMatrix₂ ℤ g * aeval s q)}
      add_mem' := fun a b => by simpa only [Set.mem_setOf_eq, map_add, mul_add] using Sec.add a b
      zero_mem' := by simpa only [Set.mem_setOf_eq, map_zero, mul_zero] using Sec.zero }
  have h0 : ∀ u, u ^ 2 ∈ W := fun u => by
    have := h.pull (q u).1
    rwa [(q u).2, mul_assoc, ← map_mul, ← sq] at this
  have h1 : ∀ u, X * u ^ 2 ∈ W := fun u => by
    have := (h.pull k).pull (q u).1
    rw [es, ← mul_assoc, (q u).2, mul_assoc, mul_assoc] at this
    show Sec P (StandardAlternatingMatrix₂ ℤ g * aeval s _)
    rwa [sq, mul_left_comm, map_mul, map_mul, aeval_X]
  have m := s.charpoly_monic.mul (monic_X_pow 2)
  obtain ⟨N, hN⟩ := ucone W h0 h1 (m.sub_of_left (q := X) (degree_lt_degree (by
    rw [s.charpoly_monic.natDegree_mul (monic_X_pow 2), natDegree_X, natDegree_X_pow]; omega)))
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.lt_two_pow_self (n := N)).le
  have t : Sec P (StandardAlternatingMatrix₂ ℤ g * aeval s _) := add_mem hN (nsmul_mem (h0 1) r)
  refine ⟨N, ?_⟩
  convert t using 1
  rw [hr, ← mul_sub]
  simp only [map_add, map_sub, map_mul, aeval_self_charpoly, zero_mul, aeval_X, one_pow, nsmul_one, map_natCast, Nat.cast_add]
  congr 1
  abel
end Q
open Q

theorem tupRow_of (hH : HeatRow) (hP : SpanRow) : TupRow := by
  intro K₀ n g Φ Z c l _ hZ F z hz φ a k
  have L := lm_of hZ F hz
  obtain ⟨R, S, -, r, ad⟩ := L.inv
  have ty : ∀ i, IsEntireWithFactor (Φ.P z) (Φ.η z) (Φ.θ i z) := fun i => by simpa using mem_thetaSpace_iff_hasType.1 ((hH _ _ _ Φ Z c l hZ F).1 z hz i)
  have nz : ∀ v, ∃ i, Φ.θ i z v ≠ 0 := fun v => by
    obtain ⟨Θ, -, -, -, -, e⟩ := F.klein z hz
    simpa [e] using Θ.nz v
  obtain ⟨N, M, τ, _, G, h1, h2, h3⟩ := Sec.big ⟨_, Φ.ι, inferInstance, fun i => Φ.θ i z, L, ty, nz⟩ ⟨a, k⟩ ⟨_, ad φ a k⟩
  have h4 := h1.add (L.pull k)
  rw [sub_add_cancel] at h4
  obtain ⟨e, e1, e2⟩ := h4.triv r (L.nat _)
  have ex : ∀ t i, ∃ H : MP Φ.ι ℂ, H.IsHomogeneous (2 ^ N) ∧ frm Φ z H = e * (G t * fun v => Φ.θ i z (a *ᵥ v)) := fun t i => by
    have := e1.mul ((h2 t).mul ((ty i).pull k))
    rwa [sub_add_cancel, ← mem_thetaSpace_iff_hasType, hP _ _ _ Φ Z c l hZ F z hz] at this
  choose H u w using ex
  obtain ⟨s, ⟨E⟩⟩ := Finite.exists_equiv_fin τ
  refine ⟨_, s, fun t => H (E.symm t), fun t i => ⟨u _ _, fun _ => trivial, fun j v => ?_⟩, fun v => ?_⟩
  · simp only [w, Pi.mul_apply]; ring
  · obtain ⟨t, x⟩ := h3 v
    obtain ⟨i, y⟩ := nz (a *ᵥ v)
    exact ⟨E t, i, by simp [w, x, y, e2]⟩

end MumfordTateTateForms.LG.LevelRing
