import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.ComplexStructures
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ShimuraDatum
section
open NumberField
open scoped Matrix TensorProduct ComplexConjugate ComplexOrder
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.PeriodMap₃.TraceFormLinearAlgebra
variable {N : ℕ}
theorem lin_bound (F : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ) : ∃ C : ℝ, ∀ (R : ℝ) (X : Matrix (Fin N) (Fin N) ℂ),
    (∀ a b, ‖X a b‖ ≤ R) → ‖F X‖ ≤ C * R := by
  refine ⟨∑ a, ∑ b, ‖F (Matrix.single a b 1)‖, fun R X h => ?_⟩
  have e : F X = ∑ a, ∑ b, X a b * F (Matrix.single a b 1) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single X]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have : Matrix.single a b (X a b) = X a b • Matrix.single a b (1 : ℂ) := by
      simp [Matrix.smul_single]
    rw [this, map_smul, smul_eq_mul]
  rw [e, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (h a b) (norm_nonneg _)
open scoped MatrixOrder in
theorem exists_fac {P : Matrix (Fin N) (Fin N) ℂ} (hP : P.PosSemidef) : ∃ S : Matrix (Fin N) (Fin N) ℂ, P = Sᴴ * S := by
  have hA : 0 ≤ P := Matrix.nonneg_iff_posSemidef.2 hP
  obtain ⟨X, hX, -, h⟩ :=
    sub_zero P ▸ CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts hA.isHermitian
      (QuasispectrumRestricts.nnreal_of_nonneg hA.nonneg)
  exact ⟨X, by rw [← h, ← star_eq_conjTranspose, hX.star_eq]⟩
theorem pos_bound {P : Matrix (Fin N) (Fin N) ℂ} (hP : P.PosDef) (F : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ) :
    ∃ M : ℝ, ∀ g : Matrix (Fin N) (Fin N) ℂ, gᴴ * P * g = P → ‖F g‖ ≤ M := by
  obtain ⟨S, hS⟩ := exists_fac hP.posSemidef
  have hu : IsUnit P := hP.isUnit
  have hdet : IsUnit S.det := by
    have h1 := (Matrix.isUnit_iff_isUnit_det _).1 hu
    rw [hS, Matrix.det_mul] at h1
    exact isUnit_of_mul_isUnit_right h1
  have h1 : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul _ hdet
  have h2 : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  let G : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ := F ∘ₗ (LinearMap.mulLeft ℂ S⁻¹) ∘ₗ (LinearMap.mulRight ℂ S)
  obtain ⟨C, hC⟩ := lin_bound G
  refine ⟨C * 1, fun g hg => ?_⟩
  set U := S * g * S⁻¹ with hU
  have hUU : Uᴴ * U = 1 := by
    have h3 : (S⁻¹)ᴴ * Sᴴ = 1 := by rw [← Matrix.conjTranspose_mul, h2, Matrix.conjTranspose_one]
    calc Uᴴ * U = (S⁻¹)ᴴ * (gᴴ * (Sᴴ * S) * g) * S⁻¹ := by
          simp only [hU, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (S⁻¹)ᴴ * (Sᴴ * S) * S⁻¹ := by rw [← hS, hg, Matrix.mul_assoc]
      _ = ((S⁻¹)ᴴ * Sᴴ) * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h2, h3, Matrix.mul_one]
  have hm : U ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    exact hUU
  have e : F g = G U := by
    change F g = F (S⁻¹ * (U * S))
    congr 1
    simp only [hU, Matrix.mul_assoc, h1, Matrix.mul_one]
    rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  rw [e]
  exact hC 1 U fun a b => entry_norm_bound_of_unitary hm a b
section tr
variable {k B : Type} [Field k] [DivisionRing B] [Algebra k B] [FiniteDimensional k B]
theorem tr_lin [Algebra.IsCentral k B] (hd : Module.finrank k B = N ^ 2) (φ : k →+* ℂ)
    (ψ : B →+* Matrix (Fin N) (Fin N) ℂ) (h : ∀ a, ψ (algebraMap k B a) = Matrix.scalar _ (φ a)) :
    ∃ L : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ, ∀ b,
      φ (LinearMap.trace k B (LinearMap.mulLeft k b)) = L (ψ b) := by
  let _ := φ.toAlgebra
  have := DefiniteUnitaryGroup.isSimpleRing_baseChange (E := k) (B := B) ℂ
  have hN : N ≠ 0 := by
    rintro rfl
    have : 0 < Module.finrank k B := Module.finrank_pos
    simp [hd] at this
  have : NeZero N := ⟨hN⟩
  have : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩
  let g : B →ₐ[k] Matrix (Fin N) (Fin N) ℂ := { ψ with
    commutes' := fun a => by
      change ψ _ = _
      rw [h]; rfl }
  let f : ℂ ⊗[k] B →ₐ[ℂ] Matrix (Fin N) (Fin N) ℂ :=
    Algebra.TensorProduct.lift (Algebra.ofId ℂ _) g fun x y => by
      rw [Algebra.ofId_apply]; exact Algebra.commutes x _
  have hi : Function.Injective f := RingHom.injective (f : ℂ ⊗[k] B →+* Matrix (Fin N) (Fin N) ℂ)
  have hr : Module.finrank ℂ (ℂ ⊗[k] B) = Module.finrank ℂ (Matrix (Fin N) (Fin N) ℂ) := by
    rw [Module.finrank_baseChange, hd, Module.finrank_matrix]; simp [sq]
  have hsj : Function.Surjective f.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).1 hi
  let e : ℂ ⊗[k] B ≃ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ := LinearEquiv.ofBijective f.toLinearMap ⟨hi, hsj⟩
  let L : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ :=
    (LinearMap.trace ℂ (Matrix (Fin N) (Fin N) ℂ)) ∘ₗ (LinearMap.mul ℂ (Matrix (Fin N) (Fin N) ℂ))
  refine ⟨L, fun b => ?_⟩
  have h1 : e.conj ((LinearMap.mulLeft k b).baseChange ℂ) = LinearMap.mulLeft ℂ (ψ b) := by
    refine LinearMap.ext fun m => ?_
    obtain ⟨t, rfl⟩ := e.surjective m
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    change f ((LinearMap.baseChange ℂ (LinearMap.mulLeft k b)) t) = ψ b * f t
    induction t with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
    | tmul c y =>
      simp [f, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, g]
      rw [← mul_assoc, Algebra.commutes, mul_assoc]
  have h2 := LinearMap.trace_baseChange (LinearMap.mulLeft k b) ℂ
  change φ _ = LinearMap.trace ℂ _ (LinearMap.mulLeft ℂ (ψ b))
  rw [← h1, LinearMap.trace_conj', h2]
  rfl
end tr
end UnitaryShimuraModels.PeriodMap₃.TraceFormLinearAlgebra
end
end
section
open NumberField CharactersWithLocalConditions UnitaryShimuraModels
open scoped Matrix TensorProduct ComplexConjugate ComplexOrder
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.PeriodMap₃.TraceFormLinearAlgebra
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B]
theorem rationalTrace_add₂ (y z : B) : trQ k (y + z) = trQ k y + trQ k z := by
  have : LinearMap.mulLeft k (y + z) = LinearMap.mulLeft k y + LinearMap.mulLeft k z := by
    ext x; simp [add_mul]
  simp only [trQ, this, map_add]
theorem rationalTrace_ratCast_mul (c : ℚ) (y : B) : trQ k (algebraMap k B (c : k) * y) = c * trQ k y := by
  have : LinearMap.mulLeft k (algebraMap k B (c : k) * y) = (c : k) • LinearMap.mulLeft k y := by
    ext x; simp [Algebra.smul_def]
  simp only [trQ, this, map_smul, smul_eq_mul]
  rw [← Rat.smul_def, map_smul, smul_eq_mul]
theorem rationalTrace_one_ne_zero₂ : trQ k (1 : B) ≠ 0 := by
  have h1 : LinearMap.mulLeft k (1 : B) = LinearMap.id := by ext x; simp
  have h2 : ((Module.finrank k B : ℕ) : k) = algebraMap ℚ k (Module.finrank k B : ℚ) := by simp
  simp only [trQ, h1, LinearMap.trace_id, h2, Algebra.trace_algebraMap]
  have a : 0 < Module.finrank k B := Module.finrank_pos
  have b : 0 < Module.finrank ℚ k := Module.finrank_pos
  simp only [nsmul_eq_mul, ne_eq, mul_eq_zero, Nat.cast_eq_zero]
  omega
theorem rationalTrace_eq_sum_embeddings (y : B) : ((trQ k y : ℚ) : ℂ) =
    ∑ σ : k →ₐ[ℚ] ℂ, σ (LinearMap.trace k B (LinearMap.mulLeft k y)) := by
  have := trace_eq_sum_embeddings (K := ℚ) (L := k) ℂ (x := LinearMap.trace k B (LinearMap.mulLeft k y))
  simpa [trQ] using this
def fr (ξ : k) (β y y' : B) : ℚ := trQ k (algebraMap k B ξ * (star y * β * y'))
theorem fr_add_right (ξ : k) (β y w w' : B) : fr ξ β y (w + w') = fr ξ β y w + fr ξ β y w' := by
  simp only [fr, mul_add, rationalTrace_add₂]
theorem fr_add_left (ξ : k) (β y y' w : B) : fr ξ β (y + y') w = fr ξ β y w + fr ξ β y' w := by
  simp only [fr, star_add, add_mul, mul_add, rationalTrace_add₂]
section
variable [CharZero B]
theorem rationalTrace_smul (c : ℚ) (y : B) : trQ k (c • y) = c * trQ k y := by
  rw [← rationalTrace_ratCast_mul, Rat.smul_def, map_ratCast]
theorem fr_smul_right (ξ : k) (β y w : B) (c : ℚ) : fr ξ β y (c • w) = c * fr ξ β y w := by
  simp only [fr, mul_smul_comm, rationalTrace_smul]
theorem fr_smul_left (ξ : k) (β y w : B) (c : ℚ) : fr ξ β (c • y) w = c * fr ξ β y w := by
  simp only [fr, star_rat_smul, smul_mul_assoc, mul_smul_comm, rationalTrace_smul]
def frL (ξ : k) (β w : B) : B →ₗ[ℚ] ℚ where
  toFun y := fr ξ β y w
  map_add' y y' := fr_add_left ξ β y y' w
  map_smul' c y := fr_smul_left ξ β y w c
end
theorem nondeg {ξ : k} (hξ : ξ ≠ 0) {β w : B} (hβ : β ≠ 0) (hw : w ≠ 0) : ∃ y, fr ξ β y w ≠ 0 := by
  have ha : algebraMap k B ξ ≠ 0 := by
    simpa using hξ
  set a := algebraMap k B ξ with hadef
  have hz : β * w * a ≠ 0 := mul_ne_zero (mul_ne_zero hβ hw) ha
  refine ⟨star (β * w * a)⁻¹, ?_⟩
  have : a * (star (star (β * w * a)⁻¹) * β * w) = 1 := by
    rw [star_star, hadef, Algebra.commutes, ← hadef, mul_assoc _ β w, mul_assoc, inv_mul_cancel₀ hz]
  rw [fr, ← hadef, this]
  exact rationalTrace_one_ne_zero₂
theorem one_core [CharZero B] {ξ : k} (hξ : ξ ≠ 0) {β : B} (hβ : β ≠ 0) (Pm : B → Prop)
    (ht : ∀ y, ∃ n : ℕ, 0 < n ∧ Pm ((n : ℚ) • y)) {q : ℚ} (hq : q ≠ 0)
    (hi : ∀ y y', Pm y → Pm y' → ∃ n : ℤ, q * fr ξ β y y' = n) (u : B) {s : ℚ} (hs0 : 0 < s)
    (hu : ∀ y, Pm y → Pm (u * y)) (hs : ∀ y y', fr ξ β (u * y) (u * y') = s * fr ξ β y y') : 1 ≤ s := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨y₁, h₁⟩ := nondeg hξ hβ (one_ne_zero : (1 : B) ≠ 0)
  obtain ⟨n, hn, hP⟩ := ht y₁
  obtain ⟨n', hn', hP'⟩ := ht 1
  set y := (n : ℚ) • y₁
  set y' := (n' : ℚ) • (1 : B)
  have ha : fr ξ β y y' ≠ 0 := by
    simp only [y, y', fr_smul_left, fr_smul_right]
    have a1 : (n : ℚ) ≠ 0 := by positivity
    have a2 : (n' : ℚ) ≠ 0 := by positivity
    exact mul_ne_zero a2 (mul_ne_zero a1 h₁)
  have it : ∀ m : ℕ, ∃ z z', Pm z ∧ Pm z' ∧ fr ξ β z z' = s ^ m * fr ξ β y y' := by
    intro m
    induction m with
    | zero => exact ⟨y, y', hP, hP', by simp⟩
    | succ m ih =>
      obtain ⟨z, z', h1, h2, h3⟩ := ih
      exact ⟨u * z, u * z', hu _ h1, hu _ h2, by rw [hs, h3, pow_succ]; ring⟩
  set a := fr ξ β y y'
  have hqa : 0 < |q * a| := abs_pos.2 (mul_ne_zero hq ha)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hqa) hlt
  obtain ⟨z, z', h1, h2, h3⟩ := it m
  obtain ⟨l, hl⟩ := hi z z' h1 h2
  rw [h3] at hl
  have hl0 : l ≠ 0 := by
    rintro rfl
    have : s ^ m ≠ 0 := by positivity
    simp only [Int.cast_zero, mul_eq_zero, hq, this, ha, or_self] at hl
  have h4 : (1 : ℚ) ≤ |(l : ℚ)| := by
    have : (1 : ℤ) ≤ |l| := Int.one_le_abs hl0
    exact_mod_cast this
  rw [← hl] at h4
  have h5 : |q * (s ^ m * a)| = s ^ m * |q * a| := by
    rw [show q * (s ^ m * a) = s ^ m * (q * a) by ring, abs_mul, abs_of_pos (by positivity : 0 < s ^ m)]
  rw [h5] at h4
  have := mul_lt_mul_of_pos_right hm hqa
  rw [inv_mul_cancel₀ hqa.ne'] at this
  linarith
end UnitaryShimuraModels.PeriodMap₃.TraceFormLinearAlgebra
end
end
section
open NumberField CharactersWithLocalConditions UnitaryShimuraModels
open scoped Matrix TensorProduct ComplexConjugate ComplexOrder
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.PeriodMap₃.TraceFormLinearAlgebra
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ}
def twoSidedMulFunctional (L : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ) (a b : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ :=
  L ∘ₗ (LinearMap.mulLeft ℂ a) ∘ₗ (LinearMap.mulRight ℂ b)
theorem twoSidedMulFunctional_apply (L : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ) (a b X : Matrix (Fin N) (Fin N) ℂ) :
    twoSidedMulFunctional L a b X = L (a * X * b) := by simp [twoSidedMulFunctional, mul_assoc]
theorem emb_bound [Algebra.IsCentral k B] (hd : Module.finrank k B = N ^ 2) (φ₀ : k →+* ℂ)
    (ψ₀ : B →+* Matrix (Fin N) (Fin N) ℂ) (h₀ : UnitarySimilitudeShimura.IsArch φ₀ ψ₀) (hdef : ∀ φ : k →+* ℂ, ∃ ψ : B →+* Matrix (Fin N) (Fin N) ℂ, UnitarySimilitudeShimura.IsArch φ ψ)
    (β : B) (hpos : ∀ (φ : k →+* ℂ) (ψ : B →+* Matrix (Fin N) (Fin N) ℂ), UnitarySimilitudeShimura.IsArch φ ψ →
      InfinitePlace.mk φ ≠ InfinitePlace.mk φ₀ → (ψ β).PosDef)
    (S : Set Bˣ) (hS : ∀ γ ∈ S, star (γ : B) * β * γ = β) (R : ℝ)
    (hR : ∀ γ ∈ S, ∀ a b, ‖ψ₀ (γ : B) a b‖ ≤ R) (u v : B) (φ : k →+* ℂ) :
    ∃ M : ℝ, ∀ γ ∈ S, ‖φ (LinearMap.trace k B (LinearMap.mulLeft k (u * γ * v)))‖ ≤ M := by
  have base : ∃ M : ℝ, ∀ γ ∈ S, ‖φ₀ (LinearMap.trace k B (LinearMap.mulLeft k (u * γ * v)))‖ ≤ M := by
    obtain ⟨L, hL⟩ := tr_lin hd φ₀ ψ₀ h₀.1
    obtain ⟨C, hC⟩ := lin_bound (twoSidedMulFunctional L (ψ₀ u) (ψ₀ v))
    refine ⟨C * R, fun γ hγ => ?_⟩
    rw [hL, show ψ₀ (u * γ * v) = ψ₀ u * ψ₀ γ * ψ₀ v by simp only [map_mul], ← twoSidedMulFunctional_apply]
    exact hC R _ (hR γ hγ)
  by_cases hm : InfinitePlace.mk φ = InfinitePlace.mk φ₀
  · rcases InfinitePlace.mk_eq_iff.1 hm with rfl | e
    · exact base
    · obtain ⟨M, hM⟩ := base
      refine ⟨M, fun γ hγ => ?_⟩
      refine le_trans (le_of_eq ?_) (hM γ hγ)
      rw [← e, ComplexEmbedding.conjugate_coe_eq, RCLike.norm_conj]
  · obtain ⟨ψ, hψ⟩ := hdef φ
    obtain ⟨L, hL⟩ := tr_lin hd φ ψ hψ.1
    obtain ⟨M, hM⟩ := pos_bound (hpos φ ψ hψ hm) (twoSidedMulFunctional L (ψ u) (ψ v))
    refine ⟨M, fun γ hγ => ?_⟩
    rw [hL, show ψ (u * γ * v) = ψ u * ψ γ * ψ v by simp only [map_mul], ← twoSidedMulFunctional_apply]
    refine hM _ ?_
    rw [← hψ.2, ← map_mul, ← map_mul, hS γ hγ]
theorem tr_bound [Algebra.IsCentral k B] (hd : Module.finrank k B = N ^ 2) (φ₀ : k →+* ℂ)
    (ψ₀ : B →+* Matrix (Fin N) (Fin N) ℂ) (h₀ : UnitarySimilitudeShimura.IsArch φ₀ ψ₀) (hdef : ∀ φ : k →+* ℂ, ∃ ψ : B →+* Matrix (Fin N) (Fin N) ℂ, UnitarySimilitudeShimura.IsArch φ ψ)
    (β : B) (hpos : ∀ (φ : k →+* ℂ) (ψ : B →+* Matrix (Fin N) (Fin N) ℂ), UnitarySimilitudeShimura.IsArch φ ψ →
      InfinitePlace.mk φ ≠ InfinitePlace.mk φ₀ → (ψ β).PosDef)
    (S : Set Bˣ) (hS : ∀ γ ∈ S, star (γ : B) * β * γ = β) (R : ℝ)
    (hR : ∀ γ ∈ S, ∀ a b, ‖ψ₀ (γ : B) a b‖ ≤ R) (u v : B) :
    ∃ M : ℝ, ∀ γ ∈ S, |((trQ k (u * γ * v) : ℚ) : ℝ)| ≤ M := by
  choose M hM using fun σ : k →ₐ[ℚ] ℂ => emb_bound hd φ₀ ψ₀ h₀ hdef β hpos S hS R hR u v (σ : k →+* ℂ)
  refine ⟨∑ σ, M σ, fun γ hγ => ?_⟩
  have e : |((trQ k (u * γ * v) : ℚ) : ℝ)| = ‖((trQ k (u * γ * v) : ℚ) : ℂ)‖ := by
    rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
  rw [e, rationalTrace_eq_sum_embeddings]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => hM σ γ hγ)
theorem disc_core [CharZero B] [Algebra.IsCentral k B] (hd : Module.finrank k B = N ^ 2) (φ₀ : k →+* ℂ)
    (ψ₀ : B →+* Matrix (Fin N) (Fin N) ℂ) (h₀ : UnitarySimilitudeShimura.IsArch φ₀ ψ₀) (hdef : ∀ φ : k →+* ℂ, ∃ ψ : B →+* Matrix (Fin N) (Fin N) ℂ, UnitarySimilitudeShimura.IsArch φ ψ)
    {ξ : k} (hξ : ξ ≠ 0) {β : B} (hβ : β ≠ 0) (hpos : ∀ (φ : k →+* ℂ) (ψ : B →+* Matrix (Fin N) (Fin N) ℂ), UnitarySimilitudeShimura.IsArch φ ψ →
      InfinitePlace.mk φ ≠ InfinitePlace.mk φ₀ → (ψ β).PosDef)
    (Pm : B → Prop) (ht : ∀ y, ∃ n : ℕ, 0 < n ∧ Pm ((n : ℚ) • y)) {q : ℚ} (hq : q ≠ 0)
    (hi : ∀ y y', Pm y → Pm y' → ∃ n : ℤ, q * fr ξ β y y' = n)
    (S : Set Bˣ) (hS : ∀ γ ∈ S, star (γ : B) * β * γ = β) (hP : ∀ γ ∈ S, ∀ y, Pm y → Pm ((γ : B) * y)) (R : ℝ)
    (hR : ∀ γ ∈ S, ∀ a b, ‖ψ₀ (γ : B) a b‖ ≤ R) : S.Finite := by
  have : Module.Finite ℚ B := Module.Finite.trans k B
  let ι := Module.Free.ChooseBasisIndex ℚ B
  let e : Module.Basis ι ℚ B := Module.Free.chooseBasis ℚ B
  choose n hn hnP using fun r : ι => ht (e r)
  obtain ⟨n₀, hn₀, hy₀⟩ := ht 1
  set y₀ : B := (n₀ : ℚ) • (1 : B) with hy₀d
  have hy₀ne : y₀ ≠ 0 := by
    rw [hy₀d, Ne, smul_eq_zero]
    simp only [one_ne_zero, or_false]
    positivity
  set y : ι → B := fun r => (n r : ℚ) • e r with hy
  have hint : ∀ γ ∈ S, ∀ r, ((⌊q * fr ξ β (y r) ((γ : B) * y₀)⌋ : ℤ) : ℚ) = q * fr ξ β (y r) ((γ : B) * y₀) := by
    intro γ hγ r
    obtain ⟨l, hl⟩ := hi _ _ (hnP r) (hP γ hγ _ hy₀)
    rw [hl, Int.floor_intCast]
  choose M hM using fun r : ι => tr_bound hd φ₀ ψ₀ h₀ hdef β hpos S hS R hR
    (algebraMap k B ξ * (star (y r) * β)) y₀
  let f : Bˣ → ι → ℤ := fun γ r => ⌊q * fr ξ β (y r) ((γ : B) * y₀)⌋
  have hfin : (f '' S).Finite := by
    let W : ι → ℤ := fun r => ⌈|(q : ℝ)| * M r⌉
    refine (Set.finite_Icc (-W) W).subset ?_
    rintro _ ⟨γ, hγ, rfl⟩
    have h1 : ∀ r, |((f γ r : ℤ) : ℝ)| ≤ |(q : ℝ)| * M r := fun r => by
      have e1 : ((f γ r : ℤ) : ℝ) = (q : ℝ) * ((trQ k (algebraMap k B ξ * (star (y r) * β) * γ * y₀) : ℚ) : ℝ) := by
        have := hint γ hγ r
        have h2 : ((((f γ r : ℤ) : ℚ)) : ℝ) = ((q * fr ξ β (y r) ((γ : B) * y₀) : ℚ) : ℝ) := congrArg _ this
        rw [Rat.cast_intCast] at h2
        rw [h2, Rat.cast_mul, fr]
        simp only [mul_assoc]
      rw [e1, abs_mul]
      exact mul_le_mul_of_nonneg_left (hM r γ hγ) (abs_nonneg _)
    have h2 : ∀ r, |f γ r| ≤ W r := fun r => by
      have : ((|f γ r| : ℤ) : ℝ) ≤ (W r : ℝ) := by
        rw [Int.cast_abs]
        exact (h1 r).trans (Int.le_ceil _)
      exact_mod_cast this
    exact ⟨fun r => (abs_le.1 (h2 r)).1, fun r => (abs_le.1 (h2 r)).2⟩
  refine Set.Finite.of_finite_image hfin ?_
  intro γ hγ γ' hγ' hf
  have h1 : ∀ r, fr ξ β (y r) ((γ : B) * y₀) = fr ξ β (y r) ((γ' : B) * y₀) := fun r => by
    have a := hint γ hγ r
    have b := hint γ' hγ' r
    have c : f γ r = f γ' r := congrFun hf r
    have c' : ⌊q * fr ξ β (y r) ((γ : B) * y₀)⌋ = ⌊q * fr ξ β (y r) ((γ' : B) * y₀)⌋ := c
    rw [c', b] at a
    exact (mul_left_cancel₀ hq a).symm
  by_contra hne
  have hw : (γ : B) * y₀ - (γ' : B) * y₀ ≠ 0 := fun h0 => hne (Units.ext (mul_right_cancel₀ hy₀ne (sub_eq_zero.1 h0)))
  obtain ⟨z, hz⟩ := nondeg hξ hβ hw
  have h2 : frL ξ β ((γ : B) * y₀ - (γ' : B) * y₀) = 0 := by
    refine e.ext fun r => ?_
    have a : fr ξ β (y r) ((γ : B) * y₀ - (γ' : B) * y₀) = 0 := by
      have := fr_add_right ξ β (y r) ((γ : B) * y₀ - (γ' : B) * y₀) ((γ' : B) * y₀)
      rw [sub_add_cancel, h1 r] at this
      linarith
    rw [hy] at a
    simp only [fr_smul_left, mul_eq_zero] at a
    rcases a with a | a
    · exact absurd a (by have := hn r; positivity)
    · exact a
  exact hz (LinearMap.congr_fun h2 z)
end UnitaryShimuraModels.PeriodMap₃.TraceFormLinearAlgebra
end
end
