import Mathlib
import Gln.ForMathlib.Compatibility.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
section
open Complex
noncomputable section
namespace UnitaryShimuraModels.UniformisationSurjectivity
theorem exists_linearEquiv_complexStructure {H : Type} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] (J : Module.End ℝ H)
    (hJ : J * J = -1) (g : ℕ) (hg : Module.finrank ℝ H = 2 * g) :
    ∃ ι : H ≃ₗ[ℝ] (Fin g → ℂ), ∀ h, ι (J h) = I • ι h := by
  let f : ℂ →ₐ[ℝ] Module.End ℝ H := Complex.liftAux J hJ
  letI : Module ℂ H := Module.compHom H f.toRingHom
  have hsm : ∀ (z : ℂ) (h : H), z • h = f z h := fun _ _ => rfl
  haveI : IsScalarTower ℝ ℂ H := ⟨fun r z h => by
    rw [hsm, hsm, map_smul]; simp [Algebra.smul_def, hsm]⟩
  have hf : FiniteDimensional ℂ H := Module.Finite.of_restrictScalars_finite ℝ ℂ H
  have h2 : Module.finrank ℂ H = g := by
    have := Module.finrank_mul_finrank ℝ ℂ H
    rw [Complex.finrank_real_complex, hg] at this
    omega
  let e : H ≃ₗ[ℂ] (Fin g → ℂ) := (Module.finBasisOfFinrankEq ℂ H h2).equivFun
  refine ⟨e.restrictScalars ℝ, fun h => ?_⟩
  have : J h = I • h := by rw [hsm]; simp [f]
  change e (J h) = _
  rw [this, map_smul]
  rfl
end UnitaryShimuraModels.UniformisationSurjectivity
end
end
section
open scoped Matrix ComplexConjugate
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.UniformisationSurjectivity
variable {n : Type} [Fintype n] [DecidableEq n]
def bf (Q : Matrix n n ℂ) (x y : n → ℂ) : ℂ := star x ⬝ᵥ (Q *ᵥ y)
theorem sesqForm_add_left₂ (Q : Matrix n n ℂ) (x x' y : n → ℂ) : bf Q (x + x') y = bf Q x y + bf Q x' y := by
  simp [bf, add_dotProduct]
theorem sesqForm_add_right₂ (Q : Matrix n n ℂ) (x y y' : n → ℂ) : bf Q x (y + y') = bf Q x y + bf Q x y' := by
  simp [bf, mulVec_add, dotProduct_add]
theorem sesqForm_smul_left₂ (Q : Matrix n n ℂ) (c : ℂ) (x y : n → ℂ) : bf Q (c • x) y = conj c * bf Q x y := by
  simp [bf, star_smul, smul_dotProduct]
theorem sesqForm_smul_right₂ (Q : Matrix n n ℂ) (c : ℂ) (x y : n → ℂ) : bf Q x (c • y) = c * bf Q x y := by
  simp [bf, mulVec_smul, dotProduct_smul]
theorem conj_hermitianForm₂ {Q : Matrix n n ℂ} (h : Q.IsHermitian) (x y : n → ℂ) : conj (bf Q x y) = bf Q y x := by
  simp only [bf]
  rw [← Complex.star_def, Matrix.star_dotProduct, star_star, star_mulVec, h.eq, dotProduct_comm,
    dotProduct_mulVec, dotProduct_comm]
def refl (Q : Matrix n n ℂ) (d : n → ℂ) : Matrix n n ℂ :=
  1 - (2 / bf Q d d) • vecMulVec d (star d ᵥ* Q)
theorem refl_mulVec (Q : Matrix n n ℂ) (d x : n → ℂ) :
    refl Q d *ᵥ x = x - ((2 / bf Q d d) * bf Q d x) • d := by
  simp only [refl, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, bf, op_smul_eq_smul, smul_smul,
    dotProduct_mulVec]
theorem refl_isom {Q : Matrix n n ℂ} (h : Q.IsHermitian) (d : n → ℂ) (hd : bf Q d d ≠ 0) (x y : n → ℂ) :
    bf Q (refl Q d *ᵥ x) (refl Q d *ᵥ y) = bf Q x y := by
  have hb : conj (bf Q d d) = bf Q d d := conj_hermitianForm₂ h d d
  have hc : conj (2 / bf Q d d) = 2 / bf Q d d := by simp [hb, map_ofNat]
  rw [refl_mulVec, refl_mulVec, sub_eq_add_neg, sub_eq_add_neg y, ← neg_smul, ← neg_smul]
  simp only [sesqForm_add_left₂, sesqForm_add_right₂, sesqForm_smul_left₂, sesqForm_smul_right₂, map_neg, map_mul, hc, conj_hermitianForm₂ h]
  field_simp
  ring
theorem matrix_eq_of_sesquilinear_eq {Q R : Matrix n n ℂ} (h : ∀ x y : n → ℂ, star x ⬝ᵥ (Q *ᵥ y) = star x ⬝ᵥ (R *ᵥ y)) : Q = R := by
  ext i j
  have e : star (Pi.single i (1 : ℂ) : n → ℂ) = Pi.single i 1 := by
    ext a; by_cases c : a = i
    · subst c; simp
    · simp [c]
  have := h (Pi.single i 1) (Pi.single j 1)
  rw [e] at this
  simpa [single_one_dotProduct, mulVec_single_one] using this
theorem isom_matrix {Q g : Matrix n n ℂ} (h : ∀ x y, bf Q (g *ᵥ x) (g *ᵥ y) = bf Q x y) : gᴴ * Q * g = Q := by
  refine matrix_eq_of_sesquilinear_eq fun x y => ?_
  have := h x y
  simp only [bf] at this
  rw [← this, star_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, dotProduct_mulVec, dotProduct_mulVec, vecMul_vecMul]
  
end UnitaryShimuraModels.UniformisationSurjectivity
end
end
section
open scoped Matrix ComplexConjugate
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.UniformisationSurjectivity
variable {n : Type} [Fintype n] [DecidableEq n]
theorem sesqForm_self_real_of_isHermitian {Q : Matrix n n ℂ} (h : Q.IsHermitian) (x : n → ℂ) : ((bf Q x x).re : ℂ) = bf Q x x :=
  Complex.conj_eq_iff_real.1 (conj_hermitianForm₂ h x x) |>.choose_spec ▸ by simp
theorem exists_phase (p : ℂ) : ∃ e : ℂ, conj e * e = 1 ∧ conj (e * p) = e * p := by
  by_cases h : p = 0
  · exact ⟨1, by simp, by simp [h]⟩
  have hn : (‖p‖ : ℂ) ≠ 0 := by simpa using h
  have hm : conj p * p = (‖p‖ : ℂ) ^ 2 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; simp
  refine ⟨conj p / ‖p‖, ?_, ?_⟩
  · simp only [map_div₀, Complex.conj_conj, Complex.conj_ofReal]
    field_simp
    rw [mul_comm, hm]
  · rw [div_mul_eq_mul_div, hm]
    simp only [map_div₀, map_pow, Complex.conj_ofReal]
theorem exists_isom {Q : Matrix n n ℂ} (h : Q.IsHermitian) (u w : n → ℂ) (hu : (bf Q u u).re < 0)
    (hw : (bf Q w w).re < 0) : ∃ (g : Matrix n n ℂ) (c : ℂ), c ≠ 0 ∧ gᴴ * Q * g = Q ∧ g *ᵥ u = c • w := by
  set a := (bf Q u u).re with ha
  set b := (bf Q w w).re with hb
  have ea : bf Q u u = a := (sesqForm_self_real_of_isHermitian h u).symm
  have eb : bf Q w w = b := (sesqForm_self_real_of_isHermitian h w).symm
  set l : ℝ := Real.sqrt (a / b) with hl
  have hab : 0 < a / b := div_pos_of_neg_of_neg hu hw
  have hl0 : 0 < l := Real.sqrt_pos.2 hab
  have hl2 : l * l = a / b := Real.mul_self_sqrt hab.le
  obtain ⟨e, he, hr⟩ := exists_phase (bf Q u ((l : ℂ) • w))
  set c₀ : ℂ := e * l with hc₀
  have he0 : e ≠ 0 := fun c => by simp [c] at he
  have hc0 : c₀ ≠ 0 := mul_ne_zero he0 (by exact_mod_cast hl0.ne')
  set w₂ := c₀ • w with hw₂
  have h1 : bf Q w₂ w₂ = a := by
    rw [hw₂, sesqForm_smul_left₂, sesqForm_smul_right₂, eb, hc₀, map_mul, Complex.conj_ofReal]
    have : (conj e * (l : ℂ)) * ((e * l) * (b : ℂ)) = (conj e * e) * ((l * l : ℝ) * b) := by push_cast; ring
    rw [this, he, hl2]; have : (b : ℂ) ≠ 0 := by exact_mod_cast hw.ne
    push_cast; field_simp
  have hre : bf Q u w₂ = e * bf Q u ((l : ℂ) • w) := by
    rw [hw₂, sesqForm_smul_right₂, sesqForm_smul_right₂, hc₀, mul_assoc]
  set r := bf Q u w₂ with hr'
  have hr2 : conj r = r := by rw [hre]; exact hr
  have hr3 : bf Q w₂ u = r := by rw [← conj_hermitianForm₂ h, ← hr', hr2]
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast hu.ne
  obtain ⟨σ, hσ, hσ2⟩ : ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ (a : ℂ) - σ * r ≠ 0 := by
    by_cases c : (a : ℂ) - r = 0
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have : (a : ℂ) = r := sub_eq_zero.1 c
      rw [← this]; intro c'
      exact ha0 (by linear_combination c' / 2)
    · exact ⟨1, Or.inl rfl, by simpa using c⟩
  have hσc : conj σ = σ := by rcases hσ with rfl | rfl <;> simp
  have hσs : σ * σ = 1 := by rcases hσ with rfl | rfl <;> simp
  set d := u + (-σ) • w₂ with hd
  have h2 : bf Q d u = a - σ * r := by
    rw [hd, sesqForm_add_left₂, sesqForm_smul_left₂, hr3, ea, map_neg, hσc]; ring
  have h3 : bf Q d d = 2 * (a - σ * r) := by
    rw [hd, sesqForm_add_right₂, sesqForm_smul_right₂, ← hd]
    rw [h2, hd, sesqForm_add_left₂, sesqForm_smul_left₂, h1, map_neg, hσc, ← hr']
    linear_combination (a : ℂ) * hσs
  have h4 : bf Q d d ≠ 0 := by rw [h3]; exact mul_ne_zero two_ne_zero hσ2
  refine ⟨refl Q d, σ * c₀, mul_ne_zero (by rcases hσ with rfl | rfl <;> simp) hc0,
    isom_matrix (refl_isom h d h4), ?_⟩
  rw [refl_mulVec, h2, h3]
  have : 2 / (2 * ((a : ℂ) - σ * r)) * (a - σ * r) = 1 := by field_simp
  rw [this, one_smul, hd, mul_smul, ← hw₂]
  simp
def cay (X : Matrix n n ℂ) : Matrix n n ℂ := (1 - X) * (1 + X)⁻¹
theorem cayley_cayley {H : Matrix n n ℂ} (h : (1 + H).det ≠ 0) : (1 + cay H).det ≠ 0 ∧ cay (cay H) = H := by
  have hu : IsUnit (1 + H).det := isUnit_iff_ne_zero.2 h
  set A := 1 + H with hA
  have i1 : A * A⁻¹ = 1 := mul_nonsing_inv _ hu
  have i2 : A⁻¹ * A = 1 := nonsing_inv_mul _ hu
  have e1 : 1 + cay H = (2 : ℂ) • A⁻¹ := by
    have : 1 = A * A⁻¹ := i1.symm
    rw [cay]; nth_rw 1 [this]
    rw [← add_mul, hA]; 
    have : (1 + H + (1 - H)) = (2 : ℂ) • (1 : Matrix n n ℂ) := by rw [two_smul]; abel
    rw [this, smul_mul_assoc, one_mul]
  have e2 : 1 - cay H = (2 : ℂ) • (H * A⁻¹) := by
    have : 1 = A * A⁻¹ := i1.symm
    rw [cay]; nth_rw 1 [this]
    rw [← sub_mul, hA]
    have : (1 + H - (1 - H)) = (2 : ℂ) • H := by rw [two_smul]; abel
    rw [this, smul_mul_assoc]
  have hdet : (A⁻¹).det ≠ 0 := by
    intro c
    have := congrArg det i1
    simp [c] at this
  have h2 : (1 + cay H).det ≠ 0 := by
    rw [e1, det_smul]
    exact mul_ne_zero (pow_ne_zero _ two_ne_zero) hdet
  refine ⟨h2, ?_⟩
  have : ((2 : ℂ) • A⁻¹)⁻¹ = (2⁻¹ : ℂ) • A := by
    apply inv_eq_right_inv
    rw [smul_mul_smul_comm, i2]; simp
  rw [cay, e1, e2, this, smul_mul_smul_comm, mul_assoc, i2]; simp
theorem cayley_skew_of_preserves_form {H P : Matrix n n ℂ} (h : (1 + H).det ≠ 0) (hP : Hᴴ * P * H = P) :
    (cay H)ᴴ * P + P * cay H = 0 := by
  have hu : IsUnit (1 + H).det := isUnit_iff_ne_zero.2 h
  set A := 1 + H with hA
  have i1 : A * A⁻¹ = 1 := mul_nonsing_inv _ hu
  have i2 : A⁻¹ * A = 1 := nonsing_inv_mul _ hu
  have j1 : Aᴴ * (A⁻¹)ᴴ = 1 := by rw [← conjTranspose_mul, i2, conjTranspose_one]
  have key : (1 - Hᴴ) * P * A + Aᴴ * P * (1 - H) = 0 := by
    rw [hA]; simp only [conjTranspose_add, conjTranspose_one, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one]
    rw [hP]; abel
  have : (cay H)ᴴ * P + P * cay H = (A⁻¹)ᴴ * ((1 - Hᴴ) * P * A + Aᴴ * P * (1 - H)) * A⁻¹ := by
    rw [cay, conjTranspose_mul, conjTranspose_sub, conjTranspose_one, mul_add, add_mul]
    congr 1
    · simp only [← mul_assoc]; rw [mul_assoc _ A, i1, mul_one]
    · have j2 : (A⁻¹)ᴴ * Aᴴ = 1 := by rw [← conjTranspose_mul, i1, conjTranspose_one]
      simp only [← mul_assoc]; rw [j2, one_mul]
  rw [this, key]; simp
theorem exists_unit_det (h : Matrix n n ℂ) : ∃ t : ℂ, conj t * t = 1 ∧ (1 + t • h).det ≠ 0 := by
  have hinf : Set.Infinite {z : ℂ | conj z * z = 1} := by
    refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (1 + m * Complex.I) / (1 - m * Complex.I)) ?_ ?_
    · intro a b e
      have n1 : ∀ m : ℕ, (1 : ℂ) - m * Complex.I ≠ 0 := fun m c => by
        have := congrArg Complex.re c
        simp at this
      have := (div_eq_div_iff (n1 a) (n1 b)).1 e
      have h3 : (a : ℂ) * Complex.I * 2 = b * Complex.I * 2 := by linear_combination this
      have h4 : (a : ℂ) = b := by
        have := mul_right_cancel₀ two_ne_zero h3
        exact mul_right_cancel₀ Complex.I_ne_zero this
      exact_mod_cast h4
    · intro m
      have n1 : (1 : ℂ) - m * Complex.I ≠ 0 := fun c => by
        have := congrArg Complex.re c
        simp at this
      have n2 : (1 : ℂ) + m * Complex.I ≠ 0 := fun c => by
        have := congrArg Complex.re c
        simp at this
      simp only [Set.mem_setOf_eq, map_div₀, map_add, map_sub, map_mul, map_one, Complex.conj_I, map_natCast]
      have : (1 : ℂ) + m * -Complex.I = 1 - m * Complex.I := by ring
      have h' : (1 : ℂ) - m * -Complex.I = 1 + m * Complex.I := by ring
      rw [this, h']
      field_simp
  obtain ⟨s, hs, hs2⟩ := hinf.exists_notMem_finset (-h).charpoly.roots.toFinset
  have hs0 : s ≠ 0 := fun c => by simp [c] at hs
  have hs' : conj s * s = 1 := hs
  refine ⟨s⁻¹, ?_, ?_⟩
  · rw [map_inv₀, ← mul_inv, hs', inv_one]
  have hne : ((-h).charpoly.eval s) ≠ 0 := by
    intro c
    exact hs2 (by simpa [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero] using c)
  rw [Matrix.eval_charpoly] at hne
  have : 1 + s⁻¹ • h = s⁻¹ • (scalar n s - -h) := by
    rw [sub_neg_eq_add, smul_add]; congr 1
    ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> simp [hs0]
  rw [this, det_smul]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hs0)) hne
end UnitaryShimuraModels.UniformisationSurjectivity
end
end
section
open scoped Matrix ComplexConjugate TensorProduct
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.UniformisationSurjectivity
variable {N : ℕ} {k B : Type} [Field k] [DivisionRing B] [Algebra k B] [FiniteDimensional k B]
theorem dense_phi [CharZero k] (φ : k →+* ℂ) (ξ : k) (h : (φ ξ).im ≠ 0) : DenseRange φ := by
  set α := φ ξ with hα
  let f : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) + p.2 * α
  have hf : Continuous f := by fun_prop
  have hs : Function.Surjective f := fun z => by
    refine ⟨(z.re - z.im / α.im * α.re, z.im / α.im), ?_⟩
    apply Complex.ext <;> simp [f] <;> field_simp
  have hd : DenseRange (fun p : ℚ × ℚ => ((p.1 : ℝ), (p.2 : ℝ))) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have := hs.denseRange.comp hd hf
  refine this.mono ?_
  rintro _ ⟨p, rfl⟩
  exact ⟨(p.1 : k) + p.2 * ξ, by simp [f, map_ratCast, hα]⟩
theorem span_top [Algebra.IsCentral k B] (hd : Module.finrank k B = N ^ 2) (φ : k →+* ℂ)
    (ψ : B →+* Matrix (Fin N) (Fin N) ℂ) (h : ∀ a, ψ (algebraMap k B a) = Matrix.scalar _ (φ a)) :
    Submodule.span ℂ (Set.range ψ) = ⊤ := by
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
  rw [eq_top_iff]
  intro m _
  obtain ⟨t, rfl⟩ := hsj m
  induction t with
  | zero => simp
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ (hx Submodule.mem_top) (hy Submodule.mem_top)
  | tmul c b =>
    have : f.toLinearMap (c ⊗ₜ b) = c • ψ b := by
      simp [f, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, Algebra.smul_def, g]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
theorem dense_psi [Algebra.IsCentral k B] (hd : Module.finrank k B = N ^ 2) (φ : k →+* ℂ)
    (ψ : B →+* Matrix (Fin N) (Fin N) ℂ) (h : ∀ a, ψ (algebraMap k B a) = Matrix.scalar _ (φ a))
    (hφ : DenseRange φ) : DenseRange ψ := by
  set T : Set (Matrix (Fin N) (Fin N) ℂ) := closure (Set.range ψ) with hT
  have h1 : ∀ (a : k) x, x ∈ T → φ a • x ∈ T := fun a x hx =>
    map_mem_closure (continuous_const_smul (φ a)) hx (by
      rintro _ ⟨y, rfl⟩
      exact ⟨algebraMap k B a * y, by
        rw [map_mul, h]; ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_mul]⟩)
  have h2 : ∀ (c : ℂ) x, x ∈ T → c • x ∈ T := fun c x hx =>
    hφ.induction_on (p := fun c => c • x ∈ T) c
      (isClosed_closure.preimage (continuous_id.smul continuous_const)) fun a => h1 a x hx
  have h3 : ∀ x y, x ∈ T → y ∈ T → x + y ∈ T := fun x y hx hy =>
    map_mem_closure₂ continuous_add hx hy (by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      exact ⟨a + b, map_add _ _ _⟩)
  intro m
  have hm : m ∈ Submodule.span ℂ (Set.range ψ) := by rw [span_top hd φ ψ h]; trivial
  induction hm using Submodule.span_induction with
  | mem x hx => exact subset_closure hx
  | zero => exact subset_closure ⟨0, map_zero _⟩
  | add x y _ _ hx hy => exact h3 _ _ hx hy
  | smul c x _ hx => exact h2 _ _ hx
end UnitaryShimuraModels.UniformisationSurjectivity
end
end
section
open scoped Matrix ComplexConjugate TensorProduct
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.UniformisationSurjectivity
variable {n : Type} [Fintype n] [DecidableEq n]
theorem continuousAt_cayley {X : Matrix n n ℂ} (h : (1 + X).det ≠ 0) : ContinuousAt cay X := by
  have h1 : ContinuousAt (fun Y : Matrix n n ℂ => (1 + Y)⁻¹) X := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    have c1 : Continuous (fun Y : Matrix n n ℂ => (1 + Y).det) := by fun_prop
    have c2 : Continuous (fun Y : Matrix n n ℂ => (1 + Y).adjugate) :=
      (continuous_const.add continuous_id).matrix_adjugate
    exact (c1.continuousAt.inv₀ h).smul c2.continuousAt
  have h2 : Continuous (fun Y : Matrix n n ℂ => 1 - Y) := by fun_prop
  exact h2.continuousAt.mul h1
variable {N : ℕ} {k B : Type} [Field k] [Star k] [DivisionRing B] [StarRing B] [Algebra k B]
  [StarModule k B] [FiniteDimensional k B]
theorem unit_of_skew [CharZero B] (β : B) (hβ : β ≠ 0) (hs : star β = β) (x : B) (hx : star x * β + β * x = 0) :
    1 + x ≠ 0 ∧ 1 - x ≠ 0 ∧ star ((1 - x) * (1 + x)⁻¹) * β * ((1 - x) * (1 + x)⁻¹) = β := by
  have h2 : (2 : B) * β ≠ 0 := mul_ne_zero two_ne_zero hβ
  have hx' : star x * β = -(β * x) := eq_neg_of_add_eq_zero_left hx
  have a1 : 1 + x ≠ 0 := fun c => by
    have e : x = -1 := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact c
    rw [e] at hx'
    simp only [star_neg, star_one, neg_mul, one_mul, mul_neg, mul_one, neg_neg] at hx'
    exact h2 (by rw [two_mul]; nth_rw 1 [← hx']; simp)
  have a2 : 1 - x ≠ 0 := fun c => by
    have e : x = 1 := (sub_eq_zero.1 c).symm
    rw [e] at hx'
    simp only [star_one, one_mul, mul_one] at hx'
    exact h2 (by rw [two_mul]; nth_rw 1 [hx']; simp)
  refine ⟨a1, a2, ?_⟩
  have e1 : star (1 + x) * β = β * (1 - x) := by
    simp only [star_add, star_one, add_mul, mul_add, mul_neg, one_mul, mul_one, hx', sub_eq_add_neg]
  have e2 : star (1 - x) * β = β * (1 + x) := by
    simp only [star_sub, star_one, sub_mul, mul_add, one_mul, mul_one, hx', sub_neg_eq_add]
  have e3 : (1 - x) * (1 + x) = (1 + x) * (1 - x) := by noncomm_ring
  have a3 : star (1 + x) ≠ 0 := star_ne_zero.2 a1
  rw [star_mul, star_inv₀]
  calc (star (1 + x))⁻¹ * star (1 - x) * β * ((1 - x) * (1 + x)⁻¹)
      = (star (1 + x))⁻¹ * (star (1 - x) * β) * ((1 - x) * (1 + x)⁻¹) := by noncomm_ring
    _ = (star (1 + x))⁻¹ * β * ((1 + x) * (1 - x) * (1 + x)⁻¹) := by rw [e2]; noncomm_ring
    _ = (star (1 + x))⁻¹ * β * (1 - x) := by rw [← e3, mul_assoc (1 - x), mul_inv_cancel₀ a1, mul_one]
    _ = (star (1 + x))⁻¹ * (star (1 + x) * β) := by rw [e1]; noncomm_ring
    _ = β := by rw [← mul_assoc, inv_mul_cancel₀ a3, one_mul]
theorem real_app [Algebra.IsCentral k B] [CharZero B] (hd : Module.finrank k B = N ^ 2)
    (ψ : B →+* Matrix (Fin N) (Fin N) ℂ) (hψ : DenseRange ψ) (hstar : ∀ b, ψ (star b) = (ψ b)ᴴ)
    (β : Bˣ) (hs : star (β : B) = β) (u w : Fin N → ℂ)
    (hu : (bf (-(ψ (β⁻¹ : Bˣ))ᵀ) u u).re < 0) (hw : (bf (-(ψ (β⁻¹ : Bˣ))ᵀ) w w).re < 0) :
    w ∈ closure {w | ∃ γ : Bˣ, star (γ : B) * β * γ = β ∧
      ∃ z : ℂ, z ≠ 0 ∧ w = z • ((ψ γ)ᵀ *ᵥ u)} := by
  set P := ψ (β : B) with hP
  set R := ψ ((β⁻¹ : Bˣ) : B) with hR
  have PR : P * R = 1 := by rw [hP, hR, ← map_mul, Units.mul_inv, map_one]
  have RP : R * P = 1 := by rw [hP, hR, ← map_mul, Units.inv_mul, map_one]
  have Ph : Pᴴ = P := by rw [hP, ← hstar, hs]
  have Rh : Rᴴ = R := by
    rw [hR, ← hstar, Units.val_inv_eq_inv_val, star_inv₀, hs]
  have ct : ∀ M : Matrix (Fin N) (Fin N) ℂ, (Mᵀ)ᴴ = (Mᴴ)ᵀ := fun M => by ext i j; simp [conjTranspose_apply]
  have Qh : (-Rᵀ).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_neg, ct, Rh]
  obtain ⟨g, c, hc, hg, hgu⟩ := exists_isom Qh u w hu hw
  set h := gᵀ with hh
  have hR1 : h * (R * hᴴ) = R := by
    have := congrArg transpose hg
    simp only [transpose_mul, transpose_neg, transpose_transpose, ← ct] at this
    rw [← hh] at this
    have e : h * (-R * hᴴ) = -(h * (R * hᴴ)) := by noncomm_ring
    rw [e] at this
    exact neg_injective this
  have hP1 : hᴴ * P * h = P := by
    have e1 : h * (R * hᴴ * P) = 1 := by rw [← mul_assoc, ← mul_assoc, mul_assoc h, hR1, RP]
    have e2 := mul_eq_one_comm.1 e1
    calc hᴴ * P * h = P * (R * hᴴ * P * h) := by
          rw [← mul_assoc P, ← mul_assoc P, ← mul_assoc P, PR, one_mul, mul_assoc]
      _ = P := by rw [e2, mul_one]
  obtain ⟨t, ht, hdet⟩ := exists_unit_det h
  set H := t • h with hH
  have hHP : Hᴴ * P * H = P := by
    rw [hH, conjTranspose_smul]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hP1]
    rw [mul_comm, show star t * t = 1 from ht, one_smul]
  obtain ⟨d1, e1⟩ := cayley_cayley hdet
  have hsk := cayley_skew_of_preserves_form hdet hHP
  set X := cay H with hX
  have t0 : t ≠ 0 := fun c' => by simp [c'] at ht
  set z : ℂ := (t * c)⁻¹ with hz
  have z0 : z ≠ 0 := inv_ne_zero (mul_ne_zero t0 hc)
  let sk : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ := fun Y => Y - R * Yᴴ * P
  let G : Matrix (Fin N) (Fin N) ℂ → Fin N → ℂ := fun M => z • (Mᵀ *ᵥ u)
  have skc : Continuous sk :=
    continuous_id.sub ((continuous_const.matrix_mul continuous_id.matrix_conjTranspose).matrix_mul continuous_const)
  have Gc : Continuous G :=
    (continuous_id.matrix_transpose.matrix_mulVec continuous_const).const_smul z
  have hY : sk ((2⁻¹ : ℂ) • X) = X := by
    have e : Xᴴ * P = -(P * X) := eq_neg_of_add_eq_zero_left hsk
    have e2 : R * Xᴴ * P = -X := by rw [mul_assoc, e, mul_neg, ← mul_assoc, RP, one_mul]
    simp only [sk, conjTranspose_smul, smul_mul_assoc, mul_smul_comm, e2]
    have : star (2⁻¹ : ℂ) = 2⁻¹ := by simp
    rw [this, smul_neg, sub_neg_eq_add, ← add_smul]; norm_num
  have hF : ContinuousAt (fun Y => G (cay (sk Y))) ((2⁻¹ : ℂ) • X) := by
    have hc' : ContinuousAt (fun Y => cay (sk Y)) ((2⁻¹ : ℂ) • X) :=
      ContinuousAt.comp (g := cay) (f := sk) (by rw [hY]; exact continuousAt_cayley d1) skc.continuousAt
    exact ContinuousAt.comp (g := G) Gc.continuousAt hc'
  have hF0 : G (cay (sk ((2⁻¹ : ℂ) • X))) = w := by
    simp only [G]
    rw [hY, e1, hH, transpose_smul, hh, transpose_transpose, smul_mulVec, hgu, smul_smul, smul_smul, hz,
      mul_assoc, inv_mul_cancel₀ (mul_ne_zero t0 hc), one_smul]
  rw [mem_closure_iff_nhds]
  intro W hW
  have h1 : (fun Y => G (cay (sk Y))) ⁻¹' W ∈ nhds ((2⁻¹ : ℂ) • X) :=
    hF (by show W ∈ nhds (G (cay (sk ((2⁻¹ : ℂ) • X)))); rw [hF0]; exact hW)
  obtain ⟨_, hm, y, rfl⟩ := mem_closure_iff_nhds.1 (hψ ((2⁻¹ : ℂ) • X)) _ h1
  refine ⟨_, hm, ?_⟩
  set b : B := ((β : Bˣ) : B) with hb
  set bi : B := ((β⁻¹ : Bˣ) : B) with hbi
  have bib : bi * b = 1 := Units.inv_mul _
  have bbi : b * bi = 1 := Units.mul_inv _
  have sbi : star bi = bi := by rw [hbi, Units.val_inv_eq_inv_val, star_inv₀, hs]
  set x : B := y - bi * star y * b with hx
  have hx0 : star x * b + b * x = 0 := by
    have : star x = star y - b * y * bi := by
      rw [hx, star_sub, star_mul, star_mul, star_star, hs, sbi, mul_assoc]
    rw [this, hx]
    have e : (star y - b * y * bi) * b + b * (y - bi * star y * b) =
        star y * b - b * y * (bi * b) + b * y - (b * bi) * star y * b := by noncomm_ring
    rw [e, bib, bbi]; noncomm_ring
  obtain ⟨a1, a2, a3⟩ := unit_of_skew b β.ne_zero hs x hx0
  refine ⟨Units.mk0 _ (mul_ne_zero a2 (inv_ne_zero a1)), a3, z, z0, ?_⟩
  have hxs : ψ x = sk (ψ y) := by
    simp only [sk, hx, map_sub, map_mul, hstar, ← hbi, ← hR, hb, ← hP]
    rfl
  have hi : (1 + ψ x)⁻¹ = ψ (1 + x)⁻¹ := by
    apply inv_eq_right_inv
    rw [← map_one ψ, ← map_add, ← map_mul, mul_inv_cancel₀ a1]
  have : ψ ((1 - x) * (1 + x)⁻¹) = cay (sk (ψ y)) := by
    rw [← hxs, cay, hi, map_mul, map_sub, map_one]
  simp only [G, Units.val_mk0, this]
end UnitaryShimuraModels.UniformisationSurjectivity
end
end
section
open scoped Matrix ComplexConjugate
open Matrix Complex
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.UniformisationSurjectivity
variable {n : Type} [Fintype n] [DecidableEq n]
def OrthogonalLineProjection (P : Matrix n n ℂ) (v : n → ℂ) : Matrix n n ℂ := (bf P v v)⁻¹ • vecMulVec v (star v ᵥ* P)
theorem lineProjection_mulVec (P : Matrix n n ℂ) (v y : n → ℂ) : OrthogonalLineProjection P v *ᵥ y = ((bf P v v)⁻¹ * bf P v y) • v := by
  simp only [OrthogonalLineProjection, smul_mulVec, vecMulVec_mulVec, bf, op_smul_eq_smul, smul_smul, dotProduct_mulVec]
variable {P : Matrix n n ℂ} {v : n → ℂ}
theorem projection_mul_self₃ (hv : bf P v v ≠ 0) : OrthogonalLineProjection P v * OrthogonalLineProjection P v = OrthogonalLineProjection P v := by
  refine Matrix.toLin'.injective (LinearMap.ext fun y => ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← mulVec_mulVec, lineProjection_mulVec, lineProjection_mulVec P v y, sesqForm_smul_right₂]
  congr 1
  field_simp
theorem sesqForm_lineProjection_selfAdjoint (h : P.IsHermitian) (hv : bf P v v ≠ 0) (x y : n → ℂ) :
    bf P (OrthogonalLineProjection P v *ᵥ x) y = bf P x (OrthogonalLineProjection P v *ᵥ y) := by
  have hb : conj (bf P v v) = bf P v v := conj_hermitianForm₂ h v v
  rw [lineProjection_mulVec, lineProjection_mulVec, sesqForm_smul_left₂, sesqForm_smul_right₂, map_mul, map_inv₀, hb, conj_hermitianForm₂ h, ← conj_hermitianForm₂ h v x,
    conj_hermitianForm₂ h]
  ring
def S0 (P : Matrix n n ℂ) (v : n → ℂ) : Matrix n n ℂ := I • ((2 : ℂ) • OrthogonalLineProjection P v - 1)
theorem S0_sq (hv : bf P v v ≠ 0) : S0 P v * S0 P v = -1 := by
  have h := projection_mul_self₃ hv
  have T2 : ((2 : ℂ) • OrthogonalLineProjection P v - 1) * ((2 : ℂ) • OrthogonalLineProjection P v - 1) = 1 := by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_sub, sub_mul, mul_one, one_mul, h]
    module
  simp only [S0, smul_mul_assoc, mul_smul_comm, smul_smul, T2, I_mul_I]
  simp
theorem hermitianForm_mulVec_invariant (h : P.IsHermitian) (hv : bf P v v ≠ 0) (x y : n → ℂ) :
    bf P (S0 P v *ᵥ x) (S0 P v *ᵥ y) = bf P x y := by
  have h1 : ∀ z : n → ℂ, S0 P v *ᵥ z = I • ((2 : ℂ) • (OrthogonalLineProjection P v *ᵥ z) - z) := fun z => by
    simp [S0, smul_mulVec, sub_mulVec]
  have e : ∀ a b : n → ℂ, bf P (a - b) y = bf P a y - bf P b y := fun a b => by
    rw [sub_eq_add_neg, sesqForm_add_left₂, ← neg_one_smul ℂ b, sesqForm_smul_left₂]; simp; ring
  have e' : ∀ (a b c : n → ℂ), bf P c (a - b) = bf P c a - bf P c b := fun a b c => by
    rw [sub_eq_add_neg, sesqForm_add_right₂, ← neg_one_smul ℂ b, sesqForm_smul_right₂]; simp; ring
  have e'' : ∀ a b c : n → ℂ, bf P (a - b) c = bf P a c - bf P b c := fun a b c => by
    rw [sub_eq_add_neg, sesqForm_add_left₂, ← neg_one_smul ℂ b, sesqForm_smul_left₂]; simp; ring
  rw [h1, h1, sesqForm_smul_left₂, sesqForm_smul_right₂, e'', e', e', sesqForm_smul_left₂, sesqForm_smul_left₂, sesqForm_smul_right₂, sesqForm_smul_right₂,
    sesqForm_lineProjection_selfAdjoint h hv]
  have h2 : OrthogonalLineProjection P v *ᵥ (OrthogonalLineProjection P v *ᵥ y) = OrthogonalLineProjection P v *ᵥ y := by rw [mulVec_mulVec, projection_mul_self₃ hv]
  rw [h2, sesqForm_lineProjection_selfAdjoint h hv]
  have : conj I * I = 1 := by simp
  simp only [conj_I, map_ofNat]
  ring_nf
  simp
theorem S0_pos (h : P.IsHermitian) (hv : 0 < (bf P v v).re)
    (hp : ∀ y : n → ℂ, y ≠ 0 → bf P v y = 0 → (bf P y y).re < 0) (y : n → ℂ) (hy : y ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ bf P (S0 P v *ᵥ y) y = -I * r := by
  have hv0 : bf P v v ≠ 0 := fun c => by simp [c] at hv
  set yp := OrthogonalLineProjection P v *ᵥ y with hyp
  set ym := y - yp with hym
  have hy' : y = yp + ym := by simp [hym]
  have e1 : bf P v ym = 0 := by
    have : bf P v ym = bf P v y - bf P v yp := by
      rw [hym, sub_eq_add_neg, sesqForm_add_right₂, ← neg_one_smul ℂ yp, sesqForm_smul_right₂]; ring
    rw [this, hyp, lineProjection_mulVec, sesqForm_smul_right₂]
    field_simp
    simp
  set c := (bf P v v)⁻¹ * bf P v y with hc
  have e2 : yp = c • v := lineProjection_mulVec P v y
  have e3 : bf P yp ym = 0 := by rw [e2, sesqForm_smul_left₂, e1, mul_zero]
  have e4 : bf P ym yp = 0 := by rw [← conj_hermitianForm₂ h, e3, map_zero]
  have e5 : bf P yp y = bf P yp yp := by
    nth_rw 1 [hy']; rw [sesqForm_add_right₂, e3, add_zero]
  have e6 : bf P y y = bf P yp yp + bf P ym ym := by
    nth_rw 1 [hy']; nth_rw 1 [hy']
    rw [sesqForm_add_left₂, sesqForm_add_right₂, sesqForm_add_right₂, e3, e4]; ring
  have e7 : bf P yp yp = (Complex.normSq c * (bf P v v).re : ℝ) := by
    rw [e2, sesqForm_smul_left₂, sesqForm_smul_right₂, ← mul_assoc]
    push_cast
    rw [Complex.normSq_eq_conj_mul_self, sesqForm_self_real_of_isHermitian h v]
  have e8 : S0 P v *ᵥ y = I • ((2 : ℂ) • yp - y) := by simp [S0, smul_mulVec, sub_mulVec, hyp]
  have e9 : bf P ((2 : ℂ) • yp - y) y = 2 * bf P yp y - bf P y y := by
    rw [sub_eq_add_neg, sesqForm_add_left₂, ← neg_one_smul ℂ y, sesqForm_smul_left₂, sesqForm_smul_left₂]
    simp only [map_ofNat, map_neg, map_one]; ring
  set r₂ := (bf P ym ym).re with hr₂
  have e10 : bf P ym ym = r₂ := (sesqForm_self_real_of_isHermitian h ym).symm
  refine ⟨Complex.normSq c * (bf P v v).re - r₂, ?_, ?_⟩
  · by_cases hm : ym = 0
    · have h0 : r₂ = 0 := by simp [hr₂, hm, bf]
      have hc0 : c ≠ 0 := fun c' => hy (by rw [hy', hm, e2, c']; simp)
      have := mul_pos (Complex.normSq_pos.2 hc0) hv
      linarith
    · have h1 := hp ym hm e1
      have := mul_nonneg (Complex.normSq_nonneg c) hv.le
      linarith
  · rw [e8, sesqForm_smul_left₂, e9, e5, e6, e7, e10]
    simp only [conj_I]
    push_cast; ring
end UnitaryShimuraModels.UniformisationSurjectivity
end
end
section
open scoped Matrix ComplexConjugate TensorProduct
open Matrix Complex
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.UniformisationSurjectivity
theorem trace_mulLeft_matrix {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    LinearMap.trace ℂ _ (LinearMap.mulLeft ℂ A) = N * A.trace := by
  classical
  let b : Module.Basis (Fin N × Fin N) ℂ (Matrix (Fin N) (Fin N) ℂ) :=
    Module.Basis.ofEquivFun (LinearEquiv.curry ℂ ℂ (Fin N) (Fin N)).symm
  have hr : ∀ (M : Matrix (Fin N) (Fin N) ℂ) p, b.repr M p = M p.1 p.2 := fun M p =>
    Module.Basis.ofEquivFun_repr_apply (LinearEquiv.curry ℂ ℂ (Fin N) (Fin N)).symm M p
  have hb : ∀ p, b p = Matrix.single p.1 p.2 1 := fun p => by
    have e := congrFun (Module.Basis.coe_ofEquivFun (LinearEquiv.curry ℂ ℂ (Fin N) (Fin N)).symm) p
    ext i j
    have e2 := congrFun (congrFun e i) j
    refine e2.trans ?_
    simp [Matrix.single_apply, Pi.single_apply, Prod.ext_iff, eq_comm, Function.curry]
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply, hr, hb]
  rw [Fintype.sum_prod_type]
  simp [Matrix.mul_single_apply_same, Finset.mul_sum]
variable {k B : Type} [Field k] [DivisionRing B] [Algebra k B] [FiniteDimensional k B]
theorem emb_trace [Algebra.IsCentral k B] {N : ℕ} (hd : Module.finrank k B = N ^ 2) (φ : k →+* ℂ)
    (ψ : B →+* Matrix (Fin N) (Fin N) ℂ) (h : ∀ a, ψ (algebraMap k B a) = Matrix.scalar _ (φ a)) (b : B) :
    φ (LinearMap.trace k B (LinearMap.mulLeft k b)) = N * (ψ b).trace := by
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
  have h1 : (LinearMap.mulLeft k b).baseChange ℂ = (e.symm.toLinearMap ∘ₗ (LinearMap.mulLeft ℂ (ψ b))) ∘ₗ e.toLinearMap := by
    refine LinearMap.ext fun t => e.injective ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearMap.mulLeft_apply]
    induction t with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, mul_add]
    | tmul c y =>
      have e1 : ∀ (c : ℂ) (y : B), e (c ⊗ₜ y) = c • ψ y := fun c y => by
        change f (c ⊗ₜ y) = _
        simp [f, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, Algebra.smul_def, g]
      simp [e1, LinearMap.baseChange_tmul]
  have h2 := LinearMap.trace_baseChange (R := k) (A := ℂ) (LinearMap.mulLeft k b)
  rw [h1] at h2
  have h3 : LinearMap.trace ℂ _ ((e.symm.toLinearMap ∘ₗ (LinearMap.mulLeft ℂ (ψ b))) ∘ₗ e.toLinearMap) =
      LinearMap.trace ℂ _ (LinearMap.mulLeft ℂ (ψ b)) := by
    rw [LinearMap.comp_assoc, LinearMap.trace_comp_comm']
    simp [LinearMap.comp_assoc]
  rw [h3, trace_mulLeft_matrix] at h2
  exact h2.symm
end UnitaryShimuraModels.UniformisationSurjectivity
end
end
section
open scoped Matrix ComplexConjugate TensorProduct
open Matrix Complex
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.UniformisationSurjectivity
structure Sys (k B : Type) [Field k] [CharZero k] [DivisionRing B] [StarRing B] [Algebra k B] (N : ℕ) where
  W : Type
  [fW : Fintype W]
  [dW : DecidableEq W]
  ph : W → k →+* ℂ
  ps : W → B →+* Matrix (Fin N) (Fin N) ℂ
  sc : ∀ w a, ps w (algebraMap k B a) = Matrix.scalar _ (ph w a)
  st : ∀ w b, ps w (star b) = (ps w b)ᴴ
  trc : ∀ t : k, ((Algebra.trace ℚ k t : ℚ) : ℝ) = ∑ w, 2 * (ph w t).re
attribute [instance] Sys.fW Sys.dW
variable {k B : Type} [Field k] [CharZero k] [DivisionRing B] [StarRing B] [Algebra k B] [FiniteDimensional k B]
  {N : ℕ} (S : Sys k B N)
abbrev Sys.H : Type := S.W → Matrix (Fin N) (Fin N) ℂ
def Sys.rho : B →+ S.H where
  toFun y w := S.ps w y
  map_zero' := by ext; simp
  map_add' a b := by ext; simp
def trB (k : Type) {B : Type} [Field k] [CharZero k] [DivisionRing B] [Algebra k B] (y : B) : ℚ :=
  Algebra.trace ℚ k (LinearMap.trace k B (LinearMap.mulLeft k y))
theorem Sys.trace_eq_sum_re_matrixTrace [Algebra.IsCentral k B] (hd : Module.finrank k B = N ^ 2) (b : B) :
    (trB k b : ℝ) = ∑ w, 2 * N * ((S.ps w b).trace).re := by
  rw [trB, S.trc]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [emb_trace hd (S.ph w) (S.ps w) (S.sc w) b]
  simp [mul_assoc]
def Sys.RealTwistedTraceForm (ξ : k) (β : B) : S.H →ₗ[ℝ] S.H →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun Y Y' => ∑ w, 2 * N * (S.ph w ξ * ((Y w)ᴴ * S.ps w β * Y' w).trace).re)
    (fun Y Y' Z => by
      simp only [← Finset.sum_add_distrib, ← mul_add, ← Complex.add_re]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp [conjTranspose_add, add_mul, Matrix.trace_add, mul_add])
    (fun r Y Z => by
      simp only [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp [conjTranspose_smul, Matrix.trace_smul]
      ring)
    (fun Y Y' Z => by
      simp only [← Finset.sum_add_distrib, ← mul_add, ← Complex.add_re]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp [mul_add, Matrix.trace_add])
    (fun r Y Z => by
      simp only [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp [Matrix.trace_smul]
      ring)
theorem Sys.Ef_eq_sum_re_trace (ξ : k) (β : B) (Y Y' : S.H) :
    S.RealTwistedTraceForm ξ β Y Y' = ∑ w, 2 * N * (S.ph w ξ * ((Y w)ᴴ * S.ps w β * Y' w).trace).re := rfl
theorem Sys.Ef_rho_rho_eq_trB [Algebra.IsCentral k B] (hd : Module.finrank k B = N ^ 2) (ξ : k) (β y y' : B) :
    S.RealTwistedTraceForm ξ β (S.rho y) (S.rho y') = (trB k (algebraMap k B ξ * (star y * β * y')) : ℝ) := by
  rw [S.trace_eq_sum_re_matrixTrace hd, S.Ef_eq_sum_re_trace]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [Sys.rho, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_mul, S.sc, S.st]
  congr 2
  rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, smul_mul_assoc, one_mul, Matrix.trace_smul, smul_eq_mul]
theorem trace_eq_sum_sesquilinearForm (Y P Y' : Matrix (Fin N) (Fin N) ℂ) : (Yᴴ * P * Y').trace = ∑ j, bf P (Yᵀ j) (Y'ᵀ j) := by
  simp only [Matrix.trace, Matrix.diag, bf, Matrix.mul_assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.mul_apply, dotProduct, mulVec, conjTranspose_apply]
theorem col_mul (A Y : Matrix (Fin N) (Fin N) ℂ) (j) : (A * Y)ᵀ j = A *ᵥ (Yᵀ j) := by
  ext i; simp [Matrix.mul_apply, mulVec, dotProduct]
end UnitaryShimuraModels.UniformisationSurjectivity
end
end
section
open scoped Matrix ComplexConjugate TensorProduct
open Matrix Complex
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.UniformisationSurjectivity
variable {k B : Type} [Field k] [CharZero k] [DivisionRing B] [StarRing B] [Algebra k B] [FiniteDimensional k B]
  {N : ℕ} (S : Sys k B N) (w₀ : S.W) (β : B) (v : Fin N → ℂ)
def Sys.ComplexStructureMatrix (w : S.W) : Matrix (Fin N) (Fin N) ℂ := if w = w₀ then S0 (S.ps w₀ β) v else (-I) • 1
def Sys.J : Module.End ℝ S.H where
  toFun Y w := S.ComplexStructureMatrix w₀ β v w * Y w
  map_add' Y Y' := by ext1 w; simp [mul_add]
  map_smul' r Y := by ext1 w; simp
theorem Sys.J_apply (Y : S.H) (w) : S.J w₀ β v Y w = S.ComplexStructureMatrix w₀ β v w * Y w := rfl
structure Sys.Pt (ξ : k) : Prop where
  herm : star β = β
  line : 0 < (bf (S.ps w₀ β) v v).re
  perp : ∀ y : Fin N → ℂ, y ≠ 0 → bf (S.ps w₀ β) v y = 0 → (bf (S.ps w₀ β) y y).re < 0
  pd : ∀ w, w ≠ w₀ → ∀ y : Fin N → ℂ, y ≠ 0 → 0 < (bf (S.ps w β) y y).re
  neg : ∀ w, w ≠ w₀ → (S.ph w ξ).im * (S.ph w₀ ξ).im < 0
  imag : ∀ w, (S.ph w ξ).re = 0
  ne : (S.ph w₀ ξ).im ≠ 0
variable {S w₀ β v} {ξ : k} (h : S.Pt w₀ β v ξ)
include h
theorem Sys.Pt.hm (w) : (S.ps w β).IsHermitian := by
  rw [Matrix.IsHermitian, ← S.st, h.herm]
theorem Sys.Pt.v0 : bf (S.ps w₀ β) v v ≠ 0 := fun c => by have := h.line; simp [c] at this
theorem Sys.Pt.Sm_mul_self_eq_neg_one (w) : S.ComplexStructureMatrix w₀ β v w * S.ComplexStructureMatrix w₀ β v w = -1 := by
  by_cases c : w = w₀
  · simp only [Sys.ComplexStructureMatrix, c, if_true]; exact S0_sq h.v0
  · simp only [Sys.ComplexStructureMatrix, c, if_false, smul_mul_smul_comm, mul_one, neg_mul_neg, I_mul_I]
    simp
theorem Sys.Pt.J_sq : S.J w₀ β v * S.J w₀ β v = -1 := by
  refine LinearMap.ext fun Y => funext fun w => ?_
  change S.ComplexStructureMatrix w₀ β v w * (S.ComplexStructureMatrix w₀ β v w * Y w) = -Y w
  rw [← Matrix.mul_assoc, h.Sm_mul_self_eq_neg_one]; simp
theorem Sys.Pt.sesqForm_Sm_mulVec_invariant (w) (x y : Fin N → ℂ) :
    bf (S.ps w β) (S.ComplexStructureMatrix w₀ β v w *ᵥ x) (S.ComplexStructureMatrix w₀ β v w *ᵥ y) = bf (S.ps w β) x y := by
  by_cases c : w = w₀
  · subst c; simp only [Sys.ComplexStructureMatrix, if_true]; exact hermitianForm_mulVec_invariant (h.hm w) h.v0 x y
  · simp only [Sys.ComplexStructureMatrix, c, if_false, smul_mulVec, one_mulVec, sesqForm_smul_left₂, sesqForm_smul_right₂]
    simp [← mul_assoc]
theorem Sys.Pt.Ef_J_invariant (Y Y' : S.H) : S.RealTwistedTraceForm ξ β (S.J w₀ β v Y) (S.J w₀ β v Y') = S.RealTwistedTraceForm ξ β Y Y' := by
  simp only [Sys.Ef_eq_sum_re_trace, Sys.J_apply, trace_eq_sum_sesquilinearForm, col_mul, h.sesqForm_Sm_mulVec_invariant]
theorem Sys.Pt.Ef_self_eq_zero (Y : S.H) : S.RealTwistedTraceForm ξ β Y Y = 0 := by
  rw [Sys.Ef_eq_sum_re_trace]
  refine Finset.sum_eq_zero fun w _ => ?_
  have h1 : (S.ph w ξ * ((Y w)ᴴ * S.ps w β * Y w).trace).re = 0 := by
    rw [trace_eq_sum_sesquilinearForm, Complex.mul_re, h.imag w, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero]
    right
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := sesqForm_self_real_of_isHermitian (h.hm w) ((Y w)ᵀ j)
    rw [← this]; simp
  rw [h1, mul_zero]
theorem Sys.Pt.col_pos (w) (y : Fin N → ℂ) (hy : y ≠ 0) :
    0 < (S.ph w₀ ξ).im * (S.ph w ξ * bf (S.ps w β) (S.ComplexStructureMatrix w₀ β v w *ᵥ y) y).re := by
  set e := (S.ph w₀ ξ).im with he
  by_cases c : w = w₀
  · subst c
    obtain ⟨r, hr, e1⟩ := S0_pos (h.hm w) h.line h.perp y hy
    simp only [Sys.ComplexStructureMatrix, if_true, e1]
    have : (S.ph w ξ * (-I * r)).re = e * r := by
      simp [Complex.mul_re, Complex.mul_im, he]
    rw [this]
    have := mul_pos (mul_self_pos.2 h.ne) hr
    nlinarith
  · have hp := h.pd w c y hy
    set r := (bf (S.ps w β) y y).re with hr
    have e1 : bf (S.ps w β) y y = r := (sesqForm_self_real_of_isHermitian (h.hm w) y).symm
    simp only [Sys.ComplexStructureMatrix, c, if_false, smul_mulVec, one_mulVec, sesqForm_smul_left₂, e1]
    have : (S.ph w ξ * (conj (-I) * r)).re = -(S.ph w ξ).im * r := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [this]
    have := mul_pos (neg_pos.2 (h.neg w c)) hp
    nlinarith
theorem Sys.Pt.im_mul_Ef_J_self_pos (Y : S.H) (hY : Y ≠ 0) :
    0 < (S.ph w₀ ξ).im * S.RealTwistedTraceForm ξ β (S.J w₀ β v Y) Y := by
  obtain ⟨w, hw⟩ : ∃ w, Y w ≠ 0 := by
    by_contra c; push_neg at c; exact hY (funext c)
  obtain ⟨j, hj⟩ : ∃ j, (Y w)ᵀ j ≠ 0 := by
    by_contra c; push_neg at c
    exact hw (by ext a b; exact congrFun (c b) a)
  set e := (S.ph w₀ ξ).im with he
  have hN : (0 : ℝ) < N := by
    have : 0 < N := j.pos
    exact_mod_cast this
  have key : ∀ w (y : Fin N → ℂ), 0 ≤ e * (S.ph w ξ * bf (S.ps w β) (S.ComplexStructureMatrix w₀ β v w *ᵥ y) y).re := fun w y => by
    by_cases c : y = 0
    · simp [c, bf]
    · exact (h.col_pos w y c).le
  rw [Sys.Ef_eq_sum_re_trace, Finset.mul_sum]
  have term : ∀ w, e * (2 * N * (S.ph w ξ * ((S.J w₀ β v Y w)ᴴ * S.ps w β * Y w).trace).re) =
      ∑ j, 2 * N * (e * (S.ph w ξ * bf (S.ps w β) (S.ComplexStructureMatrix w₀ β v w *ᵥ (Y w)ᵀ j) ((Y w)ᵀ j)).re) := fun w => by
    rw [trace_eq_sum_sesquilinearForm, Finset.mul_sum, Complex.re_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Sys.J_apply, col_mul]; ring
  refine Finset.sum_pos' (fun w _ => ?_) ⟨w, Finset.mem_univ _, ?_⟩
  · rw [term]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (key _ _)
  · rw [term]
    exact Finset.sum_pos' (fun j _ => mul_nonneg (by positivity) (key _ _))
      ⟨j, Finset.mem_univ _, mul_pos (by positivity) (h.col_pos w _ hj)⟩
end UnitaryShimuraModels.UniformisationSurjectivity
end
end
section
open scoped Matrix ComplexConjugate TensorProduct
open Matrix Complex
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.UniformisationSurjectivity
variable {k B : Type} [Field k] [CharZero k] [DivisionRing B] [StarRing B] [Algebra k B] [FiniteDimensional k B]
  {N : ℕ} (S : Sys k B N)
def trL (k : Type) {B : Type} [Field k] [CharZero k] [DivisionRing B] [CharZero B] [Algebra k B] : B →ₗ[ℚ] ℚ :=
  (Algebra.trace ℚ k) ∘ₗ ((LinearMap.trace k B) ∘ₗ (LinearMap.mul k B)).restrictScalars ℚ
theorem traceLinearMap_apply₂ [CharZero B] (y : B) : trL k y = trB k y := rfl
theorem algebraTrace_one_ne_zero [FiniteDimensional ℚ k] (hd : 0 < Module.finrank k B) : trB k (1 : B) ≠ 0 := by
  have : Nontrivial B := inferInstance
  rw [trB, LinearMap.mulLeft_one, ← Module.End.one_eq_id, LinearMap.trace_one]
  have e : ((Module.finrank k B : ℕ) : k) = algebraMap ℚ k (Module.finrank k B : ℕ) := by simp
  rw [e, Algebra.trace_algebraMap]
  have h1 : 0 < Module.finrank ℚ k := Module.finrank_pos
  simp only [nsmul_eq_mul]
  have : ((Module.finrank ℚ k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast h1.ne'
  exact mul_ne_zero this (by exact_mod_cast hd.ne')
def Sys.Lam (y : B) : S.H →ₗ[ℝ] ℝ where
  toFun Y := ∑ w, 2 * N * ((S.ps w y * Y w).trace).re
  map_add' Y Y' := by
    simp only [← Finset.sum_add_distrib, ← mul_add, ← Complex.add_re]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp [mul_add, Matrix.trace_add]
  map_smul' r Y := by
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp [Matrix.trace_smul]
    ring
theorem Sys.Lam_rho [Algebra.IsCentral k B] (hd : Module.finrank k B = N ^ 2) (y b : B) :
    S.Lam y (S.rho b) = (trB k (y * b) : ℝ) := by
  rw [S.trace_eq_sum_re_matrixTrace hd]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp [Sys.Lam, Sys.rho]
theorem Sys.rho_indep [Algebra.IsCentral k B] [CharZero B] [FiniteDimensional ℚ k]
    (hd : Module.finrank k B = N ^ 2) {n : ℕ} (u : Module.Basis (Fin n) ℚ B) :
    LinearIndependent ℝ (fun l => S.rho (u l)) := by
  have hf : FiniteDimensional ℚ B := Module.Finite.trans k B
  let q : B →ₗ[ℚ] Module.Dual ℚ B := LinearMap.mk₂ ℚ (fun y b => trL k (y * b))
    (fun _ _ _ => by rw [add_mul, map_add]) (fun c y b => by rw [smul_mul_assoc, map_smul])
    (fun _ _ _ => by rw [mul_add, map_add]) (fun c y b => by rw [mul_smul_comm, map_smul])
  have hi : Function.Injective q := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    by_contra c
    have h1 : trL k (y * y⁻¹) = 0 := congrArg (fun f => f y⁻¹) hy
    rw [mul_inv_cancel₀ c, traceLinearMap_apply₂] at h1
    exact algebraTrace_one_ne_zero (by rw [Module.finrank_pos_iff]; infer_instance) h1
  have hs : Function.Surjective q :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (Subspace.dual_finrank_eq).symm).1 hi
  rw [Fintype.linearIndependent_iff]
  intro r hr m
  obtain ⟨y, hy⟩ := hs (u.coord m)
  have h2 := congrArg (S.Lam y) hr
  simp only [map_sum, map_smul, map_zero, S.Lam_rho hd, smul_eq_mul] at h2
  have h3 : ∀ l, (trB k (y * u l) : ℝ) = if l = m then 1 else 0 := fun l => by
    have : trL k (y * u l) = u.coord m (u l) := congrArg (fun f => f (u l)) hy
    rw [traceLinearMap_apply₂] at this
    rw [this]
    by_cases e : l = m
    · subst e; simp
    · simp [e, Finsupp.single_apply, Ne.symm e]
  simpa [h3] using h2
end UnitaryShimuraModels.UniformisationSurjectivity
end
end
section
open scoped Matrix ComplexConjugate TensorProduct
open Matrix Complex
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.UniformisationSurjectivity
variable {k B : Type} [Field k] [CharZero k] [DivisionRing B] [StarRing B] [Algebra k B] [FiniteDimensional k B]
  {N : ℕ} (S : Sys k B N)
def Sys.T (b : B) : Module.End ℝ S.H where
  toFun Y w := Y w * S.ps w b
  map_add' Y Y' := by ext1 w; simp [add_mul]
  map_smul' r Y := by ext1 w; simp
theorem Sys.T_apply (b : B) (Y : S.H) (w) : S.T b Y w = Y w * S.ps w b := rfl
theorem Sys.T_rho (b y : B) : S.T b (S.rho y) = S.rho (y * b) := by
  ext1 w; simp [Sys.T_apply, Sys.rho]
theorem Sys.T_add (b b' : B) (Y : S.H) : S.T (b + b') Y = S.T b Y + S.T b' Y := by
  ext1 w; simp [Sys.T_apply, mul_add]
theorem Sys.T_mul (b b' : B) (Y : S.H) : S.T (b * b') Y = S.T b' (S.T b Y) := by
  ext1 w; simp [Sys.T_apply, Matrix.mul_assoc]
theorem Sys.T_one (Y : S.H) : S.T 1 Y = Y := by
  ext1 w; simp [Sys.T_apply]
variable {S} {w₀ : S.W} {β : B} {v : Fin N → ℂ}
theorem Sys.T_J (b : B) (Y : S.H) : S.T b (S.J w₀ β v Y) = S.J w₀ β v (S.T b Y) := by
  ext1 w; simp [Sys.T_apply, Sys.J_apply, Matrix.mul_assoc]
theorem Sys.Ef_T_adjoint_star (ξ : k) (b : B) (Y Y' : S.H) : S.RealTwistedTraceForm ξ β (S.T b Y) Y' = S.RealTwistedTraceForm ξ β Y (S.T (star b) Y') := by
  simp only [Sys.Ef_eq_sum_re_trace, Sys.T_apply, S.st, conjTranspose_mul, Matrix.mul_assoc]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]
variable {g : ℕ} {ι : S.H ≃ₗ[ℝ] (Fin g → ℂ)} (hι : ∀ h, ι (S.J w₀ β v h) = I • ι h)
include hι
theorem scal (c : ℂ) (h : S.H) : ι (c.re • h + c.im • S.J w₀ β v h) = c • ι h := by
  rw [map_add, map_smul, map_smul, hι]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  nth_rw 3 [← Complex.re_add_im c]
  ring
def Tc (b : B) : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ) where
  toFun z := ι (S.T b (ι.symm z))
  map_add' z z' := by simp
  map_smul' c z := by
    have : ι.symm (c • z) = c.re • ι.symm z + c.im • S.J w₀ β v (ι.symm z) := by
      rw [LinearEquiv.symm_apply_eq, scal hι, LinearEquiv.apply_symm_apply]
    rw [this, map_add, map_smul, map_smul, Sys.T_J, RingHom.id_apply, scal hι]
theorem complexRightMul_apply (b : B) (Y : S.H) : Tc hι b (ι Y) = ι (S.T b Y) := by simp [Tc]
end UnitaryShimuraModels.UniformisationSurjectivity
end
end
section
open scoped Matrix ComplexConjugate TensorProduct
open Matrix Complex
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.UniformisationSurjectivity
variable {k B : Type} [Field k] [CharZero k] [DivisionRing B] [StarRing B] [Algebra k B] [FiniteDimensional k B]
  {N : ℕ} {S : Sys k B N} {w₀ : S.W} {β : B} {v : Fin N → ℂ} {ξ : k}
variable (S w₀ v) in
def Sys.emb (r : Fin N → ℂ) : S.H := Pi.single w₀ (vecMulVec v r)
theorem Sys.T_alg (a : k) (Y : S.H) (w) : S.T (algebraMap k B a) Y w = S.ph w a • Y w := by
  rw [Sys.T_apply, S.sc, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, mul_smul_comm, mul_one]
theorem lineProjection_mul_vecMulVec {P : Matrix (Fin N) (Fin N) ℂ} (h : bf P v v ≠ 0) (r : Fin N → ℂ) :
    OrthogonalLineProjection P v * vecMulVec v r = vecMulVec v r := by
  rw [Matrix.mul_vecMulVec, lineProjection_mulVec]
  have : (bf P v v)⁻¹ * bf P v v = 1 := inv_mul_cancel₀ h
  rw [this, one_smul]
theorem projection_mul_eq_vecMulVec (P M : Matrix (Fin N) (Fin N) ℂ) :
    OrthogonalLineProjection P v * M = (bf P v v)⁻¹ • vecMulVec v (star v ᵥ* (P * M)) := by
  rw [OrthogonalLineProjection, smul_mul_assoc, Matrix.vecMulVec_mul, Matrix.vecMul_vecMul]
variable (h : S.Pt w₀ β v ξ)
include h
theorem Sys.Pt.J_emb (r : Fin N → ℂ) : S.J w₀ β v (S.emb w₀ v r) = I • S.emb w₀ v r := by
  ext1 w
  by_cases c : w = w₀
  · subst c
    simp only [Sys.J_apply, Sys.ComplexStructureMatrix, if_true, Sys.emb, Pi.single_eq_same, Pi.smul_apply, S0, smul_mul_assoc,
      sub_mul, lineProjection_mul_vecMulVec h.v0, one_mul]
    rw [two_smul, add_sub_cancel_right]
  · simp [Sys.J_apply, Sys.emb, Pi.single_eq_of_ne c]
theorem Sys.Pt.v_ne : v ≠ 0 := fun c => h.v0 (by simp [c, bf])
variable {g : ℕ} {ι : S.H ≃ₗ[ℝ] (Fin g → ℂ)} (hι : ∀ h, ι (S.J w₀ β v h) = I • ι h)
include hι
theorem scal' {Y : S.H} (hY : S.J w₀ β v Y = I • Y) (c : ℂ) : ι (c • Y) = c • ι Y := by
  rw [← scal hι c Y, hY]
  congr 1
  ext w i j
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
  nth_rw 1 [← Complex.re_add_im c]
  ring
theorem Sys.Pt.emb_smul (c : ℂ) (r : Fin N → ℂ) : ι (c • S.emb w₀ v r) = c • ι (S.emb w₀ v r) :=
  scal' h hι (h.J_emb r) c
def Sys.Pt.kap : (Fin N → ℂ) →ₗ[ℂ] (Fin g → ℂ) where
  toFun r := ι (S.emb w₀ v r)
  map_add' r r' := by
    rw [← map_add]; congr 1
    ext1 w
    by_cases c : w = w₀
    · subst c; simp [Sys.emb, Matrix.vecMulVec_add]
    · simp [Sys.emb, Pi.single_eq_of_ne c]
  map_smul' c r := by
    rw [RingHom.id_apply, ← h.emb_smul hι]; congr 1
    ext1 w
    by_cases e : w = w₀
    · subst e; simp [Sys.emb, Matrix.vecMulVec_smul]
    · simp [Sys.emb, Pi.single_eq_of_ne e]
theorem Sys.Pt.kap_apply (r : Fin N → ℂ) : h.kap hι r = ι (S.emb w₀ v r) := rfl
theorem Sys.Pt.kap_inj : Function.Injective (h.kap hι) := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  have h1 : S.emb w₀ v r = 0 := ι.injective (by rw [map_zero]; exact hr)
  have h2 : vecMulVec v r = 0 := by simpa [Sys.emb] using congrFun h1 w₀
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra c; push_neg at c; exact h.v_ne (funext c)
  ext j
  have := congrFun (congrFun h2 i) j
  simpa [vecMulVec_apply, hi] using this
variable {a : k} {α : ℂ} (ha : ∀ w, S.ph w a = α)
include ha
theorem Sys.Pt.Tc_sub_conj_smul_eq_projection (Y : S.H) : Tc hι (algebraMap k B a) (ι Y) - conj α • ι Y =
    ι (Pi.single w₀ ((α - conj α) • (OrthogonalLineProjection (S.ps w₀ β) v * Y w₀))) := by
  rw [complexRightMul_apply, ← scal hι (conj α), ← map_sub]
  congr 1
  ext1 w
  have hx : α = (α.re : ℂ) + α.im * I := (Complex.re_add_im α).symm
  by_cases c : w = w₀
  · subst c
    ext i j
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Sys.T_alg, ha, Sys.J_apply, Sys.ComplexStructureMatrix, if_true, S0,
      smul_mul_assoc, sub_mul, one_mul, Pi.single_eq_same, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Complex.real_smul, conj_re, conj_im]
    set p := (OrthogonalLineProjection (S.ps w β) v * Y w) i j
    set y := Y w i j
    have hc : conj α = (α.re : ℂ) - α.im * I := by
      apply Complex.ext <;> simp
    generalize α.re = ar at hc hx ⊢
    generalize α.im = ai at hc hx ⊢
    rw [hc, hx]
    push_cast
    ring
  · ext i j
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Sys.T_alg, ha, Sys.J_apply, Sys.ComplexStructureMatrix, c, if_false,
      smul_mul_assoc, one_mul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Complex.real_smul, conj_re, conj_im, Pi.single_eq_of_ne c, Matrix.zero_apply]
    generalize α.re = ar at hx ⊢
    generalize α.im = ai at hx ⊢
    rw [hx]
    push_cast
    ring
theorem Sys.Pt.complexRightMul_rho_sub (y : B) : Tc hι (algebraMap k B a) (ι (S.rho y)) - conj α • ι (S.rho y) =
    ((α - conj α) * (bf (S.ps w₀ β) v v)⁻¹) • h.kap hι (star v ᵥ* (S.ps w₀ β * S.ps w₀ y)) := by
  rw [h.Tc_sub_conj_smul_eq_projection hι ha, Sys.Pt.kap_apply, ← h.emb_smul hι]
  congr 1
  ext1 w
  by_cases c : w = w₀
  · subst c
    simp [Sys.emb, Sys.rho, projection_mul_eq_vecMulVec, smul_smul]
  · simp [Sys.emb, Pi.single_eq_of_ne c]
theorem Sys.Pt.ker_iff (him : α.im ≠ 0) (z : Fin g → ℂ) :
    Tc hι (algebraMap k B a) z = α • z ↔ z ∈ LinearMap.range (h.kap hι) := by
  have hx : α = (α.re : ℂ) + α.im * I := (Complex.re_add_im α).symm
  have hi0 : (α.im : ℂ) ≠ 0 := by exact_mod_cast him
  have two_I : (2 : ℂ) * (α.im : ℂ) * I ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hi0) I_ne_zero
  constructor
  · intro hz
    obtain ⟨Y, rfl⟩ := ι.surjective z
    rw [complexRightMul_apply, ← scal hι α] at hz
    have hT := ι.injective hz
    have hw : ∀ w, w ≠ w₀ → Y w = 0 := fun w c => by
      ext i j
      have e := congrFun (congrFun (congrFun hT w) i) j
      simp only [Sys.T_alg, ha, Pi.add_apply, Pi.smul_apply, Sys.J_apply, Sys.ComplexStructureMatrix, c, if_false, smul_mul_assoc,
        one_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul] at e
      set y := Y w i j
      generalize α.re = ar at e hx
      generalize α.im = ai at e hx two_I
      rw [hx] at e
      have : (2 * (ai : ℂ) * I) * y = 0 := by linear_combination e
      simpa [two_I] using this
    have hA : OrthogonalLineProjection (S.ps w₀ β) v * Y w₀ = Y w₀ := by
      ext i j
      have e := congrFun (congrFun (congrFun hT w₀) i) j
      simp only [Sys.T_alg, ha, Pi.add_apply, Pi.smul_apply, Sys.J_apply, Sys.ComplexStructureMatrix, if_true, S0, smul_mul_assoc,
        sub_mul, one_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul] at e
      set p := (OrthogonalLineProjection (S.ps w₀ β) v * Y w₀) i j
      set y := Y w₀ i j
      generalize α.re = ar at e hx
      generalize α.im = ai at e hx two_I
      rw [hx] at e
      have : (2 * (ai : ℂ) * I) * (p - y) = 0 := by linear_combination -e
      have h0 : p - y = 0 := by simpa [two_I] using this
      exact sub_eq_zero.1 h0
    refine ⟨(bf (S.ps w₀ β) v v)⁻¹ • (star v ᵥ* (S.ps w₀ β * Y w₀)), ?_⟩
    rw [Sys.Pt.kap_apply]
    congr 1
    ext1 w
    by_cases c : w = w₀
    · subst c
      rw [Sys.emb, Pi.single_eq_same, Matrix.vecMulVec_smul, ← projection_mul_eq_vecMulVec, hA]
    · rw [hw w c, Sys.emb, Pi.single_eq_of_ne c]
  · rintro ⟨r, rfl⟩
    rw [Sys.Pt.kap_apply, complexRightMul_apply, ← h.emb_smul hι]
    congr 1
    ext1 w
    rw [Sys.T_alg, ha]; rfl
theorem Sys.Pt.Tc_algebraMap_kap_eq_smul (z : k) (r : Fin N → ℂ) :
    Tc hι (algebraMap k B z) (h.kap hι r) = S.ph w₀ z • h.kap hι r := by
  rw [Sys.Pt.kap_apply, complexRightMul_apply, ← h.emb_smul hι]
  congr 1
  ext1 w
  by_cases c : w = w₀
  · subst c; rw [Sys.T_alg]; rfl
  · simp [Sys.T_alg, Sys.emb, Pi.single_eq_of_ne c]
end UnitaryShimuraModels.UniformisationSurjectivity
end
end
