import Gln.Functoriality.SmallRank.RealGroups.UnitaryDiscreteSeries.BruhatFunctions
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.RealGroups.UnitaryDiscreteSeries.SingularValueDecomposition
import Gln.Functoriality.SmallRank.RealGroups.UnitaryDiscreteSeries.InductionStep
import Gln.Functoriality.SmallRank.RealGroups.UnitaryDiscreteSeries.CharacterInduction
section
open MeasureTheory Matrix
open scoped Kronecker InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryWhittaker.DualPairNonvanishing
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.Hs AutomorphicComparison
variable {κ : Type} [Fintype κ] [DecidableEq κ]
theorem height_maximalCompact_mul_mul {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ} {k k' : UC S} (h : k ∈ RealUnitaryMaximalCompact S) (h' : k' ∈ RealUnitaryMaximalCompact S)
    (a : UC S) : hgt (k * a * k') = hgt a := by
  have : 1 + mat (k * a * k') * (mat (k * a * k'))ᴴ = mat k * ((1 + mat a * (mat a)ᴴ) * (mat k)ᴴ) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, mem_realUnitaryMaximalCompact.1 h, mat_mul, mat_mul, conjTranspose_mul,
      conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (mat k'), mem_realUnitaryMaximalCompact.1 h', Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  rw [hgt, this, det_mul_comm, Matrix.mul_assoc, mul_eq_one_comm.1 (mem_realUnitaryMaximalCompact.1 h), Matrix.mul_one, hgt]
theorem exists_cartan_decomposition_det_le (g : UC (SplitHermitianForm₃ κ)) : ∃ k ∈ RealUnitaryMaximalCompact (SplitHermitianForm₃ κ), ∃ k' ∈ RealUnitaryMaximalCompact (SplitHermitianForm₃ κ), ∃ a, g = k * a * k' ∧ (mat a).toBlocks₂₁ = 0 ∧
    ‖(mat a).toBlocks₁₁.det‖ ≤ 2 ^ Fintype.card κ * hgt g ^ (-1 / 2 : ℝ) := by
  obtain ⟨η, r, hr, fr⟩ := Hs.frame (hSJ (κ := κ))
  obtain ⟨U, -, -, f0, -⟩ := fr 0 isHermitian_zero (by simp)
  have hN : Fintype.card (κ ⊕ κ) = 2 * Fintype.card κ := by simp [two_mul]
  generalize Fintype.card (κ ⊕ κ) = N at *
  have e0 : Hs.S0 N r η = Uᴴ * (SplitHermitianForm₃ κ * U) := by rw [f0.s, f0.can]
  have ss : ∀ a : Fin N, Hs.sw r (Hs.sw r a) = a := fun a => by
    unfold Hs.sw; split_ifs with p q <;> simp_all [or_comm]
  have η2 : ∀ _ : Fin N, η * η = 1 := fun a => by
    have : Hs.S0 N r η * Hs.S0 N r η = 1 := by
      rw [e0, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc U, f0.r', Matrix.one_mul, ← Matrix.mul_assoc (SplitHermitianForm₃ κ),
        hSJ.2, Matrix.one_mul, f0.l]
    have := congrFun (congrFun this a) a
    rw [mul_apply, Finset.sum_eq_single (Hs.sw r a) (fun b _ e => by simp [Hs.S0, e]) (by simp)] at this
    simpa [Hs.S0, ss] using this
  have rK : r = Fintype.card κ := by
    by_contra ne
    let a : Fin N := ⟨r, by omega⟩
    have t : (Hs.S0 N r η).trace = 0 := by
      rw [e0, trace_mul_comm, Matrix.mul_assoc, f0.r', Matrix.mul_one]; simp [SplitHermitianForm₃, trace]
    simp only [trace, diag, Hs.S0, of_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_eq_zero,
      Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at t
    rcases t with t | t
    · exact t (Finset.mem_univ a) (by rw [Hs.sw, if_neg (by simp only [Fin.val_rev, a]; omega)])
    · simpa [t] using η2 a
  let e := Fintype.equivFinOfCardEq rK.symm
  let φ : κ ⊕ κ → Fin N := Sum.elim (fun i => ⟨e i, by omega⟩) fun i => Fin.rev ⟨e i, by omega⟩
  have pb : Function.Bijective φ := (Fintype.bijective_iff_injective_and_card _).2 ⟨by
    rintro (i | i) (j | j) h <;> have := (e i).2 <;> have := (e j).2 <;>
      simp only [φ, Sum.elim_inl, Sum.elim_inr, Fin.ext_iff, Fin.val_rev] at h <;>
      first | omega | exact congrArg _ (e.injective (Fin.ext (by omega))), by simp [hN, two_mul]⟩
  have sr : ∀ a : Fin N, Hs.sw r a = a.rev := fun a => if_pos (by rw [Fin.val_rev]; omega)
  let s : κ ⊕ κ → ℂ := Sum.elim 1 fun _ => -Complex.I * η
  have s1 : ∀ I, s I * star (s I) = 1 := by
    rintro (i | i)
    · simp [s]
    · rcases mul_self_eq_one_iff.1 (η2 (φ (.inl i))) with h | h <;> simp [s, h]
  let V : Matrix (κ ⊕ κ) (Fin N) ℂ := of fun I a => if a = φ I then s I else 0
  have cj : ∀ d : Fin N → ℂ, V * diagonal d * Vᴴ = diagonal fun I => d (φ I) := fun d => Matrix.ext fun I J => by
    simp only [V, mul_apply, diagonal_apply, conjTranspose_apply, of_apply, apply_ite star, star_zero, ite_mul, zero_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, pb.1.eq_iff]
    by_cases q : I = J
    · subst q; simp only [if_true]; rw [mul_right_comm, s1, one_mul]
    · simp [q, Ne.symm q]
  have v1 : V * Vᴴ = 1 := by simpa using cj 1
  have f : Hs.Fr (SplitHermitianForm₃ κ) r η V := ⟨(mul_eq_one_comm_of_equiv (Equiv.ofBijective _ pb)).1 v1, v1, Matrix.ext fun I a => by
    have : (V * Hs.S0 N r η) I a = if a = (φ I).rev then s I * η else 0 := by
      simp only [V, mul_apply, Hs.S0, sr, of_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        mul_ite, mul_zero, Fin.rev_eq_iff]
    rw [this]
    have := η2 a
    have r1 : ∀ i, (φ (.inl i)).rev = φ (.inr i) := fun _ => rfl
    have r2 : ∀ i, (φ (.inr i)).rev = φ (.inl i) := fun _ => Fin.rev_rev _
    have m1 : ∀ (X : Matrix (κ ⊕ κ) (Fin N) ℂ) i, (SplitHermitianForm₃ κ * X) (.inl i) a = Complex.I * X (.inr i) a ∧
        (SplitHermitianForm₃ κ * X) (.inr i) a = -Complex.I * X (.inl i) a := fun X i => by simp [SplitHermitianForm₃, mul_apply, one_apply, apply_ite Neg.neg]
    rcases I with i | i <;> simp only [r1, r2, (m1 V _).1, (m1 V _).2, V, of_apply] <;> split_ifs with q <;>
      simp only [s, Sum.elim_inl, Sum.elim_inr, Pi.one_apply, mul_zero]
    · linear_combination (-η) * Complex.I_mul_I
    · linear_combination Complex.I * η2 a⟩
  obtain ⟨k, hk, k', hk', H, hH, eg, -⟩ := Hs.exists_cartan_decomposition_norm_le hSJ hr f fr g
  have ma : mat (Hs.aH hSJ f H) = diagonal fun I => (Real.exp (Hs.wl H (φ I)) : ℂ) := cj _
  have w1 : ∀ i, Hs.wl H (φ (.inl i)) = -H (e i) := fun i => by
    have := (e i).2
    rw [Hs.wl, Hs.ex_ge H (by simp only [φ, Sum.elim_inl, Fin.val_rev]; omega), zero_sub]; exact congrArg _ (ex_val H _)
  have w2 : ∀ i, Hs.wl H (φ (.inr i)) = H (e i) := fun i => by
    rw [show φ (.inr i) = Hs.sw r (φ (.inl i)) from (sr _).symm, Hs.wl_swap_eq_neg₂, w1, neg_neg]
  refine ⟨k, hk, k', hk', _, eg, by rw [ma, toBlocks₂₁_diagonal], ?_⟩
  have hg : hgt (Hs.aH hSJ f H) = ∏ i, (1 + Real.exp (-H (e i)) ^ 2) * (1 + Real.exp (H (e i)) ^ 2) := by
    rw [hgt, ma, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one, diagonal_add, det_diagonal,
      Fintype.prod_sum_type, ← Finset.prod_mul_distrib, ← Complex.ofReal_re (∏ _, _)]
    simp only [w1, w2, Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]
    congr 1; push_cast; simp only [sq]
  rw [eg, height_maximalCompact_mul_mul hk hk', ma, toBlocks₁₁_diagonal, det_diagonal, norm_prod]
  simp only [w1, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have p : 0 < hgt (Hs.aH hSJ f H) := by rw [hg]; positivity
  rw [neg_div, Real.rpow_neg p.le, ← Real.sqrt_eq_rpow, le_mul_inv_iff₀ (Real.sqrt_pos.2 p)]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt p.le, hg, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← pow_mul, mul_comm _ 2, pow_mul,
    ← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
  have a : Real.exp (-H (e i)) * Real.exp (H (e i)) = 1 := by rw [← Real.exp_add]; simp
  have b : Real.exp (-H (e i)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hH.2 (e i)])
  have c := Real.exp_pos (-H (e i))
  generalize Real.exp (-H (e i)) = x at *
  generalize Real.exp (H (e i)) = y at *
  calc _ = (1 + x ^ 2) * (x ^ 2 + (x * y) ^ 2) := by ring
    _ ≤ 2 * 2 := by rw [a]; gcongr <;> nlinarith
    _ = _ := by norm_num
theorem co_bound (O : OscillatorRepresentation κ) : ∃ r : ℝ, 0 ≤ r ∧ ∀ f f' : PolynomialGaussianSpace κ, ∃ C, ∀ g1 g2,
    ‖⟪O.ρ g1 (O.j f'), O.ρ g2 (O.j f)⟫_ℂ‖ ≤ C * nrm g1 ^ r * hgt g2 ^ (-1 / 2 : ℝ) := by
  obtain ⟨r, hr⟩ := O.grow (Module.finrank ℝ (κ → ℂ) + 1)
  obtain ⟨B, hB⟩ := (isCompact_realUnitaryMaximalCompact (hSJ (κ := κ))).exists_bound_of_continuousOn nrm_cont.continuousOn
  simp only [Real.norm_of_nonneg (nrm_pos _).le] at hB
  have B0 : 0 ≤ B := (nrm_pos _).le.trans (hB 1 (one_mem _))
  refine ⟨|r|, abs_nonneg _, fun f f' => ?_⟩
  obtain ⟨C, hC⟩ := hr f
  obtain ⟨C', hC'⟩ := hr f'
  set A : ℝ := ((Module.finrank ℝ (κ → ℂ) + 1 : ℕ) : ℝ) with hA
  have I := integrable_one_add_norm (E := κ → ℂ) (μ := volume) (r := A) (by rw [hA]; push_cast; linarith)
  have pw : ∀ (g : UC (SplitHermitianForm₃ κ)) b, nrm g ≤ b → nrm g ^ r ≤ b ^ |r| := fun g b h =>
    (Real.rpow_le_rpow_of_exponent_le (one_le_nrm _) (le_abs_self _)).trans
      (Real.rpow_le_rpow (nrm_pos _).le h (abs_nonneg _))
  refine ⟨|C'| * B ^ |r| * 2 ^ Fintype.card κ * (|C| * B ^ |r|) * ∫ x : κ → ℂ, (1 + ‖x‖) ^ (-A), fun g1 g2 => ?_⟩
  obtain ⟨k, hk, k', hk', a, e, a0, a1⟩ := exists_cartan_decomposition_det_le g2
  have : ⟪O.ρ g1 (O.j f'), O.ρ g2 (O.j f)⟫_ℂ = ⟪O.j (O.Ω (k⁻¹ * g1) f'), O.j (O.Ω a (O.Ω k' f))⟫_ℂ := by
    rw [← (O.ρ k⁻¹).inner_map_map, O.jΩ, O.jΩ, O.jΩ, O.jΩ, e]
    simp only [← Module.End.mul_apply, ← map_mul, mul_assoc, inv_mul_cancel_left]
  rw [this, L2.inner_def, mul_right_comm _ _ (nrm g1 ^ |r|), mul_right_comm _ _ (hgt g2 ^ _), ← integral_const_mul]
  refine norm_integral_le_of_norm_le (I.const_mul _) ?_
  filter_upwards [O.j_ae (O.Ω (k⁻¹ * g1) f'), O.j_ae (O.Ω a (O.Ω k' f))] with x e1 e2
  rw [e1, e2, O.ΩP _ _ a0]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_mul, norm_mul, norm_e, norm_star, mul_one]
  have p1 := nrm_pos g1
  have p2 := nrm_pos k'
  have p3 := nrm_pos (k⁻¹ * g1)
  have b1 : ‖(O.Ω (k⁻¹ * g1) f').1 x‖ ≤ |C'| * (B ^ |r| * nrm g1 ^ |r|) * (1 + ‖x‖) ^ (-A) := by
    refine (hC' _ _).trans ?_
    rw [← Real.mul_rpow B0 p1.le]
    gcongr
    exacts [le_abs_self _, pw _ _ ((nrm_mul _ _).trans (by gcongr; exact hB _ (inv_mem hk)))]
  have b2 : ∀ y, ‖(O.Ω k' f).1 y‖ ≤ |C| * B ^ |r| := fun y => by
    refine (hC _ _).trans ?_
    calc _ ≤ |C| * B ^ |r| * 1 := by
          gcongr
          exacts [le_abs_self _, pw _ _ (hB _ hk'), Real.rpow_le_one_of_one_le_of_nonpos (by simp)
            (by rw [hA]; exact neg_nonpos.2 (Nat.cast_nonneg _))]
      _ = _ := mul_one _
  refine (mul_le_mul b1 (mul_le_mul a1 (b2 _) (norm_nonneg _) ((norm_nonneg _).trans a1)) (by positivity)
    (by positivity)).trans_eq (by ring)
theorem height_one_kronecker {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {S' : Matrix ι' ι' ℂ}
    {Q : Matrix (κ ⊕ κ) (ι × ι') ℂ} (q1 : Q * Qᴴ = 1) (q2 : Qᴴ * Q = 1) {g : UC (SplitHermitianForm₃ κ)} {h : UC S'}
    (e : mat g = Q * ((1 : Matrix ι ι ℂ) ⊗ₖ mat h) * Qᴴ) : hgt g = hgt h ^ Fintype.card ι := by
  have c : ∀ X : Matrix (ι × ι') (κ ⊕ κ) ℂ, Qᴴ * (Q * X) = X := fun X => by rw [← Matrix.mul_assoc, q2, Matrix.one_mul]
  have : mat g * (mat g)ᴴ = Q * (((1 : Matrix ι ι ℂ) ⊗ₖ (mat h * (mat h)ᴴ)) * Qᴴ) := by
    rw [show (1 : Matrix ι ι ℂ) ⊗ₖ (mat h * (mat h)ᴴ) = (1 ⊗ₖ mat h) * ((1 : Matrix ι ι ℂ) ⊗ₖ mat h)ᴴ by
      rw [conjTranspose_kronecker, ← mul_kronecker_mul]; simp, e]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, c]
  have hh : (1 + mat h * (mat h)ᴴ).IsHermitian := isHermitian_one.add (isHermitian_mul_conjTranspose_self _)
  have re : (1 + mat h * (mat h)ᴴ).det = (hgt h : ℝ) :=
    (Complex.conj_eq_iff_re.1 (by rw [← RCLike.star_def, ← det_conjTranspose, hh.eq])).symm
  rw [hgt, this, det_one_add_mul_comm, Matrix.mul_assoc, q2, Matrix.mul_one, ← one_kronecker_one, ← kronecker_add,
    det_kronecker, re, det_one, one_pow, one_mul, ← Complex.ofReal_pow, Complex.ofReal_re]
end UnitaryWhittaker.DualPairNonvanishing
end
end
section
open MeasureTheory Matrix Topology Filter
open scoped Kronecker InnerProductSpace ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.OscillatorCoefficientDecay
open SymplecticTransfer LocalHarmonicAnalysis DualPairNonvanishing
variable {κ ι ι' : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {S : Matrix ι ι ℂ} {S' : Matrix ι' ι' ℂ} {Q : Matrix (κ ⊕ κ) (ι × ι') ℂ} {em : UC S × UC S' →* UC (SplitHermitianForm₃ κ)}
def ConjKroneckerLeftHom (q1 : Q * Qᴴ = 1) (q2 : Qᴴ * Q = 1) : Matrix ι ι ℂ →ₐ[ℂ] Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ :=
  AlgHom.ofLinearMap
    { toFun := fun X => Q * (X ⊗ₖ (1 : Matrix ι' ι' ℂ)) * Qᴴ
      map_add' := fun X Y => by simp [add_kronecker, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by simp [smul_kronecker] }
    (by simp [q1]) fun X Y => by
      show Q * ((X * Y) ⊗ₖ (1 : Matrix ι' ι' ℂ)) * Qᴴ =
        Q * (X ⊗ₖ (1 : Matrix ι' ι' ℂ)) * Qᴴ * (Q * (Y ⊗ₖ (1 : Matrix ι' ι' ℂ)) * Qᴴ)
      have : (X * Y) ⊗ₖ (1 : Matrix ι' ι' ℂ) = (X ⊗ₖ (1 : Matrix ι' ι' ℂ)) * (Y ⊗ₖ (1 : Matrix ι' ι' ℂ)) := by rw [← mul_kronecker_mul, Matrix.one_mul]
      rw [this]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Qᴴ Q, q2, Matrix.one_mul]
def ConjKroneckerRightHom (q1 : Q * Qᴴ = 1) (q2 : Qᴴ * Q = 1) : Matrix ι' ι' ℂ →ₐ[ℂ] Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ :=
  AlgHom.ofLinearMap
    { toFun := fun X => Q * ((1 : Matrix ι ι ℂ) ⊗ₖ X) * Qᴴ
      map_add' := fun X Y => by simp [kronecker_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by simp [kronecker_smul] }
    (by simp [q1]) fun X Y => by
      show Q * ((1 : Matrix ι ι ℂ) ⊗ₖ (X * Y)) * Qᴴ =
        Q * ((1 : Matrix ι ι ℂ) ⊗ₖ X) * Qᴴ * (Q * ((1 : Matrix ι ι ℂ) ⊗ₖ Y) * Qᴴ)
      have : (1 : Matrix ι ι ℂ) ⊗ₖ (X * Y) = ((1 : Matrix ι ι ℂ) ⊗ₖ X) * ((1 : Matrix ι ι ℂ) ⊗ₖ Y) := by rw [← mul_kronecker_mul, Matrix.one_mul]
      rw [this]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Qᴴ Q, q2, Matrix.one_mul]
theorem conjKroneckerLeftHom_apply (q1 : Q * Qᴴ = 1) (q2 : Qᴴ * Q = 1) (X) : ConjKroneckerLeftHom q1 q2 X = Q * (X ⊗ₖ (1 : Matrix ι' ι' ℂ)) * Qᴴ := rfl
theorem conjKroneckerRightHom_apply (q1 : Q * Qᴴ = 1) (q2 : Qᴴ * Q = 1) (X) : ConjKroneckerRightHom q1 q2 X = Q * ((1 : Matrix ι ι ℂ) ⊗ₖ X) * Qᴴ := rfl
theorem isUnitaryElement_of_conj_unitary (q1 : Q * Qᴴ = 1) (q2 : Qᴴ * Q = 1) {g : UC (SplitHermitianForm₃ κ)} {M : Matrix (ι × ι') (ι × ι') ℂ} (e : mat g = Q * M * Qᴴ)
    (h : M * Mᴴ = 1) : IsUnitaryElement g := by
  show mat g * (mat g)ᴴ = 1
  rw [e]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Qᴴ Q, q2, Matrix.one_mul, ← Matrix.mul_assoc M, h, Matrix.one_mul, q1]
theorem em_cont (hJ : IsHermitianInvolution (SplitHermitianForm₃ κ)) (he : ∀ p, mat (em p) = Q * (mat p.1 ⊗ₖ mat p.2) * Qᴴ) : Continuous em := by
  refine (mat_emb hJ).isInducing.continuous_iff.2 ?_
  have e : (mat ∘ em : UC S × UC S' → _) = fun p => Q * (mat p.1 ⊗ₖ mat p.2) * Qᴴ := funext he
  rw [e]
  refine (continuous_const.matrix_mul (continuous_matrix fun a b => ?_)).matrix_mul continuous_const
  simp only [kroneckerMap_apply]
  exact ((continuous_unitary_mat.comp continuous_fst).matrix_elem _ _).mul ((continuous_unitary_mat.comp continuous_snd).matrix_elem _ _)
theorem em_nrm (he : ∀ p, mat (em p) = Q * (mat p.1 ⊗ₖ mat p.2) * Qᴴ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ p, nrm (em p) ≤ c * (nrm p.1 * nrm p.2) := by
  let w : κ ⊕ κ → κ ⊕ κ → ℝ := fun I J => ∑ q, ∑ p, ‖Q I p‖ * ‖Qᴴ q J‖
  have w0 : ∀ I J, 0 ≤ w I J := fun I J => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have W0 : 0 ≤ ∑ I, ∑ J, w I J := Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun J _ => w0 I J
  refine ⟨1 + ∑ I, ∑ J, w I J, by linarith, fun p => ?_⟩
  set B := nrm p.1 * nrm p.2 with hB
  have B1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le (one_le_nrm _) (one_le_nrm _)
  have M : ∀ a b, ‖(mat p.1 ⊗ₖ mat p.2) a b‖ ≤ B := fun a b => by
    rw [kroneckerMap_apply, norm_mul]
    have x := le_n1 (mat p.1) a.1 b.1
    have y := le_n1 (mat p.2) a.2 b.2
    have := n1_nonneg (mat p.1); have := n1_nonneg (mat p.2)
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (nrm_pos _).le
    · rw [nrm_eq]; linarith
    · rw [nrm_eq]; linarith
  have E : ∀ I J, ‖mat (em p) I J‖ ≤ B * w I J := fun I J => by
    rw [he, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    simp only [w, Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [norm_mul, norm_mul]
    calc _ ≤ ‖Q I a‖ * B * ‖Qᴴ q J‖ := by gcongr; exact M a q
      _ = _ := by ring
  rw [nrm_eq, add_mul, one_mul]
  refine add_le_add B1 ?_
  calc n1 (mat (em p)) ≤ ∑ I, ∑ J, B * w I J := Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ => E I J
    _ = _ := by simp only [← Finset.mul_sum]; ring
theorem unitaryGroup_height_pos (h : UC S') : 0 < hgt h := by
  have : (1 + mat h * (mat h)ᴴ).PosDef := Matrix.PosDef.one.add_posSemidef (posSemidef_self_mul_conjTranspose _)
  exact (Complex.pos_iff.1 this.det_pos).1
theorem F_le' {r r0 c : ℝ} (h : r0 ≤ r) (r00 : 0 ≤ r0) (c1 : 1 ≤ c)
    (hc : ∀ p, nrm (em p) ≤ c * (nrm p.1 * nrm p.2)) (p : UC S × UC S') :
    nrm (em p) ^ r0 ≤ c ^ r0 * (nrm p.1 ^ r * nrm p.2 ^ r) := by
  have a := one_le_nrm p.1
  have b := one_le_nrm p.2
  calc _ ≤ (c * (nrm p.1 * nrm p.2)) ^ r0 := Real.rpow_le_rpow (nrm_pos _).le (hc p) r00
    _ = c ^ r0 * (nrm p.1 ^ r0 * nrm p.2 ^ r0) := by
      rw [Real.mul_rpow (by linarith) (by positivity), Real.mul_rpow (by linarith) (by linarith)]
    _ ≤ _ := by
      have := Real.rpow_le_rpow_of_exponent_le a h
      have := Real.rpow_le_rpow_of_exponent_le b h
      have : 0 ≤ c ^ r0 := Real.rpow_nonneg (by linarith) _
      gcongr
theorem co_le' (hS : IsHermitianInvolution S) (O : OscillatorRepresentation κ) (q1 : Q * Qᴴ = 1) (q2 : Qᴴ * Q = 1) (he : ∀ p, mat (em p) = Q * (mat p.1 ⊗ₖ mat p.2) * Qᴴ)
    {c r r1 : ℝ} (hr : r1 ≤ r) (r10 : 0 ≤ r1) (c1 : 1 ≤ c) (hc : ∀ p, nrm (em p) ≤ c * (nrm p.1 * nrm p.2)) {f f' : PolynomialGaussianSpace κ}
    (co : ∃ C, ∀ g1 g2, ‖⟪O.ρ g1 (O.j f'), O.ρ g2 (O.j f)⟫_ℂ‖ ≤ C * nrm g1 ^ r1 * hgt g2 ^ (-1 / 2 : ℝ)) :
    ∃ C, ∀ p, ‖⟪O.j f', O.ρ (em p) (O.j f)⟫_ℂ‖ ≤ C * nrm p.1 ^ r * hgt p.2 ^ (-(Fintype.card ι : ℝ) / 2) := by
  obtain ⟨C, hC⟩ := co
  have C0 : 0 ≤ |C| := abs_nonneg _
  set K := (c * (cS S * nrm (1 : UC S'))) ^ r1 with hK
  have cs := one_le_cS (S := S)
  have n1 := one_le_nrm (1 : UC S')
  have K0 : 0 ≤ K := Real.rpow_nonneg (by positivity) _
  refine ⟨|C| * K, fun p => ?_⟩
  obtain ⟨g, h⟩ := p
  have dec : em (g, h) = em (g, 1) * em (1, h) := by rw [← map_mul]; simp
  have e1 : ⟪O.j f', O.ρ (em (g, h)) (O.j f)⟫_ℂ = ⟪O.ρ (em (g⁻¹, 1)) (O.j f'), O.ρ (em (1, h)) (O.j f)⟫_ℂ := by
    have inv : em (g, 1) * em (g⁻¹, 1) = 1 := by rw [← map_mul]; simp; exact map_one em
    have m : ∀ a b x, O.ρ (a * b) x = O.ρ a (O.ρ b x) := (oscillatorUnitaryRep O).mul
    have o : ∀ x, O.ρ 1 x = x := (oscillatorUnitaryRep O).one
    have a : O.j f' = O.ρ (em (g, 1)) (O.ρ (em (g⁻¹, 1)) (O.j f')) := by rw [← m, inv, o]
    rw [dec, m]
    conv_lhs => rw [a]
    rw [LinearIsometryEquiv.inner_map_map]
  have e2 : hgt (em (1, h)) = hgt h ^ Fintype.card ι := height_one_kronecker q1 q2 (by rw [he]; simp)
  have nb : nrm (em (g⁻¹, 1)) ^ r1 ≤ K * nrm g ^ r := by
    have a : nrm (em (g⁻¹, 1)) ≤ c * (cS S * nrm (1 : UC S')) * nrm g := by
      refine (hc _).trans ?_
      have := nrm_inv hS g
      calc _ ≤ c * (cS S * nrm g * nrm (1 : UC S')) := by gcongr
        _ = _ := by ring
    have gp := one_le_nrm g
    calc _ ≤ (c * (cS S * nrm (1 : UC S')) * nrm g) ^ r1 := Real.rpow_le_rpow (nrm_pos _).le a r10
      _ = K * nrm g ^ r1 := Real.mul_rpow (by positivity) (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le gp hr) K0
  have he2 : hgt (em (1, h)) ^ (-1 / 2 : ℝ) = hgt h ^ (-(Fintype.card ι : ℝ) / 2) := by
    rw [e2, ← Real.rpow_natCast, ← Real.rpow_mul (unitaryGroup_height_pos h).le]; congr 1; ring
  rw [e1]
  refine (hC _ _).trans ?_
  rw [he2]
  have hp : 0 ≤ hgt h ^ (-(Fintype.card ι : ℝ) / 2) := Real.rpow_nonneg (unitaryGroup_height_pos h).le _
  calc _ ≤ |C| * nrm (em (g⁻¹, 1)) ^ r1 * hgt h ^ (-(Fintype.card ι : ℝ) / 2) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) ?_) hp
        exact Real.rpow_nonneg (nrm_pos _).le _
    _ ≤ |C| * (K * nrm g ^ r) * hgt h ^ (-(Fintype.card ι : ℝ) / 2) := by gcongr
    _ = _ := by ring
end UnitaryWhittaker.OscillatorCoefficientDecay
end
end
section
open MeasureTheory Matrix Topology
open scoped Kronecker InnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer LocalHarmonicAnalysis OscillatorCoefficientDecay
theorem OscillatorCoefficientDecay.kronecker_one_unitary_of_mem {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {S : Matrix ι ι ℂ} {S' : Matrix ι' ι' ℂ}
    {k : UC S} (h : k ∈ RealUnitaryMaximalCompact S) : (mat k ⊗ₖ mat (1 : UC S')) * (mat k ⊗ₖ mat (1 : UC S'))ᴴ = 1 := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, mem_realUnitaryMaximalCompact.1 h]; simp
theorem OscillatorCoefficientDecay.one_kronecker_unitary_of_mem {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {S : Matrix ι ι ℂ} {S' : Matrix ι' ι' ℂ}
    {k : UC S'} (h : k ∈ RealUnitaryMaximalCompact S') : (mat (1 : UC S) ⊗ₖ mat k) * (mat (1 : UC S) ⊗ₖ mat k)ᴴ = 1 := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, mem_realUnitaryMaximalCompact.1 h]; simp
theorem existsPairIntegralFunctional_of_dual (hD : StDual) : ExistsPairIntegralFunctional := by
  intro ι ι' κ _ _ _ _ _ _ S S' hS hS' O Q em q1 q2 he A
  have hA : Fintype.card κ < A + Fintype.card κ + 1 := by omega
  obtain ⟨r0, r00, hG⟩ := gr_ex O (A + Fintype.card κ + 1)
  obtain ⟨r1, r10, co⟩ := DualPairNonvanishing.co_bound O
  have ce : Continuous em := em_cont DualPairNonvanishing.hSJ he
  obtain ⟨cc, c1, hc⟩ := em_nrm he
  refine ⟨max r0 r1, le_max_of_le_left r00, fun N' χ' Y _ μ x c mx mc hi hN => ?_⟩
  have hi' := lam_i1 (A := A + Fintype.card κ + 1) mx mc hi (by omega)
  have cl : Continuous (em.comp (MonoidHom.inl (UC S) (UC S'))) := ce.comp (continuous_id.prodMk continuous_const)
  have cr : Continuous (em.comp (MonoidHom.inr (UC S) (UC S'))) := ce.comp (continuous_const.prodMk continuous_id)
  let ω : UnitaryContinuousRep (UC S × UC S') := (oscillatorUnitaryRep O).comp em ce
  let d : Diff (restrictLeftFactor ω) := mkD O (em.comp (MonoidHom.inl _ _)) cl (ConjKroneckerLeftHom q1 q2) (fun g => he (g, 1))
    (fun k hk => isUnitaryElement_of_conj_unitary q1 q2 (he (k, 1)) (OscillatorCoefficientDecay.kronecker_one_unitary_of_mem hk))
  let d' : Diff (restrictRightFactor ω) := mkD O (em.comp (MonoidHom.inr _ _)) cr (ConjKroneckerRightHom q1 q2) (fun g => he (1, g))
    (fun k hk => isUnitaryElement_of_conj_unitary q1 q2 (he (1, k)) (OscillatorCoefficientDecay.one_kronecker_unitary_of_mem hk))
  have fj : ∀ φ : DD O, O.j ((eW O).symm φ).1 = φ.1 := fun φ => by
    rw [← gaussianSubmoduleEmbedding_val, LinearEquiv.apply_symm_apply]
  refine ⟨{ ω := ω, d := d, d' := d', eqD := rfl, B := BB κ, j := divWeightToL2 hA, inj := jB_injective₃ hA
            F := fun φ p => WeightedOscillatorAction hG ((eW O).symm φ).1 (em p)
            lam := weightedIntegralFunctional mx mc hi'
            dual := ?_, F_cont := ?_, embeddingActionEq := ?_, F_le := ?_, co_le := ?_, lam_N := ?_ }, fun f hf => ⟨eW O ⟨f, hf⟩, fun p => ?_⟩⟩
  · intro k u u' e
    have : u = u' := Subtype.ext e
    subst this
    exact congrArg (fun T : Module.End ℂ (DD O) => (T u).1)
      (dual_D O hD Q q2 d.L d'.L (fun X => rfl) (fun X => rfl) k)
  · exact fun φ => (FG_cont r00 hG _).comp ce
  · exact fun φ p => (jFG hA hG _ _).trans (congrArg (O.ρ (em p)) (fj φ))
  · intro φ
    refine ⟨GrowthConstant hG ((eW O).symm φ).1 * cc ^ r0, fun p => (FG_norm hG _ _).trans ?_⟩
    have := F_le' (le_max_left r0 r1) r00 c1 hc p
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left this (growthConstant_nonneg hG _)
  · intro φ φ'
    obtain ⟨C, hC⟩ := co_le' hS O q1 q2 he (le_max_right r0 r1) r10 c1 hc (co ((eW O).symm φ).1 ((eW O).symm φ').1)
    refine ⟨C, fun p => ?_⟩
    exact (congrArg norm (congrArg₂ (fun a b : Lp ℂ 2 (volume : Measure (κ → ℂ)) => ⟪a, O.ρ (em p) b⟫_ℂ)
      (fj φ') (fj φ))).symm.le.trans (hC p)
  · intro φ g h n hn
    show weightedIntegralFunctional mx mc hi' (WeightedOscillatorAction hG _ _) = _ * weightedIntegralFunctional mx mc hi' (WeightedOscillatorAction hG _ _)
    rw [weightedIntegralFunctional_oscillatorAction, weightedIntegralFunctional_oscillatorAction]
    exact hN _ g h n hn
  · show weightedIntegralFunctional mx mc hi' (WeightedOscillatorAction hG _ _) = _
    rw [weightedIntegralFunctional_oscillatorAction, LinearEquiv.symm_apply_apply]
end UnitaryWhittaker
end
end
section
namespace UnitaryWhittaker
theorem existsGenericUnitaryRepLargeStep_of : StVol → OscillatorRepresentationExists → StDual → StStep → StTwist → DeterminacyOfMoments → ExistsGenericUnitaryRepLargeStepTwoConst :=
  fun _ hO hD hS hT hM => DualPairNonvanishing.existsGenericUnitaryRep_of_oscillatorRepresentation (existsPairIntegralFunctional_of_dual hD) hO hS hT hM
end UnitaryWhittaker
end
