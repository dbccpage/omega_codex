import Gln.AbelianVarieties.MumfordTate.TateForms.Curves.Sheets.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.Curves.Sheets.NormDeterminant

open IntermediateField Matrix
noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG

theorem luonorm_key {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} (ω : Module.Basis (Fin m) K L)
    (z : L) (Mv : Matrix (Fin m) (Fin m) K) (hM : ∀ i, z * ω i = ∑ j, Mv j i • ω j) (l : Fin m) :
    Mv.det • ω l = z * ∑ i, Mvᵀ.adjugate l i • ω i := by
  classical
  rw [Finset.mul_sum]
  simp_rw [mul_smul_comm, hM, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  have h3 : ∀ j, ∑ i, Mvᵀ.adjugate l i * Mv j i = if l = j then Mv.det else 0 := by
    intro j
    have := congrFun (congrFun (Matrix.adjugate_mul Mvᵀ) l) j
    rw [Matrix.mul_apply] at this
    simpa [Matrix.det_transpose, Matrix.one_apply] using this
  simp_rw [h3, ite_smul, zero_smul]
  simp

set_option maxHeartbeats 1000000 in
theorem oNorm : SheetNormStatement := by
  intro p _ x L m ω hx1 hxt
  classical
  letI iF : Algebra (Polynomial ℤ) ℚ⟮x⟯ := (Polynomial.aeval (AdjoinSimple.gen ℚ x)).toRingHom.toAlgebra
  haveI : IsFractionRing (Polynomial ℤ) ℚ⟮x⟯ := fractionRing_adjoinSimple_of_transcendental x hxt
  have hco : ∀ q : Polynomial ℤ, ((algebraMap (Polynomial ℤ) ℚ⟮x⟯ q : ℚ⟮x⟯) : ℂ_[p]) = Polynomial.aeval x q :=
    coe_aeval_adjoinSimple_gen₂ x
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (Polynomial ℤ))
    (fun t : Fin m × Fin m × Fin m => Algebra.leftMulMatrix ω (ω t.1) t.2.1 t.2.2)
  have hb' : ∀ t : Fin m × Fin m × Fin m, ∃ a : Polynomial ℤ, algebraMap (Polynomial ℤ) ℚ⟮x⟯ a =
      (b : Polynomial ℤ) • Algebra.leftMulMatrix ω (ω t.1) t.2.1 t.2.2 := fun t => hb t
  choose A hA using hb'
  set MF : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m ⊕ PUnit.{1}) ℤ) := Matrix.of fun j k => ∑ i,
    MvPolynomial.X (Sum.inl i) * MvPolynomial.rename (fun _ : PUnit.{1} => (Sum.inr PUnit.unit : Fin m ⊕ PUnit.{1}))
      (mvPolynomialPUnitEquiv.symm (A (i, j, k))) with hMF
  set FF : MvPolynomial (Fin m ⊕ PUnit.{1}) ℤ := MF.det with hFF
  obtain ⟨C0, hC0⟩ := (lowProperty_holds PUnit.{1} (Fin m ⊕ PUnit.{1})).1 FF
  refine ⟨C0, fun s ρ P hP hfree hP0 => ?_⟩
  set M : Matrix (Fin m) (Fin m) (Polynomial ℤ) := Matrix.of fun j k => ∑ i, P i * A (i, j, k) with hMdef
  set y : Fin m ⊕ PUnit.{1} → MvPolynomial PUnit.{1} ℤ :=
    Sum.elim (fun i => mvPolynomialPUnitEquiv.symm (P i)) (fun _ => MvPolynomial.X PUnit.unit) with hy
  have hlow : Low (C0 * (s + 1)) (MvPolynomial.aeval y FF) := by
    apply hC0 (s + 1) y (Nat.succ_pos s)
    rintro (i | u)
    · exact low_mvPolynomialPUnitEquiv_symm _ _ ((hP i).1.trans (Nat.le_succ s))
        (fun k => ((hP i).2 k).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ s)))
    · refine ⟨by simp [y, MvPolynomial.totalDegree_X], fun μ => ?_⟩
      simp only [y, Sum.elim_inr, MvPolynomial.coeff_X']
      split_ifs
      · simp only [abs_one]; exact one_le_pow₀ (by norm_num)
      · simp only [abs_zero]; positivity
  have hDe : mvPolynomialPUnitEquiv (MvPolynomial.aeval y FF) = M.det := mvPolynomialPUnitEquiv_det_eq_det_sum P A
  have hbd := natDegree_le_and_abs_coeff_le_of_low _ _ hlow
  rw [hDe] at hbd
  have hMvN := map_matrix_sum_eq_smul_leftMulMatrix ω (algebraMap (Polynomial ℤ) ℚ⟮x⟯) P A (algebraMap (Polynomial ℤ) ℚ⟮x⟯ b)
    (fun t => by rw [hA t, Algebra.smul_def])
  set zF : L := ∑ i, algebraMap (Polynomial ℤ) ℚ⟮x⟯ (P i) • ω i with hzF
  have hsm : ∀ (r : ℚ⟮x⟯) (w : L), ((r • w : L) : ℂ_[p]) = (r : ℂ_[p]) * (w : ℂ_[p]) := fun r w => rfl
  have hzc : ((zF : L) : ℂ_[p]) = ∑ i, Polynomial.aeval x (P i) * (ω i : ℂ_[p]) := by
    rw [hzF, AddSubmonoidClass.coe_finset_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hco]
    exact hsm _ _
  have hzF0 : zF ≠ 0 := by
    intro h
    apply hP0
    funext i
    have h1 := Fintype.linearIndependent_iff.1 ω.linearIndependent (fun i => algebraMap (Polynomial ℤ) ℚ⟮x⟯ (P i)) h i
    exact IsFractionRing.injective (Polynomial ℤ) ℚ⟮x⟯ (by rw [Pi.zero_apply, map_zero]; exact h1)
  set Mv : Matrix (Fin m) (Fin m) ℚ⟮x⟯ := M.map (algebraMap (Polynomial ℤ) ℚ⟮x⟯) with hMv
  have hv0 : algebraMap (Polynomial ℤ) ℚ⟮x⟯ (b : Polynomial ℤ) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
  have hdetMv : Mv.det = algebraMap (Polynomial ℤ) ℚ⟮x⟯ M.det := (RingHom.map_det _ M).symm
  have hdet0 : Mv.det ≠ 0 := by
    rw [hMvN, Matrix.det_smul, Fintype.card_fin, ← Algebra.norm_eq_matrix_det ω]
    exact mul_ne_zero (pow_ne_zero _ hv0) ((Algebra.norm_ne_zero_iff_of_basis ω).2 hzF0)
  have hD0 : M.det ≠ 0 := fun h => hdet0 (by rw [hdetMv, h, map_zero])
  set zz : L := algebraMap ℚ⟮x⟯ L (algebraMap (Polynomial ℤ) ℚ⟮x⟯ b) * zF with hzz
  have hrel : ∀ i, zz * ω i = ∑ j, Mv j i • ω j := by
    intro i
    rw [hMvN, hzz, mul_assoc, ← ω.sum_repr (zF * ω i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Algebra.smul_def, smul_smul, Matrix.smul_apply, smul_eq_mul, Algebra.leftMulMatrix_eq_repr_mul]
  have hm : Nonempty (Fin m) := by
    by_contra h
    apply hP0
    funext i
    exact (h ⟨i⟩).elim
  obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun i => ‖(ω i : ℂ_[p])‖) Finset.univ_nonempty
  have hωl : (ω l : ℂ_[p]) ≠ 0 := fun h => ω.ne_zero l (by exact_mod_cast h)
  have hadj : ∀ a c, Mvᵀ.adjugate a c = algebraMap (Polynomial ℤ) ℚ⟮x⟯ (Mᵀ.adjugate a c) := by
    intro a c
    have := RingHom.map_adjugate (algebraMap (Polynomial ℤ) ℚ⟮x⟯) Mᵀ
    rw [show Mvᵀ = (algebraMap (Polynomial ℤ) ℚ⟮x⟯).mapMatrix Mᵀ from rfl, ← this]
    rfl
  have hk := congrArg L.val (luonorm_key ω zz Mv hrel l)
  have hk2 : (Mv.det : ℂ_[p]) * (ω l : ℂ_[p]) = ((algebraMap (Polynomial ℤ) ℚ⟮x⟯ b : ℚ⟮x⟯) : ℂ_[p]) *
      (zF : ℂ_[p]) * ∑ i, ((Mvᵀ.adjugate l i : ℚ⟮x⟯) : ℂ_[p]) * (ω i : ℂ_[p]) := by
    rw [map_mul, map_sum] at hk
    exact hk
  have hS : ‖∑ i, ((Mvᵀ.adjugate l i : ℚ⟮x⟯) : ℂ_[p]) * (ω i : ℂ_[p])‖ ≤ ‖(ω l : ℂ_[p])‖ := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
    intro i _
    rw [norm_mul, hadj, hco]
    exact (mul_le_of_le_one_left (norm_nonneg _) (padicComplex_norm_aeval_int_le_one₂ x hx1 _)).trans (hl i (Finset.mem_univ _))
  have hvb : ‖((algebraMap (Polynomial ℤ) ℚ⟮x⟯ b : ℚ⟮x⟯) : ℂ_[p])‖ ≤ 1 := by
    rw [hco]; exact padicComplex_norm_aeval_int_le_one₂ x hx1 _
  have hle : ‖(Mv.det : ℂ_[p])‖ ≤ ‖(zF : ℂ_[p])‖ := by
    have h1 : ‖(Mv.det : ℂ_[p])‖ * ‖(ω l : ℂ_[p])‖ ≤ ‖(zF : ℂ_[p])‖ * ‖(ω l : ℂ_[p])‖ := by
      rw [← norm_mul, hk2, norm_mul, norm_mul]
      calc _ ≤ 1 * ‖(zF : ℂ_[p])‖ * ‖(ω l : ℂ_[p])‖ := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_right h1 (norm_pos_iff.2 hωl)
  have hfr := hfree M.det hD0 hbd.1 hbd.2
  rw [← hzc]
  refine hfr.trans ?_
  rw [← hco, ← hdetMv]
  exact hle

end MumfordTateTateForms.LU
