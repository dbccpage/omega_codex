import Gln.ForMathlib.LinearAlgebra.Determinant.MaximalDeterminantBasis
import Gln.ForMathlib.LinearAlgebra.MatrixPolynomial
import Gln.ForMathlib.LinearAlgebra.Rank.Basic

open Polynomial Module.End

theorem Module.End.ker_aeval_prod_X_sub_C {K V τ : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : End K V) {μ : τ → K} (injective : μ.Injective) (s : Finset τ) :
    (aeval f (∏ t ∈ s, (X - C (μ t)))).ker = ⨆ t ∈ s, f.eigenspace (μ t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [one_eq_id]
  | insert t s notMem ih =>
    have coprime : IsCoprime (X - C (μ t)) (∏ t ∈ s, (X - C (μ t))) := .prod_right fun _ mem ↦
      pairwise_coprime_X_sub_C injective (ne_of_mem_of_not_mem mem notMem).symm
    rw [Finset.prod_insert notMem, ← sup_ker_aeval_eq_ker_aeval_mul_of_coprime _ coprime, ih,
      Finset.iSup_insert]
    simp [eigenspace_def, Algebra.algebraMap_eq_smul_one]

namespace Matrix

variable {K ι τ : Type*} [Field K] [Fintype ι] [DecidableEq ι] {T M M' : Matrix ι ι K} {S : Set K}
  {f : K → K} {a : K} {v : ι → K}

def IsDiagonalizable (T : Matrix ι ι K) (S : Set K := .univ) : Prop :=
  ⨆ a ∈ S, eigenspace T.mulVecLin a = ⊤

omit [DecidableEq ι] in
theorem IsDiagonalizable.iSup_eigenspace_eq_top (hT : T.IsDiagonalizable S) :
    ⨆ a, eigenspace T.mulVecLin a = ⊤ :=
  top_unique (hT.ge.trans (iSup₂_le_iSup _ _))

theorem IsDiagonalizable.spectrum_subset (hT : T.IsDiagonalizable S) : spectrum K T ⊆ S := by
  intro a ha
  obtain ⟨v, ne, eigen⟩ := mem_spectrum_iff_exists_mulVec_eq.1 ha
  contrapose ne with notMem
  exact ((eigenspaces_iSupIndep T.mulVecLin).disjoint_biSup notMem).le_bot
    ⟨mem_eigenspace_iff.2 eigen, hT.ge trivial⟩

omit [DecidableEq ι] in
@[elab_as_elim]
theorem IsDiagonalizable.induction (hT : T.IsDiagonalizable S) {motive : (ι → K) → Prop}
    (v : ι → K) (zero : motive 0) (eigen : ∀ (a : K) v, v ≠ 0 → T *ᵥ v = a • v → motive v)
    (add : ∀ v w, motive v → motive w → motive (v + w)) : motive v := by
  refine Submodule.iSup_induction _ (motive := motive) (hT.iSup_eigenspace_eq_top.ge trivial)
    (fun a v hv ↦ ?_) zero add
  obtain rfl | ne := eq_or_ne v 0
  · exact zero
  · exact eigen a v ne (mem_eigenspace_iff.1 hv)

theorem IsDiagonalizable.ext (hT : T.IsDiagonalizable S)
    (agree : ∀ a ∈ spectrum K T, ∀ v, T *ᵥ v = a • v → M *ᵥ v = M' *ᵥ v) : M = M' := by
  refine ext_iff_mulVec.2 fun v ↦ ?_
  induction v using hT.induction with
  | zero => simp
  | eigen a v ne hv => exact agree a (mem_spectrum_iff_exists_mulVec_eq.2 ⟨v, ne, hv⟩) v hv
  | add v w hv hw => rw [mulVec_add, mulVec_add, hv, hw]

omit [DecidableEq ι] in
theorem _root_.Module.End.IsSemisimple.isDiagonalizable [IsAlgClosed K]
    (semisimple : IsSemisimple T.mulVecLin) : T.IsDiagonalizable :=
  iSup_univ.trans semisimple.iSup_eigenspace_eq_top

theorem IsDiagonalizable.isSemisimple (hT : T.IsDiagonalizable S) : IsSemisimple T.mulVecLin := by
  let p := Lagrange.nodal T.finite_spectrum.toFinset id
  have kills : aeval T p = 0 := hT.ext fun a ha v hv ↦ by
    have root : p.eval a = 0 := Lagrange.eval_nodal_at_node (v := id) (by simpa)
    simp [aeval_mulVec_eq_eval_smul hv, root]
  exact isSemisimple_of_squarefree_aeval_eq_zero (p := p)
    (separable_prod_X_sub_C_iff'.2 (Set.injOn_id _)).squarefree (by simp [aeval_mulVecLin, kills])

theorem isDiagonalizable_iff_aeval_eq_zero [CharZero K] {a b : ℤ} :
    T.IsDiagonalizable ((↑) '' Set.Icc a b) ↔
      aeval T (∏ j ∈ Finset.Icc a b, (X - C j : ℤ[X])) = 0 := by
  have ker_eq : (aeval T (∏ j ∈ Finset.Icc a b, (X - C j : ℤ[X]))).mulVecLin.ker =
      ⨆ j ∈ Set.Icc a b, eigenspace T.mulVecLin (j : K) := by
    simpa [← aeval_map_algebraMap K T, Polynomial.map_prod, aeval_mulVecLin] using
      ker_aeval_prod_X_sub_C T.mulVecLin Int.cast_injective (Finset.Icc a b)
  rw [IsDiagonalizable, iSup_image, ← ker_eq, LinearMap.ker_eq_top]
  exact toLin'.map_eq_zero_iff

theorem isDiagonalizable_iff_pow_three [CharZero K] :
    T.IsDiagonalizable ((↑) '' Set.Icc (-1 : ℤ) 1) ↔ T ^ 3 = T := by
  have prod_eq : ∏ j ∈ Finset.Icc (-1 : ℤ) 1, (X - C j : ℤ[X]) = X ^ 3 - X := by
    simp [show Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} from rfl]
    ring
  rw [isDiagonalizable_iff_aeval_eq_zero, prod_eq]
  simp [sub_eq_zero]

def conjDiagonal (P : GL ι K) : (ι → K) →ₐ[K] Matrix ι ι K :=
  (MulSemiringAction.toAlgHom K _ (ConjAct.toConjAct P)).comp (diagonalAlgHom K)

theorem conjDiagonal_apply (P : GL ι K) (d : ι → K) :
    conjDiagonal P d = P.1 * diagonal d * P⁻¹.1 := rfl

theorem conjDiagonal_injective (P : GL ι K) : Function.Injective (conjDiagonal P) :=
  (MulAction.injective (ConjAct.toConjAct P)).comp diagonal_injective

@[simp] theorem trace_conjDiagonal (P : GL ι K) (d : ι → K) :
    (conjDiagonal P d).trace = ∑ i, d i := by
  rw [conjDiagonal_apply, trace_units_conj, trace_diagonal]

@[simp] theorem spectrum_conjDiagonal (P : GL ι K) (d : ι → K) :
    spectrum K (conjDiagonal P d) = Set.range d := by
  rw [conjDiagonal_apply, spectrum.units_conjugate, spectrum_diagonal]

theorem conjDiagonal_mulVec_col (P : GL ι K) (d : ι → K) (i : ι) :
    conjDiagonal P d *ᵥ P.1.col i = d i • P.1.col i := by
  have eq : conjDiagonal P d * P.1 = P.1 * diagonal d := Units.inv_mul_cancel_right _ P
  exact funext fun j ↦ (congrFun₂ eq j i).trans (by simp [mul_comm])

theorem eq_conjDiagonal {P : GL ι K} {d : ι → K} (eigen : ∀ i, T *ᵥ P.1.col i = d i • P.1.col i) :
    T = conjDiagonal P d :=
  P.mul_left_inj.1 (ext_col fun i ↦ (eigen i).trans (conjDiagonal_mulVec_col P d i).symm)

theorem isDiagonalizable_conjDiagonal (P : GL ι K) (d : ι → K) :
    (conjDiagonal P d).IsDiagonalizable := by
  have spans : P.1.mulVecLin.range = ⊤ :=
    LinearMap.range_eq_top.2 (mulVec_surjective_iff_isUnit.2 P.isUnit)
  rw [IsDiagonalizable, iSup_univ, eq_top_iff, ← spans, range_mulVecLin, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact Submodule.mem_iSup_of_mem (d i) (mem_eigenspace_iff.2 (conjDiagonal_mulVec_col P d i))

theorem exists_forall_eq_conjDiagonal_of_commute {A : τ → Matrix ι ι K}
    (hA : ∀ t, (A t).IsDiagonalizable S) (commute : ∀ t t', Commute (A t) (A t')) :
    ∃ (P : GL ι K) (d : τ → ι → K), ∀ t, A t = conjDiagonal P (d t) := by
  have eq (t) := (hA t).isSemisimple.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace
  have spans : ⨆ χ : τ → K, ⨅ t, eigenspace (A t).mulVecLin (χ t) = ⊤ := by
    simpa only [eq] using
      iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
      (fun t ↦ (A t).mulVecLin) (fun t t' _ ↦ (commute t t').map toLinAlgEquiv')
      (by simpa only [eq] using! fun t ↦ (hA t).iSup_eigenspace_eq_top)
  obtain ⟨b, joint⟩ :
      ∃ b : Module.Basis ι K (ι → K), ∀ i, ∃ χ : τ → K, ∀ t, A t *ᵥ b i = χ t • b i := by
    rw [Submodule.iSup_eq_span] at spans
    simpa using (Pi.basisFun K ι).exists_forall_mem_of_span_eq_top spans
  choose χ eigen using joint
  have unit : IsUnit (of b)ᵀ := linearIndependent_col_iff_isUnit.1 b.linearIndependent
  exact ⟨unit.unit, fun t i ↦ χ i t, fun t ↦ eq_conjDiagonal (eigen · t)⟩

theorem IsDiagonalizable.exists_eq_conjDiagonal (hT : T.IsDiagonalizable S) :
    ∃ (P : GL ι K) (d : ι → K), T = conjDiagonal P d := by
  obtain ⟨P, d, eq⟩ :=
    exists_forall_eq_conjDiagonal_of_commute (fun _ : Unit => hT) fun _ _ => .refl T
  exact ⟨P, d (), eq ()⟩

theorem IsDiagonalizable.ncard_spectrum_le (hT : T.IsDiagonalizable S) :
    (spectrum K T).ncard ≤ Fintype.card ι := by
  obtain ⟨P, d, rfl⟩ := hT.exists_eq_conjDiagonal
  simpa using Set.ncard_image_le (f := d) Set.finite_univ

open scoped Classical in
noncomputable def applyFun (T : Matrix ι ι K) (f : K → K) : Matrix ι ι K :=
  aeval T (Lagrange.interpolate T.finite_spectrum.toFinset id f)

theorem applyFun_mem_adjoin (T : Matrix ι ι K) (f : K → K) : T.applyFun f ∈ Algebra.adjoin K {T} :=
  aeval_mem_adjoin_singleton K T

theorem applyFun_mulVec_of_mulVec_eq_smul (hv : T *ᵥ v = a • v) (f : K → K) :
    T.applyFun f *ᵥ v = f a • v := by
  classical
  obtain rfl | ne := eq_or_ne v 0
  · simp
  rw [applyFun, aeval_mulVec_eq_eval_smul hv]
  exact congr($(Lagrange.eval_interpolate_at_node f (Set.injOn_id _)
    (T.finite_spectrum.mem_toFinset.2 (mem_spectrum_iff_exists_mulVec_eq.2 ⟨v, ne, hv⟩))) • v)

theorem applyFun_mulVec_mem_of_invariant {U : Submodule K (ι → K)} (hU : ∀ x ∈ U, T *ᵥ x ∈ U)
    (f : K → K) (hv : v ∈ U) : T.applyFun f *ᵥ v ∈ U :=
  mulVec_mem_of_mem_adjoin_singleton (T.applyFun_mem_adjoin f) hU v hv

theorem applyFun_conjDiagonal (P : GL ι K) (d : ι → K) (f : K → K) :
    (conjDiagonal P d).applyFun f = conjDiagonal P (f ∘ d) :=
  eq_conjDiagonal fun i ↦ applyFun_mulVec_of_mulVec_eq_smul (conjDiagonal_mulVec_col P d i) f

noncomputable def eigenProj (T : Matrix ι ι K) (a : K) : Matrix ι ι K :=
  T.applyFun (Set.indicator {a} 1)

theorem eigenProj_mulVec_of_mulVec_eq [DecidableEq K] (hv : T *ᵥ v = a • v) (b : K) :
    T.eigenProj b *ᵥ v = if a = b then v else 0 := by
  simp [eigenProj, applyFun_mulVec_of_mulVec_eq_smul hv, Pi.single_apply]

namespace IsDiagonalizable

variable (hT : T.IsDiagonalizable S)
include hT

theorem adjoin_applyFun (injOn : Set.InjOn f (spectrum K T)) :
    Algebra.adjoin K {T.applyFun f} = Algebra.adjoin K {T} := by
  have inverse : T = (T.applyFun f).applyFun (f.invFunOn (spectrum K T)) :=
    hT.ext fun a ha v hv ↦ by
      rw [applyFun_mulVec_of_mulVec_eq_smul (applyFun_mulVec_of_mulVec_eq_smul hv f), hv,
        injOn.leftInvOn_invFunOn ha]
  refine (Algebra.adjoin_singleton_le (applyFun_mem_adjoin T f)).antisymm
    (Algebra.adjoin_singleton_le ?_)
  nth_rw 2 [inverse]
  exact applyFun_mem_adjoin _ _

theorem eq_zero_of_forall_trace_mul_applyFun [CharZero K]
    (orthogonal : ∀ φ : K →ₗ[ℚ] ℚ, (T * T.applyFun (φ ·)).trace = 0) : T = 0 := by
  obtain ⟨P, d, rfl⟩ := hT.exists_eq_conjDiagonal
  suffices d = 0 by simp [this]
  refine funext fun i ↦ (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ ↦ ?_
  have trace_eq : ∑ i, φ (d i) • d i = 0 := by
    simpa [applyFun_conjDiagonal, ← _root_.map_mul, trace_conjDiagonal, Rat.smul_def, mul_comm]
      using orthogonal φ
  have sum_sq : ∑ i, φ (d i) * φ (d i) = 0 := by simpa using congrArg φ trace_eq
  exact mul_self_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _).1 sum_sq i (by simp))

theorem mem_adjoin_of_commute [IsAlgClosed K] (commute : Commute T M) {f : K → K}
    (determines : ∀ a μ v, v ≠ 0 → T *ᵥ v = a • v → M *ᵥ v = μ • v → a = f μ) :
    T ∈ Algebra.adjoin K {M} := by
  let V (a : spectrum K T) := eigenspace T.mulVecLin a.1
  let g (a) : Module.End K (V a) := M.mulVecLin.restrict
    (mapsTo_genEigenspace_of_comm (commute.map toLinAlgEquiv') a.1 1)
  let q (a) := (g a).charpoly
  have root (a μ) (zero : aeval μ (q a) = 0) : a.1 = f μ := by
    have eigenvalue : (g a).HasEigenvalue μ := (hasEigenvalue_iff_isRoot_charpoly ..).2 (by simpa)
    obtain ⟨v, eigen, ne⟩ := eigenvalue.exists_hasEigenvector
    exact determines a μ v (by simpa) (mem_eigenspace_iff.1 v.2)
      (congrArg Subtype.val (mem_eigenspace_iff.1 eigen))
  have coprime (a a') (ne : a ≠ a') : IsCoprime (q a) (q a') :=
    (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K ..).2 fun μ ↦ by
      by_contra! ⟨zero, zero'⟩
      exact ne (Subtype.ext ((root a μ zero).trans (root a' μ zero').symm))
  have kills (a) (v : V a) : aeval M (q a) *ᵥ v = 0 := calc
    _ = (V a).subtype (aeval (g a) (q a) v) := by
      rw [apply_aeval (T := (V a).subtype) (g := M.mulVecLin) fun _ ↦ rfl, aeval_mulVecLin]
      rfl
    _ = 0 := by simp [q, LinearMap.aeval_self_charpoly]
  obtain ⟨p, hp⟩ := Ideal.exists_forall_sub_mem_ideal (I := fun a ↦ Ideal.span {q a})
    (fun a a' ne ↦ (Ideal.isCoprime_span_singleton_iff ..).2 (coprime a a' ne)) fun a ↦ C a.1
  suffices eq : aeval M p = T by simpa only [eq] using aeval_mem_adjoin_singleton K M (p := p)
  refine hT.ext fun a ha v eigen ↦ ?_
  obtain ⟨r, hr⟩ : ∃ r, r * q ⟨a, ha⟩ = p - C a := Ideal.mem_span_singleton'.1 (hp ⟨a, ha⟩)
  rw [eq_add_of_sub_eq hr.symm, map_add, map_mul, add_mulVec, ← mulVec_mulVec,
    kills ⟨a, ha⟩ ⟨v, mem_eigenspace_iff.2 eigen⟩, eigen]
  simp [Algebra.algebraMap_eq_smul_one, smul_mulVec]

theorem sum_smul_eigenProj : ∑ a ∈ T.finite_spectrum.toFinset, a • T.eigenProj a = T :=
  hT.ext fun b hb v hv ↦ by
    classical
    simp [sum_mulVec, smul_mulVec, eigenProj_mulVec_of_mulVec_eq hv, hv, hb]

theorem isIdempotentElem_eigenProj (a : K) : IsIdempotentElem (T.eigenProj a) :=
  hT.ext fun b _ v hv ↦ by
    classical
    by_cases eq : b = a <;> simp [← mulVec_mulVec, eigenProj_mulVec_of_mulVec_eq hv, eq]

end IsDiagonalizable

end Matrix
