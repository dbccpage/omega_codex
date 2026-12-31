import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.QuotientIntegral
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace BaseChangeAndInduction.S3
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB AutomorphicRepresentationsGL LocalHarmonicAnalysis LocalHarmonicAnalysis.MirabolicRankinSelberg
section alg
variable {A : Type} [CommRing A] {n m : ℕ}
def fM (n : ℕ) (A : Type) [CommRing A] : Matrix (Fin n) (Fin n) A := of fun i j => if i.val = j.val + 1 then 1 else 0
def Hess (η : Matrix (Fin n) (Fin n) A) : Prop := ∀ i j, j < i → η i j = fM n A i j
def cj (g : GL (Fin n) A) (X : Matrix (Fin n) (Fin n) A) : Matrix (Fin n) (Fin n) A := g.val * X * (g⁻¹).val
theorem matrixConj_mul₃ (g h : GL (Fin n) A) (X) : cj (g * h) X = cj g (cj h X) := by
  simp only [cj, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
theorem matrixConj_one₂ (X : Matrix (Fin n) (Fin n) A) : cj 1 X = X := by simp [cj]
theorem conj_invT_transpose (g : GL (Fin n) A) (X) : cj (invTranspose g) Xᵀ = (cj g X)ᵀ := by
  simp only [cj, transpose_mul, Matrix.mul_assoc]; rfl
theorem matrixConj_of_commute {g : GL (Fin n) A} {X} (h : g.val * X = X * g.val) : cj g X = X := by
  rw [cj, h, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
theorem matrix_conj_sub_one (g : GL (Fin n) A) (X) : cj g (X - 1) = cj g X - 1 := by
  rw [cj, cj, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Units.mul_inv]
theorem matrixConj_pow₂ (g : GL (Fin n) A) (X) (k : ℕ) : cj g X ^ k = cj g (X ^ k) := Units.conj_pow g X k
theorem J_mul (X : Matrix (Fin n) (Fin n) A) (i j) : ((Jn n A).val * X) i j = X i.rev j := by
  rw [mul_apply, Finset.sum_eq_single i.rev] <;> simp +contextual [Jn_val]
theorem mul_J (X : Matrix (Fin n) (Fin n) A) (i j) : (X * (Jn n A).val) i j = X i j.rev := by
  rw [← transpose_apply (X * _), transpose_mul, Jn_transpose_eq_self, J_mul]; rfl
theorem conj_Jn_transpose_apply (X : Matrix (Fin n) (Fin n) A) (i j) : cj (Jn n A) Xᵀ i j = X j.rev i.rev := by
  rw [cj, Jn_inv_eq_self, mul_J, J_mul]; rfl
theorem fM_rev_rev (i j : Fin n) : fM n A j.rev i.rev = fM n A i j := by
  have := i.2; have := j.2
  exact if_congr (by simp only [Fin.val_rev]; omega) rfl rfl
theorem Hess.J {η : Matrix (Fin n) (Fin n) A} (h : Hess η) : Hess (cj (Jn n A) ηᵀ) := fun i j l => by
  rw [conj_Jn_transpose_apply, h _ _ (Fin.rev_lt_rev.2 l), fM_rev_rev]
theorem Hess.cj {η : Matrix (Fin n) (Fin n) A} (h : Hess η) {u : GL (Fin n) A} (hu : UniT u) : Hess (cj u η) := by
  have a : Hess (u.val * η) := fun i j l => by
    rw [mul_apply, Finset.sum_eq_single i (fun k _ e => ?_) (by simp), hu i i le_rfl, one_apply_eq, one_mul, h i j l]
    rcases lt_or_gt_of_ne e with c | c
    · rw [hu i k c.le, one_apply_ne e.symm, zero_mul]
    · rw [h k j (l.trans c), fM, of_apply, if_neg (by rw [Fin.lt_def] at *; omega), mul_zero]
  intro i j l
  rw [S3.cj, mul_apply, Finset.sum_eq_single j (fun k _ e => ?_) (by simp), hu.inv j j le_rfl, one_apply_eq, mul_one, a i j l]
  rcases lt_or_gt_of_ne e with c | c
  · rw [a i k (c.trans l), fM, of_apply, if_neg (by rw [Fin.lt_def] at *; omega), zero_mul]
  · rw [hu.inv k j c.le, one_apply_ne e, mul_zero]
theorem hess_f : Hess (fM n A) := fun _ _ _ => rfl
theorem Hess.add_one {η : Matrix (Fin n) (Fin n) A} (h : Hess η) : Hess (η + 1) := fun i j l => by
  rw [Matrix.add_apply, one_apply_ne l.ne', add_zero, h i j l]
def krylovMatrix₂ (η : Matrix (Fin n) (Fin n) A) : Matrix (Fin n) (Fin n) A := of fun i j => (η ^ j.val) i ⟨0, j.pos⟩
theorem Hess.pow {η : Matrix (Fin n) (Fin n) A} (h : Hess η) (z : Fin n) (hz : z.val = 0) (j : ℕ) :
    ∀ i : Fin n, j ≤ i.val → (η ^ j) i z = if i.val = j then 1 else 0 := by
  induction j with
  | zero => intro i _; simp [one_apply, Fin.ext_iff, hz]
  | succ j ih =>
    intro i l
    have := i.2
    rw [pow_succ', mul_apply, Finset.sum_eq_single ⟨j, by omega⟩ (fun k _ e => ?_) (by simp), ih _ le_rfl, if_pos rfl,
      mul_one, h _ _ (by rw [Fin.lt_def]; exact l)]
    · rfl
    have e' : k.val ≠ j := fun c => e (Fin.ext c)
    by_cases c : j ≤ k.val
    · rw [ih k c, if_neg e', mul_zero]
    · rw [h i k (by rw [Fin.lt_def]; omega), fM, of_apply, if_neg (by omega), zero_mul]
theorem ex_uni {M : Matrix (Fin n) (Fin n) A} (h : ∀ i j, j ≤ i → M i j = (1 : Matrix _ _ A) i j) :
    ∃ u : GL (Fin n) A, u.val = M ∧ UniT u := by
  have : M.det = 1 := by
    rw [det_of_isUpperTriangular (fun i j (l : j < i) => by rw [h i j l.le, one_apply_ne l.ne'])]
    exact Finset.prod_eq_one fun i _ => by rw [h i i le_rfl, one_apply_eq]
  obtain ⟨u, rfl⟩ := (isUnit_iff_isUnit_det M).2 (this ▸ isUnit_one)
  exact ⟨u, rfl, h⟩
theorem Hess.exists_unitriangular_krylovMatrix {η : Matrix (Fin n) (Fin n) A} (h : Hess η) : ∃ u : GL (Fin n) A, u.val = krylovMatrix₂ η ∧ UniT u :=
  ex_uni fun i j l => by rw [S3.krylovMatrix₂, of_apply, h.pow _ rfl _ _ l]; simp [one_apply, Fin.ext_iff]
theorem fpow (k : ℕ) : ∀ i j : Fin n, (fM n A ^ k) i j = if i.val = j.val + k then 1 else 0 := by
  induction k with
  | zero => intro i j; simp [one_apply, Fin.ext_iff]
  | succ k ih =>
    intro i j
    have := i.2
    rw [pow_succ, mul_apply]
    simp only [ih]
    simp only [fM, of_apply]
    by_cases e : i.val = j + (k + 1)
    on_goal 1 => rw [if_pos e]
    on_goal 2 => rw [if_neg e]
    · rw [Finset.sum_eq_single ⟨j + 1, by omega⟩ (fun b _ c => ?_) (by simp), if_pos (by simp; omega), if_pos rfl, one_mul]
      rw [if_neg (show ¬ b.val = j + 1 from fun d => c (Fin.ext d)), mul_zero]
    · exact Finset.sum_eq_zero fun b _ => by split_ifs <;> first | omega | simp
theorem inv_mul_krylov_eq_toeplitz_sum {g u : GL (Fin n) A} (hu : u.val = krylovMatrix₂ (cj g (fM n A))) (z : Fin n) (hz : z.val = 0) :
    (g⁻¹ * u).val = ∑ k : Fin n, (g⁻¹).val k z • fM n A ^ k.val := Matrix.ext fun i j => by
  have : (g⁻¹ * u).val i j = ((g⁻¹).val * cj g (fM n A) ^ j.val) i z := by
    rw [Units.val_mul, hu, mul_apply, mul_apply, show z = ⟨0, j.pos⟩ from Fin.ext hz]; rfl
  rw [this, matrixConj_pow₂, cj, Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, mul_apply, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [Matrix.smul_apply, fpow, fpow, add_comm, smul_eq_mul, mul_comm]
def bl (X : Matrix (Fin (m + 1)) (Fin (m + 1)) A) : Matrix (Fin m) (Fin m) A := (LeadingInclusionMatrix A (m + 1) m)ᵀ * X * LeadingInclusionMatrix A (m + 1) m
theorem upperLeftBlock_apply (X : Matrix (Fin (m + 1)) (Fin (m + 1)) A) (i j) : bl X i j = X i.castSucc j.castSucc := by
  rw [bl, mul_leadingInclusionMatrix_apply m.le_succ, leadingInclusionMatrix_transpose_mul_apply m.le_succ]; rfl
theorem bl_conj_emb (h : GL (Fin m) A) (X) : bl (cj (emb m.le_succ h) X) = cj h (bl X) := by
  have : (LeadingInclusionMatrix A (m + 1) m)ᵀ * upperLeftEmbedMatrix (m + 1) h.val = h.val * (LeadingInclusionMatrix A (m + 1) m)ᵀ := by
    rw [upperLeftEmbedMatrix, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, PtP m.le_succ]; simp [Matrix.sub_mul]
  rw [bl, cj, ← map_inv, emb_val, emb_val, Matrix.mul_assoc, Matrix.mul_assoc, upperLeftEmbedMatrix_mul_leadingInclusion m.le_succ, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, this]
  simp only [cj, bl, Matrix.mul_assoc]
theorem tr_emb (X) (h : GL (Fin m) A) : trace (X * ((emb m.le_succ h).val - 1)) = trace (bl X * (h.val - 1)) := by
  rw [emb_val, upperLeftEmbedMatrix, add_sub_cancel_left, ← Matrix.mul_assoc, trace_mul_comm]
  simp only [bl, Matrix.mul_assoc]
theorem Hess.bl {η : Matrix (Fin (m + 1)) (Fin (m + 1)) A} (h : Hess η) : Hess (bl η) := fun i j l => by
  rw [upperLeftBlock_apply, h _ _ (Fin.castSucc_lt_castSucc_iff.2 l)]; rfl
theorem tr_f (X : Matrix (Fin n) (Fin n) A) : trace (fM n A * X) = supA X := by
  rw [trace_mul_comm, superdiagonalSum_fin, trace]
  simp only [diag_apply, mul_apply, fM, of_apply, mul_ite, mul_one, mul_zero]
end alg
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m : ℕ}
theorem integralMatrix_shift : IsIntegralMatrix₃ v (fM n (Fv F v)) := fun i j => by rw [fM, of_apply]; split_ifs <;> simp
theorem integralMatrix_pow₂ {X : Matrix (Fin n) (Fin n) (Fv F v)} (h : IsIntegralMatrix₃ v X) (k : ℕ) : IsIntegralMatrix₃ v (X ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact IsIntegralMatrix₃.one
  | succ k ih => rw [pow_succ]; exact ih.mul h
theorem integralMatrix_conj {X} (h : IsIntegralMatrix₃ v X) {g : GG n v} (hg : g ∈ IntegralGLSubgroup v (Fin n)) : IsIntegralMatrix₃ v (cj g X) :=
  ((mem_integralGLSubgroup.1 hg).1.mul h).mul (mem_integralGLSubgroup.1 hg).2
theorem exists_unitriangular_krylov {X} (h : IsIntegralMatrix₃ v X) (H : Hess X) : ∃ u : GG n v, u.val = krylovMatrix₂ X ∧ UniT u ∧ u ∈ IntegralGLSubgroup v (Fin n) :=
  let ⟨u, a, b⟩ := H.exists_unitriangular_krylovMatrix
  ⟨u, a, b, mem_integralGL_iff_norm_det.2 ⟨fun i j => by rw [a]; exact integralMatrix_pow₂ h _ _ _, by rw [b.det, norm_one]⟩⟩
theorem invTranspose_mem_integralGL_of_mem {g : GG n v} (hg : g ∈ IntegralGLSubgroup v (Fin n)) : invTranspose g ∈ IntegralGLSubgroup v (Fin n) :=
  mem_integralGLSubgroup.2 ⟨(mem_integralGLSubgroup.1 hg).2.transpose, (mem_integralGLSubgroup.1 hg).1.transpose⟩
def Cen (T : GG n v) (z : (Fv F v)ˣ) : Prop := T ∈ IntegralGLSubgroup v (Fin n) ∧ cj T (fM n _) = fM n _ ∧ ‖z.val‖ = 1 ∧
  ∀ i j, i ≤ j → T.val i j = if i = j then z.val else 0
theorem kostant_hessenberg_unitriangular_centralizer_factor (n0 : 0 < n) {g : GG n v} (hg : g ∈ IntegralGLSubgroup v (Fin n)) (H : Hess (cj g (fM n _))) :
    ∃ u T z, UniT u ∧ Cen T z ∧ g = u * T⁻¹ := by
  obtain ⟨u, a, b, c⟩ := exists_unitriangular_krylov (integralMatrix_conj integralMatrix_shift hg) H
  have t := inv_mul_krylov_eq_toeplitz_sum a ⟨0, n0⟩ rfl
  have k := mul_mem (inv_mem hg) c
  have e : ∀ i j, i ≤ j → (g⁻¹ * u).val i j = if i = j then (g⁻¹).val ⟨0, n0⟩ ⟨0, n0⟩ else 0 := fun i j l => by
    rw [t, Matrix.sum_apply, Finset.sum_eq_single ⟨0, n0⟩ (fun k _ e => ?_) (by simp)]
    · simp [one_apply]
    · have : k.val ≠ 0 := fun c => e (Fin.ext c)
      rw [Matrix.smul_apply, fpow, if_neg (by rw [Fin.le_def] at l; omega), smul_zero]
  have d := (mem_integralGL_iff_norm_det.1 k).2
  rw [det_of_isLowerTriangular _ (fun i j (l : i < j) => by rw [e i j l.le, if_neg l.ne]),
    Finset.prod_congr rfl fun i _ => (e i i le_rfl).trans (if_pos rfl), Finset.prod_const, norm_pow, Finset.card_fin,
    pow_eq_one_iff_of_nonneg (norm_nonneg _) n0.ne'] at d
  refine ⟨u, g⁻¹ * u, Units.mk0 _ (norm_pos_iff.1 (d ▸ one_pos)), b, ⟨k, matrixConj_of_commute ?_, d, e⟩, by group⟩
  rw [t]
  exact Commute.sum_left _ _ _ fun k _ => ((Commute.refl _).pow_left _).smul_left _
theorem univ (v : Pl F) (m : ℕ) : ∃ (P : GG (m + 1) v) (h : GG m v), UniT P ∧ P ∈ IntegralGLSubgroup v _ ∧ h ∈ IntegralGLSubgroup v _ ∧
    bl (cj P (fM _ _)) = fM _ _ - 1 ∧ Hess (cj (emb m.le_succ h) (cj P (fM _ _))ᵀ) := by
  obtain ⟨P, a, b, c⟩ := exists_unitriangular_krylov (integralMatrix_shift.add IsIntegralMatrix₃.one) (hess_f (n := m + 1) (A := Fv F v)).add_one
  obtain ⟨E, e, e'⟩ := ex_uni (M := (fM (m + 1) (Fv F v) + 1)ᵀ) fun i j l => by
    rw [transpose_apply, Matrix.add_apply, fM, of_apply, if_neg (by rw [Fin.le_def] at l; omega), zero_add, one_apply,
      one_apply]; exact if_congr eq_comm rfl rfl
  have EK : invTranspose E ∈ IntegralGLSubgroup v _ := invTranspose_mem_integralGL_of_mem (mem_integralGL_iff_norm_det.2 ⟨e ▸ (integralMatrix_shift.add IsIntegralMatrix₃.one).transpose, by rw [e'.det, norm_one]⟩)
  have Ev : ((invTranspose E)⁻¹).val = fM _ _ + 1 := congrArg transpose e
  set B := invTranspose E ^ m * P with hB
  have gK : Jn _ _ * invTranspose B ∈ IntegralGLSubgroup v _ := mul_mem Jn_mem_integralGL (invTranspose_mem_integralGL_of_mem (mul_mem (pow_mem EK _) c))
  obtain ⟨h, u, hu⟩ := mirabolic_decomposition₂ (p := Jn _ _ * invTranspose B) (funext fun j => by
    rw [MirabolicRankinSelberg.lastBasisVector_vecMul₂, Units.val_mul, J_mul]
    show (B⁻¹).val j _ = _
    have : (B⁻¹).val j (Fin.last m).rev = ((P⁻¹).val * P.val) j (Fin.last m) := by
      rw [hB, _root_.mul_inv_rev, ← inv_pow, Units.val_mul, Units.val_pow_eq_pow_val, Ev, a, mul_apply, mul_apply,
        Fin.rev_last]; rfl
    rw [this, Units.inv_mul]; simp [eA, one_apply, Fin.ext_iff])
  have he : emb m.le_succ h = (xk m.lt_succ_self u)⁻¹ * (Jn _ _ * invTranspose B) := by rw [hu]; group
  refine ⟨P⁻¹, h, b.inv, inv_mem c, mem_integralGL_iff_norm_det.2 ⟨fun i j => ?_, ?_⟩, ?_, ?_⟩
  · have := (mem_integralGLSubgroup.1 gK).1 i.castSucc j.castSucc
    rw [hu, Units.val_mul, xk_val_eq_xM, columnUnipotentMatrix_mul_apply, emb_val, upperLeftEmbedMatrix_apply, upperLeftEmbedMatrix_apply, dif_pos (by simp), dif_neg (by simp),
      one_apply_ne (fun z => by have := j.2; simp [Fin.ext_iff] at z; omega), mul_zero, add_zero] at this
    exact this
  · have := (mem_integralGL_iff_norm_det.1 gK).2
    rwa [hu, Units.val_mul, det_mul, (uniT_xk _ _).det, one_mul, emb_det] at this
  · have : ∀ i (j : Fin m), ((fM (m + 1) (Fv F v) + 1) * P.val) i j.castSucc = (P.val * fM (m + 1) (Fv F v)) i j.castSucc := fun i j => by
      rw [mul_apply (M := P.val), Finset.sum_eq_single j.succ (fun k _ e => ?_) (by simp),
        fM, of_apply, if_pos (by simp), mul_one, a]
      · simp only [krylovMatrix₂, of_apply, Fin.val_succ, pow_succ', mul_apply, Fin.val_castSucc]; rfl
      · rw [fM, of_apply, if_neg fun z => e (Fin.ext (by simpa using z)), mul_zero]
    rw [← add_sub_cancel_right (fM (m + 1) _) 1, matrix_conj_sub_one]
    refine Matrix.ext fun i j => ?_
    rw [upperLeftBlock_apply, Matrix.sub_apply, cj, inv_inv, Matrix.mul_assoc, mul_apply]
    simp only [this]
    rw [← mul_apply, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]; simp [one_apply, fM]
  · have : cj (invTranspose E ^ m) (fM _ _) = fM _ _ := matrixConj_of_commute (by
      have : Commute (invTranspose E)⁻¹.val (fM _ _) := Ev ▸ (Commute.refl _).add_left (Commute.one_left _)
      simpa using (this.units_inv_left.pow_left m).eq)
    rw [he, matrixConj_mul₃, matrixConj_mul₃, conj_invT_transpose, ← matrixConj_mul₃ B, hB, mul_inv_cancel_right, this]
    exact hess_f.J.cj (uniT_xk _ _).inv
end BaseChangeAndInduction.S3
end
end
section
open MeasureTheory SymplecticTransfer
namespace BaseChangeAndInduction.GL2ConverseAnalysis
theorem integral_const_integralGL {K : Type} [Field K] [NumberField K] {v : AdelicSymplecticBasics.Pl K} (n : ℕ) (c : ℂ) :
    ∫ _ : IntegralGLSubgroup v (Fin n), c ∂normalizedHaar _ Set.univ = c := by simp
end BaseChangeAndInduction.GL2ConverseAnalysis
end
