import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.QuotientIntegrals
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.FixedUniformiser
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.Admissibility
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
section alg
variable {A : Type} [CommRing A] [StarRing A] {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι A}
theorem q_complete (hS : S * S = 1) (hS' : Sᴴ = S) {R : Matrix (Fin n) ι A} {N : Matrix ι (Fin n) A}
    (e : R * N = 1) (iso : R * S * Rᴴ = 0) {θ : A} (hθ : θ + star θ = 1) {U}
    (hU : U = Nᴴ * S - θ • (Nᴴ * S * N * R)) : U * S * Uᴴ = 0 ∧ U * S * Rᴴ = 1 ∧ R * S * Uᴴ = 1 := by
  have s : ∀ X : Matrix ι (Fin n) A, S * (S * X) = X := fun X => by rw [← Matrix.mul_assoc, hS, Matrix.one_mul]
  have e' : Nᴴ * Rᴴ = 1 := by rw [← conjTranspose_mul, e, conjTranspose_one]
  have i : R * (S * Rᴴ) = 0 := by rw [← Matrix.mul_assoc, iso]
  have i' : ∀ X : Matrix (Fin n) (Fin n) A, R * (S * (Rᴴ * X)) = 0 := fun X => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, iso, Matrix.zero_mul]
  have e2 : ∀ X : Matrix (Fin n) (Fin n) A, Nᴴ * (Rᴴ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, e', Matrix.one_mul]
  subst hU
  simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, hS',
    Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, s, e, e', i, i', e2,
    Matrix.mul_zero, Matrix.mul_one, smul_zero, sub_zero, and_self, and_true]
  rw [sub_sub, ← add_smul, hθ, one_smul, sub_self]
theorem q_col (y : UG S) {x : ι} (h : ∀ j, mat y x j = (1 : Matrix ι ι A) x j) (a) : (mat y * S) a x = S a x := by
  have := congrFun (congrFun (mat_form y) a) x
  rw [mul_apply] at this
  simpa [conjTranspose_apply, h, one_apply, apply_ite star] using this
theorem q_row {g k : UG S} {x : ι} (h : mat g x = mat k x) (j) : mat (g * k⁻¹) x j = (1 : Matrix ι ι A) x j := by
  rw [← mat_mul_inv k, mat_mul, mul_apply, mul_apply, h]
theorem mul_inv_mem_unipotentQ_of_rows_eq {g k : GG n A} (h : ∀ i, mat g (.inl (.inr i)) = mat k (.inl (.inr i)))
    (h' : (mat g * OddFormMatrix n A * (mat k)ᴴ) (.inr ()) (.inr ()) = 1) : g * k⁻¹ ∈ UQ n n A := by
  have h1 := fun i => q_row (h i)
  have h2 : ∀ i a, mat (g * k⁻¹) a (.inl (.inl i)) = OddFormMatrix n A a (.inl (.inr i)) := fun i a => by
    rw [← q_col _ (h1 i), mul_apply]; simp [OddFormMatrix, EvenFormMatrix, one_apply, -mat_mul]; rfl
  refine mem_unitaryRadical_iff.2 ?_
  rintro ((a | a) | a) ((b | b) | b) hab
  any_goals exact h1 _ _
  any_goals rw [h2]; simp [OddFormMatrix, EvenFormMatrix, one_apply]
  any_goals simp [wG, maximalParabolicWeight] at hab
  rw [mat_mul, mat_inv oddFormMatrix_mul_self, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_apply]
  simpa [OddFormMatrix] using h'
theorem oddUnitaryParabolicRadical_le_borelRadical : UQ n n A ≤ OddUnitaryBorelRadical n A := fun x hx => mem_unitaryRadical_iff.2 fun a b hab => by
  by_cases h : wG (maximalParabolicWeight n n) a ≤ wG (maximalParabolicWeight n n) b
  · exact mem_unitaryRadical_iff.1 hx a b h
  · rcases a with (a | a) | a <;> rcases b with (b | b) | b <;> simp [wG, maximalParabolicWeight, wtB] at h hab <;> omega
theorem mat_oddLevi_eq_fromBlocks (a : GL (Fin n) A) : mat (mG a) = fromBlocks (fromBlocks a.val 0 0 (a⁻¹).valᴴ) 0 0 1 := rfl
theorem mat_oddUnitaryCorner (ε : unitary A) : mat (anisotropicDiagonalElement (n := n) ε) = fromBlocks 1 0 0 (diagonal fun _ => ε.1) := rfl
theorem q_mat_emb (x : EvenUnitaryGroup n A) : mat (emb x) = fromBlocks (mat x) 0 0 1 := rfl
theorem exists_mul_inv_eq_siegelParabolic_of_rows_eq {g k : EvenUnitaryGroup n A} (h : ∀ i, mat g (.inr i) = mat k (.inr i)) : ∃ a b, g * k⁻¹ = mH a * nH b :=
  exists_eq_siegelLevi_mul_siegelUnipotent₂ (Matrix.ext fun i j => (q_row (h i) (.inl j)).trans (by simp))
theorem emb_mem_oddUnitaryBorelRadical {x : EvenUnitaryGroup n A} (h : x ∈ EvenUnitaryBorelRadical n A) : emb x ∈ OddUnitaryBorelRadical n A := mem_unitaryRadical_iff.2 (by
  rintro (a | a) (b | b) hab
  · exact (mem_unitaryRadical_iff.1 h a b hab).trans (by simp [one_apply])
  all_goals simp [q_mat_emb])
theorem emb_mul_oddUnitaryCorner_comm (x : EvenUnitaryGroup n A) (ε : unitary A) : emb x * anisotropicDiagonalElement ε = anisotropicDiagonalElement ε * emb x :=
  unitaryGroup_ext_mat (by simp [mat_oddUnitaryCorner, q_mat_emb, fromBlocks_multiply])
end alg
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ι : Type} [Fintype ι] [DecidableEq ι]
def IsIntegralMatrix₁₂ {κ μ : Type} (g : Matrix κ μ (SemilocalCompletion v)) : Prop := ∀ i j, ‖g i j‖ ≤ 1
theorem IsIntegralMatrix₁₂.mul {κ μ ν : Type} [Fintype μ] {g : Matrix κ μ (SemilocalCompletion v)} {h : Matrix μ ν (SemilocalCompletion v)} (a : IsIntegralMatrix₁₂ g) (b : IsIntegralMatrix₁₂ h) :
    IsIntegralMatrix₁₂ (g * h) := fun i j => by simpa using norm_semilocal_matrix_mul_apply_le zero_le_one zero_le_one a b i j
theorem IsIntegralMatrix₁₂.star {κ μ : Type} {g : Matrix κ μ (SemilocalCompletion v)} (a : IsIntegralMatrix₁₂ g) : IsIntegralMatrix₁₂ gᴴ := fun i j => (norm_star _).trans_le (a j i)
theorem IsIntegralMatrix₁₂.add {κ μ : Type} {g h : Matrix κ μ (SemilocalCompletion v)} (a : IsIntegralMatrix₁₂ g) (b : IsIntegralMatrix₁₂ h) : IsIntegralMatrix₁₂ (g + h) :=
  fun i j => localAlgebra_norm_add_le (a i j) (b i j)
theorem IsIntegralMatrix₁₂.neg {κ μ : Type} {g : Matrix κ μ (SemilocalCompletion v)} (a : IsIntegralMatrix₁₂ g) : IsIntegralMatrix₁₂ (-g) := fun i j => (norm_neg _).trans_le (a i j)
theorem IsIntegralMatrix₁₂.sub {κ μ : Type} {g h : Matrix κ μ (SemilocalCompletion v)} (a : IsIntegralMatrix₁₂ g) (b : IsIntegralMatrix₁₂ h) : IsIntegralMatrix₁₂ (g - h) :=
  sub_eq_add_neg g h ▸ a.add b.neg
theorem Av_norm_mul_le_one {x y : SemilocalCompletion v} (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 :=
  (norm_mul_le _ _).trans (mul_le_one₀ a (norm_nonneg _) b)
theorem IsIntegralMatrix₁₂.smul {κ μ : Type} {g : Matrix κ μ (SemilocalCompletion v)} {c : SemilocalCompletion v} (hc : ‖c‖ ≤ 1) (a : IsIntegralMatrix₁₂ g) : IsIntegralMatrix₁₂ (c • g) :=
  fun i j => Av_norm_mul_le_one hc (a i j)
open Classical in
def sW (w : Ov v) (a : Fv E w.1) : SemilocalCompletion v := mkA (Pi.single w a)
@[simp] theorem evalAtPlace_singlePlace (w : Ov v) (a) : evO w (sW w a) = a := by simp [sW]
theorem evalAtPlace_singlePlace_of_ne {w u : Ov v} (h : u ≠ w) (a) : evO u (sW w a) = 0 := by
  classical exact Pi.single_eq_of_ne (M := fun w : Ov v => Fv E w.1) h a
theorem evalAtPlace_star_eq_zero {w : Ov v} {x : SemilocalCompletion v} (h : evO (cO w) x = 0) : evO w (star x) = 0 := by
  rw [semilocalEval_star, h]; exact map_zero _
theorem sW_mul_star_sW_eq_zero (h : Split v) (w : Ov v) (a b) : sW w a * star (sW w b) = 0 := localAlgebra_ext fun u => by
  have h1 := (split_iff' w).1 h
  rcases placeOver_eq_or_eq_conj w u with rfl | rfl
  · rw [map_mul, evalAtPlace_star_eq_zero (evalAtPlace_singlePlace_of_ne h1 _), mul_zero, map_zero]
  · rw [map_mul, evalAtPlace_singlePlace_of_ne h1, zero_mul, map_zero]
theorem singlePlace_mul (w : Ov v) (a) (x : SemilocalCompletion v) : sW w a * x = sW w (a * evO w x) := localAlgebra_ext fun u => by
  by_cases h : u = w
  · subst h; simp
  · simp [evalAtPlace_singlePlace_of_ne h]
def eW (w : Ov v) : SemilocalCompletion v := sW w 1
theorem norm_eW_le_one (w : Ov v) : ‖eW w‖ ≤ 1 := semilocalCompletion_norm_le_iff.2 fun u => by
  by_cases h : u = w
  · subst h; simp [eW]
  · simp [eW, evalAtPlace_singlePlace_of_ne h]
theorem eW_add_star_and_mul_star (h : Split v) (w : Ov v) : eW w + star (eW w) = 1 ∧ eW w * star (eW w) = 0 := by
  have h1 := (split_iff' w).1 h
  refine ⟨localAlgebra_ext fun u => ?_, sW_mul_star_sW_eq_zero h w _ _⟩
  rcases placeOver_eq_or_eq_conj w u with rfl | rfl
  · rw [map_add, eW, evalAtPlace_star_eq_zero (evalAtPlace_singlePlace_of_ne h1 _), evalAtPlace_singlePlace, add_zero, map_one]
  · rw [map_add, eW, evalAtPlace_singlePlace_of_ne h1, zero_add, map_one]
    exact (semilocalEval_conjPlaceOver_star w _).trans (by rw [evalAtPlace_singlePlace]; exact map_one _)
theorem iwasawa_levi (a : LocalSiegelLevi n v) : ∃ u μ, ∃ k ∈ SemilocalIntegralGL (Fin n) v, UniT u ∧ a = u * tA μ * k := by
  choose u μ k hk hu e using fun w : Ov v => iwasawa_GL (gw w a)
  exact ⟨semilocalGLOfComponents u, μ, semilocalGLOfComponents k, mem_semilocalIntegralGL_iff.2 fun w => by simpa using hk w, unitriangular_iff_components.2 fun w => by simpa using hu w, 
    semilocalGL_ext fun w => by simpa [placeComponent_tA] using e w⟩
theorem q_rows (g : GL ι (SemilocalCompletion v)) (x : Fin n → ι) (hx : Function.Injective x) :
    ∃ (Q : Matrix (Fin n) (Fin n) (SemilocalCompletion v)) (R : Matrix (Fin n) ι (SemilocalCompletion v)) (N : Matrix ι (Fin n) (SemilocalCompletion v)),
      IsIntegralMatrix₁₂ R ∧ IsIntegralMatrix₁₂ N ∧ R * N = 1 ∧ g.val.submatrix x id = Q * R := by
  classical
  choose p k hp hk e using fun w : Ov v => LocalHarmonicAnalysis.Jac.iwasawa_parabolicGL (fun a => if a ∈ Set.range x then 0 else 1) (gw w g)
  have hK := mem_KA'.1 ((mem_semilocalIntegralGL_iff (g := semilocalGLOfComponents k)).2 fun w => by simpa using hk w)
  have e' : g = semilocalGLOfComponents p * semilocalGLOfComponents k := semilocalGL_ext fun w => by simpa using e w
  refine ⟨(semilocalGLOfComponents p).val.submatrix x x, (semilocalGLOfComponents k).val.submatrix x id, ((semilocalGLOfComponents k)⁻¹).val.submatrix id x,
    fun i j => hK.1 _ _, fun i j => hK.2 _ _, ?_, ?_⟩
  · have := submatrix_mul_equiv (semilocalGLOfComponents k).val ((semilocalGLOfComponents k)⁻¹).val x (Equiv.refl _) x
    rw [Units.mul_inv, submatrix_one _ hx] at this; exact this
  · ext i j
    rw [e', Units.val_mul, submatrix_apply, mul_apply, mul_apply]
    refine (Finset.sum_of_injOn x hx.injOn (by simp) (fun b _ hb => ?_) fun _ _ => rfl).symm
    rw [show (semilocalGLOfComponents p).val (x i) b = 0 from localAlgebra_ext fun w => hp w _ _ (by simp_all), zero_mul]
theorem q_frame {S : Matrix ι ι (SemilocalCompletion v)} (hS : S * S = 1) (hS' : Sᴴ = S) (h1 : IsIntegralMatrix₁₂ S) {θ : SemilocalCompletion v} (h2 : ‖θ‖ ≤ 1)
    (hθ : θ + star θ = 1) (g : UG S) (x x' : Fin n → ι) (hx : Function.Injective x)
    (s0 : S.submatrix x x = 0) (s1 : S.submatrix x x' = 1) : ∃ (a : LocalSiegelLevi n v) (U R : Matrix (Fin n) ι (SemilocalCompletion v)),
      IsIntegralMatrix₁₂ U ∧ IsIntegralMatrix₁₂ R ∧ U * S * Uᴴ = 0 ∧ U * S * Rᴴ = 1 ∧ R * S * Uᴴ = 1 ∧ R * S * Rᴴ = 0 ∧
      (mat g).submatrix x id = (a⁻¹).valᴴ * R := by
  obtain ⟨Q, R, N, a, b, c, d⟩ := q_rows g.1 x hx
  have f : ∀ y : Fin n → ι, Q * R * S * ((mat g).submatrix y id)ᴴ = S.submatrix x y := fun y => by
    rw [← d]; conv_rhs => rw [← mat_form g]
    rfl
  have f1 := (f x').trans s1
  rw [Matrix.mul_assoc, Matrix.mul_assoc] at f1
  generalize R * (S * ((mat g).submatrix x' id)ᴴ) = P at f1
  have f2 := mul_eq_one_comm.1 f1
  have f3 : Qᴴ * Pᴴ = 1 := by rw [← conjTranspose_mul, f2, conjTranspose_one]
  have iso : R * S * Rᴴ = 0 := by
    have := congrArg (fun X => P * X * Pᴴ) ((f x).trans s0)
    simp only [show (mat g).submatrix x id = _ from d, conjTranspose_mul, Matrix.mul_assoc, f3] at this
    simpa [← Matrix.mul_assoc, f2] using this
  obtain ⟨u1, u2, u3⟩ := q_complete hS hS' c iso hθ rfl
  exact ⟨⟨Pᴴ, Qᴴ, mul_eq_one_comm.1 f3, f3⟩, _, R, (b.star.mul h1).sub ((((b.star.mul h1).mul b).mul a).smul h2),
    a, u1, u2, u3, iso, by simpa using d⟩
variable {ψ : Psi v}
theorem iwasawa_evenUnitary (h : IsUnramifiedAdditiveDatum ψ) (g : LocalEvenUnitary n v) : ∃ a b, ∃ k ∈ EvenUnitaryIntegralPoints n v, g = mH a * nH b * k := by
  obtain ⟨θ, h2, hθ⟩ := exists_theta h
  obtain ⟨a, U, R, iU, iR, e1, e2, e3, e4, e⟩ := q_frame evenFormMatrix_mul_self evenFormMatrix_conjTranspose norm_evenHermitianMatrix_apply_le_one h2 hθ g .inr .inl Sum.inr_injective rfl rfl
  obtain ⟨k, hk⟩ : ∃ k : LocalEvenUnitary n v, mat k = fromRows U R := ⟨mkU evenFormMatrix_mul_self (fromRows U R) (by
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromRows_mul, fromRows_mul_fromCols, e1, e2, e3, e4]
    rfl), rfl⟩
  obtain ⟨a', b, e'⟩ := exists_mul_inv_eq_siegelParabolic_of_rows_eq (g := g) (k := mH a * k) fun i => funext fun c =>
    (congrFun (congrFun e i) c).trans (by simp [mat_siegelLevi₂, mul_apply, hk, -coe_units_inv])
  refine ⟨a' * a, skC (a⁻¹).val b, k, mem_evenUnitaryIntegralPoints_iff.2 ?_, ?_⟩
  · rw [hk]; rintro (i | i) j; exacts [iU i j, iR i j]
  · rw [map_mul, mul_assoc (mH a'), ← evenUnipotent_mul_evenLevi, ← mul_assoc, ← e']; group
theorem iwasawa_decomposition_H (h : IsUnramifiedAdditiveDatum ψ) (g : LocalEvenUnitary n v) : ∃ x ∈ EvenUnitaryBorelRadical n (SemilocalCompletion v), ∃ μ, ∃ k ∈ EvenUnitaryIntegralPoints n v, g = x * mH (tA μ) * k := by
  obtain ⟨a, b, k, hk, rfl⟩ := iwasawa_evenUnitary h g
  obtain ⟨u, μ, k', hk', hu, rfl⟩ := iwasawa_levi a
  refine ⟨_, mem_NH'.2 ⟨u, _, hu, rfl⟩, μ, mH k' * k, mul_mem (mem_evenUnitaryIntegralPoints_iff.2 ?_) hk, by
    rw [evenLevi_mul_evenUnipotent, map_mul, map_mul]; simp only [mul_assoc]; rfl⟩
  rintro (i | i) (j | j)
  exacts [(mem_KA'.1 hk').1 i j, by simp [mat_siegelLevi₂], by simp [mat_siegelLevi₂], IsIntegralMatrix₁₂.star (mem_KA'.1 hk').2 i j]
end UnitaryLift
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped NNReal ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ι : Type} [Fintype ι] [DecidableEq ι]
  {ψ : Psi v}
theorem exists_eps (t : ι → SemilocalCompletion v) (h : ∀ i j, ‖star (t i) * t j‖ ≤ 1) (h0 : ∀ w, ∃ i, evO w (t i) ≠ 0) :
    ∃ ε : unitary (SemilocalCompletion v), ∀ j, ‖star ε.1 * t j‖ ≤ 1 := by
  classical
  by_cases hs : Split v
  · let w := chosenPlaceAbove₂ v
    have h1 := (split_iff' w).1 hs
    obtain ⟨i, hi⟩ := h0 w
    have : Nonempty ι := ⟨i⟩
    obtain ⟨j, hj⟩ := Finite.exists_max fun j => ‖evO w (t j)‖
    have hb : evO w (t j) ≠ 0 := norm_pos_iff.1 ((norm_pos_iff.2 hi).trans_le (hj i))
    let b := evO w (t j)
    have e : (sW w b + star (sW w b⁻¹)) * star (sW w b + star (sW w b⁻¹)) = 1 := by
      have e1 : sW w b * sW w b⁻¹ = eW w := by rw [singlePlace_mul, evalAtPlace_singlePlace, mul_inv_cancel₀ hb]; rfl
      have e2 := congrArg star e1
      rw [star_mul'] at e2
      rw [star_add, star_star]
      linear_combination e1 + e2 + sW_mul_star_sW_eq_zero hs w b b + sW_mul_star_sW_eq_zero hs w b⁻¹ b⁻¹ + (eW_add_star_and_mul_star hs w).1
    refine ⟨⟨_, (mul_comm _ _).trans e, e⟩, fun l => ?_⟩
    have e3 : sW w b = eW w * t j := by rw [eW, singlePlace_mul, one_mul]
    simp only [star_add, star_star]
    rw [add_mul, e3, star_mul', mul_assoc, singlePlace_mul]
    refine localAlgebra_norm_add_le (Av_norm_mul_le_one (by simpa using norm_eW_le_one w) (h j l)) (semilocalCompletion_norm_le_iff.2 fun u => ?_)
    by_cases hu : u = w
    · rw [hu, evalAtPlace_singlePlace, norm_mul, norm_inv]; exact inv_mul_le_one_of_le₀ (hj l) (norm_nonneg _)
    · simp [evalAtPlace_singlePlace_of_ne hu]
  · refine ⟨1, fun j => semilocalCompletion_norm_le_iff.2 fun w => ?_⟩
    have := (norm_semilocalEval_le w _).trans (h j j)
    rw [map_mul, norm_mul, norm_semilocalEval_star, conjPlaceOver_of_not_split hs] at this
    simpa using abs_le_one_iff_mul_self_le_one.2 this
theorem mH_mem_KH₂ {k : LocalSiegelLevi n v} (hk : k ∈ SemilocalIntegralGL (Fin n) v) : mH k ∈ EvenUnitaryIntegralPoints n v := mem_evenUnitaryIntegralPoints_iff.2 (by
  rintro (i | i) (j | j)
  exacts [(mem_KA'.1 hk).1 i j, by simp [mat_siegelLevi₂], by simp [mat_siegelLevi₂], IsIntegralMatrix₁₂.star (mem_KA'.1 hk).2 i j])
theorem emb_mem_oddUnitaryIntegralPoints_iff₂ {k : LocalEvenUnitary n v} : emb k ∈ OddUnitaryIntegralPoints n v ↔ k ∈ EvenUnitaryIntegralPoints n v := by
  rw [mem_oddUnitaryIntegralPoints_iff, mem_evenUnitaryIntegralPoints_iff]
  refine ⟨fun h i j => h (.inl i) (.inl j), fun h => ?_⟩
  rintro (i | i) (j | j)
  exacts [h i j, by simp [q_mat_emb], by simp [q_mat_emb], by simp [q_mat_emb]]
theorem q_last {A : Type} [CommRing A] [StarRing A] (g : GG n A) {a : GL (Fin n) A} {U R : Matrix (Fin n) (OddUnitaryIndex n) A}
    (e1 : U * OddFormMatrix n A * Uᴴ = 0) (e2 : U * OddFormMatrix n A * Rᴴ = 1) (e3 : R * OddFormMatrix n A * Uᴴ = 1) (e4 : R * OddFormMatrix n A * Rᴴ = 0)
    (e : (mat g).submatrix (.inl ∘ .inr) id = (a⁻¹).valᴴ * R) : ∃ (y : Matrix Unit (OddUnitaryIndex n) A) (k : GG n A),
    (∀ ε, mat (anisotropicDiagonalElement ε⁻¹ * k) = fromRows (fromRows U R) (star ε.1 • y)) ∧ yᴴ * y = OddFormMatrix n A - (Uᴴ * R + Rᴴ * U) ∧
    y * OddFormMatrix n A * yᴴ = 1 ∧ g * (mG a * k)⁻¹ ∈ UQ n n A := by
  obtain ⟨x, hx⟩ : ∃ x : Matrix Unit (OddUnitaryIndex n) A, x = (mat g).submatrix .inr id := ⟨_, rfl⟩
  have f : ∀ {κ : Type} (y : κ → OddUnitaryIndex n), x * OddFormMatrix n A * ((mat g).submatrix y id)ᴴ = (OddFormMatrix n A).submatrix .inr y :=
    fun y => by rw [hx]; (conv_rhs => rw [← mat_form g]); rfl
  have f1 : x * OddFormMatrix n A * xᴴ = 1 := by nth_rw 2 [hx]; exact f _
  have f2 : x * OddFormMatrix n A * Rᴴ = 0 := by
    have := congrArg (· * a.val) ((f (.inl ∘ .inr)).trans (show _ = 0 from rfl))
    simpa [e, Matrix.mul_assoc, -coe_units_inv] using this
  have ad : ∀ {κ μ : Type} (X : Matrix κ (OddUnitaryIndex n) A) (Y : Matrix μ (OddUnitaryIndex n) A),
      X * OddFormMatrix n A * Yᴴ = (Y * OddFormMatrix n A * Xᴴ)ᴴ := fun X Y => by simp [oddFormMatrix_conjTranspose, Matrix.mul_assoc]
  obtain ⟨y, hy⟩ : ∃ y, y = x - x * OddFormMatrix n A * Uᴴ * R := ⟨_, rfl⟩
  have g0 : ∀ {κ : Type} (Y : Matrix κ (OddUnitaryIndex n) A), y * OddFormMatrix n A * Yᴴ =
      x * OddFormMatrix n A * Yᴴ - x * OddFormMatrix n A * Uᴴ * (R * OddFormMatrix n A * Yᴴ) := fun Y => by
    simp only [hy, Matrix.sub_mul, Matrix.mul_assoc]
  have g1 : y * OddFormMatrix n A * Uᴴ = 0 := by rw [g0, e3]; simp
  have g2 : y * OddFormMatrix n A * Rᴴ = 0 := by rw [g0, e4, f2]; simp
  have g3 : x * OddFormMatrix n A * yᴴ = 1 := by rw [ad, g0, f1, ad R, f2]; simp
  have g4 : y * OddFormMatrix n A * yᴴ = 1 := by rw [g0, g3, ad R, g2]; simp
  obtain ⟨k, ek⟩ : ∃ k : GG n A, mat k = fromRows (fromRows U R) y := ⟨mkU oddFormMatrix_mul_self (fromRows (fromRows U R) y) (by
    simp only [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromRows_mul, mul_fromCols,
      e1, e2, e3, e4, g1, g2, g4, ad U y, ad R y, conjTranspose_zero, fromRows_zero]
    ext ((i | i) | i) ((j | j) | j) <;> rfl), rfl⟩
  have hk : (mat k)ᴴ * OddFormMatrix n A * mat k = OddFormMatrix n A := by
    have := congrArg (OddFormMatrix n A * ·) (mat_inv_mul k)
    simpa only [mat_inv oddFormMatrix_mul_self, ← Matrix.mul_assoc, oddFormMatrix_mul_self, Matrix.one_mul, Matrix.mul_one] using this
  have hk' : yᴴ * y = OddFormMatrix n A - (Uᴴ * R + Rᴴ * U) := by
    rw [← hk, ek, OddFormMatrix, EvenFormMatrix]
    simp only [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks, fromCols_mul_fromRows,
      Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add]
    abel
  refine ⟨y, k, fun ε => ?_, hk', g4, mul_inv_mem_unipotentQ_of_rows_eq (fun i => funext fun c => ?_) ?_⟩
  · rw [mat_mul, mat_oddUnitaryCorner, ek, fromBlocks_mul_fromRows]
    simp [← Unitary.star_eq_inv, ← smul_eq_diagonal_mul]
  · refine (congrFun (congrFun e i) c).trans ?_
    simp [mat_oddLevi_eq_fromBlocks, mul_apply, ek, -coe_units_inv]
  · refine Eq.trans ?_ (congrFun (congrFun g3 ()) ())
    simp [hx, mat_oddLevi_eq_fromBlocks, mul_apply, ek, -coe_units_inv]
theorem iwasawa_oddUnitary_parabolic (h : IsUnramifiedAdditiveDatum ψ) (g : LocalOddUnitary n v) : ∃ x ∈ UQ n n (SemilocalCompletion v), ∃ a ε, ∃ k ∈ OddUnitaryIntegralPoints n v, g = x * mG a * anisotropicDiagonalElement ε * k := by
  obtain ⟨θ, h2, hθ⟩ := exists_theta h
  obtain ⟨a, U, R, iU, iR, e1, e2, e3, e4, e⟩ := q_frame oddFormMatrix_mul_self oddFormMatrix_conjTranspose norm_oddFormMatrix_apply_le_one h2 hθ g (.inl ∘ .inr) (.inl ∘ .inl)
    (Sum.inl_injective.comp Sum.inr_injective) rfl rfl
  obtain ⟨y, k, ek, hk', g4, hq⟩ := q_last g e1 e2 e3 e4 e
  obtain ⟨ε, hε⟩ := exists_eps (y ()) (fun i j => by
    have := IsIntegralMatrix₁₂.sub norm_oddFormMatrix_apply_le_one ((iU.star.mul iR).add (iR.star.mul iU)) i j
    rw [← hk'] at this; simpa [mul_apply] using this) fun w => by
      by_contra! hc
      have := congrArg (fun M => evO w (M () ())) g4
      simp [mul_apply, hc] at this
  refine ⟨g * (mG a * k)⁻¹, hq, a, ε, anisotropicDiagonalElement ε⁻¹ * k, mem_oddUnitaryIntegralPoints_iff.2 ?_, ?_⟩
  · rw [ek]; rintro ((i | i) | i) j; exacts [iU i j, iR i j, hε j]
  · have : anisotropicDiagonalElement (n := n) ε * anisotropicDiagonalElement ε⁻¹ = 1 := unitaryGroup_ext_mat (by
      simp [mat_oddUnitaryCorner, fromBlocks_multiply, ← Unitary.star_eq_inv])
    rw [mul_assoc _ (anisotropicDiagonalElement ε), ← mul_assoc (anisotropicDiagonalElement ε), this]; group
theorem iwasawa_oddUnitary_borel (h : IsUnramifiedAdditiveDatum ψ) (g : LocalOddUnitary n v) :
    ∃ x ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), ∃ μ ε, ∃ k ∈ OddUnitaryIntegralPoints n v, g = x * mG (tA μ) * anisotropicDiagonalElement ε * k := by
  obtain ⟨x, hx, a, ε, k, hk, rfl⟩ := iwasawa_oddUnitary_parabolic h g
  obtain ⟨u, μ, k', hk', hu, rfl⟩ := iwasawa_levi a
  refine ⟨x * mG u, mul_mem (oddUnitaryParabolicRadical_le_borelRadical hx) (emb_mem_oddUnitaryBorelRadical (evenLevi_mem_NH_iff.2 hu)), μ, ε, mG k' * k,
    mul_mem (emb_mem_oddUnitaryIntegralPoints_iff₂.2 (mH_mem_KH₂ hk')) hk, ?_⟩
  simp only [mG, map_mul, mul_assoc]
  rw [← mul_assoc (anisotropicDiagonalElement ε), ← emb_mul_oddUnitaryCorner_comm, mul_assoc]
theorem mod_equiv {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] (e : G ≃ₜ* G) (g : G) :
    modularCharacter (e g) = modularCharacter g := by
  have := e.isHaarMeasure_map haar
  have m : Measurable e := e.continuous.measurable
  have h1 := map_right_mul_eq_modularCharacterFun_smul (haar.map e) (e g)
  rw [map_map (measurable_mul_const _) m, show ((· * e g) ∘ e) = e ∘ (· * g) from funext fun x => (map_mul e x g).symm,
    ← map_map m (measurable_mul_const _), map_right_mul_eq_modularCharacterFun_smul, Measure.map_smul] at h1
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : G)
  have := congrArg (· K) h1
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at this
  exact (ENNReal.coe_injective ((ENNReal.mul_left_inj (measure_pos_of_mem_nhds _ hK1).ne' hK.measure_lt_top.ne).1
    this)).symm
  all_goals exact (by first | assumption | fun_prop | measurability | exact Measurable.aemeasurable (by first | assumption | fun_prop | measurability | solve_by_elim) | exact Continuous.aestronglyMeasurable (by first | assumption | fun_prop) | (apply MeasureTheory.MemLp.aestronglyMeasurable; assumption) | (apply Measurable.aemeasurable; first | (apply MeasurableEmbedding.measurable; assumption) | (apply MeasureTheory.MeasurePreserving.measurable; assumption) | (apply Continuous.measurable; first | assumption | fun_prop)) | (apply MeasureTheory.Integrable.aestronglyMeasurable; assumption) | apply MeasureTheory.Lp.aestronglyMeasurable | solve_by_elim)
section
variable {S : Matrix ι ι (SemilocalCompletion v)} (hS : S * S = 1)
include hS
theorem mod_symm (hS' : Sᴴ = S) (h2 : S.map (starRingEnd _) = S) {t : UG S} (ht : (mat t)ᵀ = mat t) :
    modularCharacter t = 1 := by
  let σ := unitaryGroupMap (starRingEnd (SemilocalCompletion v)) (fun _ => rfl) h2
  have i : ∀ g, σ (σ g) = g := fun g => unitaryGroup_ext_mat (Matrix.ext fun i j => star_star _)
  have c : Continuous σ := continuous_unitaryGroupMap _ _ continuous_star
  let s : UG S := mkU hS S (by rw [hS, hS', Matrix.one_mul])
  have e : t⁻¹ = s * σ t * s := unitaryGroup_ext_mat (by rw [mat_inv hS]; nth_rw 1 [← ht]; rfl)
  have e1 : modularCharacter (σ t) = modularCharacter t := mod_equiv ⟨⟨⟨σ, σ, i, i⟩, map_mul σ⟩, c, c⟩ t
  refine (pow_eq_one_iff_of_nonneg zero_le two_ne_zero).1 ?_
  have e2 : modularCharacter (t * t⁻¹) = 1 := by simp
  rwa [e, map_mul, map_mul, map_mul, e1, mul_right_comm, ← map_mul _ s, show s * s = 1 from unitaryGroup_ext_mat hS, map_one,
    one_mul, ← sq] at e2
theorem rad_conj (h1 : IsIntegralMatrix₁₂ S) {wt : ι → ℤ} (hw : ∀ a b, S a b ≠ 0 → wt a + wt b = 0) {x : UG S}
    (hx : x ∈ unitaryUnipotentRadical S wt) : ∃ t, t * x * t⁻¹ ∈ (SemilocalIntegralGL ι v).subgroupOf (UG S) := by
  let p0 : (SemilocalCompletion v)ˣ := tU (n := 1) (fun _ _ => 1) 0
  have h0 : ‖p0.val‖ < 1 := semilocalCompletion_norm_lt_iff.2 fun w => by
    rw [semilocalEval_cocharacterUnit, norm_unif_zpow]; exact zpow_lt_one_of_neg₀ (one_lt_residueCard₇ _) (by norm_num)
  obtain ⟨p, hp, hp1⟩ : ∃ p : (SemilocalCompletion v)ˣ, star p = p ∧ ‖p.val‖ < 1 := ⟨p0 * star p0, by rw [star_mul', star_star, mul_comm],
    (norm_mul_le _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h0 ((norm_star _).trans_le h0.le))⟩
  have hz : ∀ k : ℤ, star (p ^ k).val = (p ^ k).val := fun k => by rw [← Units.coe_star, star_zpow, hp]
  let t : ℤ → UG S := fun m => mkU hS (diagonal fun a => (p ^ (m * wt a)).val) (by
    ext a b
    rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul, Pi.star_apply, hz]
    by_cases e : S a b = 0
    · simp [e]
    · rw [mul_right_comm, ← Units.val_mul, ← _root_.zpow_add, ← mul_add, hw a b e]; simp)
  obtain ⟨C, hC⟩ := Finite.exists_le fun q : ι × ι => ‖mat x q.1 q.2‖
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (zero_lt_one.trans_le (le_max_left 1 C))) hp1
  have e : (t m)⁻¹ = t (-m) := inv_eq_of_mul_eq_one_right (unitaryGroup_ext_mat (by
    simp only [mat_mul, t, mat_mkUnitary, diagonal_mul_diagonal, ← Units.val_mul, ← _root_.zpow_add]; simp))
  refine ⟨t m, (mem_semilocalIntegralGL_subgroupOf_unitary_iff hS h1).2 fun a b => ?_⟩
  rw [e]
  simp only [mat_mul, t, mat_mkUnitary, mul_diagonal, diagonal_mul]
  rw [mul_right_comm, ← Units.val_mul, ← _root_.zpow_add, neg_mul, ← sub_eq_add_neg, ← mul_sub]
  by_cases h : wt a ≤ wt b
  · rw [mem_unitaryRadical_iff.1 hx a b h, one_apply]
    split_ifs with e <;> simp [*]
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, wt a - wt b = d + 1 := ⟨(wt a - wt b - 1).toNat, by omega⟩
    rw [hd, show (m : ℤ) * (d + 1) = (m * d + m : ℕ) by push_cast; ring, zpow_natCast, Units.val_pow_eq_pow_val]
    refine (norm_mul_le _ _).trans ((mul_le_mul ((norm_pow_le _ _).trans ((pow_le_pow_of_le_one (norm_nonneg _)
      hp1.le (Nat.le_add_left _ _)).trans hm.le)) ((hC (a, b)).trans (le_max_right 1 C)) (norm_nonneg _)
      (by positivity)).trans (inv_mul_le_one_of_le₀ le_rfl (by positivity)))
theorem mod_rad (h1 : IsIntegralMatrix₁₂ S) {wt : ι → ℤ} (hw : ∀ a b, S a b ≠ 0 → wt a + wt b = 0) {x : UG S}
    (hx : x ∈ unitaryUnipotentRadical S wt) : modularCharacter x = 1 := by
  obtain ⟨t, ht⟩ := rad_conj hS h1 hw hx
  have := mod_compactOpen (isClosedEmbedding_unitaryGroup_val.isCompact_preimage isCompact_semilocalIntegralGL) (isOpen_semilocalIntegralGL.preimage continuous_subtype_val) ht
  rwa [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul] at this
theorem unimod_rad (h1 : IsIntegralMatrix₁₂ S) {wt : ι → ℤ} (hw : ∀ a b, S a b ≠ 0 → wt a + wt b = 0) (ν : Measure (unitaryUnipotentRadical S wt))
    [ν.IsHaarMeasure] : ν.IsMulRightInvariant :=
  right_of_conj (isClosedEmbedding_unitaryGroup_val.isCompact_preimage isCompact_semilocalIntegralGL) (isOpen_semilocalIntegralGL.preimage continuous_subtype_val)
    (isClosed_unitaryUnipotentRadical wt) (fun u hu => rad_conj hS h1 hw hu) ν
end
theorem hwH {wt : EvenUnitaryIndex n → ℤ} (h : ∀ i, wt (.inl i) + wt (.inr i) = 0) (a b) (e : EvenFormMatrix n (SemilocalCompletion v) a b ≠ 0) :
    wt a + wt b = 0 := by
  rcases a with a | a <;> rcases b with b | b <;> simp [EvenFormMatrix, one_apply] at e <;> obtain rfl := e <;>
    have := h a <;> omega
theorem hwG {wt : EvenUnitaryIndex n → ℤ} (h : ∀ i, wt (.inl i) + wt (.inr i) = 0) (a b) (e : OddFormMatrix n (SemilocalCompletion v) a b ≠ 0) :
    wG wt a + wG wt b = 0 := by
  rcases a with a | a <;> rcases b with b | b
  exacts [hwH h a b e, absurd rfl e, absurd rfl e, rfl]
theorem hwB (i : Fin n) : wtB n (.inl i) + wtB n (.inr i) = 0 := by simp [wtB]
theorem hwQ (j) (i : Fin n) : maximalParabolicWeight n j (.inl i) + maximalParabolicWeight n j (.inr i) = 0 := by simp only [maximalParabolicWeight, Sum.elim_inl, Sum.elim_inr]; split_ifs <;> rfl
instance isMulRightInvariant_evenBorelRadical (ν : Measure (EvenUnitaryBorelRadical n (SemilocalCompletion v))) [ν.IsHaarMeasure] : ν.IsMulRightInvariant :=
  unimod_rad evenFormMatrix_mul_self norm_evenHermitianMatrix_apply_le_one (hwH hwB) ν
instance unimod_QH (j) (ν : Measure (unitaryUnipotentRadical (EvenFormMatrix n (SemilocalCompletion v)) (maximalParabolicWeight n j))) [ν.IsHaarMeasure] : ν.IsMulRightInvariant :=
  unimod_rad evenFormMatrix_mul_self norm_evenHermitianMatrix_apply_le_one (hwH (hwQ j)) ν
theorem siegelUnipotentRadical_isMulRightInvariant (ν : Measure (SiegelUnipotentRadical n (SemilocalCompletion v))) [ν.IsHaarMeasure] : ν.IsMulRightInvariant := inferInstance
instance isMulRightInvariant_oddBorelRadical (ν : Measure (OddUnitaryBorelRadical n (SemilocalCompletion v))) [ν.IsHaarMeasure] : ν.IsMulRightInvariant :=
  unimod_rad oddFormMatrix_mul_self norm_oddFormMatrix_apply_le_one (hwG hwB) ν
instance isMulRightInvariant_parabolicRadical (j) (ν : Measure (UQ n j (SemilocalCompletion v))) [ν.IsHaarMeasure] : ν.IsMulRightInvariant :=
  unimod_rad oddFormMatrix_mul_self norm_oddFormMatrix_apply_le_one (hwG (hwQ j)) ν
theorem mat_siegelLevi_torus_eq_diagonal (μ : LocalCocharacter n v) : mat (mH (tA μ)) =
    diagonal (Sum.elim (fun i => (tU μ i).val) fun i => star ((tU μ i)⁻¹).val) := by
  rw [mat_siegelLevi₂, cocharacterTorusElement_eq_diagonal, ← diagonalGL_inv₃, diagonalGL_val, diagonalGL_val, diagonal_conjTranspose, fromBlocks_diagonal]; rfl
theorem mat_oddLevi_mul_corner_eq_diagonal (μ : LocalCocharacter n v) (ε) : mat (mG (tA μ) * anisotropicDiagonalElement ε) =
    diagonal (Sum.elim (Sum.elim (fun i => (tU μ i).val) fun i => star ((tU μ i)⁻¹).val) fun _ => ε.1) := by
  rw [← fromBlocks_diagonal, ← mat_siegelLevi_torus_eq_diagonal]; simp [mat_oddUnitaryCorner, q_mat_emb, fromBlocks_multiply]
theorem unimod_H (h : IsUnramifiedAdditiveDatum ψ) (μ : Measure (LocalEvenUnitary n v)) [μ.IsHaarMeasure] : μ.IsMulRightInvariant :=
  right_of_mod μ fun g => by
    obtain ⟨x, hx, μ, k, hk, rfl⟩ := iwasawa_decomposition_H h g
    rw [map_mul, map_mul, mod_rad evenFormMatrix_mul_self norm_evenHermitianMatrix_apply_le_one (hwH hwB) hx, mod_compactOpen isCompact_evenIntegralSubgroup isOpen_evenIntegralSubgroup hk,
      mod_symm evenFormMatrix_mul_self evenFormMatrix_conjTranspose (evenFormMatrix_map _) (by rw [mat_siegelLevi_torus_eq_diagonal, diagonal_transpose]), one_mul, one_mul]
theorem unimod_G (h : IsUnramifiedAdditiveDatum ψ) (μ : Measure (LocalOddUnitary n v)) [μ.IsHaarMeasure] : μ.IsMulRightInvariant :=
  right_of_mod μ fun g => by
    obtain ⟨x, hx, μ, ε, k, hk, rfl⟩ := iwasawa_oddUnitary_borel h g
    rw [mul_assoc x, map_mul, map_mul, mod_rad oddFormMatrix_mul_self norm_oddFormMatrix_apply_le_one (hwG hwB) hx, mod_compactOpen isCompact_oddIntegralSubgroup isOpen_oddIntegralSubgroup hk,
      mod_symm oddFormMatrix_mul_self oddFormMatrix_conjTranspose (oddFormMatrix_map _) (by rw [mat_oddLevi_mul_corner_eq_diagonal, diagonal_transpose]), one_mul, one_mul]
end UnitaryLift
end
end
