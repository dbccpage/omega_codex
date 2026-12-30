import Gln.Functoriality.Statements.Statements.CompletedLFunctions.AdjointLiftStatements
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.RepresentationClass
import Gln.Functoriality.Statements.AutomorphicForms.AdjointLift.LocalLifts
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.TransfersAdmissibleFields
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.FormalSumsMain
import Gln.Functoriality.Statements.Assembly.AutomorphicRepresentations.CuspidalityCriteria
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.Contragredient
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.TotallyComplexBase
import Gln.Functoriality.Statements.NumberFields.AdmissibleFields.ComplexQuadraticExtensions
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.WeakBaseChange
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.TensorDualMatrices
import Gln.Functoriality.Statements.AutomorphicForms.AdjointLift.SymmetricSquareParameter
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.AdjointLift
import Gln.Functoriality.Statements.AutomorphicForms.AdjointLift.SymmetricSquareGL3
import Gln.Functoriality.Statements.AutomorphicForms.AdjointLift.Equidistribution
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.AdjointFactorisation
import Gln.Functoriality.Statements.Assembly.CompletedLFunctions.Main
import Gln.Functoriality.Statements.Assembly.AutomorphicRepresentations.Functoriality
import Gln.Functoriality.Statements.LFunctions.ArtinLFunctions.DedekindQuotient
import Gln.Functoriality.Statements.LFunctions.ArtinLFunctions.BrauerPoleOrder
import Gln.Functoriality.Statements.LFunctions.ArtinLFunctions.DirichletCharacter
section
open Module
open scoped Quaternion Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.TraceZeroAdjointAction
open ArchimedeanWeilGroup (Diag Cls)
open CompletedLFunctionResults (IsAdjointRepresentation)
open ArchimedeanLanglandsParameter (complexQuasiCharacter)
open ArchimedeanWeilGroup.WeilRepClassProperties (complexChar_add_add ne0)

theorem diag_span {Γ : Subgroup ℍˣ} {l : ℕ} (R : Representation ℂ Γ (Fin l → ℂ)) {κ : Type} [Fintype κ]
    (v : κ → Fin l → ℂ) (m : κ → ℤ) (w : κ → ℂ) (hs : Submodule.span ℂ (Set.range v) = ⊤)
    (hv : ∀ (x : Γ) (z : ℂ) a, x.1.val = z → R x (v a) = complexQuasiCharacter (m a) (w a) z • v a) : Diag R := by
  obtain ⟨B, hB, e, li⟩ := exists_linearIndependent ℂ (Set.range v)
  have hB' : ⊤ ≤ Submodule.span ℂ (Set.range (Subtype.val : B → Fin l → ℂ)) := by
    rw [Subtype.range_coe, e, hs]
  have hf : Finite B := ((Set.finite_range v).subset hB).to_subtype
  choose f hf' using fun y : B => hB y.2
  refine ⟨B, Fintype.ofFinite _, Basis.mk li hB', fun y => m (f y), fun y => w (f y), ?_⟩
  intro x z y hx
  rw [Basis.mk_apply, ← hf' y]
  exact hv x z _ hx

section ad
variable {n l : ℕ}
abbrev EndFinComplex (n : ℕ) : Type := Module.End ℂ (Fin n → ℂ)
def cj (A B : EndFinComplex n) : EndFinComplex n →ₗ[ℂ] EndFinComplex n := LinearMap.mulLeft ℂ A ∘ₗ LinearMap.mulRight ℂ B
theorem mulLeftRight_end_apply (A B X : EndFinComplex n) : cj A B X = A * X * B := by
  simp [cj, mul_assoc]
def cm (A B : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.mulLeft ℂ A ∘ₗ LinearMap.mulRight ℂ B
theorem tr_cm (A B : Matrix (Fin n) (Fin n) ℂ) :
    LinearMap.trace ℂ _ (cm A B) = A.trace * B.trace := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Matrix.stdBasis ℂ (Fin n) (Fin n))]
  have rp : ∀ (X : Matrix (Fin n) (Fin n) ℂ) p, (Matrix.stdBasis ℂ (Fin n) (Fin n)).repr X p = X p.1 p.2 := fun X p => by
    rcases p with ⟨i, j⟩
    first
      | (rw [Matrix.stdBasis, Module.Basis.map_repr, LinearEquiv.trans_apply, Module.Basis.repr_reindex_apply,
          Pi.basis_repr, Pi.basisFun_repr]; rfl)
      | (simp [Matrix.stdBasis]; rfl)
  have e : ∀ p : Fin n × Fin n, LinearMap.toMatrix (Matrix.stdBasis ℂ (Fin n) (Fin n)) (Matrix.stdBasis ℂ (Fin n) (Fin n)) (cm A B) p p
      = A p.1 p.1 * B p.2 p.2 := fun p => by
    rcases p with ⟨i, j⟩
    rw [LinearMap.toMatrix_apply, rp]
    simp [cm, Matrix.stdBasis_eq_single, Matrix.mul_apply, Matrix.single_apply, ite_and]
  simp only [Matrix.trace, Matrix.diag, e, Fintype.sum_prod_type, Finset.sum_mul_sum]
theorem trace_mulLeftRight_end (A B : EndFinComplex n) :
    LinearMap.trace ℂ _ (cj A B) = LinearMap.trace ℂ _ A * LinearMap.trace ℂ _ B := by
  let e : EndFinComplex n ≃ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrixAlgEquiv'
  have tm : ∀ X : EndFinComplex n, (e X).trace = LinearMap.trace ℂ _ X := fun X => by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin n))]
    simp [e, LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrixAlgEquiv']
  have h : e.toLinearEquiv.conj (cj A B) = cm (e A) (e B) := by
    ext1 X
    simp [LinearEquiv.conj_apply, mulLeftRight_end_apply, cm, mul_assoc]
  rw [← LinearMap.trace_conj' (cj A B) e.toLinearEquiv, h, tr_cm, tm, tm]
def pr (n : ℕ) : EndFinComplex n →ₗ[ℂ] EndFinComplex n := LinearMap.id - (n : ℂ)⁻¹ • (LinearMap.trace ℂ (Fin n → ℂ)).smulRight (1 : EndFinComplex n)
theorem traceZeroProj_apply₂ (X : EndFinComplex n) : pr n X = X - ((n : ℂ)⁻¹ * LinearMap.trace ℂ _ X) • (1 : EndFinComplex n) := by
  simp [pr, mul_smul]
theorem tr_one : LinearMap.trace ℂ (Fin n → ℂ) (1 : EndFinComplex n) = n := by
  simp
theorem trace_traceZeroProj (hn : 0 < n) (X : EndFinComplex n) : LinearMap.trace ℂ _ (pr n X) = 0 := by
  have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [traceZeroProj_apply₂, map_sub, map_smul, tr_one, smul_eq_mul]
  field_simp
  ring
theorem traceZeroProj_eq_self {X : EndFinComplex n} (h : LinearMap.trace ℂ _ X = 0) : pr n X = X := by
  simp [traceZeroProj_apply₂, h]
theorem tr_conj {A B : EndFinComplex n} (h : B * A = 1) (X : EndFinComplex n) : LinearMap.trace ℂ _ (A * X * B) = LinearMap.trace ℂ _ X := by
  rw [LinearMap.trace_mul_comm, ← mul_assoc, h, one_mul]
theorem traceZeroProj_conj {A B : EndFinComplex n} (h : A * B = 1) (h' : B * A = 1) (X : EndFinComplex n) : pr n (cj A B X) = cj A B (pr n X) := by
  simp only [traceZeroProj_apply₂, mulLeftRight_end_apply, tr_conj h', mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, h]
theorem sec_ex (hn : 0 < n) (j : (Fin l → ℂ) →ₗ[ℂ] EndFinComplex n) (hj : Function.Injective j)
    (hr : ∀ X, X ∈ LinearMap.range j ↔ LinearMap.trace ℂ _ X = 0) :
    ∃ s : EndFinComplex n →ₗ[ℂ] (Fin l → ℂ), (∀ X, j (s X) = pr n X) ∧ ∀ v, s (j v) = v := by
  let P : EndFinComplex n →ₗ[ℂ] LinearMap.range j := (pr n).codRestrict _ fun X => (hr _).2 (trace_traceZeroProj hn X)
  have h1 : ∀ X, j ((LinearEquiv.ofInjective j hj).symm (P X)) = pr n X := fun X => by
    have := (LinearEquiv.ofInjective j hj).apply_symm_apply (P X)
    exact congrArg Subtype.val this
  refine ⟨(LinearEquiv.ofInjective j hj).symm.toLinearMap ∘ₗ P, h1, fun v => hj ?_⟩
  have := h1 (j v)
  rw [traceZeroProj_eq_self ((hr _).1 ⟨v, rfl⟩)] at this
  exact this
theorem trace_conj_comp_traceZeroProj (A B : EndFinComplex n) (hn : 0 < n) (h : A * B = 1) (h' : B * A = 1) :
    LinearMap.trace ℂ _ (cj A B ∘ₗ pr n) = LinearMap.trace ℂ _ A * LinearMap.trace ℂ _ B - 1 := by
  have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : cj A B ∘ₗ pr n = cj A B - (n : ℂ)⁻¹ • (LinearMap.trace ℂ (Fin n → ℂ)).smulRight (1 : EndFinComplex n) := by
    ext1 X
    simp [traceZeroProj_apply₂, mulLeftRight_end_apply, mul_sub, sub_mul, h, mul_smul]
  have T : ∀ f g : EndFinComplex n →ₗ[ℂ] EndFinComplex n, LinearMap.trace ℂ (EndFinComplex n) (f - g) = LinearMap.trace ℂ (EndFinComplex n) f - LinearMap.trace ℂ (EndFinComplex n) g :=
    fun f g => map_sub (LinearMap.trace ℂ (EndFinComplex n)) f g
  rw [e, T, map_smul, trace_mulLeftRight_end, LinearMap.trace_smulRight, tr_one, smul_eq_mul, inv_mul_cancel₀ this]

section
variable {Γ : Subgroup ℍˣ} (a : Representation ℂ Γ (Fin n → ℂ))
theorem ab (g : Γ) : a g * a g⁻¹ = 1 := by rw [← map_mul]; simp
theorem ba (g : Γ) : a g⁻¹ * a g = 1 := by rw [← map_mul]; simp
def trL (n : ℕ) : EndFinComplex n →ₗ[ℂ] ℂ := LinearMap.trace ℂ (Fin n → ℂ)
theorem ad_ex (hn : 0 < n) : ∃ R : Representation ℂ Γ (Fin (n * n - 1) → ℂ), IsAdjointRepresentation a R := by
  let g : (Fin n × Fin n → ℂ) ≃ₗ[ℂ] EndFinComplex n := (Pi.basisFun ℂ (Fin n)).end.equivFun.symm
  let T : (Fin n × Fin n → ℂ) →ₗ[ℂ] ℂ := trL n ∘ₗ g.toLinearMap
  have hf : finrank ℂ (LinearMap.ker T) = n * n - 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker T
    have h2 : LinearMap.range T = ⊤ := by
      refine LinearMap.range_eq_top.2 fun y => ⟨g.symm ((y * (n : ℂ)⁻¹) • (1 : EndFinComplex n)), ?_⟩
      have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      change LinearMap.trace ℂ (Fin n → ℂ) (g (g.symm _)) = y
      rw [g.apply_symm_apply, map_smul, smul_eq_mul, tr_one]
      field_simp
    rw [h2, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card] at h1
    simp only [Fintype.card_prod, Fintype.card_fin] at h1
    omega
  have hf' : finrank ℂ (Fin (n * n - 1) → ℂ) = finrank ℂ (LinearMap.ker T) := by
    rw [hf, Module.finrank_fin_fun]
  let e := LinearEquiv.ofFinrankEq (Fin (n * n - 1) → ℂ) (LinearMap.ker T) hf'
  let j : (Fin (n * n - 1) → ℂ) →ₗ[ℂ] EndFinComplex n := g.toLinearMap ∘ₗ (LinearMap.ker T).subtype ∘ₗ e.toLinearMap
  have hj : Function.Injective j := g.injective.comp (Subtype.val_injective.comp e.injective)
  have hr : ∀ X, X ∈ LinearMap.range j ↔ LinearMap.trace ℂ _ X = 0 := fun X => by
    constructor
    · rintro ⟨v, rfl⟩
      exact (e v).2
    · intro h
      have h' : g.symm X ∈ LinearMap.ker T := by
        change LinearMap.trace ℂ (Fin n → ℂ) (g (g.symm X)) = 0
        rw [g.apply_symm_apply, h]
      exact ⟨e.symm ⟨_, h'⟩, by simp [j]⟩
  obtain ⟨s, h1, h2⟩ := sec_ex hn j hj hr
  have h3 : ∀ v, pr n (j v) = j v := fun v => traceZeroProj_eq_self ((hr _).1 ⟨v, rfl⟩)
  refine ⟨{ toFun := fun g => s ∘ₗ cj (a g) (a g⁻¹) ∘ₗ j, map_one' := ?_, map_mul' := ?_ }, j, hj, hr, ?_⟩
  · refine LinearMap.ext fun v => ?_
    simp [mulLeftRight_end_apply, h2]
  · intro g g'
    refine LinearMap.ext fun v => ?_
    have e1 : cj (a g) (a g⁻¹) (j (s (cj (a g') (a g'⁻¹) (j v)))) = cj (a (g * g')) (a (g * g')⁻¹) (j v) := by
      rw [h1, traceZeroProj_conj (ab a g') (ba a g'), h3]
      simp [mulLeftRight_end_apply, mul_assoc]
    simp only [LinearMap.comp_apply, Module.End.mul_apply, e1]
  · intro g v
    have e1 : pr n (cj (a g) (a g⁻¹) (j v)) = cj (a g) (a g⁻¹) (j v) := by
      rw [traceZeroProj_conj (ab a g) (ba a g), h3]
    change j (s (cj (a g) (a g⁻¹) (j v))) * a g = _
    rw [h1, e1, mulLeftRight_end_apply, mul_assoc, ba, mul_one]
theorem ad_cls (hn : 0 < n) {R : Representation ℂ Γ (Fin l → ℂ)} {c : ℍˣ → ℂ} (hA : IsAdjointRepresentation a R) (h : Cls a c) :
    Cls R fun x => c x * c x⁻¹ - 1 := by
  obtain ⟨j, hj, hr, he⟩ := hA
  obtain ⟨⟨ι, _, b, m, w, hb⟩, hc⟩ := h
  obtain ⟨s, h1, h2⟩ := sec_ex hn j hj hr
  have hR : ∀ g v, j (R g v) = cj (a g) (a g⁻¹) (j v) := fun g v => by
    rw [mulLeftRight_end_apply, ← he, mul_assoc, ab, mul_one]
  have hs : Function.Surjective s := fun v => ⟨j v, h2 v⟩
  refine ⟨diag_span R (fun p : ι × ι => s (b.end p)) (fun p => m p.1 - m p.2) (fun p => w p.1 - w p.2) ?_ ?_, ?_⟩
  · have : Set.range (fun p : ι × ι => s (b.end p)) = s '' Set.range b.end := by
      rw [← Set.range_comp]; rfl
    rw [this, ← Submodule.map_span, b.end.span_eq, Submodule.map_top, LinearMap.range_eq_top.2 hs]
  · rintro x z ⟨p, q⟩ hx
    have hz := ne0 hx
    set χ := complexQuasiCharacter (m p - m q) (w p - w q) z with hχ
    have e1 : a x * b.end (p, q) = χ • (b.end (p, q) * a x) := by
      refine b.ext fun r => ?_
      simp only [Module.End.mul_apply, LinearMap.smul_apply, hb x z _ hx, map_smul, Basis.end_apply_apply]
      by_cases c : q = r
      · subst c
        simp only [if_true, hb x z _ hx, smul_smul]
        congr 1
        rw [hχ, ← complexChar_add_add _ _ _ _ hz]
        simp
      · simp [c]
    have e2 : cj (a x) (a x⁻¹) (b.end (p, q)) = χ • b.end (p, q) := by
      rw [mulLeftRight_end_apply, e1, smul_mul_assoc, mul_assoc, ab, mul_one]
    refine hj ?_
    rw [hR, h1, ← traceZeroProj_conj (ab a x) (ba a x), e2, map_smul, map_smul, h1]
  · intro x
    have e1 : R x = s ∘ₗ (cj (a x) (a x⁻¹) ∘ₗ j) := LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hR, h2]
    have e2 : j ∘ₗ s = pr n := LinearMap.ext h1
    rw [e1, LinearMap.trace_comp_comm', LinearMap.comp_assoc, e2, trace_conj_comp_traceZeroProj _ _ hn (ab a x) (ba a x), hc, hc]
    rfl
end
end ad
end CompletedLFunctionTheory.TraceZeroAdjointAction
end
end
section
open Module Matrix
open scoped Quaternion Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.TraceZeroAdjointAction
open ArchimedeanLanglandsParameter (IsSym)
abbrev V3 : Type := Fin 3 → ℂ
abbrev U6 : Type := Fin 6 → ℂ
abbrev M3 : Type := Matrix (Fin 3) (Fin 3) ℂ
def p1 : Fin 6 → Fin 3 := ![0, 0, 0, 1, 1, 2]
def p2 : Fin 6 → Fin 3 := ![0, 1, 2, 1, 2, 2]
def idx : Fin 3 → Fin 3 → Fin 6 := ![![0, 1, 2], ![1, 3, 4], ![2, 4, 5]]
theorem idx_p : ∀ k, idx (p1 k) (p2 k) = k := by decide
theorem idx_c : ∀ i j, idx i j = idx j i := by decide
theorem p_idx : ∀ i j, (p1 (idx i j) = i ∧ p2 (idx i j) = j) ∨ (p1 (idx i j) = j ∧ p2 (idx i j) = i) := by decide
def qL : M3 →ₗ[ℂ] U6 where
  toFun X k := X (p1 k) (p2 k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def uL : U6 →ₗ[ℂ] M3 where
  toFun y := Matrix.of fun i j => y (idx i j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem q_u (y : U6) : qL (uL y) = y := by
  ext k
  change y (idx (p1 k) (p2 k)) = y k
  rw [idx_p]
theorem u_q {X : M3} (h : Xᵀ = X) : uL (qL X) = X := by
  ext i j
  change X (p1 (idx i j)) (p2 (idx i j)) = X i j
  rcases p_idx i j with ⟨e, e'⟩ | ⟨e, e'⟩
  · rw [e, e']
  · rw [e, e']
    exact congrFun (congrFun h i) j
theorem u_symm (y : U6) : (uL y)ᵀ = uL y := by
  ext i j
  change y (idx j i) = y (idx i j)
  rw [idx_c]
def rs (A : M3) : U6 →ₗ[ℂ] U6 := qL ∘ₗ cm A Aᵀ ∘ₗ uL
theorem symSquareRep_apply (A : M3) (y : U6) : rs A y = qL (A * (uL y * Aᵀ)) := by
  simp [rs, cm]
theorem symSquareRep_one : rs 1 = LinearMap.id := by
  refine LinearMap.ext fun y => ?_
  simp [symSquareRep_apply, q_u]
theorem symSquareRep_mul (A B : M3) : rs (A * B) = rs A * rs B := by
  refine LinearMap.ext fun y => ?_
  have h : (B * (uL y * Bᵀ))ᵀ = B * (uL y * Bᵀ) := by
    simp [Matrix.transpose_mul, u_symm, Matrix.mul_assoc]
  rw [Module.End.mul_apply, symSquareRep_apply, symSquareRep_apply, symSquareRep_apply, u_q h]
  simp [Matrix.transpose_mul, Matrix.mul_assoc]
def sM : MultilinearMap ℂ (fun _ : Fin 2 => V3) U6 where
  toFun v k := v 0 (p1 k) * v 1 (p2 k) + v 1 (p1 k) * v 0 (p2 k)
  map_update_add' := by
    intro _ m i x y
    ext k
    fin_cases i <;> simp <;> ring
  map_update_smul' := by
    intro _ m i c x
    ext k
    fin_cases i <;> simp <;> ring
theorem sM_eq_qL_vecMulVec_add (v : Fin 2 → V3) : sM v = qL (vecMulVec (v 0) (v 1) + vecMulVec (v 1) (v 0)) := by
  ext k
  change v 0 (p1 k) * v 1 (p2 k) + v 1 (p1 k) * v 0 (p2 k) = (vecMulVec (v 0) (v 1) + vecMulVec (v 1) (v 0)) (p1 k) (p2 k)
  simp [vecMulVec_apply]
theorem sM_comp_perm : ∀ (σ : Equiv.Perm (Fin 2)) (v : Fin 2 → V3), sM (v ∘ σ) = sM v := by
  have h : ∀ σ : Equiv.Perm (Fin 2), (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by decide
  intro σ v
  rcases h σ with ⟨e, e'⟩ | ⟨e, e'⟩
  · simp [sM_eq_qL_vecMulVec_add, e, e']
  · simp [sM_eq_qL_vecMulVec_add, e, e', add_comm]
theorem smul_sM_single_eq_single (k : Fin 6) : (if p1 k = p2 k then (2 : ℂ)⁻¹ else 1) • sM ![Pi.single (p1 k) 1, Pi.single (p2 k) 1] = Pi.single k 1 := by
  ext m
  fin_cases k <;> fin_cases m <;> simp [sM, p1, p2, Pi.single_apply] <;> norm_num
theorem span_range_sM_eq_top : Submodule.span ℂ (Set.range sM) = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  rw [pi_eq_sum_univ y]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
  have : (fun j => if k = j then (1 : ℂ) else 0) = Pi.single k 1 := by
    ext j; simp [Pi.single_apply, eq_comm]
  rw [this, ← smul_sM_single_eq_single]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
theorem rs_sM_eq_sM_mulVec (A : M3) (v : Fin 2 → V3) : rs A (sM v) = sM fun i => A *ᵥ v i := by
  have h : (vecMulVec (v 0) (v 1) + vecMulVec (v 1) (v 0))ᵀ = vecMulVec (v 0) (v 1) + vecMulVec (v 1) (v 0) := by
    simp [Matrix.transpose_add, Matrix.transpose_vecMulVec, add_comm]
  rw [symSquareRep_apply, sM_eq_qL_vecMulVec_add, u_q h, sM_eq_qL_vecMulVec_add]
  simp [Matrix.add_mul, Matrix.mul_add, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]
theorem sq_ex {Γ : Subgroup ℍˣ} (a : Representation ℂ Γ V3) :
    ∃ R : Representation ℂ Γ U6, IsSym 2 a R := by
  let m : Γ →* M3 := (LinearMap.toMatrixAlgEquiv' : EndFinComplex 3 ≃ₐ[ℂ] M3).toRingEquiv.toMonoidHom.comp a
  have hm : ∀ g v, m g *ᵥ v = a g v := fun g v => LinearMap.toMatrix'_mulVec (a g) v
  refine ⟨{ toFun := fun g => rs (m g), map_one' := by rw [map_one, symSquareRep_one]; rfl, map_mul' := fun g g' => by rw [map_mul, symSquareRep_mul] },
    sM, sM_comp_perm, fun x v => ?_, span_range_sM_eq_top, by simp; rfl⟩
  change rs (m x) (sM v) = _
  rw [rs_sM_eq_sM_mulVec]
  simp only [hm]
end CompletedLFunctionTheory.TraceZeroAdjointAction
end
end
section
open Module Matrix
open scoped Quaternion Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.TraceZeroAdjointAction
open ArchimedeanWeilGroup (Diag Cls)
open ArchimedeanLanglandsParameter (IsSym complexQuasiCharacter)
open ArchimedeanWeilGroup.WeilRepClassProperties (complexChar_add_add ne0)
theorem exp2 {ι : Type} [Fintype ι] (s : MultilinearMap ℂ (fun _ : Fin 2 => V3) U6) (b : Basis ι ℂ V3) (v w : V3) :
    s ![v, w] = ∑ p, ∑ q, (b.repr v p * b.repr w q) • s ![b p, b q] := by
  have m : (![v, w] : Fin 2 → V3) = fun k => ∑ p, (b.repr (![v, w] k) p) • b p := by
    funext k; rw [b.sum_repr]
  conv_lhs => rw [m]
  rw [MultilinearMap.map_sum, ← (finTwoArrowEquiv ι).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [MultilinearMap.map_smul_univ]
  simp only [Fin.prod_univ_two, finTwoArrowEquiv_symm_apply]
  have e : (fun i => b ((![p, q] : Fin 2 → ι) i)) = ![b p, b q] := by
    funext k
    fin_cases k <;> rfl
  rw [e]
  simp
theorem two_eta (m : Fin 2 → V3) : ![m 0, m 1] = m := by
  funext k; fin_cases k <;> rfl
theorem span_range_basis_pairs_eq_top {ι : Type} [Fintype ι] {s : MultilinearMap ℂ (fun _ : Fin 2 => V3) U6} (b : Basis ι ℂ V3)
    (h : Submodule.span ℂ (Set.range s) = ⊤) : Submodule.span ℂ (Set.range fun p : ι × ι => s ![b p.1, b p.2]) = ⊤ := by
  refine eq_top_iff.2 (h ▸ Submodule.span_le.2 ?_)
  rintro _ ⟨m, rfl⟩
  rw [← two_eta m, exp2 s b]
  exact Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun q _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(p, q), rfl⟩)
theorem tr_form (M : Fin 3 → Fin 3 → ℂ) : ∑ k, ∑ i, ∑ j, (M i (p1 k) * M j (p2 k)) * (if idx i j = k then 1 else 0) =
    ((∑ i, M i i) ^ 2 + ∑ i, ∑ j, M j i * M i j) / 2 := by
  simp [Fin.sum_univ_six, Fin.sum_univ_three, p1, p2, idx]
  ring
theorem tr_b {ι : Type} [Fintype ι] {W : Type} [AddCommGroup W] [Module ℂ W] (B : Basis ι ℂ W) (f : W →ₗ[ℂ] W) :
    LinearMap.trace ℂ W f = ∑ k, B.repr (f (B k)) k := by
  rw [LinearMap.trace_eq_matrix_trace ℂ B]
  simp [Matrix.trace, LinearMap.toMatrix_apply]
theorem tr_sq (f : V3 →ₗ[ℂ] V3) : LinearMap.trace ℂ V3 (f * f) =
    ∑ i, ∑ j, f (Pi.basisFun ℂ (Fin 3) i) j * f (Pi.basisFun ℂ (Fin 3) j) i := by
  rw [tr_b (Pi.basisFun ℂ (Fin 3))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : f (Pi.basisFun ℂ (Fin 3) i) = ∑ j, (f (Pi.basisFun ℂ (Fin 3) i) j) • Pi.basisFun ℂ (Fin 3) j := by
    conv_lhs => rw [← (Pi.basisFun ℂ (Fin 3)).sum_repr (f (Pi.basisFun ℂ (Fin 3) i))]
    simp
  have e : (f * f) (Pi.basisFun ℂ (Fin 3) i) = ∑ j, (f (Pi.basisFun ℂ (Fin 3) i) j) • f (Pi.basisFun ℂ (Fin 3) j) := by
    rw [Module.End.mul_apply]
    conv_lhs => rw [h]
    simp only [map_sum, map_smul]
  rw [e]
  simp [Finset.sum_apply]
theorem sq_cls {Γ : Subgroup ℍˣ} (a : Representation ℂ Γ V3) {R : Representation ℂ Γ U6} {c : ℍˣ → ℂ}
    (hS : IsSym 2 a R) (h : Cls a c) : Cls R fun x => (c x ^ 2 + c (x * x)) / 2 := by
  obtain ⟨s, hs, he, hsp, -⟩ := hS
  obtain ⟨⟨ι, _, b, m, w, hb⟩, hc⟩ := h
  have hR : ∀ x v v', R x (s ![v, v']) = s ![a x v, a x v'] := fun x v v' => by
    rw [he]
    congr 1
    funext k
    fin_cases k <;> rfl
  refine ⟨diag_span R (fun p : ι × ι => s ![b p.1, b p.2]) (fun p => m p.1 + m p.2) (fun p => w p.1 + w p.2) (span_range_basis_pairs_eq_top b hsp) ?_, ?_⟩
  · rintro x z ⟨p, q⟩ hx
    have hz := ne0 hx
    simp only [hR, hb x z _ hx]
    rw [complexChar_add_add _ _ _ _ hz]
    have e : (![complexQuasiCharacter (m p) (w p) z • b p, complexQuasiCharacter (m q) (w q) z • b q] : Fin 2 → V3) =
        fun i => (![complexQuasiCharacter (m p) (w p) z, complexQuasiCharacter (m q) (w q) z] : Fin 2 → ℂ) i • (![b p, b q] : Fin 2 → V3) i := by
      funext k
      fin_cases k <;> rfl
    rw [e, MultilinearMap.map_smul_univ]
    simp [Fin.prod_univ_two]
  · intro x
    let E := Pi.basisFun ℂ (Fin 3)
    have sw : ∀ i j, s ![E i, E j] = s ![E j, E i] := fun i j => by
      rw [← hs (Equiv.swap 0 1) ![E j, E i]]
      congr 1
      funext k
      fin_cases k <;> simp
    let B0 : Fin 6 → U6 := fun k => s ![E (p1 k), E (p2 k)]
    have h0 : ∀ i j, B0 (idx i j) = s ![E i, E j] := fun i j => by
      rcases p_idx i j with ⟨e, e'⟩ | ⟨e, e'⟩
      · simp only [B0, e, e']
      · simp only [B0, e, e', sw j i]
    have hle : ⊤ ≤ Submodule.span ℂ (Set.range B0) := by
      rw [← span_range_basis_pairs_eq_top E hsp]
      refine Submodule.span_mono ?_
      rintro _ ⟨⟨i, j⟩, rfl⟩
      exact ⟨idx i j, h0 i j⟩
    let B := basisOfTopLeSpanOfCardEqFinrank B0 hle (by simp)
    have hB : ∀ k, B k = B0 k := fun k => congrFun (coe_basisOfTopLeSpanOfCardEqFinrank B0 hle _) k
    have h1 : ∀ k, R x (B k) = ∑ i, ∑ j, (a x (E (p1 k)) i * a x (E (p2 k)) j) • B (idx i j) := fun k => by
      rw [hB, hR, exp2 s E]
      simp only [hB, h0]
      rfl
    rw [tr_b B]
    have h2 : ∀ k, B.repr (R x (B k)) k = ∑ i, ∑ j, (a x (E (p1 k)) i * a x (E (p2 k)) j) * (if idx i j = k then 1 else 0) := fun k => by
      rw [h1]
      simp [Finsupp.single_apply]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> rfl
    simp only [h2]
    have e : c (x.1 * x.1) = LinearMap.trace ℂ V3 (a (x * x)) := (hc (x * x)).symm
    rw [tr_form fun i j => a x (E j) i, ← hc x, e, map_mul, tr_sq, tr_b E (a x)]
    simp [E]
end CompletedLFunctionTheory.TraceZeroAdjointAction
end
end
section
set_option linter.unusedVariables false
namespace CompletedLFunctionTheory
theorem adA : AdA := fun _ _ τ n a hn => ⟨TraceZeroAdjointAction.ad_ex a hn, fun l R c hA h => TraceZeroAdjointAction.ad_cls a hn hA h⟩
theorem sqA : SqA := fun _ _ τ a => ⟨TraceZeroAdjointAction.sq_ex a, fun R c hS h => TraceZeroAdjointAction.sq_cls a hS h⟩
end CompletedLFunctionTheory
end
section
open NumberField Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory
theorem adjointLiftOnModelsReduction_holds : AdjointLiftOnModelsReduction := fun hF hA hS hQ k _ K _ _ σ => by
  refine ⟨fun n φ φ₀ ψ₀ o n0 P ho e => ?_, fun φ φ₀ ψ₀ P Q => ?_⟩
  · obtain rfl := LocalAdjointLifts.isOne_eq ho
    refine ⟨?_, fun ψ A => ⟨fun v => LocalAdjointLifts.fin_adj hF σ v n0 _ _ _ _ (P.1 v) (congrFun (congrArg TotallyRealAndCMFunctoriality.Fam.fin e) _) (A.1 v),
      fun τ => LocalAdjointLifts.inf_adj hA τ _ (AutomorphicRepComparison.TransferCuspidality₂.real_comp σ τ) φ₀ ψ₀ n0 _ _ (P.2 τ) e (A.2 τ)⟩⟩
    have h1 : ∀ v, ∃ U, CompletedLFunctionResults.IsAdjointWeilDeligne (φ.fin v) U := fun v => by
      obtain ⟨M, -, -⟩ := WeilDeligneDictionary.gMod LocalCorrespondence.Fin0.modelExistsAtPoint_holds k K σ v
      exact (hF _ M n _ n0).1
    have h2 : ∀ τ, ∃ R, CompletedLFunctionResults.IsAdjointRepresentation (φ.inf τ) R := fun τ => (hA K τ n _ n0).1
    choose U hU using h1
    choose R hR using h2
    exact ⟨⟨U, R⟩, hU, hR⟩
  · refine ⟨?_, fun ψ A => ⟨fun v => LocalAdjointLifts.fin_sq hS σ v _ _ _ _ (P.1 v) (Q.1 _) (A.1 v),
      fun τ => LocalAdjointLifts.inf_sq hQ τ _ (AutomorphicRepComparison.TransferCuspidality₂.real_comp σ τ) φ₀ ψ₀ _ _ (P.2 τ) Q (A.2 τ)⟩⟩
    have h1 : ∀ v, ∃ U, CompletedLFunctionResults.IsSymSquareWeilDeligne (φ.fin v) U := fun v => by
      obtain ⟨M, -, -⟩ := WeilDeligneDictionary.gMod LocalCorrespondence.Fin0.modelExistsAtPoint_holds k K σ v
      exact (hS _ M _).1
    have h2 : ∀ τ, ∃ R, ArchimedeanLanglandsParameter.IsSym 2 (φ.inf τ) R := fun τ => (hQ K τ _).1
    choose U hU using h1
    choose R hR using h2
    exact ⟨⟨U, R⟩, hU, hR⟩
end CompletedLFunctionTheory
end
end
section
open NumberField Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory
namespace LocalAdjointLifts
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentation (Rep Fam)
open AutomorphicRepComparison (famC FamPar AutomorphicHypotheses AdmissibleModelClauses IsSumOfCuspidalParameters)
open CompletedLFunctionResults
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec}
variable {k : Fld} [NumberField k] {K : Type} [Field K] [NumberField K]
theorem exp_of {φ : TotallyRealAndCMFunctoriality.Fam k} (h : ∀ t, IsTemperedAtEmbedding φ t) {b : ℝ} (hb : 0 < b) : HasBoundedInfiniteExponents φ b := fun t p hp => by
  rw [h t p hp]
  simpa using hb
theorem nice_of (dic : DIc) (wk : WKc) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec) (σ : k ≃+* K) {n : ℕ} (n0 : 0 < n) {ψ : Fam K n} {ψ₀ : TotallyRealAndCMFunctoriality.Fam k}
    (hψ : FamPar σ ψ ψ₀) (hP : HasFunctionalEquationWithPoles ψ₀ 0) (hT : ∀ t, IsTemperedAtEmbedding ψ₀ t) : Nice ε ψ 0 :=
  (wk a ε rec hL k K σ n ψ ψ₀ 0 n0 hψ hP (exp_of hT one_pos)).1.2
    ((dic k K σ n ψ ψ₀ hψ).1.2 (exp_of hT (by norm_num)))
theorem lifts (kit : AutomorphicHypotheses) (kd : AdmissibleModelClauses) (xk : TransferCuspidality.CuspidalityInputs) (dic : DIc) (wk : WKc) (tw : TwistedSumProperties) (ld : AdjointLiftOnModels) (ax : AdjointLiftOfTempered) (sx : SymmetricSquareGLThree)
    (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec) (A : AutomorphicRepresentation.Notion)
    (hA : ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (ψ : Fam F n) (u : Set ℝ), AutomorphicRepresentation.Formal rec ψ u → A ψ u) :
    Lifts ε rec A := by
  intro F _ _ hF
  obtain ⟨k, _, ⟨σ⟩⟩ := AutomorphicRepComparison.models.1 F
  have hk : SolubleTowers.Adm k := AutomorphicRepComparison.models.2.2.1 k F σ hF
  have S := AutomorphicRepComparison.formalSumModelLifting_holds kit a ε rec hL k F σ
  have cm := (AutomorphicRepComparison.unitarySumCuspidalIffFamily_and_famLink_and_poleCriterion kit xk.jacquetShalikaCriterion₂).1
  refine ⟨?_, ?_⟩
  · intro n π b φ h c hr
    obtain ⟨π₁, L⟩ := (AutomorphicRepComparison.cuspidalModelLifting_holds kit a ε rec hL k F σ n).1 π h.1
    have U := L.uni.1 h.2.1
    have hφ := (L.rc φ).1 hr
    have n0 := h.1.1
    have T := TransfersAdmissibleFields.isTemperedFamily_cusp_of_tempered kit kd hL σ hk L U hφ c
    obtain ⟨ψ₀, o, ho, e, hS, hT, hP, hSat⟩ := ax k hk n π₁ n0 U T
    have D := (ld k F σ).1 n φ _ ψ₀ o n0 hφ ho e
    refine ⟨D.1, fun ψ hj => ?_⟩
    have hψ := D.2 ψ hj
    refine ⟨hA F _ ψ _ ((S.1 _ _ _ hS).2 ψ hψ), fun h2 => ?_⟩
    have m0 : 0 < n * n - 1 := by
      have : 2 * 2 ≤ n * n := Nat.mul_le_mul h2 h2
      omega
    exact ⟨nice_of dic wk hL σ m0 hψ (hP h2) hT,
      tw a ε rec hL k F σ hk _ ψ ψ₀ _ True m0 hψ hS (hSat F σ b (AutomorphicRepComparison.TransferCuspidality₂.sat_of cm hL σ L h)) fun _ => hT⟩
  · intro π b φ h hr
    obtain ⟨π₁, L⟩ := (AutomorphicRepComparison.cuspidalModelLifting_holds kit a ε rec hL k F σ 3).1 π h.1
    have U := L.uni.1 h.2.1
    have hφ := (L.rc φ).1 hr
    obtain ⟨ψ₀, hS, Q, hT, hSat⟩ := sx k hk π₁ U
    have D := (ld k F σ).2 φ _ ψ₀ hφ Q
    refine ⟨D.1, fun ψ hj => ?_⟩
    have hψ := D.2 ψ hj
    exact ⟨hA F _ ψ _ ((S.1 _ _ _ hS).2 ψ hψ),
      tw a ε rec hL k F σ hk _ ψ ψ₀ _ True (by norm_num) hψ hS (hSat F σ b (AutomorphicRepComparison.TransferCuspidality₂.sat_of cm hL σ L h)) fun _ => hT⟩
end LocalAdjointLifts
theorem h3a : AdjointSymmetricLiftsReduction := fun kit kd xk dic wk tw ld ax sx a ε rec hL =>
  ⟨LocalAdjointLifts.lifts kit kd xk dic wk tw ld ax sx hL (AutomorphicRepresentation.Formal rec) fun _ _ _ _ _ _ h => h,
    fun M hI => LocalAdjointLifts.lifts kit kd xk dic wk tw ld ax sx hL (AutomorphicRepresentation.Automorphic rec M) fun _ _ _ _ ψ u h => AutomorphicRepComparison.PlaceInclusionComparison.formal_auto rec M hI ψ u h⟩
end CompletedLFunctionTheory
end
end
section
namespace CompletedLFunctionTheory
open AutomorphicRepComparison (AdmissibleModelClauses)
variable (k : AutomorphicRepComparison.AutomorphicHypotheses) (d : AdmissibleModelClauses)
include k d
theorem fSa (I : AutomorphicTensorProduct.In) : FSa := fSx (asX I) (bCx qEx (wT k d).1)
theorem symmetricSquareGLThree_holds (I : AutomorphicTensorProduct.In) : SymmetricSquareGLThree := sqX k d fI2 (a1y (fSa k d I) (wT k d).2)
theorem hThree (I : AutomorphicTensorProduct.In) (x : TransferCuspidality.CuspidalityInputs) (l : LocalCorrespondence.LLC) (t : TransferCuspidality.AdmissibleTransfers) (s : TransferCuspidality.SymCrit) (f : AutomorphicRepresentation.FamLink) : CompletedLFunctionResults.AdjointSymSquareIsobaricLifts :=
  ⟨h3a k d x dIc (wKc k) (tWc k d x) (adjointLiftOnModelsReduction_holds adF adA sqF sqA) (adX k d duD (pairC k.sch) (sumsC k.sch) fI2) (symmetricSquareGLThree_holds k d I),
    fun F _ _ h => ⟨(sT2 x t s f F h).1, (sT2 x t s f F h).2, sT3 t (s2L k x l (symmetricSquareGLThree_holds k d I)) F h⟩⟩
end CompletedLFunctionTheory
end
section
namespace CompletedLFunctionResults
theorem h3G (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : AdjointSymSquareIsobaricLifts :=
  CompletedLFunctionTheory.hThree (AutomorphicRepComparison.automorphicHypotheses_of_assumption hG) (AdmissibleField.admissibleFieldClauses_hold hG) (ModusPonensForm.LL.LocalLanglandsConsequences.op hG).core.gl TransferCuspidality.CuspidalityAssembly.localIsogenyCalculus_holds (LocalCorrespondence.llc_of_GA1 hG)
    (TransferCuspidality.transfers_of_admissible_theorem (AdmissibleField.theoremD hG)).1 (TransferCuspidality.cuspidality_main hG).2.2.1 (AutomorphicRepComparison.cuspidalityCriterion_and_familyLink hG).2
theorem adjoint_symSquare_lifts_of_GA1 (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : AdjointSymSquareAutomorphicLifts := fun a ε rec h =>
  have k := AutomorphicRepComparison.automorphicHypotheses_of_assumption hG
  ⟨((h3G hG).1 a ε rec h).2 _ ((AutomorphicRepresentation.mainOf hG).2.2 a ε rec h).2.1,
    CompletedLFunctionTheory.adjointFactorEveryField_holds k CompletedLFunctionTheory.adF CompletedLFunctionTheory.adA CompletedLFunctionTheory.duD (CompletedLFunctionTheory.dFc k.sch) CompletedLFunctionTheory.dIc (CompletedLFunctionTheory.finiteFactors_statement_holds k) a ε rec h⟩
theorem liftsG (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : AdjointSymSquareLifts := ⟨h3G hG, adjoint_symSquare_lifts_of_GA1 hG⟩
end CompletedLFunctionResults
end
section
namespace CompletedLFunctionResults
theorem adjointSymSquareExist_holds (F : Type) [Field F] [NumberField F] : AdjointSymSquareExist F :=
  ⟨fun n φ hn => ⟨⟨fun v => (CompletedLFunctionTheory.adF _ (LocalCorrespondence.Fin0.modelNonempty_holds _).some n (φ.fin v) hn).1.choose, fun τ => (CompletedLFunctionTheory.adA F τ n (φ.inf τ) hn).1.choose⟩,
      fun v => (CompletedLFunctionTheory.adF _ (LocalCorrespondence.Fin0.modelNonempty_holds _).some n (φ.fin v) hn).1.choose_spec, fun τ => (CompletedLFunctionTheory.adA F τ n (φ.inf τ) hn).1.choose_spec⟩,
    fun φ => ⟨⟨fun v => (CompletedLFunctionTheory.sqF _ (LocalCorrespondence.Fin0.modelNonempty_holds _).some (φ.fin v)).1.choose, fun τ => (CompletedLFunctionTheory.sqA F τ (φ.inf τ)).1.choose⟩,
      fun v => (CompletedLFunctionTheory.sqF _ (LocalCorrespondence.Fin0.modelNonempty_holds _).some (φ.fin v)).1.choose_spec, fun τ => (CompletedLFunctionTheory.sqA F τ (φ.inf τ)).1.choose_spec⟩⟩
open CompletedLFunctionTheory in
theorem h5G (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : ArtinPoleAndDedekindConjecture := fun F _ _ =>
  have k := AutomorphicRepComparison.automorphicHypotheses_of_assumption hG
  have d := AdmissibleField.admissibleFieldClauses_hold hG
  ⟨artinPoleReduction_holds k (LocalCorrespondence.llc_of_GA1 hG) galoisFamilyUniqueness_holds (pairC k.sch) duD infiniteLFactorGammaRealProduct_holds (dFc k.sch) dIc (finiteFactors_statement_holds k) fI1 fI2 F, adjointSymSquareExist_holds F, fun hF K _ _ _ hK =>
    dedekindQuotientReduction_holds k d TransferCuspidality.CuspidalityAssembly.localIsogenyCalculus_holds (regularFamilyReduction_holds k d TransferCuspidality.CuspidalityAssembly.localIsogenyCalculus_holds duD (pairC k.sch) (sumsC k.sch) infiniteLFactorGammaRealProduct_holds fI1 fI2) decay glue infiniteLFactorGammaRealProduct_holds duD (sumsC k.sch)
      (dFc k.sch) dIc (finiteFactors_statement_holds k) (wKc k) (cD k) (conv k (finiteFactors_statement_holds k)) fI1 fI2 F K hF hK⟩
theorem completedLFunctions_lifts_complements_dedekind (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Main ∧ AdjointSymSquareLifts ∧ Complements ∧ ArtinPoleAndDedekindConjecture := ⟨completedLFunctions_main hG, liftsG hG, complementsG hG, h5G hG⟩
end CompletedLFunctionResults
end
