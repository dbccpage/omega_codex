import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.LocalTestFunctions.PolynomialGaussianTranslates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.LocalTestFunctionsRealPlace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section
variable {i l : ℕ}

abbrev X3 (i l : ℕ) : Type := Mx i ℝ × (Fin i → Fin l → ℝ) × Mx l ℝ

def T3 (i l : ℕ) : Set (X3 i l → ℂ) := {F | ∃ (A : MvPolynomial (Fin i × Fin i) ℂ) (Y : MvPolynomial (Fin i × Fin l) ℂ)
  (D : MvPolynomial (Fin l × Fin l) ℂ), F = fun z => ev A z.1 * ev Y z.2.1 * ev D z.2.2}

theorem T3_mul : ∀ f ∈ T3 i l, ∀ g ∈ T3 i l, f * g ∈ T3 i l := by
  rintro _ ⟨A, Y, D, rfl⟩ _ ⟨A', Y', D', rfl⟩
  refine ⟨A * A', Y * Y', D * D', ?_⟩
  funext z
  simp only [Pi.mul_apply, ev_mul]; ring

theorem bm_apply_finSumFinEquiv (a : Mx i ℝ) (y : Fin i → Fin l → ℝ) (d : Mx l ℝ) (r c : Fin i ⊕ Fin l) :
    bm a y d (finSumFinEquiv r) (finSumFinEquiv c) = fromBlocks (of a) (of y) 0 (of d) r c := by
  simp [bm]

theorem ev_bm_mem_span (P : MvPolynomial (Fin (i + l) × Fin (i + l)) ℂ) :
    (fun z : X3 i l => ev P (bm z.1 z.2.1 z.2.2)) ∈ Submodule.span ℂ (T3 i l) := by
  have h1 : (1 : X3 i l → ℂ) ∈ Submodule.span ℂ (T3 i l) := by
    refine Submodule.subset_span ⟨1, 1, 1, ?_⟩
    funext z; rw [ev_one, ev_one, ev_one, mul_one, mul_one]; rfl
  have h2 : ∀ f ∈ Submodule.span ℂ (T3 i l), ∀ g ∈ Submodule.span ℂ (T3 i l), f * g ∈ Submodule.span ℂ (T3 i l) :=
    fun f hf g hg => span_mul T3_mul hf hg
  unfold ev
  refine poly_mem (σ := Fin (i + l) × Fin (i + l)) (Submodule.span ℂ (T3 i l)) h1 h2
    (fun z r => ((bm z.1 z.2.1 z.2.2 r.1 r.2 : ℝ) : ℂ)) (fun r => ?_) P
  obtain ⟨r1, r2⟩ := r
  obtain ⟨r1, rfl⟩ := finSumFinEquiv.surjective r1
  obtain ⟨r2, rfl⟩ := finSumFinEquiv.surjective r2
  simp only [bm_apply_finSumFinEquiv]
  rcases r1 with r1 | r1 <;> rcases r2 with r2 | r2
  · refine Submodule.subset_span ⟨MvPolynomial.X (r1, r2), 1, 1, ?_⟩
    funext z; simp [ev_one, ev_X]
  · refine Submodule.subset_span ⟨1, MvPolynomial.X (r1, r2), 1, ?_⟩
    funext z; simp [ev_one, ev_X]
  · have : (fun z : X3 i l => ((fromBlocks (of z.1) (of z.2.1) 0 (of z.2.2) (Sum.inr r1) (Sum.inl r2) : ℝ) : ℂ)) = 0 := by
      funext z; simp
    rw [this]; exact zero_mem _
  · refine Submodule.subset_span ⟨1, 1, MvPolynomial.X (r1, r2), ?_⟩
    funext z; simp [ev_one, ev_X]

theorem sq_bm_eq_add_add (a : Mx i ℝ) (y : Fin i → Fin l → ℝ) (d : Mx l ℝ) : sq (bm a y d : Mx (i + l) ℝ) = sq a + sq y + sq d := by
  unfold sq
  rw [← Equiv.sum_comp finSumFinEquiv]
  simp_rw [← Equiv.sum_comp finSumFinEquiv (fun c => bm a y d _ c ^ 2), bm_apply_finSumFinEquiv]
  simp only [Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply,
    Matrix.zero_apply, Finset.sum_add_distrib]
  simp [add_assoc]

theorem ga_bm_eq_mul (a : Mx i ℝ) (y : Fin i → Fin l → ℝ) (d : Mx l ℝ) : ga (bm a y d : Mx (i + l) ℝ) = ga y * (ga a * ga d) := by
  unfold ga
  rw [sq_bm_eq_add_add, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

def TT (i l : ℕ) : Set (Mx i ℝ × Mx l ℝ → ℂ) := {G | ∃ A ∈ PolynomialGaussianFunctions i, ∃ D ∈ PolynomialGaussianFunctions l, G = fun z => A z.1 * D z.2}

theorem smul_mem_polynomialGaussianFunctions {n : ℕ} (c : ℂ) {Ψ : Mx n ℝ → ℂ} (h : Ψ ∈ PolynomialGaussianFunctions n) : c • Ψ ∈ PolynomialGaussianFunctions n := by
  obtain ⟨P, hP⟩ := (mem_polynomialGaussianFunctions_iff Ψ).1 h
  exact (mem_polynomialGaussianFunctions_iff _).2 ⟨MvPolynomial.C c * P, fun x => by rw [ev_mul, ev_C, Pi.smul_apply, hP, smul_eq_mul, mul_assoc]⟩

theorem TT_ex {G : Mx i ℝ × Mx l ℝ → ℂ} (hG : G ∈ Submodule.span ℂ (TT i l)) : ∃ (N : ℕ) (A : Fin N → Mx i ℝ → ℂ) (D : Fin N → Mx l ℝ → ℂ),
    (∀ r, A r ∈ PolynomialGaussianFunctions i ∧ D r ∈ PolynomialGaussianFunctions l) ∧ ∀ a d, G (a, d) = ∑ r, A r a * D r d := by
  obtain ⟨N, f, g, rfl⟩ := Submodule.mem_span_set'.1 hG
  choose A hA D hD hg using fun r => (g r).2
  refine ⟨N, fun r => f r • A r, D, fun r => ⟨smul_mem_polynomialGaussianFunctions _ (hA r), hD r⟩, fun a d => ?_⟩
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Pi.smul_apply, hg r]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem T3_int {F : X3 i l → ℂ} (hF : F ∈ Submodule.span ℂ (T3 i l)) :
    (∀ a d, Integrable (fun y => F (a, y, d) * (ga y : ℂ)) (muM volume i l)) ∧
    (fun z : Mx i ℝ × Mx l ℝ => (∫ y, F (z.1, y, z.2) * (ga y : ℂ) ∂muM volume i l) * ((ga z.1 : ℂ) * (ga z.2 : ℂ))) ∈ Submodule.span ℂ (TT i l) := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨A, Y, D, rfl⟩ := hF
    have e : ∀ a d y, ev A a * ev Y y * ev D d * (ga y : ℂ) = (ev A a * ev D d) * (ev Y y * (ga y : ℂ)) := fun a d y => by ring
    refine ⟨fun a d => ?_, ?_⟩
    · simp only [e]; exact (intg Y).const_mul _
    · simp only [e, integral_const_mul]
      have : (fun z : Mx i ℝ × Mx l ℝ => ev A z.1 * ev D z.2 * (∫ y, ev Y y * (ga y : ℂ) ∂muM volume i l) * ((ga z.1 : ℂ) * (ga z.2 : ℂ)))
          = (∫ y, ev Y y * (ga y : ℂ) ∂muM volume i l) • fun z : Mx i ℝ × Mx l ℝ => (ev A z.1 * (ga z.1 : ℂ)) * (ev D z.2 * (ga z.2 : ℂ)) := by
        funext z; simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (mem_polynomialGaussianFunctions_iff _).2 ⟨A, fun _ => rfl⟩, _, (mem_polynomialGaussianFunctions_iff _).2 ⟨D, fun _ => rfl⟩, rfl⟩)
  | zero =>
    refine ⟨fun a d => ?_, ?_⟩
    · simp only [Pi.zero_apply, zero_mul]; exact integrable_zero _ _ _
    · simp only [Pi.zero_apply, zero_mul, integral_zero]; exact zero_mem _
  | add F G _ _ hF hG =>
    refine ⟨fun a d => ?_, ?_⟩
    · simp only [Pi.add_apply, add_mul]; exact (hF.1 a d).add (hG.1 a d)
    · have := Submodule.add_mem _ hF.2 hG.2
      convert this using 1
      funext z
      simp only [Pi.add_apply, add_mul]
      rw [integral_add (hF.1 _ _) (hG.1 _ _), add_mul]
  | smul c F _ hF =>
    refine ⟨fun a d => ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]; exact (hF.1 a d).const_mul c
    · have := Submodule.smul_mem _ c hF.2
      convert this using 1
      funext z
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

theorem exists_integral_bm_eq_sum_mul {Ψ : Mx (i + l) ℝ → ℂ} (h : Ψ ∈ PolynomialGaussianFunctions (i + l)) : ∃ (N : ℕ) (A : Fin N → Mx i ℝ → ℂ) (D : Fin N → Mx l ℝ → ℂ),
    (∀ r, A r ∈ PolynomialGaussianFunctions i ∧ D r ∈ PolynomialGaussianFunctions l) ∧ ∀ a d, ∫ y, Ψ (bm a y d) ∂muM volume i l = ∑ r, A r a * D r d := by
  obtain ⟨P, hP⟩ := (mem_polynomialGaussianFunctions_iff Ψ).1 h
  obtain ⟨N, A, D, h1, h2⟩ := TT_ex (T3_int (ev_bm_mem_span P)).2
  refine ⟨N, A, D, h1, fun a d => ?_⟩
  rw [← h2 a d, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  refine (hP (bm a y d)).trans ?_
  rw [ga_bm_eq_mul]
  push_cast; ring
end

end GeneralLinearForms.GodementJacquet.LocalTestFunctionsRealPlace
