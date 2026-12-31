import Gln.Functoriality.SmallRank.AutomorphicForms.CocompactLattices.SpaceOfForms
import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.CoefficientSystem
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryGeometricSide.ArchimedeanCharacter
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.AscentDescent
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.CocompactLatticeForms
section tm
variable {J : Type} [Fintype J] [DecidableEq J] {d : J → ℕ}
def tm (M : ∀ j, Matrix (Fin (d j)) (Fin (d j)) ℂ) : Matrix (∀ j, Fin (d j)) (∀ j, Fin (d j)) ℂ :=
  Matrix.of fun a b => ∏ j, M j (a j) (b j)
theorem piKronecker_mul₅ (M M' : ∀ j, Matrix (Fin (d j)) (Fin (d j)) ℂ) : tm (fun j => M j * M' j) = tm M * tm M' := by
  ext a b
  simp only [tm, Matrix.of_apply, Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.prod_mul_distrib]
theorem piKronecker_one₄ : tm (fun j => (1 : Matrix (Fin (d j)) (Fin (d j)) ℂ)) = 1 := by
  ext a b
  by_cases h : a = b
  · subst h; simp [tm]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    simp only [tm, Matrix.of_apply, Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.one_apply_ne hj)
theorem piKronecker_conjTranspose₂ (M : ∀ j, Matrix (Fin (d j)) (Fin (d j)) ℂ) : (tm M)ᴴ = tm fun j => (M j)ᴴ := by
  ext a b
  simp [tm, Matrix.conjTranspose_apply, star_prod]
theorem trace_tm_eq_prod_trace (M : ∀ j, Matrix (Fin (d j)) (Fin (d j)) ℂ) : (tm M).trace = ∏ j, (M j).trace := by
  simp only [Matrix.trace, Matrix.diag, tm, Matrix.of_apply, Finset.prod_univ_sum, Fintype.piFinset_univ]
end tm
section bq
variable {κ : Type} [Fintype κ] [DecidableEq κ]
def bq (Q : Matrix κ κ ℂ) : (κ → ℂ) →ₗ⋆[ℂ] (κ → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun x y => star (Q *ᵥ x) ⬝ᵥ (Q *ᵥ y))
    (fun x x' y => by simp [Matrix.mulVec_add, star_add, add_dotProduct])
    (fun c x y => by simp [Matrix.mulVec_smul, star_smul, smul_dotProduct])
    (fun x y y' => by simp [Matrix.mulVec_add, dotProduct_add])
    (fun c x y => by simp [Matrix.mulVec_smul, dotProduct_smul])
theorem bq_eq_star_mulVec_dotProduct (Q : Matrix κ κ ℂ) (x y) : bq Q x y = star (Q *ᵥ x) ⬝ᵥ (Q *ᵥ y) := rfl
theorem hf_of {Γ : Type} [Group Γ] {ρ : Γ →* Matrix κ κ ℂ} {Q Q' : Matrix κ κ ℂ} (h1 : Q' * Q = 1) (h2 : Q * Q' = 1)
    (hV : ∀ γ, (Q * ρ γ * Q')ᴴ * (Q * ρ γ * Q') = 1) : Hf ρ (bq Q) where
  pd x hx := by
    have hv : Q *ᵥ x ≠ 0 := fun e => hx (by
      have := congrArg (Q' *ᵥ ·) e
      simpa [Matrix.mulVec_mulVec, h1] using this)
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hv
    rw [bq_eq_star_mulVec_dotProduct]
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_pos' (fun i _ => ?_) ⟨k, Finset.mem_univ _, ?_⟩
    · simp [Complex.mul_re, ← pow_two]; nlinarith [sq_nonneg ((Q *ᵥ x) i).re, sq_nonneg ((Q *ᵥ x) i).im]
    · have : (Q *ᵥ x) k ≠ 0 := hk
      have h3 : 0 < ‖(Q *ᵥ x) k‖ ^ 2 := by positivity
      rw [Complex.sq_norm, Complex.normSq_apply] at h3
      simpa [Complex.mul_re] using h3
  sym x y := by
    simp only [bq_eq_star_mulVec_dotProduct, dotProduct, Pi.star_apply, map_sum, map_mul]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  inv γ x y := by
    have e : ∀ z, Q *ᵥ (ρ γ *ᵥ z) = (Q * ρ γ * Q') *ᵥ (Q *ᵥ z) := fun z => by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, h1, Matrix.mul_one]
    rw [bq_eq_star_mulVec_dotProduct, bq_eq_star_mulVec_dotProduct, e, e, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
end bq
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ}
  (A : Arc (E := E) 𝔅 N)
theorem lat (hN : 0 < N) (hs : ∀ i a, A.sg i a = 1) : Lat (rationalUnitaryInclusion (E := E) (𝔅 := 𝔅)) := by
  let _ : Algebra ℚ 𝔅 := Algebra.compHom 𝔅 (algebraMap ℚ E)
  have : IsScalarTower ℚ E 𝔅 := IsScalarTower.of_algebraMap_eq' rfl
  have : Module.Finite ℚ 𝔅 := Module.Finite.trans E 𝔅
  have := A.simple
  have : Nontrivial 𝔅 := inferInstance
  have : Nonempty (Fin (Module.finrank ℚ 𝔅)) := ⟨⟨0, Module.finrank_pos⟩⟩
  exact lat₀ A (Module.finBasis ℚ 𝔅) hs hN
theorem arch_mem_unitary_of_definite (hs : ∀ i a, A.sg i a = 1) (i : A.I) (γ : UnitarySubgroupOfUnits 𝔅) : A.gl i γ.1 ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N) := by
  refine Subgroup.subset_closure ?_
  have hu1 : star γ.1.val * γ.1.val = 1 := congrArg Units.val γ.2
  show (A.ψ i γ.1.val)ᴴ * A.ψ i γ.1.val = 1
  let _ : Algebra ℚ 𝔅 := Algebra.compHom 𝔅 (algebraMap ℚ E)
  have : IsScalarTower ℚ E 𝔅 := IsScalarTower.of_algebraMap_eq' rfl
  rw [← psi_star A hs, ← map_mul, hu1, map_one]
variable {n : ℕ} {A' : Arc (E := E) 𝔅 (2 * n + 1)}
theorem ex_hf (hs : ∀ i a, A'.sg i a = 1) (l : AlgebraicWeight A') : ∃ b, Hf l.ρ b := by
  choose P P' h1 h2 hu using fun i => Wt.ex_P (ξ := l.ξ i) (l.hw i).1
  refine ⟨bq (tm P), hf_of (Q' := tm P') ?_ ?_ fun γ => ?_⟩
  · rw [← piKronecker_mul₅, ← piKronecker_one₄]
    exact congrArg tm (funext h2)
  · rw [← piKronecker_mul₅, ← piKronecker_one₄]
    exact congrArg tm (funext h1)
  · have e : tm P * l.ρ γ * tm P' = tm fun i => P i * l.ξ i (A'.gl i γ.1) * P' i := by
      rw [piKronecker_mul₅, piKronecker_mul₅]
      rfl
    rw [e, piKronecker_conjTranspose₂, ← piKronecker_mul₅, ← piKronecker_one₄]
    exact congrArg tm (funext fun i => hu i _ (arch_mem_unitary_of_definite A' hs i γ))
theorem rho_trace (l : AlgebraicWeight A') (γ : UnitarySubgroupOfUnits 𝔅) : (l.ρ γ).trace = ∏ i, (l.ξ i (A'.gl i γ.1)).trace :=
  trace_tm_eq_prod_trace _
end UnitaryBaseChange.CocompactLatticeForms
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical ComplexOrder
open NumberField MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
namespace CocompactLatticeForms
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ}
  (A : Arc (E := E) 𝔅 N)
theorem unit_root {M : Matrix (Fin N) (Fin N) ℂ} (h : Mᴴ * M = 1) {z : ℂ} (hz : M.charpoly.IsRoot z) : ‖z‖ = 1 := by
  rw [Polynomial.IsRoot, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at hz
  obtain ⟨v, v0, hv⟩ := hz
  have e : M *ᵥ v = z • v := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at hv
    rw [← hv]
    ext k
    simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  have e2 : star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  rw [e, star_smul, smul_dotProduct, dotProduct_smul, smul_smul] at e2
  have d0 : star v ⬝ᵥ v ≠ 0 := fun e0 => v0 (dotProduct_star_self_eq_zero.1 e0)
  have e3 : star z * z = 1 := by
    have : (star z * z) • (star v ⬝ᵥ v) = (1 : ℂ) • (star v ⬝ᵥ v) := by simpa using e2
    exact smul_left_injective _ d0 this
  have e4 : (‖z‖ : ℂ) ^ 2 = 1 := by
    rw [← e3, Complex.star_def, Complex.conj_mul']
  have e5 : ‖z‖ ^ 2 = 1 := by exact_mod_cast e4
  nlinarith [norm_nonneg z, sq_nonneg (‖z‖ - 1)]
theorem ell_of (hs : ∀ i a, A.sg i a = 1) (b : UnitarySubgroupOfUnits 𝔅) : A.EllI b.1 := fun i z hz => by
  let _ : Algebra ℚ 𝔅 := Algebra.compHom 𝔅 (algebraMap ℚ E)
  have : IsScalarTower ℚ E 𝔅 := IsScalarTower.of_algebraMap_eq' rfl
  refine unit_root ?_ hz
  have hu1 : star b.1.val * b.1.val = 1 := congrArg Units.val b.2
  rw [← psi_star A hs, ← map_mul, hu1, map_one]
end CocompactLatticeForms
open CocompactLatticeForms in
theorem gd (h : RegularVanishing) (hS : Soft) (hAM : AdelicMatchingOfLocalMatching) (hLM : InertPointwiseMatching) (hP : EllipticOrbitsProper) (hO : SimpleTraceFormula.SupercuspidalCoefficients) : DefiniteGroupTraceIdentity := by
  intro E _ _ n 𝔅 _ _ _ _ _ A Z l hU hn hs
  have hN : 0 < 2 * n + 1 := by omega
  have L := lat A hN hs
  have hG : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis (FiniteAdelicUnitaryGroup₃ E 𝔅) := Sf.locallyProfinite_finAdelicUnitary
  obtain ⟨b, hb⟩ := ex_hf hs l
  refine ⟨FmR rationalUnitaryInclusion l.ρ, (EquivariantSmoothForms rationalUnitaryInclusion l.ρ).subtype, ⟨Subtype.val_injective, fun F => ⟨fun ⟨y, e⟩ => e ▸ y.2, fun hF => ⟨⟨F, hF⟩, rfl⟩⟩,
    fun x y g => rfl⟩, fun c hc => ⟨⟨formsRep_smooth, formsRep_admissible L hG, formsRep_isUnitarizableSmooth L hG hb⟩, fun μ h1 => ?_⟩⟩
  have h2 := L.unimod hG μ
  have := Sf.unimodular_haar_finAdelicUnitary μ h1 h2
  refine ⟨h2, fun W u Lv τ hok => ?_⟩
  have am := hAM hLM hS E n 𝔅 A Z hU hn Lv W τ
  have lcc : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ fun g : FiniteAdelicUnitaryGroup₃ E 𝔅 => τ.f g.1 := am.2.2.2.1
  obtain ⟨-, r2, -, r4⟩ := h hS hAM hLM hP hO E n 𝔅 A Z hU hn W u c Lv τ hok hc
  rw [tr_cls L hG l.ρ μ lcc, one_mul]
  refine finsum_congr fun q => ?_
  split_ifs with hg
  · have e : l.χ (minpoly E (Quotient.out q).1.val) = (l.ρ (Quotient.out q)).trace := by
      rw [rho_trace, AlgebraicWeight.χ]
      exact UnitaryGeometricSide.chi_eq A hN _ (fun i x y => by rw [map_mul, map_mul, Matrix.trace_mul_comm]) _ hg.1.separable hg.2.1
    rw [e]
  · by_cases hr : IsRegularSemisimpleUnit (E := E) (2 * n + 1) (Quotient.out q).1
    · rw [r4 μ h1 h2 _ hr (ell_of A hs _) hg, mul_zero]
    · have z : (fun g : FiniteAdelicUnitaryGroup₃ E 𝔅 => τ.f (g⁻¹ * rationalUnitaryInclusion (Quotient.out q) * g).1) = fun _ => 0 := funext fun x => by
        by_contra n0
        exact hr (r2 _ x n0)
      have e0 : discreteQuotientIntegral ((Subgroup.centralizer {Quotient.out q}).map rationalUnitaryInclusion) μ (fun g : FiniteAdelicUnitaryGroup₃ E 𝔅 => τ.f (g⁻¹ * rationalUnitaryInclusion (Quotient.out q) * g).1) = 0 := by
        rw [z]; simp [discreteQuotientIntegral]
      exact mul_eq_zero_of_right _ e0
end UnitaryBaseChange
end
end
