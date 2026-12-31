import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Valuations.SupremumNorm.Attainment
import Gln.AnabelianGeometry.Foundations.Valuations.SupremumNorm.Part10
import Gln.AnabelianGeometry.Foundations.Valuations.SupremumNorm.Part11
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

theorem coeff_aeval_mvPolynomial_X_fin_one {Ω : Type} [Field Ω] (p : Polynomial Ω) (μ : Fin 1 →₀ ℕ) :
    (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) Ω) p).coeff μ = p.coeff (μ 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, CompatibilityTheory.MvPolynomial.coeff_add, hp, hq, Polynomial.coeff_add]
  | monomial m a =>
    rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, CompatibilityTheory.MvPolynomial.coeff_C_mul, CompatibilityTheory.MvPolynomial.coeff_X_pow,
      Polynomial.coeff_monomial]
    have h : Finsupp.single 0 m = μ ↔ m = μ 0 := by
      constructor
      · rintro rfl; simp
      · intro h; refine Finsupp.ext fun i => ?_; rw [Subsingleton.elim i 0, Finsupp.single_eq_same, h]
    by_cases hm : m = μ 0
    · rw [if_pos (h.2 hm), if_pos hm, mul_one]
    · rw [if_neg (fun h' => hm (h.1 h')), if_neg hm, mul_zero]

theorem supremumNorm_attained_several_holds : TensorSupNormAttained := supremumNorm_attained_several_of_lemmas monicRootsInFiniteFreeAlgebra_holds specializedCharpolyRootsAreValues_holds

theorem supremumNorm_attained_one_of_coefficientBound (hB : SpecializedCharpolyRootsAreValues) : SupNormEqNewtonBound := by
  intro l _ Ω κ F _ _ _ _ b M x P hX G
  have : IsAlgClosed Ω := b.ok.1.1
  have : Module.Free (Polynomial Ω) (AdjoinRoot P) := Module.Free.of_basis (AdjoinRoot.powerBasis' hX.1).basis
  have : Module.Finite (Polynomial Ω) (AdjoinRoot P) := Module.Finite.of_basis (AdjoinRoot.powerBasis' hX.1).basis
  set ch := (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hX.1).basis (AdjoinRoot.mk P G)).charpoly with hchdef
  have hch : ch = (LinearMap.mulLeft (Polynomial Ω) (AdjoinRoot.mk P G)).charpoly := by
    rw [hchdef, Algebra.leftMulMatrix_apply, LinearMap.charpoly_toMatrix]
    rfl
  have hval : ∀ c ξ, (P.map (Polynomial.evalRingHom c)).eval ξ = 0 → ∃ ψ : AdjoinRoot P →+* Ω,
      ψ.comp (algebraMap (Polynomial Ω) (AdjoinRoot P)) = Polynomial.evalRingHom c ∧
        ψ (AdjoinRoot.mk P G) = EvalAtPoint G c ξ := by
    intro c ξ h
    rw [Polynomial.eval_map] at h
    refine ⟨AdjoinRoot.lift (Polynomial.evalRingHom c) ξ h, ?_, ?_⟩
    · ext a
      · simp [AdjoinRoot.algebraMap_eq]
      · simp [AdjoinRoot.algebraMap_eq]
    · rw [AdjoinRoot.lift_mk, EvalAtPoint, Polynomial.eval_map]
  have hpsi : ∀ c (ψ : AdjoinRoot P →+* Ω), ψ.comp (algebraMap (Polynomial Ω) (AdjoinRoot P)) = Polynomial.evalRingHom c →
      (P.map (Polynomial.evalRingHom c)).eval (ψ (AdjoinRoot.root P)) = 0 ∧
        ψ (AdjoinRoot.mk P G) = EvalAtPoint G c (ψ (AdjoinRoot.root P)) := by
    intro c ψ hc
    constructor
    · have h1 := congrArg ψ (AdjoinRoot.eval₂_root P)
      rw [Polynomial.hom_eval₂, map_zero, ← AdjoinRoot.algebraMap_eq, hc] at h1
      rw [Polynomial.eval_map]; exact h1
    · rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, Polynomial.hom_eval₂, hc, EvalAtPoint, Polynomial.eval_map]
  set ι : Polynomial Ω →+* MvPolynomial (Fin 1) Ω := (Polynomial.aeval (R := Ω) (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) Ω)).toRingHom
  have hmon : ch.Monic := Matrix.charpoly_monic _
  have hdeg : (ch.map ι).natDegree = ch.natDegree := hmon.natDegree_map ι
  have hpos : 0 < ch.natDegree := by
    rw [hchdef, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, AdjoinRoot.powerBasis'_dim]
    exact natDegree_pos_of_X hX
  have hev : ∀ c : Fin 1 → Ω, (ch.map ι).map (MvPolynomial.eval c) = ch.map (Polynomial.evalRingHom (c 0)) := by
    intro c; rw [Polynomial.map_map, eval_comp_aeval_X_eq_evalRingHom]
  obtain ⟨c, z, hc, hz, hmax, hG1, k₀, hk₀, μ₀, hG2⟩ :=
    gaussMaximum_holds l Ω κ b 1 (ch.map ι) (hmon.map ι) (by rw [hdeg]; exact hpos)
  rw [hev] at hz
  obtain ⟨ψ, hψc, hψD⟩ := (hB (Polynomial Ω) (AdjoinRoot P) Ω (Polynomial.evalRingHom (c 0)) (AdjoinRoot.mk P G) z).1
    (by rw [← hch]; exact hz)
  obtain ⟨hξ, hψD'⟩ := hpsi (c 0) ψ hψc
  refine ⟨c 0, ψ (AdjoinRoot.root P), ⟨hc 0, hξ⟩, fun c' ξ' hpt => ?_, fun k hk μ => ?_, ⟨k₀, by rw [← hdeg]; exact hk₀, μ₀ 0, ?_⟩⟩
  · obtain ⟨ψ', hψ'c, hψ'D⟩ := hval c' ξ' hpt.2
    have hr := (hB (Polynomial Ω) (AdjoinRoot P) Ω (Polynomial.evalRingHom c') (AdjoinRoot.mk P G) (ψ' (AdjoinRoot.mk P G))).2
      ⟨ψ', hψ'c, rfl⟩
    rw [← hch] at hr
    have h1 := hmax (fun _ => c') (ψ' (AdjoinRoot.mk P G)) (fun _ => hpt.1) (by rw [hev]; exact hr)
    rw [hψ'D] at h1
    rw [← hψD', hψD]
    exact h1
  · have h1 := hG1 k (by rw [hdeg]; exact hk) (Finsupp.single 0 μ)
    rw [Polynomial.coeff_map, hdeg] at h1
    simp only [ι, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1
    rw [coeff_aeval_mvPolynomial_X_fin_one, Finsupp.single_eq_same] at h1
    rw [← hψD', hψD]
    exact h1
  · have h1 := hG2
    rw [Polynomial.coeff_map, hdeg] at h1
    simp only [ι, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1
    rw [coeff_aeval_mvPolynomial_X_fin_one] at h1
    rw [← hψD', hψD]
    exact h1

theorem supremumNorm_attained_one_holds : SupNormEqNewtonBound := supremumNorm_attained_one_of_coefficientBound specializedCharpolyRootsAreValues_holds

end PadicSections.G.LocalCurveModels
