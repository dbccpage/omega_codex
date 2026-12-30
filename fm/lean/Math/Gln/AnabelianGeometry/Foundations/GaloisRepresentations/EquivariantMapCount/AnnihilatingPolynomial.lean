import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantMapCount.DataStatements
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)
theorem comp_aeval_eq_aeval_comp {l : ℕ} [Fact l.Prime] {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module ℚ_[l] M] [Module ℚ_[l] N]
    (f : M →ₗ[ℚ_[l]] N) (A : Module.End ℚ_[l] M) (B : Module.End ℚ_[l] N) (h : f ∘ₗ A = B ∘ₗ f) (q : Polynomial ℚ_[l]) :
    f ∘ₗ Polynomial.aeval A q = Polynomial.aeval B q ∘ₗ f := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hp, hq]
  | monomial n c =>
    ext v
    have hk := congrArg (fun F => F v) (Module.End.commute_pow_left_of_commute h.symm n)
    simp only [LinearMap.comp_apply] at hk
    simp [Polynomial.aeval_monomial, Module.algebraMap_end_apply, hk]
theorem annihilatingPolynomial_holds : ExistsIntegralAnnihilatingPolynomial := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hSc hR V0 hV0 io0 g0 hio hg0
  obtain ⟨P, hmon, hmap, -⟩ := hSc.1.ir
  have hne : minpoly ℚ_[l] θ ≠ 0 := by rw [← hmap]; exact (hmon.map _).ne_zero
  have hint : IsIntegral ℚ_[l] θ := minpoly.ne_zero_iff.mp hne
  refine ⟨P, ?_, ?_, ?_⟩
  · rw [← hmap, hmon.natDegree_map]
  · rw [hmap]; exact minpoly.irreducible hint
  · have hi := comp_aeval_eq_aeval_comp V0.subtype (g0 none) (mq T φ) (LinearMap.ext fun w => (hg0 w).1) (minpoly ℚ_[l] θ)
    rw [← Polynomial.aeval_map_algebraMap ℚ_[l], algebraMap_int_eq, hmap]
    refine LinearMap.ext fun w => Subtype.ext ?_
    have hw : w.1 ∈ Vp T φ θ := ((hV0 w.1).mp w.2).1
    have e := congrArg (fun F => F w) hi
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at e
    rw [e]
    exact LinearMap.mem_ker.mp hw
end PadicSections.G.LocalCurveModels
