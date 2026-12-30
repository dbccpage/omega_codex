import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.SupremumNorm.GaussMaximum
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

section
variable {Ω : Type} [Field Ω] {r : ℕ}

theorem eval_comp_aeval_X_eq_evalRingHom (c : Fin r → Ω) (j : Fin r) :
    (MvPolynomial.eval c).comp (Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin r) Ω)).toRingHom =
      Polynomial.evalRingHom (c j) := by
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp
  · simp

theorem map_aeval_X_map_eval (G : Polynomial (Polynomial Ω)) (c : Fin r → Ω) (j : Fin r) :
    (G.map (Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin r) Ω)).toRingHom).map (MvPolynomial.eval c) =
      G.map (Polynomial.evalRingHom (c j)) := by
  rw [Polynomial.map_map, eval_comp_aeval_X_eq_evalRingHom]

end

theorem natDegree_pos_of_X {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
    {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {x : F} {P : Polynomial (Polynomial Ω)} (hX : IsIntegralGenerator M x P) :
    0 < P.natDegree := by
  by_contra h
  push Not at h
  have h1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hX.1 (by omega)
  have h2 := hX.2.2.1
  rw [h1] at h2
  simp [EvalAtGenerators] at h2

theorem supremumNorm_attained_several_of_lemmas (hA : MonicRootsInFiniteFreeAlgebra) (hB : SpecializedCharpolyRootsAreValues) : TensorSupNormAttained := by
  intro l _ Ω κ F _ _ _ _ b M x P hX r K _ g
  have : IsAlgClosed Ω := b.ok.1.1
  let Pj : Fin r → Polynomial (MvPolynomial (Fin r) Ω) := fun j =>
    P.map (Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin r) Ω)).toRingHom
  have hPj : ∀ j, (Pj j).Monic := fun j => hX.1.map _
  obtain ⟨B, _, _, hfree, hfin, y, hy, hext⟩ := hA (MvPolynomial (Fin r) Ω) Ω r Pj hPj
  have := hfree
  have := hfin
  let D : B := ∑ k, ∏ j, ((g k j).map (Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin r) Ω)).toRingHom).eval₂
    (algebraMap (MvPolynomial (Fin r) Ω) B) (y j)
  have hψ : ∀ (c : Fin r → Ω) (ψ : B →+* Ω), ψ.comp (algebraMap (MvPolynomial (Fin r) Ω) B) = MvPolynomial.eval c →
      ψ D = ∑ k, ∏ j, EvalAtPoint (g k j) (c j) (ψ (y j)) := by
    intro c ψ hc
    simp only [D, map_sum, map_prod]
    refine Finset.sum_congr rfl fun k _ => Finset.prod_congr rfl fun j _ => ?_
    rw [Polynomial.hom_eval₂, hc, ← Polynomial.eval_map, map_aeval_X_map_eval]
    rfl
  have hpt : ∀ (c : Fin r → Ω) (ψ : B →+* Ω), ψ.comp (algebraMap (MvPolynomial (Fin r) Ω) B) = MvPolynomial.eval c →
      ∀ j, (P.map (Polynomial.evalRingHom (c j))).eval (ψ (y j)) = 0 := by
    intro c ψ hc j
    have h1 := congrArg ψ (hy j)
    rw [Polynomial.hom_eval₂, map_zero, hc, ← Polynomial.eval_map, map_aeval_X_map_eval] at h1
    exact h1
  have hroots : ∀ c : Fin r → Ω, ∃ ξ : Fin r → Ω, ∀ j, (P.map (Polynomial.evalRingHom (c j))).eval (ξ j) = 0 := by
    intro c
    have hd : ∀ j, (P.map (Polynomial.evalRingHom (c j))).degree ≠ 0 := fun j => by
      rw [Polynomial.degree_eq_natDegree (hX.1.map _).ne_zero, hX.1.natDegree_map]
      exact_mod_cast (natDegree_pos_of_X hX).ne'
    choose ξ hξ using fun j => IsAlgClosed.exists_root _ (hd j)
    exact ⟨ξ, fun j => hξ j⟩
  have hext' : ∀ (c ξ : Fin r → Ω), (∀ j, (P.map (Polynomial.evalRingHom (c j))).eval (ξ j) = 0) →
      ∃ ψ : B →+* Ω, ψ.comp (algebraMap (MvPolynomial (Fin r) Ω) B) = MvPolynomial.eval c ∧ ∀ j, ψ (y j) = ξ j := by
    intro c ξ hcξ
    refine hext (MvPolynomial.eval c) ξ fun j => ?_
    simp only [Pj]
    rw [map_aeval_X_map_eval]
    exact hcξ j
  obtain ⟨ξ₀, hξ₀⟩ := hroots 0
  obtain ⟨ψ₀, -, -⟩ := hext' 0 ξ₀ hξ₀
  have : Nontrivial B := ⟨⟨0, 1, fun h => by have := congrArg ψ₀ h; simp at this⟩⟩
  have hpos : 0 < ((LinearMap.mulLeft (MvPolynomial (Fin r) Ω) D).charpoly).natDegree := by
    rw [LinearMap.charpoly_natDegree]
    exact Module.finrank_pos
  obtain ⟨c, z, hc, hz, hmax, -, -⟩ := gaussMaximum_holds l Ω κ b r _ (LinearMap.charpoly_monic _) hpos
  obtain ⟨ψ, hψc, hψD⟩ := (hB (MvPolynomial (Fin r) Ω) B Ω (MvPolynomial.eval c) D z).1 hz
  refine ⟨c, fun j => ψ (y j), fun j => ⟨hc j, hpt c ψ hψc j⟩, fun c' ξ' hpts => ?_⟩
  obtain ⟨ψ', hψ'c, hψ'y⟩ := hext' c' ξ' fun j => (hpts j).2
  have hroot := (hB (MvPolynomial (Fin r) Ω) B Ω (MvPolynomial.eval c') D (ψ' D)).2 ⟨ψ', hψ'c, rfl⟩
  have h1 := hmax c' (ψ' D) (fun j => (hpts j).1) hroot
  rw [hψ c' ψ' hψ'c] at h1
  rw [← hψD, hψ c ψ hψc] at h1
  simpa only [hψ'y] using h1

end PadicSections.G.LocalCurveModels
