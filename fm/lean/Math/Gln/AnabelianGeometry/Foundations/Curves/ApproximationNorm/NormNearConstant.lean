import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ApproximationNorm.GaussExtensions
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
namespace ApproximationNormBounds
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem exists_valuation_mul_norm_sub_one_lt_one (M : GaussModel b F) (cc : Fin M.n → Ω) (β : F)
    (hβ : ∀ i, (M.V i).valuation (algebraMap Ω F (cc i) * β - 1) < 1) (i0 : Fin M.n) :
    ∃ C : Ω, (M.V i0).valuation
      (algebraMap Ω F C * algebraMap Ω⟮M.t⟯ F (Algebra.norm Ω⟮M.t⟯ β) - 1) < 1 := by
  have : FiniteDimensional Ω⟮M.t⟯ F := by
    obtain ⟨hfg, ⟨x0, hx0, halg⟩, -⟩ := M.ff.1
    exact finiteDimensional_adjoin_of_transcendental₂ hfg x0 hx0 halg M.t M.ff.2.1
  have : CharZero Ω := RingHom.charZero b.j
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap Ω F).injective
  have : CharZero Ω⟮M.t⟯ := RingHom.charZero (algebraMap Ω⟮M.t⟯ F)
  have : Algebra.IsSeparable Ω⟮M.t⟯ F := Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨B, hB⟩ := exists_comap_algebraMap_eq (E := AlgebraicClosure Ω⟮M.t⟯) ((M.V i0).comap (algebraMap Ω⟮M.t⟯ F))
  have hU : ∀ σ : F →ₐ[Ω⟮M.t⟯] AlgebraicClosure Ω⟮M.t⟯, ∃ i, M.V i = B.comap (σ : F →+* AlgebraicClosure Ω⟮M.t⟯) := by
    intro σ
    refine (M.ff.2.2.2 _).1 (gs_of_comap_eq M ?_ ((M.ff.2.2.2 (M.V i0)).2 ⟨i0, rfl⟩))
    rw [ValuationSubring.comap_comap, AlgHom.comp_algebraMap, hB]
  choose ι hι using hU
  have hσ : ∀ σ : F →ₐ[Ω⟮M.t⟯] AlgebraicClosure Ω⟮M.t⟯,
      B.valuation (algebraMap Ω⟮M.t⟯ _ (algebraMap Ω Ω⟮M.t⟯ (cc (ι σ))) * σ β - 1) < 1 := by
    intro σ
    have h1 := hβ (ι σ)
    rw [hι σ, comap_valuation_lt_one_iff₅] at h1
    convert h1 using 2
    rw [map_sub, map_mul, map_one, IsScalarTower.algebraMap_apply Ω Ω⟮M.t⟯ F]
    simp
    left; exact (IsScalarTower.algebraMap_apply Ω Ω⟮M.t⟯ _ _).symm
  have hy := valuation_prod_sub_one_lt_one B Finset.univ _ (fun σ _ => hσ σ)
  refine ⟨∏ σ : F →ₐ[Ω⟮M.t⟯] AlgebraicClosure Ω⟮M.t⟯, cc (ι σ), ?_⟩
  have h2 : B.valuation (algebraMap Ω⟮M.t⟯ (AlgebraicClosure Ω⟮M.t⟯)
      ((∏ σ : F →ₐ[Ω⟮M.t⟯] AlgebraicClosure Ω⟮M.t⟯, algebraMap Ω Ω⟮M.t⟯ (cc (ι σ))) *
        Algebra.norm Ω⟮M.t⟯ β - 1)) < 1 := by
    convert hy using 2
    rw [map_sub, map_mul, map_one, map_prod, Algebra.norm_eq_prod_embeddings Ω⟮M.t⟯ _ β,
      Finset.prod_mul_distrib]
  rw [← comap_valuation_lt_one_iff₅, hB, comap_valuation_lt_one_iff₅] at h2
  convert h2 using 2
  simp only [map_sub, map_mul, map_one, map_prod, ← IsScalarTower.algebraMap_apply]

end ApproximationNormBounds
end PadicSections.G.LocalCurveModels
