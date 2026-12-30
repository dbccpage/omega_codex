import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PoincareSeries.GeneralisedEigenfunctions
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.SpectralTheory.BanachAlgebraDerivatives
open NumberField ArtinGalois.AdelicMeasuresSpectralDensities
namespace ArtinSoluble.X.A12.CapelliOperator
open scoped Matrix.Norms.Operator in
theorem smoothG_of_basis {r : ℕ} {ι : Type} [Fintype ι] (b : ι → Matrix (Fin r) (Fin r) ℂ) (c : ι → Matrix (Fin r) (Fin r) ℂ →ₗ[ℝ] ℝ)
    (hb : ∀ X, ∑ i, c i X • b i = X) (S : Set (GL (Fin r) ℂ → ℂ)) (cont : ∀ f ∈ S, Continuous f)
    (der : ∀ f ∈ S, ∀ i, ∃ D ∈ S, ∀ g, HasDerivAt (fun t => f (g * AutomorphicRepresentationsGL.matrixExpGL (b i) t)) (D g) 0) {f} (m : f ∈ S) : AutomorphicRepresentationsGL.SmoothG f := by
  have ct (f : Submodule.span ℝ S) : Continuous f.1 := (Submodule.span_le (p := continuousSubmodule _ ℝ ℂ)).2 cont f.2
  have this (f : Submodule.span ℝ S) (i) : ∃ D : Submodule.span ℝ S, ∀ g, HasDerivAt (fun t => f.1 (g * AutomorphicRepresentationsGL.matrixExpGL (b i) t)) (D.1 g) 0 := by
    obtain ⟨f, m⟩ := f
    induction m using Submodule.span_induction with
    | mem f m => exact let ⟨D, m, h⟩ := der f m i; ⟨⟨D, Submodule.subset_span m⟩, h⟩
    | zero => exact ⟨0, fun _ => hasDerivAt_const _ _⟩
    | add _ _ _ _ u v => exact ⟨u.choose + v.choose, fun g => (u.choose_spec g).add (v.choose_spec g)⟩
    | smul a _ _ u => exact ⟨a • u.choose, fun g => (u.choose_spec g).const_smul a⟩
  choose D hD using this
  have e (f X g) : (∑ i, c i X • D f i).1 g = ∑ i, c i X • (D f i).1 g := by simp
  refine RamanujanSelberg.smFam ℂ r (Submodule.span ℝ S) (·.1) (fun X f => ∑ i, c i X • D f i) ct (fun f X g => ?_) (fun f g => ?_) ⟨f, Submodule.subset_span m⟩
  · rw [e]
    exact DerivativeAlongBasis.hasDerivAt_of_basis AutomorphicRepresentationsGL.matrixExpGL (fun _ _ => rfl) AutomorphicRepresentationsGL.Loc.expG_add b (fun i => (c i).toContinuousLinearMap) hb (fun i => ct _) (hD f) X g
  · simp only [e]
    exact ⟨fun _ _ => by simp only [map_add, add_smul, Finset.sum_add_distrib], fun _ _ => by simp only [map_smul, smul_assoc, Finset.smul_sum]⟩

theorem smoothAt_of_iterated_derivatives {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ} {f : RamanujanSelberg.G k r → ℂ} (hf : IsSmoothAtInfinity₃ f)
    (p : InfinitePlace k) : RamanujanSelberg.SmoothAt (complexPlaceInclusion₂ p) f := fun g => by
  have jc : Continuous (complexPlaceInclusion₂ (r := r) p) := by
    obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison k r
    exact (e.symm.continuous.comp (LocalHarmonicAnalysis.NumberFieldFlath.continuous_complexPlaceEmbedding (K := k) (n := r) ⟨p, IsTotallyComplex.isComplex p⟩)).congr fun h =>
      e.symm_apply_eq.2 ((RamanujanSelberg.isoB k r e he).2.2.2.1 ⟨p, IsTotallyComplex.isComplex p⟩ h).symm
  refine smoothG_of_basis (fun a => LieAlgebraBasisIndex.X (p, a)) (fun a => (if a.2.2 then Complex.imLm else Complex.reLm) ∘ₗ Matrix.entryLinearMap ℝ ℂ a.1 a.2.1)
    (fun X => ?_) (.range fun l h => der l f (g * complexPlaceInclusion₂ p h)) (Set.forall_mem_range.2 fun l => (hf l).1.comp (continuous_const.mul jc))
    (Set.forall_mem_range.2 fun l a => ⟨_, ⟨(p, a) :: l, rfl⟩, fun h => ?_⟩) ⟨[], rfl⟩
  · refine .trans ?_ X.matrix_eq_sum_single.symm
    simp [Fintype.sum_prod_type, LieAlgebraBasisIndex.X, ← Matrix.single_add, add_comm (_ * Complex.I)]
  · simp only [map_mul, ← mul_assoc]
    exact ((hf l).2 (p, a) _).hasDerivAt
end ArtinSoluble.X.A12.CapelliOperator
