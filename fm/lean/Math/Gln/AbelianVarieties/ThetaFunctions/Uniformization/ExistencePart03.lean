import Gln.AbelianVarieties.ThetaFunctions.Assembly.Lemmas
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.AlgebraicMapDefs
import Gln.AbelianVarieties.ThetaFunctions.Exponential.DifferentialsBaseChange
import Gln.AbelianVarieties.ThetaFunctions.FieldEmbeddings.CountableSubfield
import Gln.AbelianVarieties.ThetaFunctions.FieldEmbeddings.ComplexEmbedding
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.ConjugateExponentialStatement
import Gln.AbelianVarieties.ThetaFunctions.Exponential.Conjugate
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.BaseChangeMorphism
import Gln.AbelianVarieties.ThetaFunctions.Uniformization.OpenStabilizerHom
import Gln.AbelianVarieties.ThetaFunctions.Algebraization.Multiplication
import Gln.AbelianVarieties.ThetaFunctions.Polarisation.Main
import Gln.AbelianVarieties.ThetaFunctions.ThetaModels.ComplexLinearHom
import Gln.AbelianVarieties.ThetaFunctions.ThetaModels.SymplecticExtension
import Gln.AbelianVarieties.ThetaFunctions.Uniformization.Defs
import Gln.AbelianVarieties.ThetaFunctions.Uniformization.OpenStabilizer

open Five ThetaGeometricPoints TorusPolarisation.T AnalyticThetaSeries.K ThetaAlgebraization ConjugateThetaModels Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace ThetaUniformization.UniformizationLemmas

variable {K F M M' : Fld} {A : AbVar K} {B : AbVar F} {e : Qb →+* ℂ} {ε : ℚ → Qb} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ Cx A e}
  {j' : V (Fin g') →+ Cx B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : RationalVectorPair (Fin g) →+ ThetaGeometricPoints.Geo A} {π' : RationalVectorPair (Fin g') →+ ThetaGeometricPoints.Geo B}

theorem QuotientThetaModel.lin (h : QuotientThetaModel A X π) (h' : QuotientThetaModel B Y π') {φ : ThetaGeometricPoints.Geo A →+ ThetaGeometricPoints.Geo B} (k : IsAlg φ) :
    ∃ ψ : RationalVectorPair (Fin g) →ₗ[ℚ] RationalVectorPair (Fin g'), Lin₂ X.Ω Y.Ω ψ ∧ ∀ a, φ (π a) = π' (ψ a) := by
  obtain ⟨j, ⟨rfl, sg, -, U, t, u, N, hu, -, hj⟩, hπ⟩ := h.an
  obtain ⟨j', ⟨rfl, sg', ⟨k', -⟩, U', t', u', N', hu', N0, hj'⟩, hπ'⟩ := h'.an
  obtain ⟨-, m, m0, hm⟩ := h.ker
  obtain ⟨J, hJ⟩ := OpenStabilizer₃.ext_lin k ⟨U, t, fun σ => expConjugate _ _ _ _ _ σ _ hu⟩
    ⟨U', t', fun σ => expConjugate _ _ _ _ _ σ _ hu'⟩
  replace hJ := hJ e _ _ rfl rfl u u' hu hu'
  obtain ⟨P, hP⟩ := sg'.exists_equiv
  let T := N'⁻¹ * J.map e * N
  have key : ∀ a, j' (P.symm (T *ᵥ per X.Ω (re a))) = AdditiveValuedPoints.map B e rfl (φ (π a)) := fun a => by
    rw [hj', ← hP, P.apply_symm_apply, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_nonsing_inv _ (Ne.isUnit N0), Matrix.one_mul, ← mulVec_mulVec, ← hJ, ← hj, ← hπ]
    exact GeometricBaseChange.ext_map k rfl rfl _
  choose f hf using fun a => show ∃ b, re b = P.symm (T *ᵥ per X.Ω (re a)) by
    obtain ⟨n, n0, hn⟩ := WAll.exists_den a
    refine exists_re_eq_of_nsmul_mem_standardLattice (mul_ne_zero m0 n0) (k' ?_)
    rw [AddMonoidHom.mem_ker, map_nsmul, key, ← map_nsmul, ← map_nsmul, ← map_nsmul, mul_smul,
      hm _ hn, map_zero, map_zero]
  refine ⟨(AddMonoidHom.mk' f fun a b => WAll.re_inj ?_).toRatLinearMap, ⟨T, fun a => ?_⟩,
    fun a => ptMap_injective B e rfl ?_⟩
  · obtain ⟨P₀, hP₀⟩ := sg.exists_equiv
    simp only [re_add_ratVector, hf, ← hP₀, map_add, mulVec_add]
  · change per _ (re (f a)) = _
    rw [hf, ← hP, P.apply_symm_apply]
  · change _ = AdditiveValuedPoints.map B e rfl (π' (f a))
    rw [hπ', hf, key]

theorem alg_zero {φ : ThetaGeometricPoints.Geo A →+ ThetaGeometricPoints.Geo B} (k : IsAlg φ)
    (z : ∀ P, IsOfFinAddOrder P → φ P = 0) : φ = 0 := by
  have : Algebra.IsAlgebraic ℚ Qb := AlgebraicClosure.isAlgebraic ℚ
  let e : Qb →+* ℂ := (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨a⟩ := expExists K A
  obtain ⟨b⟩ := expExists F B
  obtain ⟨u, hu⟩ := a.exp (e.comp (algebraMap K Qb))
  obtain ⟨v, hv⟩ := b.exp (e.comp (algebraMap F Qb))
  obtain ⟨J, hJ⟩ := OpenStabilizer₃.ext_lin k a b
  replace hJ := hJ e _ _ rfl rfl u v hu hv
  have d := (expLattice _ _ _ _ _ _ hv).1
  have l := OpenStabilizer₃.lin_zero (expLattice _ _ _ _ _ _ hu).2 (u' := v)
    (inf_principal_eq_bot.1 (discreteTopology_subtype_iff.1 d 0 v.ker.zero_mem))
    (L := (J.map e).mulVecLin) fun x q => by
      obtain ⟨m, m₀, q⟩ := q.exists_nsmul_eq_zero
      obtain ⟨P, hP⟩ := exists_of_torsion (torsionCount_of ThetaAlgebraization.mult) rfl m₀.ne' q
      rw [mulVecLin_apply, ← hJ, ← hP, GeometricBaseChange.ext_map, z P, map_zero]
      refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, m₀, ptMap_injective A e rfl ?_⟩
      rw [map_nsmul, hP, q, map_zero]
  refine AddMonoidHom.ext fun P => ptMap_injective B e rfl ?_
  obtain ⟨x, hx⟩ := hu.surj (AdditiveValuedPoints.map A e rfl P)
  rw [← GeometricBaseChange.ext_map k rfl rfl, ← hx, hJ, ← mulVecLin_apply, l]
  simp

end ThetaUniformization.UniformizationLemmas

end
