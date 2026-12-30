import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.SpectralNorms.Statement

namespace AbsoluteGrothendieck.PadicGaloisTowers.SpectralNorms

universe u

noncomputable section

variable (p : ℕ) [hp : Fact (Nat.Prime p)]

def absoluteValueOfRingHom₂ {E : Type*} [Field E] (g : E →+* ℂ_[p]) : AbsoluteValue E ℝ where
  toFun y := ‖g y‖
  map_mul' a b := by simp only [map_mul, norm_mul]
  nonneg' _ := norm_nonneg _
  eq_zero' a := by simp only [norm_eq_zero, map_eq_zero]
  add_le' a b := by simp only [map_add]; exact norm_add_le _ _

theorem spectralNorm_eq_norm_map_of_complete {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] {E : Type*} [Field E] [Algebra K E] [Algebra.IsAlgebraic K E]
    (ι : E →+* ℂ_[p]) (hι : ∀ k : K, ‖ι (algebraMap K E k)‖ = ‖k‖) (x : E) :
    spectralNorm K E x = ‖ι x‖ :=
  (spectralNorm_unique_field_norm_ext (f := absoluteValueOfRingHom₂ p ι) hι x).symm

theorem inv_prime_mem_subfield {S : Type*} [SetLike S ℂ_[p]] [SubfieldClass S ℂ_[p]] (F : S) :
    ((p : ℂ_[p]))⁻¹ ∈ F :=
  inv_mem (natCast_mem F p)

theorem norm_prime_padicComplex₉ : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) p, norm_algebraMap', Padic.norm_p]

theorem one_lt_norm_inv_prime₂ : 1 < ‖((p : ℂ_[p]))⁻¹‖ := by
  rw [norm_inv, norm_prime_padicComplex₉, inv_inv]
  exact_mod_cast hp.out.one_lt

abbrev subfieldNontriviallyNormedField₃ {S : Type*} [SetLike S ℂ_[p]] [SubfieldClass S ℂ_[p]] (F : S) :
    NontriviallyNormedField F :=
  { (inferInstance : NormedField F) with non_trivial := ⟨⟨_, inv_prime_mem_subfield p F⟩, one_lt_norm_inv_prime₂ p⟩ }

theorem spectralNormEmbeddingEq_holds : spectralNormEmbeddingEq.{u} p := by
  intro F hF E _ _ _ ι x
  let : NontriviallyNormedField F := subfieldNontriviallyNormedField₃ p F
  have : CompleteSpace F := hF.completeSpace_coe
  have : IsUltrametricDist F := IsUltrametricDist.subtype _
  exact spectralNorm_eq_norm_map_of_complete p ι.toRingHom (fun k => by
    show ‖ι (algebraMap F E k)‖ = ‖k‖
    rw [ι.commutes]; rfl) x

theorem spectralNorm_intermediateField_eq_norm : spectralNormIntermediateFieldEq p := by
  intro F hF E _ x
  exact spectralNormEmbeddingEq_holds p F hF E (IsScalarTower.toAlgHom F E ℂ_[p]) x

theorem isClosed_finite_intermediateField : finiteIntermediateFieldClosed p := by
  intro F hF E _
  let : NontriviallyNormedField F := subfieldNontriviallyNormedField₃ p F
  have : CompleteSpace F := hF.completeSpace_coe
  have : ContinuousSMul F ℂ_[p] := ⟨by
    show Continuous fun q : F × ℂ_[p] => (q.1 : ℂ_[p]) * q.2
    exact (continuous_subtype_val.comp continuous_fst).mul continuous_snd⟩
  let s : Submodule F ℂ_[p] := Subalgebra.toSubmodule E.toSubalgebra
  have : FiniteDimensional F s := (inferInstance : FiniteDimensional F E)
  exact s.closed_of_finiteDimensional

end

end AbsoluteGrothendieck.PadicGaloisTowers.SpectralNorms
