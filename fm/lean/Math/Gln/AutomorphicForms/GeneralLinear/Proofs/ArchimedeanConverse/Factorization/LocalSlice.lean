import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Factorization.AdelicDecomposition
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.PartialFourier.SchwartzSection

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FactorizationKernelMean
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

open GeneralLinearForms.Proofs₂.ScalarLocalEmbedding (map_partialDiagonal det_partialDiagonal_fin_one map_det' partialDiagonal_unit_one)
open GeneralLinearForms.Proofs₂.TranslateSumWhittakerCoefficient (unipotent_archEmbed superdiagonal_archEmbed)
open GeneralLinearForms.Proofs₂.GodementJacquetCoefficients (continuous_place_embedding)

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem sup_one {R : Type} [CommRing R] (p : ℕ) : SymmetricFunctions.sup p (1 : GL (Fin n) R) = 0 := by
  unfold SymmetricFunctions.sup
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  split_ifs with h
  · rw [Units.val_one, Matrix.one_apply_ne]
    intro e; subst e; omega
  · rfl

theorem superdiagonal_realEmbed (hm : St_mat) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (τ : k →+* ℂ) (y : GL (Fin n) ℝ) (p : ℕ) : SymmetricFunctions.sup p (A.infinitePlaceEmbedding₃ τ y) = A.s τ (SymmetricFunctions.sup p y) := by
  refine A.E.injective (funext fun i => ?_)
  have e : SymmetricFunctions.sup p (A.gI i (A.infinitePlaceEmbedding₃ τ y)) = ((Pi.evalRingHom (fun _ : k →+* ℂ => ℝ) i).comp A.E.toRingHom) (SymmetricFunctions.sup p (A.infinitePlaceEmbedding₃ τ y)) :=
    (((hm (EE k) n).map _ _).2.2.2 (A.infinitePlaceEmbedding₃ τ y)).2.1 p
  have e' : A.E (SymmetricFunctions.sup p (A.infinitePlaceEmbedding₃ τ y)) i = SymmetricFunctions.sup p (A.gI i (A.infinitePlaceEmbedding₃ τ y)) := e.symm
  rw [e', realComponent_realEmbed, E_s]
  split_ifs
  · rfl
  · exact sup_one p

theorem unipotent_realEmbed (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (τ : k →+* ℂ) {y : GL (Fin n) ℝ} (h : Uni y) : Uni (A.infinitePlaceEmbedding₃ τ y) := fun a b c => by
  rw [realEmbed_val, Matrix.sub_apply, h a b c, Matrix.one_apply, Matrix.one_apply, sub_self, map_zero, add_zero]

theorem unipotent_placeEmbed (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (τ : k →+* ℂ) {y : GL (Fin n) ℝ} (h : Uni y) : Uni (jA A τ y : G k n) := unipotent_archEmbed (unipotent_realEmbed A τ h)

theorem psi_superdiagonal_placeEmbed (K : AdelicBasicFacts) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (τ : k →+* ℂ) (y : GL (Fin n) ℝ) :
    psi (algebraMap k _ (1 : k) * SymmetricFunctions.sup 0 (jA A τ y : G k n)) = ek (((1 : ℤ) : ℝ) * SymmetricFunctions.sup 0 y) := by
  have : SymmetricFunctions.sup 0 (jA A τ y : G k n) = infiniteInclusion (A.s τ (SymmetricFunctions.sup 0 y)) := by
    show SymmetricFunctions.sup 0 (jE (A.infinitePlaceEmbedding₃ τ y) : G k n) = _
    rw [superdiagonal_archEmbed K.bas K.cmp K.mat, superdiagonal_realEmbed K.mat]
  rw [this, map_one, one_mul, A.psi, Finset.prod_eq_single τ]
  · rw [E_s, if_pos rfl]; simp
  · intro i _ hi
    rw [E_s, if_neg hi, GeneralLinearForms.Proofs₂.PartialFourierTriangularInversion.addChar_zero₃]
  · simp

theorem exists_jA_dia_eq_dia (hc : St_cmp) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (τ : k →+* ℂ) (z : ℝˣ) : ∃ z' : (Ad k)ˣ, ∀ n : ℕ, (jA A τ (blockScalarDiagonal n z) : G k n) = blockScalarDiagonal n z' := by
  obtain ⟨z', h0, h1⟩ := exists_idele_with_components hc ∅ (GeneralLinearGroup.det (A.infinitePlaceEmbedding₃ τ (blockScalarDiagonal 1 z) : GL (Fin 1) (EE k))) fun _ => 1
  refine ⟨z', fun n => (hc k n).ext _ _ (ext_realComponent A fun i => ?_) fun v => ?_⟩
  · rw [ginf_jA_eq_jI hc, realComponent_realEmbed, archComponent_scalar, h0]
    have e : A.gI i (blockScalarDiagonal n (GeneralLinearGroup.det (A.infinitePlaceEmbedding₃ τ (blockScalarDiagonal 1 z) : GL (Fin 1) (EE k))) : GL (Fin n) (EE k)) = blockScalarDiagonal n (Units.map _ _) := map_partialDiagonal _ _ _ _
    rw [e, map_det']
    have e2 : GeneralLinearGroup.map ((Pi.evalRingHom (fun _ : k →+* ℂ => ℝ) i).comp A.E.toRingHom) (A.infinitePlaceEmbedding₃ τ (blockScalarDiagonal 1 z) : GL (Fin 1) (EE k)) = A.gI i (A.infinitePlaceEmbedding₃ τ (blockScalarDiagonal 1 z)) := rfl
    rw [e2, realComponent_realEmbed]
    split_ifs
    · rw [det_partialDiagonal_fin_one]
    · rw [map_one, partialDiagonal_unit_one]
  · rw [localComponent_placeEmbed hc, localComponent_scalar₄, h1]; simp [partialDiagonal_unit_one]

section
variable [IsTotallyReal k] [AdeleTopologyProperties k]

theorem slice (K : AdelicBasicFacts) (hC : EisensteinSums.MirabolicCoefficientProperties) (h1 : MirabolicExpansion.St_co1) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (τ : k →+* ℂ) {ω : (Ad k)ˣ → ℂ} {Θ : G k n → ℂ} (hc : Continuous Θ) (hi : IsInvariantRationalUnipotentFromRow n Θ)
    (hz : ∀ z g, Θ (blockScalarDiagonal n z * g) = ω z * Θ g) {g : G k n} (hg : gA A τ g = 1) :
    Continuous (fun t => co 1 0 Θ (g * jA A τ t)) ∧
    (∀ y t, Uni y → co 1 0 Θ (g * jA A τ (y * t)) = ek (((1 : ℤ) : ℝ) * SymmetricFunctions.sup 0 y) * co 1 0 Θ (g * jA A τ t)) ∧
    ∃ ω' : ℝˣ → ℂ, ∀ z t, co 1 0 Θ (g * jA A τ (blockScalarDiagonal n z * t)) = ω' z * co 1 0 Θ (g * jA A τ t) := by
  have H := hC k n 1 Θ n hc hi 0 (Nat.zero_le _)
  refine ⟨H.1.comp (continuous_const.mul (continuous_place_embedding A τ)), fun y t hy => ?_, ?_⟩
  · rw [map_mul, ← mul_assoc, comm_at K.cmp A hg, mul_assoc, H.2.2.1 _ _ (((K.mat _ _).z0 _).2.2.1.1 (unipotent_placeEmbed A τ hy)), psi_superdiagonal_placeEmbed K]
  · choose z' hz' using exists_jA_dia_eq_dia K.cmp A τ
    refine ⟨fun z => ω (z' z), fun z t => ?_⟩
    rw [map_mul, ← mul_assoc, comm_at K.cmp A hg, mul_assoc, hz', (h1 k n 1).cen 0 Θ _ _ (hz _)]

end

end GeneralLinearForms.Proofs₂.FactorizationKernelMean
