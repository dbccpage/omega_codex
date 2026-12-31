import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.MatrixCoefficients
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Adeles.IntegralClopen
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.PairingAndZeta.SecondBlockBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetCoefficients
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

theorem s_mul (A : UniformInfinitePlaces k 𝕜 ι) {i j : ι} (h : i ≠ j) (a b : 𝕜) : A.s i a * A.s j b = 0 := by
  show A.E.symm (Pi.single i a) * A.E.symm (Pi.single j b) = 0
  have : (Pi.single i a * Pi.single j b : ι → 𝕜) = 0 := by
    funext l
    simp only [Pi.mul_apply, Pi.single_apply, Pi.zero_apply]
    split_ifs <;> simp_all
  rw [← map_mul, this, map_zero]

theorem placeEmbedding_comm (A : UniformInfinitePlaces k 𝕜 ι) {i j : ι} (h : i ≠ j) (x y : GL (Fin n) 𝕜) : Commute (A.infinitePlaceEmbedding₃ i x) (A.infinitePlaceEmbedding₃ j y) := by
  have key : ∀ {i j : ι}, i ≠ j → ∀ X Y : Matrix (Fin n) (Fin n) 𝕜, X.map (A.s i) * Y.map (A.s j) = 0 := by
    intro i j h X Y
    refine Matrix.ext fun a b => ?_
    simp [Matrix.mul_apply, s_mul A h]
  refine Units.ext ?_
  show (1 + (x.val - 1).map (A.s i)) * (1 + (y.val - 1).map (A.s j)) = (1 + (y.val - 1).map (A.s j)) * (1 + (x.val - 1).map (A.s i))
  rw [mul_add, add_mul, add_mul, mul_add, add_mul, add_mul, key h, key h.symm]
  simp only [one_mul, mul_one]; abel

theorem commute_place_embedding (A : UniformInfinitePlaces k 𝕜 ι) {i j : ι} (h : i ≠ j) (x y : GL (Fin n) 𝕜) : Commute (jA A i x) (jA A j y) :=
  (placeEmbedding_comm A h x y).map jE

theorem pw (A : UniformInfinitePlaces k 𝕜 ι) : Pairwise fun i j : ι => ∀ x y : GL (Fin n) 𝕜, Commute (jA A i x) (jA A j y) := fun _ _ h x y => commute_place_embedding A h x y

def pjH (A : UniformInfinitePlaces k 𝕜 ι) : (ι → GL (Fin n) 𝕜) →* G k n :=
  MonoidHom.noncommPiCoprod (fun i => jA A i) (pw A)

theorem productEmbedding_eq_hom (A : UniformInfinitePlaces k 𝕜 ι) (x : ι → GL (Fin n) 𝕜) : pj A x = pjH A x := by
  have := Finset.noncommProd_toFinset (Finset.univ : Finset ι).toList (fun i => jA A i (x i))
    (fun a _ b _ hab => commute_place_embedding A hab _ _) (Finset.nodup_toList _)
  rw [pj, ← this]
  simp only [Finset.toList_toFinset]
  rfl

theorem prod_place_embedding_inv (A : UniformInfinitePlaces k 𝕜 ι) (x : ι → GL (Fin n) 𝕜) : (pj A x)⁻¹ = pj A x⁻¹ := by rw [productEmbedding_eq_hom, productEmbedding_eq_hom, map_inv]
theorem prod_place_embedding_one (A : UniformInfinitePlaces k 𝕜 ι) : pj A (1 : ι → GL (Fin n) 𝕜) = 1 := by rw [productEmbedding_eq_hom, map_one]
theorem prod_place_embedding_mul_mulSingle (A : UniformInfinitePlaces k 𝕜 ι) (g : ι → GL (Fin n) 𝕜) (i : ι) (x : GL (Fin n) 𝕜) :
    pj A (g * MonoidHom.mulSingle (fun _ : ι => GL (Fin n) 𝕜) i x) = pj A g * jA A i x := by
  rw [productEmbedding_eq_hom, productEmbedding_eq_hom, map_mul, MonoidHom.mulSingle_apply]
  exact congrArg _ (MonoidHom.noncommPiCoprod_mulSingle (fun i => jA A i) (hcomm := pw A) i x)

theorem cont_emb {R S : Type} [CommRing R] [CommRing S] [TopologicalSpace R] [TopologicalSpace S] [IsTopologicalRing R] [IsTopologicalRing S]
    (φ : R →ₙ+* S) (h : Continuous φ) : Continuous (emb φ : GL (Fin n) R → GL (Fin n) S) := by
  unfold emb
  refine Continuous.units_map _ ?_
  show Continuous fun g : Matrix (Fin n) (Fin n) R => (1 + (g - 1).map φ : Matrix (Fin n) (Fin n) S)
  exact continuous_const.add ((continuous_id.sub continuous_const).matrix_map h)

theorem continuous_place_embedding (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) : Continuous (jA A i : GL (Fin n) 𝕜 → G k n) := by
  have h : Continuous (fun x : 𝕜 => (Pi.single i x : ι → 𝕜)) := by
    refine continuous_pi fun l => ?_
    by_cases h : l = i
    · subst h; simp only [Pi.single_eq_same]; exact continuous_id
    · simpa [Pi.single_apply, h] using continuous_const
  exact (cont_emb infiniteInclusion GeneralLinearForms.Proofs₂.AdeleNormBasics.continuous_einf).comp (cont_emb (A.s i) (A.conti.comp h))

theorem continuous_prod_place_embedding (A : UniformInfinitePlaces k 𝕜 ι) : Continuous (pj A : (ι → GL (Fin n) 𝕜) → G k n) :=
  continuous_list_prod _ fun i _ => (continuous_place_embedding A i).comp (continuous_apply i)
end GeneralLinearForms.Proofs₂.GodementJacquetCoefficients
