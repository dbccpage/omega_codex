import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.OnePlaceZetaIntegrals.EntireContinuation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.Unitarity.CentralCharacter
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.AdelicComparison.EnumerationOfPlaces

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.InvariantInnerProductCoefficients
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.DeepCharacters GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

theorem out {H Γ : Type} [Group H] [Group Γ] (F : ι → Γ →* H) (hF : ∀ i j, i ≠ j → ∀ x y, Commute (F i x) (F j y)) (i : ι) (x : ι → Γ) :
    ∀ l : List ι, l.Nodup → (l.map fun j => F j (x j)).prod = (if i ∈ l then F i (x i) else 1) * (l.map fun j => F j (Function.update x i 1 j)).prod := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons j l ih =>
    intro hl
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ih hl.2]
    by_cases hj : j = i
    · subst hj
      rw [if_neg hl.1, if_pos List.mem_cons_self, Function.update_self, map_one, one_mul]
    · rw [Function.update_of_ne hj]
      by_cases hi : i ∈ l
      · rw [if_pos hi, if_pos (List.mem_cons_of_mem _ hi), ← mul_assoc, (hF j i hj (x j) (x i)).eq, mul_assoc]
      · rw [if_neg hi, if_neg (by simp [hi, Ne.symm hj]), one_mul, one_mul]

def ElementFromParts (A : UniformInfinitePlaces k 𝕜 ι) (x : ι → GL (Fin n) 𝕜) : GL (Fin n) (RankinSelbergDefinitions.EE k) := ((Finset.univ : Finset ι).toList.map fun j => A.infinitePlaceEmbedding₃ j (x j)).prod
def yy (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (x : ι → GL (Fin n) 𝕜) : GL (Fin n) (RankinSelbergDefinitions.EE k) := ElementFromParts A (Function.update x i 1)

theorem productEmbedding_eq_elementFromParts (A : UniformInfinitePlaces k 𝕜 ι) (x : ι → GL (Fin n) 𝕜) : pj A x = jE (ElementFromParts A x) := by
  unfold pj ElementFromParts
  rw [map_list_prod, List.map_map]
  rfl

theorem elementFromParts_eq_mul (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (x : ι → GL (Fin n) 𝕜) : ElementFromParts A x = A.infinitePlaceEmbedding₃ i (x i) * yy A i x := by
  unfold yy ElementFromParts
  rw [out (fun j => A.infinitePlaceEmbedding₃ j) (fun a b hab u v => GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.placeEmbedding_comm A hab u v) i x _ (Finset.nodup_toList _), if_pos (by simp)]

theorem yy_eq_of_eq_off_index (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (x x' : ι → GL (Fin n) 𝕜) (h : ∀ j, j ≠ i → x j = x' j) : yy A i x = yy A i x' := by
  unfold yy
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_of_ne hj, h j hj]

theorem placeComponent_complement_eq_one (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (x : ι → GL (Fin n) 𝕜) : A.gI i (yy A i x) = 1 := by
  unfold yy ElementFromParts
  rw [map_list_prod, List.map_map]
  apply List.prod_eq_one
  intro u hu
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hu
  show A.gI i (A.infinitePlaceEmbedding₃ j (Function.update x i 1 j)) = 1
  rw [GeneralLinearForms.Proofs₂.UnitarityCentralCharacter.gI_jI_eq_ite]
  by_cases hj : i = j
  · subst hj; simp
  · rw [if_neg hj]

theorem commute_archPlaceEmbedding_complement (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (u : GL (Fin n) 𝕜) (x : ι → GL (Fin n) 𝕜) : Commute (A.infinitePlaceEmbedding₃ i u) (yy A i x) := by
  unfold yy ElementFromParts
  apply Commute.list_prod_right
  intro v hv
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hv
  by_cases hj : i = j
  · subst hj; simp
  · exact GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.placeEmbedding_comm A hj _ _

theorem productEmbedding_eq_mul_complement (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (x : ι → GL (Fin n) 𝕜) : (pj A x : G k n) = jA A i (x i) * jE (yy A i x) := by
  rw [productEmbedding_eq_elementFromParts, elementFromParts_eq_mul A i, map_mul]; rfl

theorem productEmbedding_inv (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (x : ι → GL (Fin n) 𝕜) : (pj A x : G k n)⁻¹ = jA A i (x i)⁻¹ * jE (yy A i x)⁻¹ := by
  rw [productEmbedding_eq_elementFromParts, elementFromParts_eq_mul A i, (commute_archPlaceEmbedding_complement A i _ x).eq, ← map_inv, _root_.mul_inv_rev, map_mul, ← map_inv (A.infinitePlaceEmbedding₃ i)]; rfl

theorem productEmbedding_one (A : UniformInfinitePlaces k 𝕜 ι) : (pj A (1 : ι → GL (Fin n) 𝕜) : G k n) = 1 := by
  unfold pj
  apply List.prod_eq_one
  intro u hu
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hu
  simp

theorem continuous_YY (A : UniformInfinitePlaces k 𝕜 ι) : Continuous (ElementFromParts A : (ι → GL (Fin n) 𝕜) → GL (Fin n) (RankinSelbergDefinitions.EE k)) := by
  unfold ElementFromParts
  apply continuous_list_prod
  intro j _
  exact (GeneralLinearForms.Proofs₂.AdelicIteratedConvolution.placeInclusion_continuous A j).comp (continuous_apply j)

end GeneralLinearForms.Proofs₂.InvariantInnerProductCoefficients
