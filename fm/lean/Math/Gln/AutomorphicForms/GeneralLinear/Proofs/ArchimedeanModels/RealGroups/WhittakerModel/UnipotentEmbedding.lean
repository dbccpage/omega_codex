import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.Admissibility.Embeddings

open Complex Matrix MeasureTheory RamanujanSelberg

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerNonvanishing₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.SymmetricFunctions GeneralLinearForms.WhittakerRays GeneralLinearForms.Proofs₂.AdmissibilityTransfer

section pure
variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ} (e : R →ₙ+* S)

theorem emb_entry (y : GL (Fin n) R) (a b : Fin n) : (emb e y).val a b = (if a = b then 1 else 0) + e (y.val a b - if a = b then 1 else 0) := by
  rw [emb_val]; simp [Matrix.one_apply]

theorem emb_uni {y : GL (Fin n) R} (hy : Uni y) : Uni (emb e y) := fun a b hab => by
  rw [emb_entry, hy a b hab]; simp

theorem emb_sup (y : GL (Fin n) R) : sup 0 (emb e y) = e (sup 0 y) := by
  unfold sup
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with h
  · have : a ≠ b := fun hh => by subst hh; omega
    rw [emb_entry]; simp [this]
  · simp

theorem mem_subgroup_one_of_unipotent {y : GL (Fin n) R} (hy : Uni y) : IsUnipotentTrivialColumns₂ 1 y := ⟨hy, fun a b hb hab => by
  rw [hy a b (by rw [Fin.le_def]; omega), if_neg hab]⟩
end pure

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

theorem psi_superdiagonal_placeEmbedding (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (y : GL (Fin n) 𝕜) :
    RankinSelbergDefinitions.psi (algebraMap k (Ad k) 1 * sup 0 (jA A i y : G k n)) = ek (sup 0 y) := by
  classical
  have : sup 0 (jA A i y : G k n) = infiniteInclusion (A.s i (sup 0 y)) := by
    change sup 0 (emb infiniteInclusion (emb (A.s i) y)) = _
    rw [emb_sup, emb_sup]
  rw [this, map_one, one_mul, A.psi]
  change ∏ j, ek (A.E (A.E.symm (Pi.single i (sup 0 y))) j) = _
  rw [RingEquiv.apply_symm_apply, Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj, ek]
  · simp

theorem embedding_mem_subgroup_one_of_unipotent (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) {y : GL (Fin n) 𝕜} (hy : Uni y) : IsUnipotentTrivialColumns₂ 1 (jA A i y : G k n) :=
  mem_subgroup_one_of_unipotent (emb_uni infiniteInclusion (emb_uni (A.s i) hy))

end GeneralLinearForms.Proofs₂.WhittakerNonvanishing₂
