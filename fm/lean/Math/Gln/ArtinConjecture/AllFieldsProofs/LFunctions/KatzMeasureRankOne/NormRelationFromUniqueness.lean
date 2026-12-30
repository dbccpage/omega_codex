import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRankOne.TwistedTrivialMeasure
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsLemmas.KatzNormRamifiedPlaces
open ArtinSoluble ArtinSoluble.Z Polynomial Filter Pointwise

theorem katzNormRelationSigma_of_uniqueness (U : ArtinAllFieldsProofs.C.KatzMeasureRankOne.UniqueF) : ArtinAllFieldsProofs.C.KatzMeasureRankOne.KatzNormRelationSigma := by
  unfold ArtinAllFieldsProofs.C.KatzMeasureRankOne.KatzNormRelationSigma
  intro p _ B hs Z llc hT hA hD π S h1 le m v hv φ hφ f hf
  obtain ⟨χ, a⟩ := hA B.ι π h1
  obtain ⟨π₀, g0, triv⟩ := hT llc π h1
  have m' := isModulus_union m (isFinPl_primeOf π.G v)
  have fR := isFinPl_ram a
  have eq : ∀ S', B.IsModulus false π.G S' (B.P false) → ∀ f', IsFn π.G S' f' →
      B.katz false π S' f' = B.katz false π₀ (S' ∪ Ram π.G χ) (χ * f') := fun S' mS f' hf' =>
    (U B hs Z llc hT hA hD π S' h1 le mS _ (moved_isKatz Z le h1 a g0 triv mS) f' hf').symm
  have hp := char_ne_p m hv
  have hsh : ∀ i : ℕ, IsFn π.G S fun g => f (φ ^ i * g) := fun i => isFn_shift hf (pow_mem hφ.1 i)
  rw [eq _ m' f (isFn_mono hf Set.subset_union_left), Finset.sum_congr rfl fun i _ => by rw [eq _ m _ (hsh i)], h1]
  by_cases hr : v ∈ Ram π.G χ
  · have he : π.euler (π.pl v) = 1 := (a.loc hp).2.2 fun u =>
      hr.elim fun i h => h.2.2 ((a.loc hp).1.1 u i h.1 h.2.1)
    have es : S ∪ primeOf π.G v ∪ Ram π.G χ = S ∪ Ram π.G χ := by
      refine Set.Subset.antisymm ?_ (Set.union_subset_union_left _ Set.subset_union_left)
      rintro w ((h | ⟨g, hg, rfl⟩) | h)
      · exact Or.inl h
      · exact Or.inr (fR.stable g hg v hr)
      · exact Or.inr h
    rw [es, Finset.sum_range_succ, Finset.sum_range_one]
    simp [Form.H, he, coeff_one]
  · have u : π.Unr v := (a.loc hp).1.2 fun i hi iv => by_contra fun ne => hr ⟨i, hi, iv, ne⟩
    have mR := isModulus_union m fR
    have hn := Z.norm π₀ (S ∪ Ram π.G χ) triv (g0.trans_le le) (by rw [g0]; exact mR) v (fun h => h.elim hv hr) φ
      (by rw [g0]; exact hφ) (χ * f) (by rw [g0]; exact isFn_mul a.char hf)
    have es : S ∪ primeOf π.G v ∪ Ram π.G χ = S ∪ Ram π.G χ ∪ primeOf π₀.G v := by
      rw [g0, Set.union_right_comm]
    have K := Z.isKatz π₀ _ triv (g0.trans_le le) (by rw [g0]; exact mR)
    have hc := katz_congr K (f := fun g => (χ * f) (φ ^ 1 * g)) (f' := χ φ • (χ * fun g => f (φ ^ 1 * g)))
      (by rw [g0]; exact isFn_shift (isFn_mul a.char hf) (pow_mem hφ.1 1))
      (by rw [g0]; exact isFn_smul (isFn_mul a.char (hsh 1)) (χ φ))
      (fun g hg => by rw [g0] at hg; simp [a.char.mul φ hφ.1 g hg, mul_assoc])
    rw [es, hn, triv_H triv, (a.loc hp).2.1 u φ hφ, triv.1]
    simp only [Finset.sum_range_succ, Base.katz] at hc ⊢
    rw [hc, map_smul]
    simp [coeff_one, coeff_X]
    rfl

end ArtinAllFieldsLemmas.KatzNormRamifiedPlaces
