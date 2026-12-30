import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.PrimeIdealZeta.DedekindZeta
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.Z
open NumberField IsDedekindDomain Filter Topology
noncomputable section

variable (K : Type) [Field K] [NumberField K]

theorem z_fin (t : Finset ℕ) : {I : Ideal (𝓞 K) | Ideal.absNorm I ∈ t}.Finite :=
  Set.Finite.preimage' (s := (t : Set ℕ)) t.finite_toSet
    (fun n _ ↦ Ideal.finite_setOfPred_absNorm_eq n)

def z_ids (t : Finset ℕ) : Finset (Ideal (𝓞 K)) := (z_fin K t).toFinset

theorem z_mem_ids {t : Finset ℕ} {I : Ideal (𝓞 K)} : I ∈ z_ids K t ↔ Ideal.absNorm I ∈ t := by
  simp [z_ids]

theorem z_sum_ids (s : ℝ) (t : Finset ℕ) :
    ∑ I ∈ z_ids K t, (Ideal.absNorm I : ℝ) ^ (-s) =
      ∑ n ∈ t, (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) * (n : ℝ) ^ (-s) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun I : Ideal (𝓞 K) ↦ Ideal.absNorm I) (t := t)
    (fun I hI ↦ (z_mem_ids K).1 hI)]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have h1 : ∑ I ∈ z_ids K t with Ideal.absNorm I = n, (Ideal.absNorm I : ℝ) ^ (-s) =
      ∑ I ∈ z_ids K t with Ideal.absNorm I = n, (n : ℝ) ^ (-s) :=
    Finset.sum_congr rfl fun I hI ↦ by rw [(Finset.mem_filter.1 hI).2]
  have hc : (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}) =
      (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset.card :=
    Nat.card_eq_card_finite_toFinset _
  have hc2 : (z_ids K t).filter (fun I ↦ Ideal.absNorm I = n) =
      (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset := by
    ext I
    simp only [Finset.mem_filter, z_mem_ids, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · exact fun h ↦ h.2
    · intro h
      exact ⟨h ▸ hn, h⟩
  rw [h1, Finset.sum_const, nsmul_eq_mul, hc, hc2]

theorem z_sum_le {s : ℝ} (hs : 1 < s) (F : Finset (Ideal (𝓞 K))) :
    ∑ I ∈ F, (Ideal.absNorm I : ℝ) ^ (-s) ≤ realDedekindZetaSum K s := by
  classical
  calc ∑ I ∈ F, (Ideal.absNorm I : ℝ) ^ (-s)
      ≤ ∑ I ∈ z_ids K (F.image fun I ↦ Ideal.absNorm I), (Ideal.absNorm I : ℝ) ^ (-s) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun I hI ↦ (z_mem_ids K).2 (Finset.mem_image_of_mem _ hI)) (fun _ _ _ ↦ by positivity)
    _ = _ := z_sum_ids K s _
    _ ≤ realDedekindZetaSum K s := (z_summable K hs).sum_le_tsum _ (fun n _ ↦ z_nonneg K s n)

theorem realDedekindZetaSum_le_of_partial_sums {s c : ℝ}
    (h : ∀ N : ℕ, ∑ I ∈ z_ids K (Finset.range N), (Ideal.absNorm I : ℝ) ^ (-s) ≤ c) :
    realDedekindZetaSum K s ≤ c :=
  Real.tsum_le_of_sum_range_le (fun n ↦ z_nonneg K s n) fun N ↦ by
    rw [← z_sum_ids]; exact h N

theorem z_prime_sum_le {s : ℝ} (hs : 1 < s) (U : Finset (HeightOneSpectrum (𝓞 K))) :
    ∑ v ∈ U, (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) ≤ realDedekindZetaSum K s := by
  classical
  calc _ = ∑ I ∈ U.image (fun v ↦ v.asIdeal), (Ideal.absNorm I : ℝ) ^ (-s) :=
        (Finset.sum_image fun v _ w _ h ↦ HeightOneSpectrum.ext h).symm
    _ ≤ _ := z_sum_le K hs _

theorem z_prime_summable {s : ℝ} (hs : 1 < s) :
    Summable fun v : HeightOneSpectrum (𝓞 K) ↦ (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) :=
  summable_of_sum_le (fun _ ↦ by positivity) (z_prime_sum_le K hs)

end
end AbsoluteGrothendieck.DegreeOnePrimeRigidity.Z
