import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.PrimeIdealZeta.IdealFactorization
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.Z
open NumberField IsDedekindDomain Filter Topology
noncomputable section

variable (K : Type) [Field K] [NumberField K]

theorem z_box {s : ℝ} (hs : 1 < s) (N : ℕ) :
    ∑ I ∈ z_ids K (Finset.range N), (Ideal.absNorm I : ℝ) ^ (-s) ≤
      ∏ v ∈ z_ps K N, ∑ k ∈ Finset.range N, ((Ideal.absNorm v.asIdeal : ℝ) ^ (-s)) ^ k := by
  classical
  set T := z_ps K N
  set x : HeightOneSpectrum (𝓞 K) → ℝ := fun v ↦ (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) with hx
  set F := (z_ids K (Finset.range N)).filter (fun I ↦ Ideal.absNorm I ≠ 0)
  have hF : ∀ I ∈ F, I ≠ 0 ∧ Ideal.absNorm I < N := by
    intro I hI
    rw [Finset.mem_filter, z_mem_ids, Finset.mem_range] at hI
    exact ⟨fun h ↦ hI.2 (by rw [h, map_zero]), hI.1⟩
  have hT : ∀ I ∈ F, ∀ v, primeIdealExponent K I v ≠ 0 → v ∈ T := fun I hI v hv ↦
    (z_mem_ps K).2 (z_e_mem K (hF I hI).1 (hF I hI).2 v hv)
  have h1 : ∑ I ∈ z_ids K (Finset.range N), (Ideal.absNorm I : ℝ) ^ (-s) =
      ∑ I ∈ F, (Ideal.absNorm I : ℝ) ^ (-s) := by
    refine (Finset.sum_filter_of_ne fun I _ h ↦ ?_).symm
    intro h0
    apply h
    rw [h0, Nat.cast_zero, Real.zero_rpow (by linarith)]
  let E : Ideal (𝓞 K) → T → ℕ := fun I v ↦ primeIdealExponent K I v
  have hE : ∀ I ∈ F, (Ideal.absNorm I : ℝ) ^ (-s) = ∏ v : T, x v ^ E I v := by
    intro I hI
    rw [z_norm_rpow K (hF I hI).1 T (hT I hI) s, ← Finset.prod_coe_sort T]
  have hinj : Set.InjOn E F := by
    intro I hI J hJ h
    rw [← z_factor K (hF I hI).1 T (hT I hI), ← z_factor K (hF J hJ).1 T (hT J hJ),
      ← Finset.prod_coe_sort T, ← Finset.prod_coe_sort T]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [show primeIdealExponent K I v = primeIdealExponent K J v from congrFun h v]
  have hsub : F.image E ⊆ Fintype.piFinset (fun _ : T ↦ Finset.range N) := by
    intro f hf
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 hf
    rw [Fintype.mem_piFinset]
    intro v
    exact Finset.mem_range.2 (z_e_lt K (hF I hI).1 (hF I hI).2 v)
  rw [h1, Finset.sum_congr rfl hE, ← Finset.prod_coe_sort T, Finset.prod_univ_sum,
    ← Finset.sum_image (f := fun f : T → ℕ ↦ ∏ v : T, x v ^ f v) hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)

end
end AbsoluteGrothendieck.DegreeOnePrimeRigidity.Z
