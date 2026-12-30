import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.OrthonormalBases.CompletionCoordinates

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases

open Filter Topology

section Ultra

variable {L : Type*} [NormedField L] [IsUltrametricDist L]

theorem norm_sum_eq_max_of_distinct_norms {ι : Type*} [DecidableEq ι] (y : ι → L) (s : Finset ι)
    (hy : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → y i ≠ 0 → y j ≠ 0 → ‖y i‖ ≠ ‖y j‖) :
    (∀ i ∈ s, y i = 0) ∨ ∃ j ∈ s, ‖∑ i ∈ s, y i‖ = ‖y j‖ ∧ ∀ i ∈ s, ‖y i‖ ≤ ‖y j‖ := by
  induction s using Finset.induction_on with
  | empty => left; simp
  | insert a s ha ih =>
    have hy' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → y i ≠ 0 → y j ≠ 0 → ‖y i‖ ≠ ‖y j‖ :=
      fun i hi j hj => hy i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    by_cases hall : ∀ i ∈ s, y i = 0
    · have h0 : ∑ i ∈ s, y i = 0 := Finset.sum_eq_zero hall
      by_cases hya : y a = 0
      · left; exact Finset.forall_mem_insert _ _ _ |>.2 ⟨hya, hall⟩
      · right
        refine ⟨a, Finset.mem_insert_self _ _, by rw [Finset.sum_insert ha, h0, add_zero], ?_⟩
        rw [Finset.forall_mem_insert]
        exact ⟨le_rfl, fun i hi => by rw [hall i hi, norm_zero]; exact norm_nonneg _⟩
    · rcases ih hy' with h | ⟨j, hj, hs, hle⟩
      · exact absurd h hall
      have hyj : y j ≠ 0 := by
        intro hyj; apply hall; intro i hi
        have := hle i hi; rw [hyj, norm_zero] at this; exact norm_le_zero_iff.mp this
      right
      by_cases hya : y a = 0
      · refine ⟨j, Finset.mem_insert_of_mem hj, by rw [Finset.sum_insert ha, hya, zero_add]; exact hs, ?_⟩
        rw [Finset.forall_mem_insert]
        exact ⟨by rw [hya, norm_zero]; exact norm_nonneg _, hle⟩
      have hne : ‖y a‖ ≠ ‖∑ i ∈ s, y i‖ := by
        rw [hs]; exact hy a (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
          (fun h => ha (h ▸ hj)) hya hyj
      have hmax := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne
      rw [hs] at hmax
      rcases le_total ‖y a‖ ‖y j‖ with hl | hl
      · refine ⟨j, Finset.mem_insert_of_mem hj, by rw [Finset.sum_insert ha, hmax, max_eq_right hl], ?_⟩
        rw [Finset.forall_mem_insert]; exact ⟨hl, hle⟩
      · refine ⟨a, Finset.mem_insert_self _ _, by rw [Finset.sum_insert ha, hmax, max_eq_left hl], ?_⟩
        rw [Finset.forall_mem_insert]; exact ⟨le_rfl, fun i hi => (hle i hi).trans hl⟩

theorem normSumEqMaxOfDistinct_thm : normSumEqMaxOfDistinct L := by
  intro F n x hx f hf
  set y : Fin n → L := fun i => f i * x i with hydef
  have hy : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ j ∈ (Finset.univ : Finset (Fin n)),
      i ≠ j → y i ≠ 0 → y j ≠ 0 → ‖y i‖ ≠ ‖y j‖ := by
    intro i _ j _ hij hyi _ heq
    have hfi : f i ≠ 0 := left_ne_zero_of_mul hyi
    apply hx i j hij (f j * (f i)⁻¹) (F.mul_mem (hf j) (F.inv_mem (hf i)))
    simp only [hydef, norm_mul] at heq
    rw [norm_mul, norm_inv]
    have hfi' : ‖f i‖ ≠ 0 := norm_ne_zero_iff.mpr hfi
    field_simp
    linarith [heq]
  rcases norm_sum_eq_max_of_distinct_norms y Finset.univ hy with h | ⟨j, _, hs, hle⟩
  · have h' : ∀ i, f i * x i = 0 := fun i => h i (Finset.mem_univ i)
    change ‖∑ i, y i‖ = ⨆ i, ‖y i‖
    rw [Finset.sum_eq_zero h]
    simp [hydef, h']
  · have : Nonempty (Fin n) := ⟨j⟩
    change ‖∑ i, y i‖ = ⨆ i, ‖y i‖
    apply le_antisymm
    · rw [hs]; exact le_ciSup (f := fun i => ‖y i‖) (Set.finite_range _).bddAbove j
    · exact ciSup_le (fun i => (hle i (Finset.mem_univ i)).trans hs.symm.le)

theorem orthonormalBaseExtension_thm : orthonormalBaseExtension L := by
  classical
  intro K F hKF n vp hd ι e c he hO s la hla o ho
  have hc : 0 ≤ c := nonneg_of_orthonormalUpToConstant hO o
  have hex : ∀ o, ∃ a : Fin n → L, o ∈ s → ((∀ i, a i ∈ K) ∧ la o = ∑ i, a i * vp ^ (i : ℕ)) := by
    intro o
    by_cases hos : o ∈ s
    · obtain ⟨a, h1, h2⟩ := hla o hos; exact ⟨a, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hos⟩
  choose a ha using hex
  set g : Fin n → L := fun i => ∑ j ∈ s, a j i * e j with hg
  have hgF : ∀ i, g i ∈ F := fun i => F.sum_mem (fun j hj => F.mul_mem (hKF ((ha j hj).1 i)) (he j))
  have hsum : ∑ j ∈ s, la j * e j = ∑ i, g i * vp ^ (i : ℕ) := by
    rw [Finset.sum_congr rfl (fun j hj => by rw [(ha j hj).2])]
    simp only [hg, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  have hdist := normSumEqMaxOfDistinct_thm F n (fun i : Fin n => vp ^ (i : ℕ)) hd g hgF
  rw [(ha o ho).2]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hc (norm_nonneg _))
  intro i _
  have hb : ‖a o i‖ ≤ c * ‖g i‖ :=
    hO.2 s (fun j => a j i) (fun j hj => (ha j hj).1 i) o ho
  rw [norm_mul]
  calc ‖a o i‖ * ‖vp ^ (i : ℕ)‖ ≤ c * ‖g i‖ * ‖vp ^ (i : ℕ)‖ :=
        mul_le_mul_of_nonneg_right hb (norm_nonneg _)
    _ = c * ‖g i * vp ^ (i : ℕ)‖ := by rw [norm_mul]; ring
    _ ≤ c * ‖∑ j ∈ s, la j * e j‖ := by
        apply mul_le_mul_of_nonneg_left _ hc
        rw [hsum, hdist]
        exact le_ciSup (f := fun i : Fin n => ‖g i * vp ^ (i : ℕ)‖) (Set.finite_range _).bddAbove i

end Ultra

theorem traceDualCoordinateBound_thm (F L : Type*) [NormedField F] [NormedField L] [Algebra F L]
    [FiniteDimensional F L] [Algebra.IsSeparable F L] : traceDualCoordinateBound F L := by
  intro hTr ι _ _ b f i
  have hrep : b.repr f i = Algebra.trace F L
      (f * (Algebra.traceForm F L).dualBasis (traceForm_nondegenerate F L) b i) := by
    conv_lhs => rw [← LinearMap.BilinForm.dualBasis_dualBasis (traceForm_nondegenerate F L)
      (Algebra.traceForm_isSymm F) b]
    rw [LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply]
  rw [hrep]
  calc _ ≤ ‖f * (Algebra.traceForm F L).dualBasis (traceForm_nondegenerate F L) b i‖ := hTr _
    _ = _ := by rw [norm_mul, mul_comm]

theorem completedTensorInvariants_thm (L : Type*) [NormedField L] : completedTensorInvariants L := by
  intro K P1 C I b coord A hCo hKP1 hKC G act χ hiso hfix hC hχ hTate hTate0 j f hf
  obtain ⟨hbP, _, hcC, _, hsum, _, huniq⟩ := hCo
  have key : ∀ σ i, χ σ ^ j * act σ (coord i f) = coord i f := by
    intro σ
    have hcont : Continuous (act σ) :=
      AddMonoidHomClass.continuous_of_bound (act σ) 1 (fun x => by rw [hiso, one_mul])
    have h1 := ((hsum f).map (act σ) hcont).mul_left (χ σ ^ j)
    rw [hf σ] at h1
    have h2 : HasSum (fun i => (χ σ ^ j * act σ (coord i f)) * b i) f := by
      have e : (fun i => (χ σ ^ j * act σ (coord i f)) * b i) =
          (fun i => χ σ ^ j * (⇑(act σ) ∘ fun i => coord i f * b i) i) := by
        funext i
        simp only [Function.comp, map_mul, hfix σ _ (hbP i)]
        ring
      rw [e]; exact h1
    intro i
    exact huniq f _ (fun i => C.mul_mem (C.zpow_mem (hKC (hχ σ)) j) (hC σ _ (hcC i f))) h2 i
  constructor
  · intro hj
    have hz : ∀ i, coord i f = 0 := fun i => hTate j hj _ (hcC i f) (fun σ => key σ i)
    have h0 : HasSum (fun i => coord i f * b i) 0 := by simp only [hz, zero_mul]; exact hasSum_zero
    exact (hsum f).unique h0
  · intro hj0
    subst hj0
    have hK : ∀ i, coord i f ∈ K := fun i =>
      hTate0 _ (hcC i f) (fun σ => by simpa using key σ i)
    exact mem_closure_of_tendsto (hsum f) (Eventually.of_forall fun s =>
      P1.sum_mem (fun i _ => P1.mul_mem (hKP1 (hK i)) (hbP i)))

theorem completionCoordinates_main (L : Type*) [NormedField L] [IsUltrametricDist L] [CompleteSpace L] :
    completionCoordinates L := completionCoordinates_thm L

end AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases
