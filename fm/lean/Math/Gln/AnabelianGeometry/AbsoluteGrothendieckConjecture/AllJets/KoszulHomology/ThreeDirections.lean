import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.KoszulHomology.ClosedVectors

namespace AbsoluteGrothendieck.DepthThreeToAllJets.KoszulHomologyDirections
section
variable {R M ι κ : Type} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι] {D : ι → R} {A B : Submodule R M}
  {X : κ → R}

def IsSurjectiveWithinKernels (X : κ → R) (A B : Submodule R M) : Prop :=
  ∀ k, ∀ m ∈ A, ∃ n ∈ B, X k • n = m ∧ ∀ k', k' ≠ k → X k' • m = 0 → X k' • n = 0

theorem exists_smul_eq_sum_of_mem_span_range {x : R} (h : x ∈ Ideal.span (Set.range D)) (B : Submodule R M) :
    ∃ a : ι → R, ∀ m ∈ B, x • m = ∑ r, D r • a r • m := by
  obtain ⟨a, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 h
  exact ⟨a, fun m _ => by simp only [Finset.sum_smul, smul_smul, mul_comm]⟩

theorem koszul_exact_zero_of_isSurjectiveWithinKernels (hX : ∀ k, X k ∈ Ideal.span (Set.range D)) (h : IsSurjectiveWithinKernels X A B) (k : κ) : koszulExactDegreeZero D A B :=
  koszulExactDegreeZero_of_actsInIdealAndMapsOnto (X := X k) ⟨exists_smul_eq_sum_of_mem_span_range (hX k) B, fun m hm => (h k m hm).imp fun _ hn => ⟨hn.1, hn.2.1⟩⟩

theorem koszul_exact_one_two_of_three_directions {t : R} (ht : 2 * t = 1) (hD : ∀ r, ∀ m ∈ B, D r • m ∈ A) (hX : ∀ k, X k ∈ Ideal.span (Set.range D))
    (h : IsSurjectiveWithinKernels X A B) {k1 k2 k3 : κ} (h12 : k1 ≠ k2) (h13 : k1 ≠ k3) (h23 : k2 ≠ k3) : koszulExactDegreeOne D A B ∧ koszulExactDegreeTwo D A B := by
  have hk : ∀ (x : R) (A B : Submodule R M), (∀ r, ∀ m ∈ B, D r • m ∈ A) →
      ∀ r, ∀ m ∈ smulKernelPart x B, D r • m ∈ smulKernelPart x A := fun x A B hD r m hm =>
    ⟨hD r m hm.1, by rw [smul_comm, hm.2, smul_zero]⟩
  have d1 : actsInIdealAndMapsOnto D (X k1) A B := ⟨exists_smul_eq_sum_of_mem_span_range (hX k1) B, fun m hm => (h k1 m hm).imp fun _ hn => ⟨hn.1, hn.2.1⟩⟩
  have d2 : actsInIdealAndMapsOnto D (X k2) (smulKernelPart (X k1) A) (smulKernelPart (X k1) B) := ⟨exists_smul_eq_sum_of_mem_span_range (hX k2) _, fun m hm =>
    (h k2 m hm.1).imp fun _ hn => ⟨⟨hn.1, hn.2.2 k1 h12 hm.2⟩, hn.2.1⟩⟩
  have d3 : actsInIdealAndMapsOnto D (X k3) (smulKernelPart (X k2) (smulKernelPart (X k1) A)) (smulKernelPart (X k2) (smulKernelPart (X k1) B)) :=
    ⟨exists_smul_eq_sum_of_mem_span_range (hX k3) _, fun m hm => (h k3 m hm.1.1).imp fun _ hn =>
      ⟨⟨⟨hn.1, hn.2.2 k1 h13 hm.1.2⟩, hn.2.2 k2 h23 hm.2⟩, hn.2.1⟩⟩
  exact ⟨koszulExactDegreeOne_of_smulKernelPart hD d1 (koszulExactDegreeZero_of_actsInIdealAndMapsOnto d2), koszulExactDegreeTwo_of_smulKernelPart ht hD d1 (koszulExactDegreeOne_of_smulKernelPart (hk _ _ _ hD) d2 (koszulExactDegreeZero_of_actsInIdealAndMapsOnto d3))⟩
end

theorem koszul_closed_vectors_exact_of_action {K R N ι κ : Type} [Field K] [CommRing R] [AddCommGroup N] [Module K N] [Fintype ι]
    (act : R →+* Module.End K N) (D ρ : ι → R) (X : κ → R) (S : ℕ → Submodule K N) (j : ℕ) {t : R} (ht : 2 * t = 1)
    (hS : ∀ (i : ℕ) (a : R), ∀ m ∈ S i, act a m ∈ S i)
    (hD : ∀ (i : ℕ) (r : ι), ∀ m ∈ S (i + 1), act (D r) m ∈ S i ∧ act (ρ r) m ∈ S i)
    (hX : ∀ k, X k ∈ Ideal.span (Set.range D) ∧ X k ∈ Ideal.span (Set.range ρ))
    (hF : ∀ k, ∀ i ≤ j + 1, ∀ m ∈ S i, ∃ n ∈ S (i + 1), act (X k) n = m ∧
      ∀ k', k' ≠ k → act (X k') m = 0 → act (X k') n = 0)
    {k1 k2 k3 : κ} (h12 : k1 ≠ k2) (h13 : k1 ≠ k3) (h23 : k2 ≠ k3) :
    (∀ m : ι → N, (∀ i, m i ∈ S j) → ∑ i, act (ρ i) (m i) = 0 → ∃ E : ι → ι → N, (∀ r i, E r i ∈ S (j + 1)) ∧
      (∀ r, ∑ i, act (ρ i) (E r i) = 0) ∧ ∀ i, m i = ∑ r, act (D r) (E r i)) ∧
    ∀ E : ι → ι → N, (∀ r i, E r i ∈ S j) → (∀ r, ∑ i, act (ρ i) (E r i) = 0) → (∀ i, ∑ r, act (D r) (E r i) = 0) →
      ∃ U : ι → ι → ι → N, (∀ r s i, U r s i ∈ S (j + 1) ∧ U s r i = -U r s i) ∧
        (∀ r s, ∑ i, act (ρ i) (U r s i) = 0) ∧ ∀ r i, E r i = ∑ s, act (D s) (U r s i) := by
  letI : Module R N := Module.compHom N act
  let S' : ℕ → Submodule R N := fun i =>
    { carrier := S i
      add_mem' := (S i).add_mem
      zero_mem' := (S i).zero_mem
      smul_mem' := fun a m hm => hS i a m hm }
  have f0 : IsSurjectiveWithinKernels X (S' j) (S' (j + 1)) := fun k => hF k j (by omega)
  have f1 : IsSurjectiveWithinKernels X (S' (j + 1)) (S' (j + 2)) := fun k => hF k (j + 1) le_rfl
  obtain ⟨h1, h2⟩ := koszul_exact_one_two_of_three_directions (D := D) ht (fun r m hm => (hD j r m hm).1) (fun k => (hX k).1) f0 h12 h13 h23
  have h0 := koszul_exact_zero_of_isSurjectiveWithinKernels (fun k => (hX k).2) f1 k1
  exact ⟨closed_vectors_koszul_exact_zero ht (fun r m hm => (hD j r m hm).2) (fun r m hm => (hD (j + 1) r m hm).1)
      (koszul_exact_zero_of_isSurjectiveWithinKernels (fun k => (hX k).1) f0 k1) h1 h0,
    closed_vectors_koszul_exact_one ht (fun r m hm => (hD j r m hm).2) (fun r m hm => (hD (j + 1) r m hm).1) h1 h2 h0⟩

end AbsoluteGrothendieck.DepthThreeToAllJets.KoszulHomologyDirections
