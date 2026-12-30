import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.IntermediateStatements

namespace AbsoluteGrothendieck.VertexKernelTriviality
open AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem conj_mem_of_mem_normaliser₃ {N : Subgroup F} {h u : F} (hh : h ∈ SubgroupNormaliser N) (hu : u ∈ N) : h * u * h⁻¹ ∈ N :=
  (Subgroup.mem_normalizer_iff.1 hh u).1 hu

theorem le_normaliser_of_conj_mem₂ {N : Subgroup F} {H : Subgroup F} (h : ∀ g ∈ H, ∀ u ∈ N, g * u * g⁻¹ ∈ N) : H ≤ SubgroupNormaliser N := by
  intro g hg
  refine Subgroup.mem_normalizer_iff.2 fun u => ⟨fun hu => h g hg u hu, fun hu => ?_⟩
  have := h g⁻¹ (H.inv_mem hg) _ hu
  simpa [mul_assoc] using this

theorem le_normaliser_self (N : Subgroup F) : N ≤ SubgroupNormaliser N := Subgroup.le_normalizer

theorem normalIn_of_le_of_le {M A N : OpenSubgroup F} (h : Nle M N) (h1 : M ≤ A) (h2 : A ≤ N) : Nle M A :=
  ⟨h1, le_trans (show (A : Subgroup F) ≤ N from h2) h.2⟩

theorem pow_relIndex_mem_of_le_normaliser {N K : Subgroup F} (hK : K ≤ SubgroupNormaliser N) {k : F} (hk : k ∈ K) : k ^ N.relIndex K ∈ N := by
  have : (N.subgroupOf K).Normal := ⟨fun u hu g => by
    rw [Subgroup.mem_subgroupOf] at hu ⊢
    exact conj_mem_of_mem_normaliser₃ (hK g.2) hu⟩
  have h := Subgroup.pow_index_mem (N.subgroupOf K) ⟨k, hk⟩
  rw [Subgroup.mem_subgroupOf] at h
  exact h

theorem Pp_iff_forall_pow_mem [CompactSpace F] {l : ℕ} [Fact l.Prime] {U N : OpenSubgroup F} (h : (N : Subgroup F) ≤ SubgroupNormaliser (U : Subgroup F)) :
    HasPrimePowerIndex l U N ↔ ∀ s ∈ N, ∃ a : ℕ, s ^ l ^ a ∈ U := by
  constructor
  · rintro ⟨a, ha⟩ s hs
    exact ⟨a, by rw [← ha]; exact pow_relIndex_mem_of_le_normaliser h hs⟩
  · intro hs
    have hn : ((U : Subgroup F).subgroupOf N).Normal := ⟨fun u hu g => by
      rw [Subgroup.mem_subgroupOf] at hu ⊢
      exact conj_mem_of_mem_normaliser₃ (h g.2) hu⟩
    have hi : (U : Subgroup F).index ≠ 0 := by
      have : Finite (F ⧸ (U : Subgroup F)) := Subgroup.quotient_finite_of_isOpen _ U.isOpen
      exact Subgroup.index_ne_zero_of_finite
    have hr : ((U : Subgroup F).subgroupOf N).index ≠ 0 := fun h0 =>
      hi (Subgroup.index_eq_zero_of_relIndex_eq_zero h0)
    have : Finite ((N : Subgroup F) ⧸ (U : Subgroup F).subgroupOf N) := Nat.finite_of_card_ne_zero hr
    have hp : IsPGroup l ((N : Subgroup F) ⧸ (U : Subgroup F).subgroupOf N) := by
      intro q
      obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨a, ha⟩ := hs s.1 s.2
      exact ⟨a, by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]; exact ha⟩
    exact IsPGroup.iff_card.1 hp

theorem levelRelation_lam_inf [CompactSpace F] {l : ℕ} [Fact l.Prime] {N A B M M' : OpenSubgroup F} (hAN : A ≤ N) (hAB : A ≤ B)
    (hBN : B ≤ N) (h : Lam l N A M) (h' : Lam l N B M') : Lam l N A (M ⊓ M') := by
  have hn : (N : Subgroup F) ≤ SubgroupNormaliser ((M ⊓ M' : OpenSubgroup F) : Subgroup F) :=
    le_normaliser_of_conj_mem₂ fun g hg u hu => ⟨conj_mem_of_mem_normaliser₃ (h.1.2 hg) hu.1, conj_mem_of_mem_normaliser₃ (h'.1.2 hg) hu.2⟩
  refine ⟨⟨fun u hu => h.1.1 hu.1, hn⟩, fun u hu => h.2.1 hu.1, ?_⟩
  refine (Pp_iff_forall_pow_mem (le_trans (show (A : Subgroup F) ≤ N from hAN) hn)).2 fun s hs => ?_
  obtain ⟨a, ha⟩ := (Pp_iff_forall_pow_mem (le_trans (show (A : Subgroup F) ≤ N from hAN) h.1.2)).1 h.2.2 s hs
  obtain ⟨b, hb⟩ := (Pp_iff_forall_pow_mem (le_trans (show (B : Subgroup F) ≤ N from hBN) h'.1.2)).1 h'.2.2 s (hAB hs)
  refine ⟨a + b, ?_, ?_⟩
  · rw [pow_add, pow_mul]; exact M.toSubgroup.pow_mem ha _
  · rw [add_comm, pow_add, pow_mul]; exact M'.toSubgroup.pow_mem hb _

theorem levelRelation_lam_self {l : ℕ} {N A : OpenSubgroup F} (h : Nle A N) : Lam l N A A :=
  ⟨h, le_rfl, 0, by simp⟩

theorem levelRelation_lam_fin [CompactSpace F] {l : ℕ} [Fact l.Prime] {N A : OpenSubgroup F} (h : Nle A N) {ι : Type} [Finite ι]
    (f : ι → OpenSubgroup F) (hf : ∀ i : ι, Lam l N A (f i)) : ∃ M : OpenSubgroup F, Lam l N A M ∧ ∀ i : ι, M ≤ f i := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, ∃ M : OpenSubgroup F, Lam l N A M ∧ ∀ i ∈ s, M ≤ f i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨A, levelRelation_lam_self h, by simp⟩
    | insert j s _ ih =>
      obtain ⟨M, hM, hs⟩ := ih
      refine ⟨M ⊓ f j, levelRelation_lam_inf h.1 le_rfl h.1 hM (hf j), fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact inf_le_right
      · exact le_trans inf_le_left (hs i hi)
  obtain ⟨M, hM, hs⟩ := key Finset.univ
  exact ⟨M, hM, fun i => hs i (Finset.mem_univ i)⟩

theorem mem_of_coprime_pow_mem {A : Subgroup F} {k : F} {a b : ℕ} (h : Nat.Coprime a b) (ha : k ^ a ∈ A) (hb : k ^ b ∈ A) : k ∈ A := by
  have h1 : k = (k ^ a) ^ (Nat.gcdA a b) * (k ^ b) ^ (Nat.gcdB a b) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, ← Nat.gcd_eq_gcd_ab, h.gcd_eq_one]
    simp
  rw [h1]
  exact A.mul_mem (A.zpow_mem ha _) (A.zpow_mem hb _)

theorem mem_of_pow_prime_pow_mem_of_mem_K {p g n : ℕ} {x : Fin n → F} {M A : Subgroup F} {X : LevelGraphWithLegs M n} (h : X.IsAdmissibleLevelGraph p x g) (hA : M ≤ A) {v : X.V}
    {k : F} (hk : k ∈ X.K v) {a : ℕ} (ha : k ^ p ^ a ∈ A) : k ∈ A := by
  obtain ⟨-, h2, h3, -⟩ := h.2.2.2.2.2.1 v
  exact mem_of_coprime_pow_mem (Nat.Coprime.pow_left a h3) ha (hA (pow_relIndex_mem_of_le_normaliser (fun s hs => (h2 hs).1) hk))

theorem dart_fixed_pow {n : ℕ} {M : Subgroup F} (X : LevelGraphWithLegs M n) {s : F} (hs : s ∈ SubgroupNormaliser M) {a : X.Dt} (h : X.ad s a = a) (i : ℕ) :
    X.ad (s ^ i) a = a := by
  induction i with
  | zero => rw [pow_zero]; exact X.ad_N 1 M.one_mem a
  | succ i ih => rw [pow_succ, X.ad_mul _ ((SubgroupNormaliser M).pow_mem hs i) _ hs, h, ih]

theorem inc_pow {z f s : F} (h : InC z f s) (i : ℕ) : InC z f (s ^ i) := by
  have := (Cyc z).pow_mem h i
  unfold InC
  rwa [show (f⁻¹ * s * f) ^ i = f⁻¹ * s ^ i * f by simpa using conj_pow (a := f⁻¹) (b := s) (i := i)] at this

theorem normalIn_of_abelian_quotient {N A N1 : OpenSubgroup F} (h : Abq N A) (h1 : A ≤ N1) (h2 : N1 ≤ N) : Nle N1 N := by
  refine ⟨h2, le_normaliser_of_conj_mem₂ fun g hg u hu => ?_⟩
  have := N1.toSubgroup.mul_mem (h1 (h g hg u (h2 hu))) hu
  simpa using this

end
end AbsoluteGrothendieck.VertexKernelTriviality
