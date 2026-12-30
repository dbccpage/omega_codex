import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Devissage.ParabolicSystemStatements
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.EfAuto.CohomologyComparison
open ArtinAllFields.Ch ArtinAllFields.Cx

section FlagToStandardFlag
variable {K : Type} [Field K] {N : ℕ}

def IsPartialFlagBasis (σ : Finset ℕ) (F : ℕ → CoordSubspace K N) (k : ℕ) (v : ℕ → Fin N → K) : Prop :=
  LinearIndependent K (fun i : Fin k => v i) ∧
  (∀ j ∈ σ, j ≤ k → Submodule.span K (Set.range (fun i : Fin j => v i)) = F j) ∧
  (∀ j ∈ σ, k ≤ j → ∀ i < k, v i ∈ F j)

theorem yzInv_step (σ : Finset ℕ) (F : ℕ → CoordSubspace K N)
    (hdim : ∀ j ∈ σ, Module.finrank K (F j) = j)
    (hmono : ∀ i ∈ σ, ∀ j ∈ σ, i ≤ j → F i ≤ F j)
    (k : ℕ) (hk : k < N) (v : ℕ → Fin N → K) (hv : IsPartialFlagBasis σ F k v) :
    ∃ v' : ℕ → Fin N → K, IsPartialFlagBasis σ F (k + 1) v' := by
  classical
  obtain ⟨hli, hspan, hin⟩ := hv
  obtain ⟨U, h1, h2, h3⟩ : ∃ U : CoordSubspace K N, (∀ j ∈ σ, k < j → U ≤ F j) ∧ (∀ i < k, v i ∈ U) ∧
      k < Module.finrank K U := by
    by_cases h : ∃ j, j ∈ σ ∧ k < j
    · refine ⟨F (Nat.find h), ?_, ?_, ?_⟩
      · intro j hj hkj
        exact hmono _ (Nat.find_spec h).1 _ hj (Nat.find_min' h ⟨hj, hkj⟩)
      · intro i hi
        exact hin _ (Nat.find_spec h).1 (Nat.find_spec h).2.le i hi
      · rw [hdim _ (Nat.find_spec h).1]
        exact (Nat.find_spec h).2
    · refine ⟨⊤, fun j hj hkj => (h ⟨j, hj, hkj⟩).elim, fun _ _ => Submodule.mem_top, ?_⟩
      rw [finrank_top, Module.finrank_fin_fun]
      exact hk
  have hSU : Submodule.span K (Set.range (fun i : Fin k => v i)) ≤ U :=
    Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h2 i i.2)
  have hSk : Module.finrank K (Submodule.span K (Set.range (fun i : Fin k => v i))) = k := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hlt : Submodule.span K (Set.range (fun i : Fin k => v i)) < U := by
    refine lt_of_le_of_ne hSU ?_
    intro hEq
    rw [← hEq, hSk] at h3
    exact lt_irrefl _ h3
  obtain ⟨w, hwU, hwS⟩ := SetLike.exists_of_lt hlt
  have hfam : (fun i : Fin (k + 1) => (fun n : ℕ => if n < k then v n else w) (i : ℕ)) =
      Fin.snoc (fun i : Fin k => v i) w := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp
    · simp [Fin.snoc_castSucc, i.2]
  have hli' : LinearIndependent K
      (fun i : Fin (k + 1) => (fun n : ℕ => if n < k then v n else w) (i : ℕ)) := by
    rw [hfam, linearIndependent_finSnoc]
    exact ⟨hli, hwS⟩
  have hmem : ∀ j ∈ σ, k + 1 ≤ j → ∀ i < k + 1, (fun n : ℕ => if n < k then v n else w) i ∈ F j := by
    intro j hj hkj i hi
    by_cases hik : i < k
    · simp only [hik, if_true]
      exact hin j hj (Nat.le_of_succ_le hkj) i hik
    · simp only [hik, if_false]
      exact h1 j hj hkj hwU
  refine ⟨fun n : ℕ => if n < k then v n else w, hli', ?_, hmem⟩
  intro j hj hjk
  rcases Nat.lt_or_ge j (k + 1) with hj' | hj'
  · have hjk' : j ≤ k := Nat.lt_succ_iff.1 hj'
    have heq : (fun i : Fin j => (fun n : ℕ => if n < k then v n else w) (i : ℕ)) =
        fun i : Fin j => v i := by
      funext i
      simp [show (i : ℕ) < k from lt_of_lt_of_le i.2 hjk']
    rw [heq]
    exact hspan j hj hjk'
  · have hjeq : j = k + 1 := le_antisymm hjk hj'
    subst hjeq
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · exact Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hmem _ hj le_rfl i i.2)
    · rw [finrank_span_eq_card hli', Fintype.card_fin, hdim _ hj]

theorem yzInv_exists (σ : Finset ℕ) (hσ : σ ⊆ Finset.Ioo 0 N) (F : ℕ → CoordSubspace K N)
    (hdim : ∀ j ∈ σ, Module.finrank K (F j) = j)
    (hmono : ∀ i ∈ σ, ∀ j ∈ σ, i ≤ j → F i ≤ F j) :
    ∀ k ≤ N, ∃ v : ℕ → Fin N → K, IsPartialFlagBasis σ F k v := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun _ => 0, linearIndependent_empty_type, ?_, ?_⟩
    · intro j hj hj0
      exact absurd hj0 (Nat.not_le.2 (Finset.mem_Ioo.1 (hσ hj)).1)
    · intro j _ _ i hi
      exact absurd hi (Nat.not_lt_zero i)
  | succ k ih =>
    intro hk
    obtain ⟨v, hv⟩ := ih (Nat.le_of_succ_le hk)
    exact yzInv_step σ F hdim hmono k hk v hv

end FlagToStandardFlag

theorem yZFlag_holds : FlagTransitivity := by
  intro K _ N σ hσ F hdim hmono
  obtain ⟨v, hli, hspan, -⟩ := yzInv_exists σ hσ F hdim hmono N le_rfl
  let b : Module.Basis (Fin N) K (Fin N → K) :=
    Module.Basis.mk hli (hli.span_eq_top_of_card_eq_finrank' (by simp)).ge
  have hb : ∀ i, b i = v i := fun i => Module.Basis.mk_apply _ _ i
  let e : (Fin N → K) ≃ₗ[K] (Fin N → K) := b.equiv (Pi.basisFun K (Fin N)) (Equiv.refl _)
  have he : ∀ i : Fin N, e (v i) = Pi.single i 1 := fun i => by
    rw [← hb]
    simp [e, Module.Basis.equiv_apply]
  let g : GeneralLinearOver K N :=
    ⟨LinearMap.toMatrix' (e : (Fin N → K) →ₗ[K] (Fin N → K)),
      LinearMap.toMatrix' (e.symm : (Fin N → K) →ₗ[K] (Fin N → K)),
      by rw [← LinearMap.toMatrix'_comp]; simp,
      by rw [← LinearMap.toMatrix'_comp]; simp⟩
  refine ⟨g, fun j hj => ?_⟩
  have hjN : j ≤ N := (Finset.mem_Ioo.1 (hσ hj)).2.le
  have hgj : Matrix.toLin' (g : Matrix (Fin N) (Fin N) K) = (e : (Fin N → K) →ₗ[K] (Fin N → K)) :=
    Matrix.toLin'_toMatrix' _
  rw [hgj, ← hspan j hj hjN, Submodule.map_span]
  unfold stdSub
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    have hiN : (i : ℕ) < N := lt_of_lt_of_le i.2 hjN
    exact ⟨⟨i, hiN⟩, i.2, he ⟨i, hiN⟩⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨v k, ⟨⟨k, hk⟩, rfl⟩, he k⟩

end ArtinAllFieldsProofs.EfAuto.CohomologyComparison
