import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TateModule.LargeMonodromy

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Tate
open Filter ProP.Family ProP.Family.Varieties ProP.Count ProP.Index ProP.Index.Package

def MonodromyExists {p : ℕ} [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p]) : Prop :=
  ∀ (S : Set ℂ) (Ψ : Specialisations ι S) (G : Finset ℂ) (g n l : ℕ) [Fact l.Prime] (Ω : Mat g ℂ)
    (τ : ℂ ≃+* ℂ), (∀ ζ : ℂ, ζ ^ 32 = 1 → τ ζ = ζ) → l ≠ 2 → ↑G ⊆ algebraicOver S → IsPeriodMatrix Ω →
    IsInertial ι τ → (∀ i ≤ n, ⇑(τ ^ i) '' moduli Ω ⊆ algebraicOver S) →
    ∃ M : Monodromy l Ω n, M.filter = Ψ.filter ∧ M.scale = Ψ.scale ∧
      (∀ᶠ j in Ψ.filter, ∀ γ ∈ M.group j, ∃ σ ∈ decompositionSet G (Ψ.map j),
        ∀ i, (γ i).val = shift τ i (tate l Ω) σ) ∧
      (∀ (a : ℕ) (A : Mat a ℂ) ψ, IsVarietyOver ∅ A → IsHom A Ω ψ → M.IsConstantOn τ A ψ) ∧
      ∀ (a b r e : ℕ) (A : Mat a ℂ) (B : Mat b ℂ) (P : Product Ω A B) (R : Summand B r)
        (κ : ℂ ≃+* ℂ_[l]) (T : Finset ℂ), 2 ≤ r → e ≤ n → IsVarietyOver ∅ A → IsVarietyOver T B →
        (∀ s ∈ T, IsAlgebraic ℚ_[p] (ι s) ∧ τ s = s) →
        S ⊆ algebraicOver (⋃ i ≤ n, ⇑(τ ^ i) '' moduli Ω) → R.IsCyclotomic p →
        R.IsLocallyDense ι τ e → M.IsLargeOn P R κ T.card e

variable {p : ℕ} [Fact p.Prime] {ι : ℂ ≃+* ℂ_[p]}
  {S : Set ℂ} {Ψ : Specialisations ι S} {G : Finset ℂ} {g a b n l : ℕ} [Fact l.Prime]
  {Ω : Mat g ℂ} {A : Mat a ℂ} {B : Mat b ℂ} {τ : ℂ ≃+* ℂ} {M : Monodromy l Ω n}

theorem isLargeOn (H : IsImage Ψ G τ M) (roots : ∀ ζ : ℂ, ζ ^ 32 = 1 → τ ζ = ζ) (hl : l ≠ 2)
    (hΩ : IsPeriodMatrix Ω) (hτ : IsInertial ι τ)
    (hS : ∀ i ≤ n, ⇑(τ ^ i) '' moduli Ω ⊆ algebraicOver S) {r e : ℕ} (P : Product Ω A B)
    (R : Summand B r) (κ : ℂ ≃+* ℂ_[l]) (T : Finset ℂ) (hr : 2 ≤ r) (he : e ≤ n)
    (hA : IsVarietyOver ∅ A) (hB : IsVarietyOver T B)
    (hT : ∀ s ∈ T, IsAlgebraic ℚ_[p] (ι s) ∧ τ s = s)
    (generates : S ⊆ algebraicOver (⋃ i ≤ n, ⇑(τ ^ i) '' moduli Ω)) (cyclotomic : R.IsCyclotomic p)
    (dense : R.IsLocallyDense ι τ e) : M.IsLargeOn P R κ T.card e := by
  classical
  have fixes : τ ∈ fixingSubgroup (ℂ ≃+* ℂ) (T : Set ℂ) := fun s => (hT s s.2).2
  have same {X} := isVarietyOver_iff_of_product (S := X) P hΩ hA hB.1
  have inside (i) (hi : i ≤ n) : ⇑(τ ^ i) '' moduli B ⊆ algebraicOver S :=
    image_subset_algebraicOver (moduli_subset (same.1 (isVarietyOver_moduli hΩ))) (hS i hi)
  have least {X} (h : ∀ i : ℕ, ⇑(τ ^ i) '' moduli B ⊆ algebraicOver X) :
      algebraicOver S ⊆ algebraicOver X :=
    (algebraicOver_subset generates).trans <| algebraicOver_subset <| Set.iUnion₂_subset fun i _ =>
      image_subset_algebraicOver (moduli_subset (same.2 (isVarietyOver_moduli hB.1))) (h i)
  have padic (c) (hc : c ∈ algebraicOver S) : IsAlgebraic ℚ_[p] (ι c) :=
    isAlgebraic_apply ι.toRingHom (fun s hs => (hT s hs).1)
      (least (fun i => image_subset_of_fixes (moduli_subset hB) (pow_mem fixes i)) hc)
  obtain ⟨G', le, hG', kB⟩ := exists_superset (eventually_fixesConjugates hB.1 inside) H.subset
  obtain ⟨I, -, moves, realises⟩ := monodromyIsLarge ι S Ψ G' b r e l κ B R τ roots hr hG' hB.1 hτ padic
    (fun i hi => inside i (hi.trans he)) cyclotomic dense
  refine ⟨Finset.univ.filter (·.val ∈ I), fun k hk => ?_, fun i hi F hF => ⟨1, ?_⟩⟩
  · by_contra absent
    refine moves (least (image_pow_subset_of_consecutive (k := k) (moduli_subset hB) fixes
      fun i lower upper => ?_) (Ψ.free_mem 0))
    exact Set.subset_iUnion₂_of_subset i
      ⟨upper.trans hk, fun hi => absent ⟨⟨i, by omega⟩, by simpa, lower, upper⟩⟩ subset_rfl
  rw [H.filter_eq, H.scale_eq]
  filter_upwards [realises i (by simpa using hi) F hF] with j ⟨c, sum, hc⟩
  choose! γ mem constant moving using fun σ (hσ : σ ∈ c.support) =>
    H.exists_geometric hl hΩ hA hB.1 P (decompositionSet_anti le (hc σ hσ).1) (hc σ hσ).2.1
      (kB σ (hc σ hσ).1.choose_spec.1)
  let s := c.support.equivFin.symm
  refine ⟨_, fun x => c (s x), fun x => γ (s x), fun x =>
    ⟨mem _ (s x).2, by simpa using (hc _ (s x).2).2.2, constant _ (s x).2⟩, fun i' hi' X hX => ?_⟩
  have := sum i' (by simpa using hi') X hX
  rw [Finsupp.sum, ← Finset.sum_coe_sort, ← s.sum_comp] at this
  simp only [fun x => moving _ (s x).2, Fin.ext_iff]
  exact this

variable (ι) in
theorem monodromyExists : MonodromyExists ι := by
  intro S Ψ G g n l _ Ω τ roots hl hG hΩ hτ hS
  obtain ⟨G', M, le, H⟩ := Package.exists_isImage Ψ hl hΩ hG hS
  exact ⟨M, H.filter_eq, H.scale_eq, .of_forall fun j γ hγ =>
    (H.exists_preimage j γ hγ).imp fun _ h => ⟨Package.decompositionSet_anti le h.1, h.2⟩,
    fun _ _ _ hA => H.isConstantOn (constantFieldIsSmall ι) hl hΩ hA,
    fun _ _ _ _ _ _ => isLargeOn H roots hl hΩ hτ hS⟩

end MainClauses.AnabelianReciprocity.ProP.Two.Tate
