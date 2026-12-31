import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.MainTheorem
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Data.Factors
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Data.Groups

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Index
open Filter Family Family.Varieties ProP.Count

variable {p : ℕ} [Fact p.Prime] {ι : ℂ ≃+* ℂ_[p]}

namespace Package
variable {S : Set ℂ} {Ψ : Specialisations ι S} {G : Finset ℂ} {g a b n l : ℕ} [Fact l.Prime]
  {Ω : Mat g ℂ} {A : Mat a ℂ} {B : Mat b ℂ} {τ : ℂ ≃+* ℂ} {M : Monodromy l Ω n}

variable (Ψ G τ M) in
structure IsImage : Prop where
  subset : ↑G ⊆ algebraicOver S
  filter_eq : M.filter = Ψ.filter
  scale_eq : M.scale = Ψ.scale
  fixes : ∀ j, ∀ σ ∈ decompositionSet G (Ψ.map j), FixesConjugates Ω τ n σ
  exists_image : ∀ j, ∀ σ ∈ decompositionSet G (Ψ.map j), ∃ γ ∈ M.group j,
    ∀ i, (γ i).val = shift τ i (tate l Ω) σ
  exists_preimage : ∀ j, ∀ γ ∈ M.group j, ∃ σ ∈ decompositionSet G (Ψ.map j),
    ∀ i, (γ i).val = shift τ i (tate l Ω) σ

variable (Ψ) in
theorem exists_isImage (hl : l ≠ 2) (hΩ : IsPeriodMatrix Ω) (hG : ↑G ⊆ algebraicOver S)
    (hS : ∀ i ≤ n, ⇑(τ ^ i) '' moduli Ω ⊆ algebraicOver S) :
    ∃ (G' : Finset ℂ) (M : Monodromy l Ω n), G ⊆ G' ∧ IsImage Ψ G' τ M := by
  obtain ⟨G', le, hG', near⟩ := exists_superset
    ((eventually_fixesConjugates hΩ hS).and (eventually_norm_sub_one hl hΩ hS)) hG
  have near (j σ) (hσ : σ ∈ decompositionGroup G' (Ψ.map j)) := near σ hσ.choose_spec.1
  let ρ (j) := action hl hΩ _ fun σ hσ => (near j σ hσ).1
  refine ⟨G', ⟨Ψ.filter, Ψ.scale, Ψ.tendsto_scale, fun j => (ρ j).range, .of_forall ?_,
    fun φ hφ => .of_forall ?_⟩, le, hG', rfl, rfl, fun j σ hσ => (near j σ hσ).1,
    fun j σ hσ => ⟨_, ⟨⟨σ, hσ⟩, rfl⟩, fun _ => rfl⟩, ?_⟩ <;> rintro j _ ⟨⟨σ, hσ⟩, rfl⟩
  · exact (near j σ hσ).2
  · exact fun i => tate_mul_hom hl hΩ hΩ ((near j σ hσ).1 i) ((near j σ hσ).1 i) hφ
  · exact ⟨σ, hσ, fun _ => rfl⟩

theorem IsImage.isConstantOn (H : IsImage Ψ G τ M) (small : ConstantFieldIsSmall ι) (hl : l ≠ 2)
    (hΩ : IsPeriodMatrix Ω) (hA : IsVarietyOver ∅ A) {φ} (hφ : IsHom A Ω φ) : M.IsConstantOn τ A φ := by
  rw [Monodromy.IsConstantOn, numberGalois, ← algebraicOver_empty, H.filter_eq, H.scale_eq]
  filter_upwards [eventually_fixesConjugates (τ := τ) (n := n) hA.1 fun i _ =>
    image_subset_of_fixes (moduli_subset hA) fun s => s.2.elim] with σ kA
  refine ⟨1, (small S Ψ G H.subset).mono fun j hj => ?_⟩
  obtain ⟨m, pos, le, σ', hσ', power⟩ := hj σ
  obtain ⟨γ, mem, hγ⟩ := H.exists_image j σ' hσ'
  exact ⟨m, pos, by simpa, γ, mem, fun i =>
    hγ i ▸ shift_tate_mul_hom hl hΩ hA hφ kA (H.fixes j σ' hσ') power i⟩

theorem IsImage.exists_geometric (H : IsImage Ψ G τ M) (hl : l ≠ 2) (hΩ : IsPeriodMatrix Ω)
    (hA : IsVarietyOver ∅ A) (hB : IsPeriodMatrix B) (P : Product Ω A B) {j σ}
    (hσ : σ ∈ decompositionSet G (Ψ.map j)) (geometric : FixesAlgebraic σ)
    (kB : FixesConjugates B τ n σ) : ∃ γ ∈ M.group j,
      (∀ i, (γ i).val * P.inl.map (Int.cast : ℤ → ℤ_[l]) = P.inl.map (Int.cast : ℤ → ℤ_[l])) ∧
      ∀ i, P.snd.map (Int.cast : ℤ → ℤ_[l]) * (γ i).val * P.inr.map (Int.cast : ℤ → ℤ_[l]) =
        shift τ i (tate l B) σ := by
  obtain ⟨γ, mem, hγ⟩ := H.exists_image j σ hσ
  have k := H.fixes j σ hσ
  refine ⟨γ, mem, fun i => ?_, fun i => ?_⟩
  · rw [hγ, shift_tate_mul_hom (σ := 1) (m := 0) hl hΩ hA P.isHom_inl
      (fun _ => by simpa using isConjugate_one A) k geometric, pow_zero, Matrix.mul_one]
  · rw [hγ, shift, ← tate_mul_hom hl hΩ hB (k i) (kB i) P.isHom_snd, Matrix.mul_assoc,
      ← map_intCast_mul, P.snd_mul_inr]
    simp [shift]

theorem IsImage.isLargeOn (H : IsImage Ψ G τ M) (large : MonodromyIsLarge ι) (hp : p ≠ 2) (hl : l ≠ 2)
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
  obtain ⟨I, -, moves, realises⟩ := large S Ψ G' b r e l κ B R τ hp hl hr hG' hB.1 hτ padic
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

end Package

theorem monodromyExists_of (small : ConstantFieldIsSmall ι) (large : MonodromyIsLarge ι) :
    MonodromyExists ι := by
  intro S Ψ G g n l _ Ω τ hp hl hG hΩ hτ hS
  obtain ⟨G', M, le, H⟩ := Package.exists_isImage Ψ hl hΩ hG hS
  exact ⟨M, H.filter_eq, H.scale_eq, .of_forall fun j γ hγ =>
    (H.exists_preimage j γ hγ).imp fun _ h => ⟨Package.decompositionSet_anti le h.1, h.2⟩,
    fun _ _ _ hA => H.isConstantOn small hl hΩ hA, fun _ _ _ _ _ _ => H.isLargeOn large hp hl hΩ hτ hS⟩

end MainClauses.AnabelianReciprocity.ProP.Index
