import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Large.Monodromy

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Large
open Filter Topology Family Family.Varieties ProP.Count

variable {p g r e : ℕ} [Fact p.Prime] {B : Mat g ℂ} {R : Summand B r} {τ : ℂ ≃+* ℂ} {ι : ℂ ≃+* ℂ_[p]}
  {S : Set ℂ} {G : Finset ℂ}

theorem finite_moduli (B : Mat g ℂ) : (moduli B).Finite := moduli_eq_range B ▸ Set.finite_range _

theorem tendsto_conjugates (hp : p ≠ 2) (hB : IsPeriodMatrix B)
    (h : ∀ i : Fin (e + 1), ⇑(τ ^ i.val) '' moduli B ⊆ algebraicOver S) :
    Tendsto (conjugates e R τ ι) (fixing (algebraicOver S)) (𝓝 1) := tendsto_pi_nhds.2 fun i =>
  ((continuous_block R ι).tendsto' 1 1 (R.block_one ι)).comp
    ((tendsto_tate hp (Package.isVarietyOver_moduli hB)).comp (Package.tendsto_conj (h i)))

variable (R ι) in
theorem exists_isBase (lifts : LiftsExist) (hp : p ≠ 2) (hB : IsPeriodMatrix B)
    (h : ∀ i ≤ e, ⇑(τ ^ i) '' moduli B ⊆ algebraicOver S) {T : Set ℂ} (finite : T.Finite) (hT : T ⊆ algebraicOver S) :
    ∃ G : Finset ℂ, T ⊆ G ∧ ↑G ⊆ algebraicOver S ∧ IsBase e R τ ι G := by
  have h' (i : Fin (e + 1)) := h i i.is_le
  obtain ⟨G₀, eq⟩ := (finite.union (Set.finite_iUnion fun i : Fin (e + 1) =>
    (finite_moduli B).image ⇑(τ ^ i.val))).exists_finset_coe
  obtain ⟨G₁, le₁, hG₁, small⟩ := Package.exists_superset (G := G₀) ((Package.eventually_fixesConjugates hB h).and
    (eventually_all.2 fun i => ((tendsto_conjugates (R := R) (ι := ι) hp hB h').apply_nhds i).eventually
      eventually_hasLogarithm)) (eq ▸ Set.union_subset hT (Set.iUnion_subset h'))
  obtain ⟨G, le, hG, lifts⟩ := lifts G₁
  have := Finset.coe_subset.2 (le₁.trans le)
  rw [eq, Set.union_subset_iff, Set.iUnion_subset_iff] at this
  exact ⟨G, this.1, hG.trans (Package.algebraicOver_subset hG₁), hB, this.2,
    fun σ k => (small σ fun c hc => k c (le hc)).1, fun σ k => (small σ fun c hc => k c (le hc)).2, lifts⟩

theorem exists_subgroup {q : (ℂ ≃+* ℂ) → Prop} (h : ∀ᶠ σ in decomposition ι, q σ) :
    ∃ H : Subgroup (ℂ ≃+* ℂ), (∀ᶠ σ in decomposition ι, σ ∈ H) ∧ ∀ σ ∈ H, q σ := by
  rw [decomposition, inf_comm, eventually_inf_principal] at h
  obtain ⟨H, mem, le⟩ := exists_subgroup_subset h
  exact ⟨⟨⟨⟨{σ | IsLocal ι σ}, IsLocal.mul⟩, fun _ => rfl⟩, IsLocal.inv⟩ ⊓ H,
    inter_mem_inf (mem_principal_self _) mem, fun σ k => le k.2 k.1⟩

theorem IsBase.exists_tendsto (base : IsBase e R τ ι G) (Ψ : Specialisations ι S) (hp : p ≠ 2)
    (hG : ↑G ⊆ algebraicOver S) {σ : ℂ ≃+* ℂ} (fixes : ∀ c ∈ G, σ c = c)
    (commute : ∀ c ∈ algebraicOver S, ∀ᶠ j in Ψ.filter, σ (Ψ.map j c) = Ψ.map j (σ c)) :
    ∃ d, Tendsto d Ψ.filter.toFilter (𝓝 (conjugates e R τ ι σ)) ∧
      ∀ᶠ j in Ψ.filter, d j ∈ conjugates e R τ ι '' decompositionSet G (Ψ.map j) ∧ IsUnit (d j) := by
  have : ∀ᶠ j in Ψ.filter, ∃ s, Lifts G (Ψ.map j) s σ := by
    filter_upwards [Ψ.isSpecialisation G hG, G.eventually_all.2 fun c hc => commute c (hG hc)] with j hψ h
    exact base.lifts _ hψ σ fun c hc => by rw [h c hc, fixes c hc]
  obtain ⟨s, hs⟩ := this.choice
  refine ⟨fun j => conjugates e R τ ι (s j), ?_, hs.mono fun j h => ⟨⟨s j, ⟨σ, h⟩, rfl⟩, base.isUnit ι hp ⟨σ, h⟩⟩⟩
  have := ((tendsto_conjugates (R := R) (ι := ι) hp base.isPeriodMatrix fun i =>
    (base.subset i).trans Package.subset_algebraicOver).comp (tendsto_lifts Ψ hG fixes commute hs)).const_mul
      (conjugates e R τ ι σ)
  rw [mul_one] at this
  refine this.congr' (hs.mono fun j h => ?_)
  simpa using (base.map_mul ι hp (σ' := σ⁻¹ * s j) fixes fun c hc =>
    σ.symm_apply_eq.2 ((h.1 c hc).trans (fixes c hc).symm)).symm

theorem IsBase.eventually_isLargeAt [Nontrivial (Fin r)] (base : IsBase e R τ ι G) (Ψ : Specialisations ι S)
    (hp : p ≠ 2) (hG : ↑G ⊆ algebraicOver S) (hτ : IsLocal ι τ) (algebraic : ∀ c ∈ G, IsAlgebraic ℚ_[p] (ι c))
    (dense : R.IsLocallyDense ι τ e) :
    ∀ᶠ j in Ψ.filter, ∀ i, IsLargeAt (conjugates e R τ ι '' decompositionSet G (Ψ.map j)) i := by
  have fixes : ∀ᶠ σ in decomposition ι, ∀ c ∈ G, σ c = c := G.eventually_all.2 fun c hc =>
    decomposition_le_fixing (S := G) algebraic (eventually_fixes (Package.subset_algebraicOver hc))
  obtain ⟨H, mem, hH⟩ := exists_subgroup (Ψ.commute.and fixes)
  obtain ⟨θ, hθ⟩ : ∃ θ : H →* Fin (e + 1) → Mat r ℂ_[p], ∀ σ, θ σ = conjugates e R τ ι σ :=
    ⟨⟨⟨fun σ => conjugates e R τ ι σ, base.map_one ι hp⟩, fun σ σ' => base.map_mul ι hp (hH σ σ.2).2 (hH σ' σ'.2).2⟩,
      fun _ => rfl⟩
  have unlinked {i j : Fin (e + 1)} (h : i < j) :
      ¬IsLinked (decomposition ι) (shift τ i (R.rep ι)) (shift τ j (R.rep ι)) := by
    rw [hτ.normalises.isLinked_shift_sub (Nat.le_of_lt h)]
    exact dense.2 _ (by omega) (by omega)
  have large := isLargeAt_of_isFull (ρ := fun i : Fin (e + 1) => shift τ i (R.rep ι))
    (fun i => (hτ.normalises.isFull_shift i.val).2 dense.1)
    (fun i j h => h.lt_or_gt.elim unlinked fun h k => unlinked h k.symm) θ (mem.mono fun σ h => ⟨⟨σ, h⟩, hθ _⟩)
    fun σ => hθ σ ▸ base.small σ (hH σ σ.2).2
  refine Large.eventually_isLargeAt θ large fun σ => ?_
  rw [hθ]
  exact base.exists_tendsto Ψ hp hG (hH σ σ.2).2 (hH σ σ.2).1

theorem subset_algebraicOver_of_image {X : Set ℂ} (h : τ '' X ⊆ algebraicOver (τ '' S)) : X ⊆ algebraicOver S := by
  simpa [Set.image_image, -Set.image_subset_iff] using Package.image_subset_algebraicOver (τ := τ.symm) (T := S) h
    (by simpa [Set.image_image, -Set.image_subset_iff] using Package.subset_algebraicOver)

end Large

open Filter Family ProP.Count Large in
theorem monodromyIsLarge_of {p : ℕ} [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p]) (discriminant : DiscriminantBound)
    (rigidity : Rigidity) (variation : VariationExists) (lifts : LiftsExist) (specialise : VarietiesSpecialise) :
    MonodromyIsLarge ι := by
  intro S Ψ G₀ g r e l _ κ B R τ hp hl hr hG₀ hB hτ algebraic defined cyclotomic dense
  have := Fin.nontrivial_iff_two_le.2 hr
  let I : Set (Fin (e + 1)) :=
    {i | ¬∀ᶠ j in Ψ.filter, Ψ.map j '' (⇑(τ ^ i.val) '' moduli B) ⊆ algebraicOver (Set.range (Fin.tail Ψ.free))}
  refine ⟨Fin.val '' I, Set.image_subset_iff.2 fun i _ => i.is_le, ?_, ?_⟩
  · have finite : (Set.Iic e \ Fin.val '' I).Finite := Set.toFinite _
    refine free_notMem Ψ (finite.biUnion fun _ _ => (finite_moduli B).image _)
      (Set.iUnion₂_subset fun i hi => defined i hi.1) ?_
    simp only [Set.image_iUnion, Set.iUnion_subset_iff]
    exact finite.eventually_all.2 fun i hi => by_contra fun h => hi.2 ⟨⟨i, Nat.lt_succ_of_le hi.1⟩, h, rfl⟩
  rintro _ ⟨i, hi, rfl⟩ f hf
  obtain ⟨G, le, hG, base⟩ := exists_isBase R ι lifts hp hB defined (G₀.finite_toSet.union (Set.finite_range Ψ.free))
    (Set.union_subset hG₀ (Set.range_subset_iff.2 Ψ.free_mem))
  obtain ⟨M, bound⟩ := exists_bound R κ f
  obtain ⟨C, variation⟩ := variation Ψ.m G.card
  obtain ⟨C', discriminant⟩ := discriminant g (e + 1)
  filter_upwards [base.eventually_isLargeAt Ψ hp hG hτ.1 (fun c hc => algebraic c (hG hc)) dense,
    Ψ.isSpecialisation G hG, Ψ.map_free, eventually_isSmall Ψ hG ((C + 1) * C' + 1) (M + 2),
    I.toFinite.eventually_all.2 fun i hi => Ultrafilter.eventually_not.2 hi]
    with j large hψ free ⟨D, hD, scale, small⟩ moves
  obtain ⟨σ, hσ, variation⟩ := variation D Ψ.free (G.image (Ψ.map j)) (by omega) Ψ.independent
    Finset.card_image_le (Finset.forall_mem_image.2 small)
  rw [Finset.coe_image, ← Set.image_comp] at variation
  rw [← decompositionSet_comp σ] at large ⊢
  replace hψ := isSpecialisation_comp hψ hσ
  choose Ω ε fibre using fun i : Fin (e + 1) => exists_isFibre R ι specialise hB
    (fun ζ h => pow_mem (show τ ∈ MulAction.stabilizer _ ζ from hτ.fixes_root hp 5 ζ h) i.val)
    (base.subset i) (fun σ h => base.fixes σ h i) hψ hp cyclotomic
  obtain ⟨Γ, X, _, _, V, x, rfl, monodromy, constant⟩ := variation g _ Ω fun i =>
    ⟨(fibre i).isPeriodMatrix, (fibre i).moduli_eq ▸ Set.image_mono (base.subset i)⟩
  obtain ⟨b, pos, hb, kills⟩ := discriminant _ Γ X V (le_trans (by omega) (Nat.le_self_pow C.succ_ne_zero D))
  have moves' (i) (hi : i ∈ I) : ¬∀ γ ∈ Γ, IsHom (V.period x i) (V.period x i) (γ i).val := fun h => by
    refine moves i hi (subset_algebraicOver_of_image (τ := σ) ?_)
    rw [← Set.image_comp, ← (fibre i).moduli_eq, ← Set.range_comp]
    exact Package.moduli_subset (constant i (rigidity _ _ _ Γ X V x i h))
  obtain ⟨c, realises, hc⟩ := base.exists_realises κ hl hψ fibre monodromy hp
    (Set.range_subset_iff.2 fun a => ⟨_, le (.inr ⟨a, rfl⟩), congrArg σ (free a)⟩) large pos.ne' kills moves' hi hf bound
  refine ⟨c, realises, fun s hs => ⟨Package.decompositionSet_anti (Set.subset_union_left.trans le)
    (geometricLifts_subset (hc s hs).1), fixesAlgebraic_of_mem hψ (hc s hs).1, (hc s hs).2.trans ?_⟩⟩
  rw [pow_succ, pow_mul] at scale
  exact_mod_cast (Nat.mul_le_mul hb (by omega : M ≤ D)).trans scale

end MainClauses.AnabelianReciprocity.ProP.Index
