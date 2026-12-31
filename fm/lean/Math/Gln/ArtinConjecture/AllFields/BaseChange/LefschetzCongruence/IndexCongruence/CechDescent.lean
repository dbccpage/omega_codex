import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.KTheory.Defs
noncomputable section
namespace ArtinAllFields.ComplexKTheory.IndexCongruence
open Topology Filter

variable {X Y Γ : Type} [TopologicalSpace X] [TopologicalSpace Y] [Group Γ] (π : Y → X) (ζ : Y → Y → Γ)

structure IsDesc : Prop where
  cont : Continuous π
  surj : Function.Surjective π
  loc : ∀ a b, π a = π b → ∀ᶠ y in 𝓝 (a, b), ζ y.1 y.2 = ζ a b
  mul : ∀ a b c, π a = π b → π b = π c → ζ a b * ζ b c = ζ a c

def TrivAt (β : Y → Γ) (x : X) : Prop := ∀ y, π y = x → (∀ᶠ y' in 𝓝 y, β y' = β y) ∧ ∀ y', π y' = x → β y' = β y * ζ y y'

def IsTransitionCocycle (c : Cocycle Γ X) (β : c.ι → Y → Γ) : Prop := ∀ i j y, c.φ i (π y) ≠ 0 → c.φ j (π y) ≠ 0 → β i y = c.z i j * β j y

variable {π ζ} [CompactSpace Y] [T2Space X] (d : IsDesc π ζ)
include d

theorem IsDesc.exists_triv (x : X) : ∃ β, ∀ᶠ x' in 𝓝 x, TrivAt π ζ β x' := by
  obtain ⟨o, rfl⟩ := d.surj x
  have h₁ y (h : π y = π o) : ∀ᶠ y' in 𝓝 y, ζ o y' = ζ o y := (d.loc o y h.symm).curry_nhds.self_of_nhds
  have h₂ := (d.cont.prodMap d.cont).isClosedMap.eventually_nhds_fiber
    (p := fun y => (∀ᶠ y' in 𝓝 y.1, ζ o y' = ζ o y.1) ∧ ζ o y.2 = ζ o y.1 * ζ y.1 y.2) (π o, π o) (by
    rintro ⟨a, b⟩ h
    obtain ⟨ha, hb⟩ := Prod.mk.inj h
    filter_upwards [(h₁ a ha).eventually_nhds.prod_nhds (h₁ b hb), d.loc a b (ha.trans hb.symm)] with y h h'
    rw [h.1.self_of_nhds, h.2, h']
    exact ⟨h.1, (d.mul _ _ _ ha.symm (ha.trans hb.symm)).symm⟩)
  refine ⟨ζ o, ((tendsto_id.prodMk_nhds tendsto_id).eventually h₂).mono fun x h y hy => ?_⟩
  exact ⟨(h (y, y) (Prod.ext hy hy)).1, fun y' hy' => (h (y, y') (Prod.ext hy hy')).2⟩

theorem IsDesc.compare {β β' : Y → Γ} {U : Set X} (hU : IsClosed U) (x : X) (h : x ∈ U → TrivAt π ζ β x ∧ TrivAt π ζ β' x) :
    ∃ γ, ∀ᶠ x' in 𝓝 x, x' ∈ U → ∀ y, π y = x' → β y = γ * β' y := by
  by_cases hx : x ∈ U
  swap; · exact ⟨1, (hU.isOpen_compl.eventually_mem hx).mono fun _ h h' => (h h').elim⟩
  obtain ⟨h, h'⟩ := h hx
  obtain ⟨o, ho⟩ := d.surj x
  refine ⟨β o * (β' o)⁻¹, (d.cont.isClosedMap.eventually_nhds_fiber (p := fun y => β y = β o * (β' o)⁻¹ * β' y) x
    fun y hy => ?_).mono fun _ h _ => h⟩
  filter_upwards [(h y hy).1, (h' y hy).1] with y' e e'
  rw [e, e', (h o ho).2 y hy, (h' o ho).2 y hy]; group

variable [CompactSpace X]

omit d in
theorem exists_partition (V : X → Set X) (hV : ∀ x, V x ∈ 𝓝 x) :
    ∃ (t : Finset X) (φ : t → C(X, ℝ)), (∀ x, ∑ i, φ i x ^ 2 = 1) ∧ ∀ i x, φ i x ≠ 0 → x ∈ V i := by
  obtain ⟨t, ht⟩ := finite_cover_nhds_interior hV
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ (fun i : t => interior (V i)) (fun _ => isOpen_interior)
    (by rw [Set.iUnion_subtype, ht])
  refine ⟨t, fun i => ⟨fun x => √(f i x), by fun_prop⟩, fun x => ?_, fun i x h => interior_subset (hf i (subset_tsupport _ ?_))⟩
  · simpa [Real.sq_sqrt (f.nonneg _ _), finsum_eq_sum_of_fintype] using f.sum_eq_one (Set.mem_univ x)
  · exact fun h' => h (by simp [h'])

theorem IsDesc.exists_isTransitionCocycle (β : X → Y → Γ) (U : X → Set X) (hU : ∀ x, U x ∈ 𝓝 x) (h : ∀ x, ∀ x' ∈ U x, TrivAt π ζ (β x) x') :
    ∃ (c : Cocycle Γ X) (a : c.ι → X), (∀ i x, c.φ i x ≠ 0 → x ∈ U (a i)) ∧ IsTransitionCocycle π c fun i => β (a i) := by
  choose C hC hc hs using fun x => exists_mem_nhds_isClosed_subset (hU x)
  obtain ⟨s, hcov⟩ := finite_cover_nhds_interior hC
  choose a ha ha' using Set.iUnion₂_eq_univ_iff.1 hcov
  choose γ hγ using fun x b => d.compare (hc b) x fun hx => ⟨h _ _ (hs _ (interior_subset (ha' x))), h _ _ (hs _ hx)⟩
  obtain ⟨t, φ, h₁, h₂⟩ := exists_partition _ fun x =>
    inter_mem (mem_interior_iff_mem_nhds.1 (ha' x)) ((eventually_all_finset s).2 fun b _ => hγ x b)
  have key i j y (hi : φ i (π y) ≠ 0) (hj : φ j (π y) ≠ 0) : β (a i) y = γ i (a j) * β (a j) y :=
    (h₂ _ _ hi).2 _ (ha _) (h₂ _ _ hj).1 y rfl
  refine ⟨⟨t, φ, h₁, fun i j => γ i (a j), fun x i j k hi hj hk => ?_⟩, fun i : t => a i, fun i x hx => hs _ (h₂ i x hx).1, key⟩
  obtain ⟨y, rfl⟩ := d.surj x
  rw [← mul_left_inj (β (a k) y), mul_assoc, ← key j k y hj hk, ← key i j y hi hj, ← key i k y hi hk]

theorem IsDesc.exists_cocycle {X' Y' G : Type} [TopologicalSpace X'] [TopologicalSpace Y'] [CompactSpace X'] [CompactSpace Y']
    [T2Space X'] [Group G] {π' : Y' → X'} {ζ' : Y' → Y' → G} (d' : IsDesc π' ζ') :
    ∃ c : Cocycle Γ X, ∀ (s : G →* Γ) (f : C(X', X)) (F : C(Y', Y)), (∀ y, π (F y) = f (π' y)) →
      (∀ a b, π' a = π' b → ζ (F a) (F b) = s (ζ' a b)) →
      ∃ (c' : Cocycle G X') (β : _), (c'.map s).IsPull f c ∧ IsTransitionCocycle π' c' β ∧ ∀ i x, c'.φ i x ≠ 0 → TrivAt π' ζ' (β i) x := by
  choose β hβ using d.exists_triv
  choose β' hβ' using d'.exists_triv
  choose C hC hc hs using fun x => exists_mem_nhds_isClosed_subset (hβ x)
  obtain ⟨c, a, ha, ht⟩ := d.exists_isTransitionCocycle β C hC hs
  refine ⟨c, fun s f F hF hζ => ?_⟩
  have ds : IsDesc π' fun a b => s (ζ' a b) := ⟨d'.cont, d'.surj, fun a b h => (d'.loc a b h).mono fun _ h => by rw [h],
    fun a b c h h' => by rw [← map_mul, d'.mul a b c h h']⟩
  choose γ hγ using fun x i => ds.compare (β := fun y => s (β' x y)) (β' := fun y => β (a i) (F y))
    ((hc (a i)).preimage f.continuous) x fun hx => by
      refine ⟨fun y hy => ?_, fun y hy => ?_⟩
      · obtain ⟨h, h'⟩ := (hβ' x).self_of_nhds y hy
        exact ⟨h.mono fun _ h => congrArg s h, fun y' hy' => by simp only [h' y' hy', map_mul]⟩
      · obtain ⟨h, h'⟩ := hs _ hx (F y) (by rw [hF, hy])
        exact ⟨(F.continuousAt y).eventually h, fun y' hy' => by
          simp only [h' (F y') (by rw [hF, hy']), hζ y y' (hy.trans hy'.symm)]⟩
  obtain ⟨c', a', ha', ht'⟩ := d'.exists_isTransitionCocycle β' _ (fun x => (hβ' x).and (eventually_all.2 (hγ x))) fun _ _ h => h.1
  refine ⟨c', _, ⟨fun i' => γ (a' i'), fun x (i' j' : c'.ι) i j hi' hj' hi hj => ?_⟩, ht', fun i x h => (ha' i x h).1⟩
  obtain ⟨y, rfl⟩ := d'.surj x
  show s (c'.z i' j') * γ (a' j') j = γ (a' i') i * c.z i j
  rw [← mul_left_inj (β (a j) (F y)), mul_assoc, mul_assoc, ← ht i j (F y) (by rwa [hF]) (by rwa [hF]),
    ← (ha' _ _ hj').2 j (ha _ _ hj) y rfl, ← (ha' _ _ hi').2 i (ha _ _ hi) y rfl, ← map_mul, ← ht' i' j' y hi' hj']

end ArtinAllFields.ComplexKTheory.IndexCongruence
