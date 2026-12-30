import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.InvariantCutoffs
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.EquivariantSection
section
open Topology Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.DiagonalVanishingSplitting
open ArithmeticGroupCohomology.Top

theorem glue_level {D : Type} [TopologicalSpace D] [T2Space D] [LocallyCompactSpace D]
    [SecondCountableTopology D] (V : ℕ → Set D) (hV : Monotone V) (ho : ∀ j, IsOpen (V j)) :
    ∃ k : D → ℕ, ∀ x ∈ ⋃ j, V j, ∃ N, ∀ᶠ y in 𝓝 x, k y ≤ N ∧ x ∈ V (k y) := by
  have hW : IsOpen (⋃ j, V j) := isOpen_iUnion ho
  have : LocallyCompactSpace ↥(⋃ j, V j) := hW.locallyCompactSpace
  let K : CompactExhaustion ↥(⋃ j, V j) := CompactExhaustion.choice _
  let E : ℕ → Set D := fun m => Subtype.val '' K m
  have hEc : ∀ m, IsCompact (E m) := fun m => (K.isCompact m).image continuous_subtype_val
  have hEm : Monotone E := fun i j hij => Set.image_mono (K.subset hij)
  have hj : ∀ m, ∃ j, E m ⊆ V j := fun m => by
    refine (hEc m).elim_directed_cover V ho ?_ (Monotone.directed_le fun i j hij => hV hij)
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  choose b hb using hj
  let a : ℕ → ℕ := fun m => (Finset.range (m + 1)).sup b
  have ham : Monotone a := fun i j hij =>
    Finset.sup_mono (Finset.range_subset_range.2 (by omega))
  have haE : ∀ m, E m ⊆ V (a m) := fun m =>
    (hb m).trans (hV (Finset.le_sup (f := b) (Finset.self_mem_range_succ m)))
  refine ⟨fun y => if h : ∃ m, y ∈ E m then a (Nat.find h) else 0, fun x hx => ?_⟩
  have hxE : ∃ m, x ∈ E m := by
    obtain ⟨m, hm⟩ := K.exists_mem ⟨x, hx⟩
    exact ⟨m, ⟨x, hx⟩, hm, rfl⟩
  let m₀ := Nat.find hxE
  have hm₀ : x ∈ E m₀ := Nat.find_spec hxE
  have hup : E (m₀ + 1) ∈ 𝓝 x := by
    obtain ⟨z, hz, rfl⟩ := hm₀
    exact hW.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds
      (mem_interior_iff_mem_nhds.1 (K.subset_interior_succ m₀ hz))
  have hlow : ∀ᶠ y in 𝓝 x, ∀ i ∈ Set.Iio m₀, y ∉ E i :=
    (eventually_all_finite (Set.finite_Iio m₀)).2 fun i hi =>
      (hEc i).isClosed.isOpen_compl.mem_nhds (Nat.find_min hxE hi)
  refine ⟨a (m₀ + 1), ?_⟩
  filter_upwards [hup, hlow] with y hy hl
  have h : ∃ m, y ∈ E m := ⟨_, hy⟩
  have h1 : Nat.find h ≤ m₀ + 1 := Nat.find_min' h hy
  have h2 : m₀ ≤ Nat.find h := by
    by_contra hc
    exact hl _ (not_le.1 hc) (Nat.find_spec h)
  simp only [dif_pos h]
  exact ⟨ham h1, hV (ham h2) (haE m₀ hm₀)⟩

section act
variable {S D Λ Γ : Type} [CommRing Λ] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]

theorem glue_inv {n : ℕ} (hn : Nice S D Γ n) {s : S × D → Γ} (hs : IsSec Γ s) {U : ℕ → Set (S × D)}
    (hU : Monotone U) (ho : ∀ j, IsInvariantOpen Γ (U j)) :
    ∃ k : S × D → ℕ, (∀ (γ : Γ) p, k (γ • p) = k p) ∧
      ∀ p ∈ ⋃ j, U j, ∃ N, ∀ᶠ y in 𝓝 p.2, k (p.1, y) ≤ N ∧ p ∈ U (k (p.1, y)) := by
  have := hn.cts
  have := nice_t2 hn
  have := nice_lc hn
  have := nice_sc hn
  have hlev := fun σ : S => glue_level (fun j => {x | (σ, x) ∈ U j}) (fun i j hij x hx => hU hij hx)
    (fun j => (ho j).1 σ)
  choose k₀ hk₀ using hlev
  refine ⟨fun p => k₀ (ret s p).1 (ret s p).2, fun γ p => by simp only [ret_smul hs], fun p hp => ?_⟩
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hp
  have hN : ∀ γ : Γ, ∃ N, ∀ᶠ y in 𝓝 (γ⁻¹ • p).2, k₀ (γ⁻¹ • p).1 y ≤ N ∧
      (γ⁻¹ • p) ∈ U (k₀ (γ⁻¹ • p).1 y) := fun γ =>
    hk₀ (γ⁻¹ • p).1 (γ⁻¹ • p).2 (Set.mem_iUnion.2 ⟨j, (ho j).2 γ⁻¹ p hj⟩)
  choose N hN using hN
  obtain ⟨A, hA, hsA⟩ := hs.2 p.1 p.2
  refine ⟨hA.toFinset.sup N, ?_⟩
  refine ret_event (B := fun z => k₀ z.1 z.2 ≤ hA.toFinset.sup N ∧ p ∈ U (k₀ z.1 z.2)) hA hsA fun γ hγ => ?_
  filter_upwards [hN γ] with y hy
  refine ⟨hy.1.trans (Finset.le_sup (f := N) (hA.mem_toFinset.2 hγ)), ?_⟩
  have := (ho _).2 γ _ hy.2
  simpa using this

theorem eventually_eq_of_le_telescope {q : ℕ} {U : ℕ → Set (S × D)} (hU : Monotone U) {f : ℕ → AlexanderSpanierCochain₂ S D Λ q}
    (hv : ∀ j, f (j + 1) - f j ∈ van Λ (U j) q) {i j : ℕ} (hij : i ≤ j) {p : S × D} (hp : p ∈ U i) :
    ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => p.2), f j p.1 x = f i p.1 x := by
  induction j, hij using Nat.le_induction with
  | base => exact Eventually.of_forall fun _ => rfl
  | succ j hj ih =>
    filter_upwards [ih, hv j p (hU hj hp)] with x h1 h2
    have h3 : f (j + 1) p.1 x - f j p.1 x = 0 := h2
    rw [sub_eq_zero.1 h3, h1]

theorem tele' {q : ℕ} {U : ℕ → Set (S × D)} (hU : Monotone U) {f : ℕ → AlexanderSpanierCochain₂ S D Λ q}
    (hv : ∀ j, f (j + 1) - f j ∈ van Λ (U j) q) {i j : ℕ} {p : S × D} (hi : p ∈ U i) (hj : p ∈ U j) :
    ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => p.2), f i p.1 x = f j p.1 x := by
  rcases le_total i j with h | h
  · filter_upwards [eventually_eq_of_le_telescope hU hv h hi] with x hx using hx.symm
  · exact eventually_eq_of_le_telescope hU hv h hj

theorem glue {n : ℕ} (hn : Nice S D Γ n) {s : S × D → Γ} (hs : IsSec Γ s) {U : ℕ → Set (S × D)}
    (hU : Monotone U) (ho : ∀ j, IsInvariantOpen Γ (U j)) (q : ℕ) (f : ℕ → AlexanderSpanierCochain₂ S D Λ q)
    (hf : ∀ j, f j ∈ invt Λ Γ q) (hv : ∀ j, f (j + 1) - f j ∈ van Λ (U j) q) :
    ∃ g ∈ invt Λ Γ q, ∀ j, g - f j ∈ van Λ (U j) q := by
  obtain ⟨k, hk, hloc⟩ := glue_inv hn hs hU ho
  refine ⟨fun σ x => f (k (σ, x 0)) σ x, fun γ σ x => ?_, fun j p hp => ?_⟩
  · have h : k (γ • σ, γ • x 0) = k (σ, x 0) := hk γ (σ, x 0)
    show f (k (γ • σ, γ • x 0)) (γ • σ) (fun i => γ • x i) = f (k (σ, x 0)) σ x
    rw [h]
    exact hf _ γ σ x
  · obtain ⟨N, hN⟩ := hloc p (Set.mem_iUnion.2 ⟨j, hp⟩)
    have hall : ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => p.2), ∀ i ∈ Set.Iic N, p ∈ U i → f i p.1 x = f j p.1 x := by
      refine (eventually_all_finite (Set.finite_Iic N)).2 fun i _ => ?_
      by_cases h : p ∈ U i
      · filter_upwards [tele' hU hv h hp] with x hx _ using hx
      · exact Eventually.of_forall fun _ h' => absurd h' h
    have h0 := ((continuous_apply (0 : Fin (q + 1))).tendsto (fun _ => p.2)).eventually hN
    filter_upwards [hall, h0] with x h1 h2
    show f (k (p.1, x 0)) p.1 x - f j p.1 x = 0
    rw [h1 _ h2.1 h2.2, sub_self]
end act
end ArithmeticGroupCohomology.DiagonalVanishingSplitting
end
end
section
open Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.Top
theorem split_of (h : SecEx) : Split := by
  intro S D Λ Γ _ _ _ _ _ n hn
  obtain ⟨s, hs⟩ := h S D Γ n hn
  refine ⟨fun U₁ U₂ h₁ h₂ q => ⟨DiagonalVanishingSplitting.neg_sup hn hs h₁ h₂ q, DiagonalVanishingSplitting.cpt_sup hn hs h₁ h₂ q,
    DiagonalVanishingSplitting.cpt_inf hn h₁ h₂ q⟩, fun U hU ho q => ⟨DiagonalVanishingSplitting.cpt_iUnion hU ho q, fun f hf hv =>
    DiagonalVanishingSplitting.glue hn hs hU ho q f hf hv⟩⟩

theorem split : Split := split_of secEx
end ArithmeticGroupCohomology.Top
end
end
