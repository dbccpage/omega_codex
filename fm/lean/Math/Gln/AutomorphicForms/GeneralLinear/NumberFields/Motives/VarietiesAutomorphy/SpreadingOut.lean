import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.Steps

open MvPolynomial

namespace GeneralLinearForms.Link.VarietiesAutomorphy
variable {σ A : Type} [CommRing A]

theorem exists_lift (g : MvPolynomial σ A) : ∃ s : Finset A, ∀ O : Subring A, (∀ a ∈ s, a ∈ O) → ∃ g₀, map O.subtype g₀ = g :=
  ⟨g.coeffs, fun O h => mem_range_map_iff_coeffs_subset.2 fun a m => ⟨⟨a, h a m⟩, rfl⟩⟩

theorem map_subtype_injective (O : Subring A) : Function.Injective (map (σ := σ) O.subtype) := map_injective _ O.subtype_injective

theorem spread {T : Set (MvPolynomial σ A)} {g} (h : g ∈ Ideal.span T) :
    ∃ s : Finset A, ∀ O : Subring A, (∀ a ∈ s, a ∈ O) → ∃ g₀ ∈ Ideal.span (map O.subtype ⁻¹' T), map O.subtype g₀ = g := by
  classical
  induction h using Submodule.span_induction with
  | mem g m => exact (exists_lift g).imp fun s h O k => (h O k).imp fun g₀ e => ⟨Ideal.subset_span (by simpa [e] using m), e⟩
  | zero => exact ⟨∅, fun O _ => ⟨0, zero_mem _, map_zero _⟩⟩
  | add f g _ _ a b =>
    obtain ⟨⟨s, a⟩, t, b⟩ := And.intro a b
    refine ⟨s ∪ t, fun O k => ?_⟩
    obtain ⟨⟨x, m, rfl⟩, y, n, rfl⟩ := And.intro (a O fun _ m => k _ (by simp [m])) (b O fun _ m => k _ (by simp [m]))
    exact ⟨x + y, add_mem m n, map_add ..⟩
  | smul f g _ b =>
    obtain ⟨⟨s, a⟩, t, b⟩ := And.intro (exists_lift f) b
    refine ⟨s ∪ t, fun O k => ?_⟩
    obtain ⟨⟨x, rfl⟩, y, n, rfl⟩ := And.intro (a O fun _ m => k _ (by simp [m])) (b O fun _ m => k _ (by simp [m]))
    exact ⟨x * y, Ideal.mul_mem_left _ _ n, map_mul ..⟩

theorem spread_finite {G T : Set (MvPolynomial σ A)} (fin : G.Finite) (h : G ⊆ Ideal.span T) : ∃ s : Finset A, ∀ O : Subring A, (∀ a ∈ s, a ∈ O) →
    ∀ T₀, map O.subtype '' T₀ = T → ∀ g₀, map O.subtype g₀ ∈ G → g₀ ∈ Ideal.span T₀ := by
  classical
  choose s hs using fun g : G => spread (h g.2)
  have := fin.fintype
  refine ⟨Finset.univ.biUnion s, fun O k T₀ e g₀ m => ?_⟩
  obtain ⟨x, n, l⟩ := hs ⟨_, m⟩ O fun a m => k a (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, m⟩)
  rwa [map_subtype_injective O l, ← e, Set.preimage_image_eq _ (map_subtype_injective O)] at n

theorem map_image_int {B : Type} [CommRing B] (h : A →+* B) (E : Set (MvPolynomial σ ℤ)) : map h '' (map (Int.castRingHom A) '' E) = map (Int.castRingHom B) '' E := by
  simp only [Set.image_image, map_map, RingHom.ext_int (h.comp _) (Int.castRingHom B)]

theorem spread_int {G : Set (MvPolynomial σ A)} {E : Set (MvPolynomial σ ℤ)} (fin : G.Finite) (h : G ⊆ Ideal.span (map (Int.castRingHom A) '' E)) :
    ∃ s : Finset A, ∀ O : Subring A, (∀ a ∈ s, a ∈ O) → ∀ (B : Type) [CommRing B] (r : O →+* B) (g₀ : MvPolynomial σ O), map O.subtype g₀ ∈ G →
      map r g₀ ∈ Ideal.span (map (Int.castRingHom B) '' E) :=
  (spread_finite fin h).imp fun s h O k B _ r g₀ m => by
    rw [← map_image_int r, ← Ideal.map_span]
    exact Ideal.mem_map_of_mem _ (h O k _ (map_image_int _ E) g₀ m)

end GeneralLinearForms.Link.VarietiesAutomorphy
