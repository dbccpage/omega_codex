import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.ShtukaThickDiagonal

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.True

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology Set
open Grand.Variety hiding Term
open QuaternionForms hiding red ulim
open FormsAsCovers.Blur.Dense (SquareField Thin)
open Submodule (span subset_span span_le)
open scoped Pointwise Grand.Volume

section
variable {k F₀ K L F ι : Type} [OpField k] [OpField F₀] [OpField K] [OpField L] [OpField F] [Consts k F₀] [Serves k F₀] [Consts L F] [Consts K F] (T : Product k F₀ L F ι)
  (am : IsAmenable k F₀) {Λ ε : ℝ} {i : ι}
include am

theorem Product.excess_factor (legs : ∀ a, T.f i (emb k F₀ a) ∈ range (emb K F)) (le : range (emb K F) ⊆ field (T.rest i)) {A : Set F₀} (f : A.Finite) (p : 0 < Λ) :
    excess K Λ (T.f i '' A) ∅ = excess k Λ A ∅ := by
  obtain ⟨j, e⟩ := Variety.exists_lift (emb K F) ((T.f i).comp (emb k F₀)) legs
  let _ : Consts k K := ⟨j⟩
  have : Serves k K := ((T.swaps i).mono (range_subset_iff.2 fun a => mem_range.2 ⟨a, e a⟩)).serves (emb K F)
  have pair : IsPair k (T.f i).toRingHom (emb K F).toRingHom := ⟨(e · |>.symm), free_hom _, fun p h t => (emb K F).rank_map t ▸ T.apart i p h _ (le ⟨t, rfl⟩)⟩
  exact Change.excess ⟨j, T.f i, (e · |>.symm), fun t S ε q => (pair.exists_shadow am (.refl _) t ((↑) : S → F₀)).imp fun _ h =>
    ⟨by linarith [h.1], fun s m => le_add_of_le_of_nonneg (by simpa [move_eq_self (.refl _) (Nominal.lies _)] using h.2 ⟨s, m⟩) q.le⟩⟩ _ f _ p

theorem Product.le_excess_tens [Serves L F] {A : Set F₀} {B : Set F} (f : A.Finite) (g : B.Finite) (sub : B ⊆ field (T.rest i)) {Λ' t} (p : 0 < Λ) (q : 0 < Λ') (m : t ∈ Ioo 0 1) :
    excess k Λ A ∅ ≤ excess L (t * (Λ * Λ')) (tens (T.f i '' A) B) ∅ + (1 - excess L Λ' B ∅) / (1 - t) := by
  obtain ⟨K, _, -, c, -, -, -, e⟩ := T.exists_rest i
  obtain ⟨j, tower⟩ := Variety.exists_lift c (emb L F) fun a => e.ge (subset_field _ (T.base_mem i a))
  let _ : Consts K F := ⟨c⟩
  let _ : Consts L K := ⟨j⟩
  have : Serves L K := ((swaps_range L F).mono (range_subset_iff.2 fun a => mem_range.2 ⟨a, tower a⟩)).serves c
  obtain ⟨B, rfl⟩ := subset_range_iff_exists_image_eq.1 (sub.trans e.ge)
  rw [← T.excess_factor am (K := K) (fun a => e.ge (subset_field _ (.inl (.inl (T.legs i a))))) e.le f p]
  refine (Variety.le_excess_tens (K := L) (F := K) tower (f.image _) (g.of_finite_image c.injective.injOn) p q m).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_right (sub_le_sub_left ?_ _) (sub_nonneg.2 m.2.le)))
  simpa using excess_image_le (Λ := Λ') (.id L) c.toRingHom tower B ∅

end

variable {L : Lin} [World L] [Arith L] {n d : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} {P ι : Type} [Limit.Divisors P] {X : Model P d} [Fintype ι]

local notation "𝔽" => Op (Sht (matrices L) n)

theorem field_sq : field (range (sqX L n) ∪ range (emb 𝔽 (Op (SquareField L n)))) = ⊤ :=
  field_eq_top _ (swaps_range 𝔽 _) (subset_union_right.trans (subset_field _))
    (by rintro g _ (⟨a, rfl⟩ | ⟨a, rfl⟩); exacts [.inl ⟨g • a, map_smul ..⟩, .inr ⟨g • a, map_smul ..⟩]) fun S h a =>
    (SubField.preimage_image (SquareField.field L n).incl).le <| (sup_le
      ((SitedFieldEmbedding.range_le _).2 fun _ _ A => ⟨_, range_le_of_graphs (σ := SquareField.snd L n) (fun a => h _ (.inr ⟨a, rfl⟩)) (SitedFieldEmbedding.range_self _ A), SubField.incl_toLin (le_sup_left (α := SubField _) (SitedFieldEmbedding.range_self _ A))⟩)
      ((SitedFieldEmbedding.range_le _).2 fun _ _ A => ⟨_, range_le_of_graphs (σ := SquareField.fst L n) (fun a => h _ (.inl ⟨a, rfl⟩)) (SitedFieldEmbedding.range_self _ A), SubField.incl_toLin (le_sup_right (α := SubField _) (SitedFieldEmbedding.range_self _ A))⟩) :
        SquareField.field L n ≤ S.image (SquareField.field L n).incl) (SubField.incl_mem _ a.graph)

namespace Fibred

variable {B : Fibred 𝓖 X ι} (S : Amalgam B.L X.F) (R : Rep B.L X.F)

abbrev slight : (square S).Slight where
  Is := S.Slight R
  mono l s h := h.mono l s
  union := .union
  copy g _ _ h := h.copy g
  mul a _ _ h := h.mul a
  of_span _ s h := h.span.mono le_rfl s
  times _ _ h := h.times.mono le_rfl (tens_mono le_rfl ((image_subset_range ..).trans subset_span))
  left w _ _ := (Amalgam.slight_left w subset_span).mono le_rfl (forall_mem_image.2 fun a _ => ⟨_, ⟨a, rfl⟩, (map_mul ..).symm⟩)
  right w _ := Amalgam.slight_right w
  poly := Amalgam.Slight.poly

theorem thick_eq : (slight S R).Thick 4⁻¹ = Resists S R := rfl

theorem exists_lift (i) : ∃ φ : Op (SquareField L n) →ₒ S.G, ∀ s, φ (sqX L n s) = S.x (B.T.f i s) ∧ φ (emb 𝔽 _ s) = S.y (B.T.f i s) := by
  obtain ⟨φ, a, b⟩ := (isPair_sq 𝓖).exists_hom (a' := (S.x.comp (B.T.f i)).toRingHom) (c' := (S.y.comp (B.T.f i)).toRingHom) (isAmenable 𝓖 B.two)
    ⟨fun a => let ⟨b, e⟩ := B.T.legs i a; by simpa [e] using S.agree b, free_hom _, fun {z _ _} p h t => by
      obtain ⟨b, e, l⟩ := S.shadow {B.T.f i z} (B.T.f i t)
      simpa [e] using (B.T.apart i p h _ (subset_field _ (B.T.base_mem i b))).trans (l _ (by simp))⟩ field_sq
  simp only [OpHom.coe_toRingHom, OpHom.comp_apply] at a b
  refine (exists_opHom φ field_sq ?_).imp fun _ e s => by simp only [e, a, b, and_self]
  rintro g _ (⟨s, rfl⟩ | ⟨s, rfl⟩) <;> rw [← map_smul] <;> simp only [a, b] <;> simp only [map_smul]

variable {S R} in
theorem Within.slight {β} (h : Within R β) (i) {φ : Op (SquareField L n) →ₒ S.G} (e : ∀ s, φ (sqX L n s) = S.x (B.T.f i s) ∧ φ (emb 𝔽 _ s) = S.y (B.T.f i s)) {δ} (q : 0 < δ) :
    ∃ γ > 0, ∀ N : Set (poly (sqX L n)), (∀ g ∈ N, g.1 ∈ span 𝔽ᵐᵒᵖ (range (sqX L n))) → (∀ t ∈ touches L β, Thin 1 γ (t.z '' N)) → S.Slight R δ ((φ ·.1) '' N) := by
  classical
  obtain ⟨ψ, val, h⟩ := h i
  refine (h δ q).imp fun γ => .imp_right fun h N two thin A s => ?_
  obtain ⟨M, sub, rfl⟩ := Finset.subset_set_image_iff.1 s
  refine (h M M.finite_toSet fun t m => (thin t m).mono le_rfl le_rfl (image_mono sub)).imp fun w => .imp_right fun h => Finset.forall_mem_image.2 fun g m => (h g m).imp fun r k => ?_
  obtain ⟨j, c, u, eq⟩ := Submodule.mem_span_set'.1 (two g (sub m))
  choose a o using fun i => (u i).2
  obtain rfl : ∑ i, px _ (a i) * py _ (c i).unop = g := Subtype.ext ((AddSubmonoidClass.coe_finsetSum ..).trans (.trans (by simp only [← o]; rfl) eq))
  refine ⟨Fin j, inferInstance, (B.T.f i <| a ·), (B.T.f i <| c · |>.unop), Prod.ext ?_ ((Finset.sum_congr rfl fun _ _ => by rw [map_mul, (val _).1, (val _).2]).trans
    ((map_sum ψ ..).symm.trans k))⟩
  rw [AddSubmonoidClass.coe_finsetSum, map_sum]
  exact Finset.sum_congr (s₁ := .univ) rfl fun l _ => ((map_mul φ ..).trans (congrArg₂ _ (e (a l)).1 (e (c l).unop).2)).symm

end Fibred
end FormsAsCovers.Summit.Diagonal.True
