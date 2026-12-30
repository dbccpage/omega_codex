import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Deformation.FirstOrder

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Submodule PowerSeries LinearMap
variable {O O' R S K J M G : Type} [Group O] [TopologicalSpace O] [Group O'] [TopologicalSpace O'] [CommRing R] [IsDomain R] [TopologicalSpace R] [IsTopologicalRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [Fintype J] [Fintype G] [Monoid M]
theorem span_range_pi_eq_top_of_no_intertwiner (bu : BU) {D I : Type} [Finite D] [Fintype I] [DecidableEq I] (r : D → M →* Matrix I I K) (h : ∀ i, span K (Set.range (r i)) = ⊤)
    (n : ∀ i k, i ≠ k → ∀ s, (∀ u, s * r i u = r k u * s) → s = 0) : span K (Set.range fun u i => r i u) = ⊤ := by
  have e := (bu K M D (fun _ => I → K) fun i => (Matrix.toLinAlgEquiv' : _ ≃ₐ[K] _).toMonoidHom.comp (r i)).2 (fun i => by
    rw [← (Matrix.toLin' (R := K) (m := I) (n := I)).range, ← Submodule.map_top, ← h i, Submodule.map_span, ← Set.range_comp]; rfl) fun i k a s b => by
      obtain ⟨s, rfl⟩ := Matrix.toLin'.surjective s
      rw [n i k a s fun u => Matrix.toLin'.injective (by rw [Matrix.toLin'_mul, Matrix.toLin'_mul]; exact b u), map_zero]
  let f := LinearEquiv.piCongrRight fun _ : D => Matrix.toLin' (R := K) (m := I) (n := I)
  refine map_injective_of_injective (f := f.toLinearMap) f.injective ?_
  rw [Submodule.map_top, f.range, ← e, Submodule.map_span, ← Set.range_comp]; rfl
omit [IsTopologicalRing S] in
theorem s5_top {A I : Type} [CommRing A] [Algebra A K] [Fintype I] [DecidableEq I] {η : O →* S} {α : S →+* A} {B : I → O → A} (F : isBasisWithExtraVector (CocycleSpan η α) B fun x => α (η x) - 1) (κ : M → O → O)
    (e : ∀ u x, η (κ u x) = η x) {r : M → Matrix I I A} {t : M → I → A} (h : ∀ u a, B a ∘ κ u = ∑ c, r u a c • B c + t u a • fun x => α (η x) - 1)
    (s : span K (Set.range fun u => (r u).map (algebraMap A K)) = ⊤) : SpansCohomologyEndomorphisms η ((algebraMap A K).comp α) κ := by
  have g : ∀ (c : I → A) (t : A), algebraMap A K ∘ (∑ a, c a • B a + t • fun x => α (η x) - 1) = ∑ a, algebraMap A K (c a) • algebraMap A K ∘ B a + algebraMap A K t • fun x => algebraMap A K (α (η x)) - 1 :=
    fun c t => funext fun x => by simp [-algebraMap_smul]
  refine exists_finsupp_sub_sum_mem_span_singleton (k := fun u => funLeft K K (κ u)) (b := fun a => algebraMap A K ∘ B a) (t := fun u a => algebraMap A K (t u a)) (fun w m => ?_) (fun a => ?_)
    (fun u a => (congrArg (algebraMap A K ∘ ·) (h u a)).trans (g _ _)) (fun u => funext fun x => by simp [funLeft_apply, e]) s
  · refine (span_le (p := LinearMap.range ((Fintype.linearCombination K _).coprod (toSpanSingleton K _ _))).2 ?_ m).elim fun y e => ⟨y.1, y.2, e.symm⟩
    rintro _ ⟨y, u, rfl⟩
    obtain ⟨c, t, e⟩ := (F.1 _).1 (subset_span ⟨y, u, rfl⟩)
    exact ⟨(_, _), ((congrArg (algebraMap A K ∘ ·) e).trans (g _ _)).symm⟩
  · refine span_le (p := ((CocycleSpan η _).restrictScalars A).comap ((Algebra.linearMap A K).compLeft O)).2 ?_ (s5_b F a)
    rintro _ ⟨y, u, rfl⟩
    exact subset_span ⟨y, u, rfl⟩
omit [IsDomain R] in
theorem s5_f0 {θ : O →* R} {D : Finset (O →* R)} {i : O' →* O} {I : Type} [Fintype I] {b : D → I → O → K} (ic : Continuous i) (θc : Continuous θ) (d1 : ∀ ψ : D, ∀ x, ψ.1 (i x) = 1) {x} (nt : θ (i x) ≠ 1)
    (F : ∀ ψ : D, isBasisWithExtraVector (CocycleSpan (ψ.1 * θ) (algebraMap R K)) (b ψ) fun x => algebraMap R K ((ψ.1 * θ) x) - 1)
    (s1 : ∀ w ∈ CocycleSpan (θ.comp i) (algebraMap R K), ∃ y : D → O → K, (∀ χ, y χ ∈ CocycleSpan (χ.1 * θ) (algebraMap R K)) ∧ w - ∑ χ, y χ ∘ i ∈ CoboundarySpan (θ.comp i) (algebraMap R K))
    (s2 : ∀ y : D → O → K, (∀ χ, y χ ∈ CocycleSpan (χ.1 * θ) (algebraMap R K)) → ∑ χ, y χ ∘ i ∈ CoboundarySpan (θ.comp i) (algebraMap R K) → ∀ χ, y χ ∈ CoboundarySpan (χ.1 * θ) (algebraMap R K)) :
    isBasisWithExtraVector (CocycleSpan (θ.comp i) (algebraMap R K)) (fun s : D × I => b s.1 s.2 ∘ i) fun x => algebraMap R K ((θ.comp i) x) - 1 := by
  refine ⟨fun w => ⟨fun h => ?_, ?_⟩, fun e τ h => ?_⟩
  · obtain ⟨y, y1, y2⟩ := s1 w h
    choose e f g using fun χ => ((F χ).1 _).1 (y1 χ)
    obtain ⟨τ, hτ⟩ := mem_span_singleton.1 y2
    refine ⟨fun s => e s.1 s.2, τ + ∑ χ, f χ, funext fun x => ?_⟩
    rw [← eq_sub_iff_add_eq.1 hτ]
    simp [g, d1, Fintype.sum_prod_type, Finset.sum_add_distrib, add_mul, Finset.sum_mul, add_left_comm]
  · rintro ⟨e, τ, rfl⟩
    exact add_mem (sum_mem fun s _ => smul_mem _ _ (comp_mem_cocycleSpan₂ i ic (by simp [d1]) (s5_b (F _) _))) (smul_mem _ _ (sub_one_mem_cocycleSpan (θ := θ.comp i) (θc.comp ic)))
  · have := s2 (fun χ => ∑ d, e (χ, d) • b χ d) (fun χ => sum_mem fun _ _ => smul_mem _ _ (s5_b (F _) _)) (mem_span_singleton.2 ⟨-τ, by
      rw [neg_smul, ← eq_neg_of_add_eq_zero_left h]; ext; simp [Fintype.sum_prod_type]⟩)
    obtain rfl : e = 0 := funext fun s => by
      obtain ⟨f, g⟩ := mem_span_singleton.1 (this s.1)
      exact congrFun ((F s.1).2 (fun d => e (s.1, d)) (-f) (by rw [← g]; simp)).1 s.2
    exact ⟨rfl, by simpa [sub_eq_zero, map_eq_one_iff _ (IsFractionRing.injective R K), nt] using congrFun h x⟩
end ProPGrothendieck.MarkedExtensions₂.B
