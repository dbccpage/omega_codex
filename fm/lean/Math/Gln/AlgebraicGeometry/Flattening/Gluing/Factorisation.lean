import Gln.AlgebraicGeometry.Flattening.NagataStatements

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace FlatteningTheory.Join

theorem app {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (e : f ≫ g = h) (x : X) : g (f x) = h x := by
  rw [← e, Scheme.Hom.comp_apply]

theorem app2 {X Y Y' Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z} (e : f ≫ g = f' ≫ g') (x : X) :
    g (f x) = g' (f' x) := by
  rw [app e, Scheme.Hom.comp_apply]

section
variable {W A B : Scheme.{u}} (a : W ⟶ A) (b : W ⟶ B) [IsOpenImmersion a] [IsOpenImmersion b]
instance inl_open : IsOpenImmersion (pushout.inl a b) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (span a b) WalkingSpan.left))
instance inr_open : IsOpenImmersion (pushout.inr a b) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (span a b) WalkingSpan.right))

theorem pushout_surj (y : ↥(pushout a b)) : y ∈ Set.range (pushout.inl a b) ∨ y ∈ Set.range (pushout.inr a b) := by
  obtain ⟨i, x, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (span a b) y
  rcases i with _ | _ | _
  · exact Or.inl ⟨a x, app (colimit.w (span a b) WalkingSpan.Hom.fst) x⟩
  · exact Or.inl ⟨x, rfl⟩
  · exact Or.inr ⟨x, rfl⟩

theorem exists_of_pushout_inl_eq_inr (x : A) (y : B) (e : pushout.inl a b x = pushout.inr a b y) : ∃ w, a w = x ∧ b w = y := by
  obtain ⟨k, fi, fj, w, h1, h2⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff (span a b)
    (i := WalkingSpan.left) (j := WalkingSpan.right)).1 e
  rcases k with _ | _ | _
  · obtain rfl : fi = WalkingSpan.Hom.fst := Subsingleton.elim _ _
    obtain rfl : fj = WalkingSpan.Hom.snd := Subsingleton.elim _ _
    exact ⟨w, h1, h2⟩
  · exact nomatch fj
  · exact nomatch fi

theorem desc_open {Z : Scheme.{u}} (s : A ⟶ Z) (t : B ⟶ Z) [IsOpenImmersion s] [IsOpenImmersion t] (e : a ≫ s = b ≫ t)
    (H : ∀ x y, s x = t y → ∃ w, a w = x ∧ b w = y) : IsOpenImmersion (pushout.desc s t e) := by
  have h1 := pushout.inl_desc s t e
  have h2 := pushout.inr_desc s t e
  refine IsOpenImmersion.of_forall_source_exists _ (fun x y h => ?_) fun x => ?_
  · obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := pushout_surj a b x <;> obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := pushout_surj a b y <;>
      simp only [app h1, app h2] at h
    · rw [s.isOpenEmbedding.injective h]
    · obtain ⟨w, rfl, rfl⟩ := H _ _ h
      exact app2 pushout.condition w
    · obtain ⟨w, rfl, rfl⟩ := H _ _ h.symm
      exact app2 pushout.condition.symm w
    · rw [t.isOpenEmbedding.injective h]
  · obtain h | h := pushout_surj a b x
    · exact ⟨_, _, inferInstance, h, by rwa [h1]⟩
    · exact ⟨_, _, inferInstance, h, by rwa [h2]⟩
end

theorem sat {W G X : Scheme.{u}} (ι : W ⟶ G) (p : G ⟶ X) [IsSeparated p] [IsOpenImmersion (ι ≫ p)] (hd : DenseRange ι)
    (z : G) (w : W) (h : p z = p (ι w)) : z ∈ Set.range ι := by
  let s : W ⟶ pullback p (ι ≫ p) := pullback.lift ι (𝟙 _) (by simp)
  have e : s ≫ pullback.fst _ _ = ι := pullback.lift_fst _ _ _
  have : IsClosedImmersion (s ≫ pullback.snd _ _) := by rw [pullback.lift_snd]; infer_instance
  have := IsClosedImmersion.of_comp s (pullback.snd _ _)
  obtain ⟨t, rfl, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := p) (g := ι ≫ p) z w (by simpa using h)
  have ho := (pullback.fst p (ι ≫ p)).isOpenEmbedding
  have hs : Dense (Set.range s) := (Dense.preimage hd ho.isOpenMap).mono (by
    rintro t ⟨w, hw⟩
    exact ⟨w, ho.injective ((app e w).trans hw)⟩)
  obtain ⟨w, rfl⟩ : t ∈ Set.range s := s.isClosedEmbedding.isClosed_range.closure_subset (hs t)
  exact ⟨w, (app e w).symm⟩

theorem loc {A B Y S : Scheme.{u}} (g : Y ⟶ S) (a : A ⟶ Y) (b : B ⟶ Y) [IsOpenImmersion a] [IsOpenImmersion b]
    (h : IsClosed (Set.range (pullback.mapDesc a b g))) (t : ↥(pullback g g)) (ha : pullback.fst g g t ∈ Set.range a)
    (hb : pullback.snd g g t ∈ Set.range b) (ht : t ∉ Set.range (pullback.diagonal g)) :
    (Set.range (pullback.diagonal g))ᶜ ∈ nhds t := by
  have H := pullback_map_diagonal_isPullback a b g
  obtain ⟨t, rfl⟩ := (Scheme.Pullback.range_map (a ≫ g) (b ≫ g) g g a b (𝟙 _) (by simp) (by simp)).ge ⟨ha, hb⟩
  refine Filter.mem_of_superset ((Scheme.Hom.isOpenEmbedding _).isOpenMap.image_mem_nhds (h.isOpen_compl.mem_nhds ?_)) ?_
  · rintro ⟨s, rfl⟩
    exact ht ⟨_, app2 H.w s⟩
  · rintro _ ⟨s, hs, rfl⟩ ⟨y, hy⟩
    obtain ⟨p, -, rfl⟩ := Scheme.exists_preimage_of_isPullback H y s hy
    exact hs ⟨p, rfl⟩

theorem cross {S X₁ X₂ Y₁ Y₂ Y G W : Scheme.{u}} {g₁ : X₁ ⟶ S} {g₂ : X₂ ⟶ S} {y₁ : Y₁ ⟶ X₁} {y₂ : Y₂ ⟶ X₂}
    {i₁ : Y₁ ⟶ Y} {i₂ : Y₂ ⟶ Y} {g : Y ⟶ S} {p₁ : G ⟶ X₁} {p₂ : G ⟶ X₂} {ι : W ⟶ G} {w₁ : W ⟶ Y₁} {w₂ : W ⟶ Y₂}
    [IsOpenImmersion y₁] [IsOpenImmersion y₂] [IsOpenImmersion i₂] [IsProper p₁] [IsSeparated g₂]
    (e₁ : i₁ ≫ g = y₁ ≫ g₁) (e₂ : i₂ ≫ g = y₂ ≫ g₂) (e : p₁ ≫ g₁ = p₂ ≫ g₂) (f₁ : w₁ ≫ y₁ = ι ≫ p₁)
    (f₂ : w₂ ≫ y₂ = ι ≫ p₂) (c : w₁ ≫ i₁ = w₂ ≫ i₂) (H : ∀ z, p₁ z ∈ Set.range y₁ → p₂ z ∈ Set.range y₂ → z ∈ Set.range ι)
    (K : ∀ x y, i₁ x = i₂ y → ∃ w, w₁ w = x) : IsClosed (Set.range (pullback.mapDesc i₁ i₂ g)) := by
  let γ := pullback.lift p₁ p₂ e
  have : IsProper (γ ≫ pullback.fst _ _) := by rw [pullback.lift_fst]; infer_instance
  have := IsProper.of_comp γ (pullback.fst _ _)
  let n := pullback.map (i₁ ≫ g) (i₂ ≫ g) g₁ g₂ y₁ y₂ (𝟙 _) (by simp [e₁]) (by simp [e₂])
  let l := pullback.lift w₁ w₂ c
  have E : (l ≫ pullback.mapDesc i₁ i₂ g) ≫ n = ι ≫ γ := by
    apply pullback.hom_ext <;> simp only [l, n, γ, f₁, f₂, pullback.mapDesc, pullback.map, Category.assoc,
      Category.comp_id, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
  convert γ.isClosedMap.isClosed_range.preimage n.continuous
  ext t
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨w, hw⟩ := K _ _ (app2 (pullback.condition (f := i₁) (g := i₂)) s)
    obtain rfl : l w = s := (pullback.fst i₁ i₂).isOpenEmbedding.injective ((app (pullback.lift_fst _ _ _) w).trans hw)
    exact ⟨ι w, by rw [← app2 E, Scheme.Hom.comp_apply]⟩
  · rintro ⟨z, hz⟩
    have := (Scheme.Pullback.range_map _ _ _ _ _ _ _ _ _).le ⟨t, hz.symm⟩
    obtain ⟨w, rfl⟩ := H z (app (pullback.lift_fst _ _ e) z ▸ this.1) (app (pullback.lift_snd _ _ e) z ▸ this.2)
    exact ⟨l w, n.isOpenEmbedding.injective (by rw [← hz, ← app2 E, Scheme.Hom.comp_apply])⟩

theorem fac {R : Type u} [CommRing R] [IsLocalRing R] {V X : Scheme.{u}} (i : V ⟶ X) [IsOpenImmersion i]
    (l : Spec (.of R) ⟶ X) (h : l (IsLocalRing.closedPoint R) ∈ Set.range i) : ∃ l', l' ≫ i = l := by
  refine ⟨_, IsOpenImmersion.lift_fac i l ?_⟩
  rintro _ ⟨x, rfl⟩
  exact ((IsLocalRing.specializes_closedPoint x).map l.continuous).mem_open i.isOpenEmbedding.isOpen_range h

end FlatteningTheory.Join
