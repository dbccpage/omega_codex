import Gln.ArtinConjecture.AllFields.GammaSpaces.Picard.ComonoidSections
open CategoryTheory MonoidalCategory Limits
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Pic

variable {C : Type*} [Category* C] [Preadditive C]

structure Cof {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : Prop where
  zero : f ≫ g = 0
  desc {W : C} (h : Y ⟶ W) : f ≫ h = 0 → ∃ k, g ≫ k = h
  epi (r : Y ⟶ X) : f ≫ r = 𝟙 X → Epi g

theorem Cof.isIso {V : ℕ → C} {S T P : C} {ι : ∀ j, V j ⟶ S} (c : IsColimit (Cofan.mk S ι)) (α : ∀ j, V j ⟶ P) (σ : ∀ j, P ⟶ V (j + 1))
    (e : ∀ j, σ j ≫ α _ = 𝟙 P) {f : S ⟶ S} {g : S ⟶ T} (h : Cof f g) (hf : ∀ j, ι j ≫ f = ι j - (α j ≫ σ j) ≫ ι _) {t} (ht : ∀ j, ι j ≫ g ≫ t = α j) : IsIso t := by
  have ext {W} {a b : S ⟶ W} : (∀ j, ι j ≫ a = ι j ≫ b) → a = b := Cofan.IsColimit.hom_ext c a b
  obtain ⟨r, hr⟩ : ∃ r : S ⟶ S, ∀ j, ι j ≫ r = ι j - α j ≫ ∑ i ∈ .range j, σ i ≫ ι _ := ⟨_, Cofan.IsColimit.fac c _⟩
  have := h.epi r (ext fun j => by simp [reassoc_of% hf, hr, reassoc_of% e, Finset.sum_range_succ])
  have k (j) : ι j ≫ g = α j ≫ σ j ≫ ι _ ≫ g := by simpa [h.zero, sub_eq_zero] using (hf j =≫ g).symm
  have l (j) : σ 0 ≫ ι _ ≫ g = σ j ≫ ι _ ≫ g := by
    induction j with
    | zero => rfl
    | succ j ih => rw [ih, k (j + 1), reassoc_of% e]
  exact ⟨σ 0 ≫ ι _ ≫ g, (cancel_epi g).1 (ext fun j => by rw [reassoc_of% ht, l j, ← k, Category.comp_id]), by simp only [Category.assoc, ht, e]⟩

variable [MonoidalCategory C]

variable (C) in
class Exact : Prop where
  [has : HasColimitsOfShape (Discrete ℕ) C]
  sums (A : C) : PreservesColimitsOfShape (Discrete ℕ) (tensorRight A)
  cone {X Y : C} (f : X ⟶ Y) : ∃ (Z : C) (g : Y ⟶ Z), ∀ {A} {Φ : C ⥤ C}, (tensorRight A ≅ Φ) → Cof (Φ.map f) (Φ.map g)

variable [BraidedCategory C] [MonoidalPreadditive C] [E : Exact C] (K : CocommComonoid C) [(tensorRight K.X).ReflectsIsomorphisms]

theorem telescope {A Z : C} {Φ : C ⥤ C} (i : tensorRight A ≅ Φ) {S : Type*} (b : S → C) (ε : ∀ x, Φ.obj (b x) ⟶ 𝟙_ C) (s : ∀ x, Φ.obj (b x) ⟶ Z)
    (step : ∀ x, ∃ (y : S) (u : b x ⟶ b y) (σ : _), Φ.map u ≫ ε y = ε x ∧ Φ.map u ≫ s y = s x ∧ σ ≫ ε y = K.κ _ ∧ K.κ _ ≫ Φ.map u = ε x ▷ K.X ≫ σ) (x₀ : S) :
    (∃ T, Nonempty (Φ.obj T ≅ 𝟙_ C)) ∧ ∃ w, ε x₀ ≫ w = s x₀ := by
  choose next u σ hε hs hσ hκ using step
  let y (n : ℕ) : S := n.rec x₀ fun _ => next
  obtain ⟨x, rfl, u, σ, hε, hs, hσ, hκ⟩ : ∃ x : ℕ → S, x 0 = x₀ ∧ ∃ (u : ∀ j, b (x j) ⟶ b (x (j + 1))) (σ : ∀ j, 𝟙_ C ⊗ K.X ⟶ Φ.obj (b (x (j + 1)))),
      (∀ j, Φ.map (u j) ≫ ε _ = ε _) ∧ (∀ j, Φ.map (u j) ≫ s _ = s _) ∧ (∀ j, σ j ≫ ε _ = K.κ _) ∧ ∀ j, K.κ _ ≫ Φ.map (u j) = ε _ ▷ K.X ≫ σ j :=
    ⟨y, rfl, (u <| y ·), (σ <| y ·), (hε <| y ·), (hs <| y ·), (hσ <| y ·), (hκ <| y ·)⟩
  have := E.has
  have := E.sums
  have := preservesColimitsOfShape_of_natIso (J := Discrete ℕ) i
  have := Functor.additive_of_iso i
  let ι := Sigma.ι fun j => b (x j)
  have ex (k : ∀ j, b (x j) ⟶ ∐ fun j => b (x j)) : ∃ f, ∀ j, ι j ≫ f = k j := ⟨_, Sigma.ι_desc k⟩
  obtain ⟨f, hf⟩ := ex fun j => ι j - u j ≫ ι (j + 1)
  replace hf (j) : Φ.map (ι j) ≫ Φ.map f = Φ.map (ι j) - Φ.map (u j) ≫ Φ.map (ι (j + 1)) := by simpa using congrArg Φ.map (hf j)
  obtain ⟨T, g, h⟩ := E.cone f
  have c := isColimitOfHasCoproductOfPreservesColimit Φ fun j => b (x j)
  have desc {Z} (s : ∀ j, Φ.obj (b (x j)) ⟶ Z) (hs : ∀ j, Φ.map (u j) ≫ s _ = s _) : ∃ t, ∀ j, Φ.map (ι j) ≫ Φ.map g ≫ t = s j := by
    obtain ⟨a, ha⟩ : ∃ a, ∀ j, Φ.map (ι j) ≫ a = s j := ⟨_, Cofan.IsColimit.fac c _⟩
    obtain ⟨t, rfl⟩ := (h i).desc a (Cofan.IsColimit.hom_ext c _ _ fun j => show Φ.map (ι j) ≫ Φ.map f ≫ a = Φ.map (ι j) ≫ 0 by simp [reassoc_of% hf, ha, hs])
    exact ⟨t, ha⟩
  obtain ⟨t, ht⟩ := desc (fun _ => ε _) hε
  obtain ⟨w, hw⟩ := desc (fun _ => s _) hs
  have : IsIso (t ▷ K.X) := by
    refine Cof.isIso (ι := fun j => Φ.map (ι j) ▷ K.X) (isColimitOfHasCoproductOfPreservesColimit (Φ ⋙ tensorRight K.X) fun j => b (x j))
      (fun j => ε _ ▷ K.X) (fun j => K.ex _ (𝟙 _) ≫ σ j ▷ K.X) (fun j => ?_) (f := Φ.map f ▷ K.X) (g := Φ.map g ▷ K.X)
      (h (tensorRightTensor A K.X ≪≫ Functor.isoWhiskerRight i _)) (fun j => ?_) fun j => ?_
    · rw [Category.assoc, ← comp_whiskerRight, hσ, K.ex_κ']
    · rw [K.ex_nat_assoc, ← comp_whiskerRight _ (σ j), ← hκ, comp_whiskerRight, K.ex_κ'_assoc, ← comp_whiskerRight, ← comp_whiskerRight, hf]
      exact (tensorRight K.X).map_sub
    · simp only [← comp_whiskerRight, ht]
  have : IsIso ((tensorRight K.X).map t) := this
  have := isIso_of_reflects_iso t (tensorRight K.X)
  exact ⟨⟨T, ⟨asIso t⟩⟩, inv t ≫ w, by simp [← ht 0, hw]⟩

theorem exists_inverse {L : C} {s : K.X ⟶ L} (h : K.Triv s) : ∃ T, Nonempty (T ⊗ L ≅ 𝟙_ C) := by
  have step (b : C) (ε : b ⊗ L ⟶ 𝟙_ C) (σ) (e : σ ≫ ε = K.κ _) :
      ∃ (b' : C) (u : b ⟶ b') (ε' : _), u ▷ L ≫ ε' = ε ∧ K.κ _ ≫ u ▷ L = ε ▷ K.X ≫ σ ≫ u ▷ L := by
    obtain ⟨i, y, hy⟩ := CocommComonoid.exists_full h (K.κ _ - ε ▷ K.X ≫ σ)
    obtain ⟨b', u, c⟩ := E.cone y
    replace c : Cof (y ▷ L) (u ▷ L) := c (.refl (tensorRight L))
    obtain ⟨ε', k⟩ := c.desc ε ((cancel_epi i.hom).1 (by simp [reassoc_of% hy, e, K.κ_nat]))
    exact ⟨b', u, ε', k, by simpa [c.zero, sub_eq_zero] using (hy =≫ u ▷ L).symm⟩
  obtain ⟨i, -⟩ := CocommComonoid.exists_full (M := 𝟙_ C) (N := L) h 0
  refine (telescope K (.refl (tensorRight L)) (S := Σ b, {ε : b ⊗ L ⟶ 𝟙_ C // ∃ σ, σ ≫ ε = K.κ _}) (·.1) (·.2.1) (·.2.1) ?_
    ⟨_, i.inv ≫ K.κ _, i.hom, by simp⟩).1
  rintro ⟨b, ε, σ, e⟩
  obtain ⟨b', u, ε', k, l⟩ := step b ε σ e
  have : (σ ≫ u ▷ L) ≫ ε' = K.κ _ := by rw [Category.assoc, k, e]
  exact ⟨⟨b', ε', _, this⟩, u, _, k, k, this, l⟩

end ArtinAllFields.GammaSpaceModel.Pic
