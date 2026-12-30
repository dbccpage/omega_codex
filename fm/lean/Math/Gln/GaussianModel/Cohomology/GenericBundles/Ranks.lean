import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.RankInHeart

namespace FormsAsCovers.Hall.Angles.RankFn

open CategoryTheory Limits RamanujanBound

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (F : RankFn D) {A B C X Y : D} {f : A ⟶ B} {g : B ⟶ C} {ι : Type} [Fintype ι]

theorem le_of_eq_comp {f : X ⟶ Y} {g : A ⟶ B} (u : X ⟶ A) (v : B ⟶ Y) (h : u ≫ g ≫ v = f := by simp) : F.r f ≤ F.r g :=
  h ▸ (F.right ..).trans (F.left ..)

theorem r_map {X Y : ι → D} (f : ∀ i, X i ⟶ Y i) : F.r (biproduct.map f) = ∑ i, F.r (f i) := by
  classical
  suffices ∀ s : Finset ι, F.r (∑ i ∈ s, biproduct.π X i ≫ f i ≫ biproduct.ι Y i) = ∑ i ∈ s, F.r (f i) by rw [biproduct.map_eq, this]
  intro s
  induction s using Finset.induction with
  | empty => exact F.zero ..
  | insert i s n ih =>
    have e : F.r (biproduct.π X i ≫ f i ≫ biproduct.ι Y i) ≤ F.r (f i) := F.le_of_eq_comp _ _ rfl
    rw [Finset.sum_insert n, Finset.sum_insert n, ← ih]
    have a : biproduct.ι X i ≫ ∑ i ∈ s, biproduct.π X i ≫ f i ≫ biproduct.ι Y i = 0 :=
      (Preadditive.comp_sum ..).trans (Finset.sum_eq_zero fun j m => by simp [biproduct.ι_π_ne_assoc _ (show i ≠ j by grind)])
    have b : (∑ i ∈ s, biproduct.π X i ≫ f i ≫ biproduct.ι Y i) ≫ biproduct.π Y i = 0 :=
      (Preadditive.sum_comp ..).trans (Finset.sum_eq_zero fun j m => by simp [biproduct.ι_π_ne _ (show j ≠ i by grind)])
    generalize ∑ i ∈ s, biproduct.π X i ≫ f i ≫ biproduct.ι Y i = g at a b
    refine le_antisymm (by grw [F.add_le, e]) ?_
    grw [F.le_of_eq_comp (f := f i) (g := f i ≫ biproduct.ι Y i) (𝟙 _) (biproduct.π Y i)]
    obtain ⟨q, c⟩ : ∃ q, (biproduct.π X i ≫ f i ≫ biproduct.ι Y i + g) ≫ q = g :=
      ⟨_, (Preadditive.comp_sub _ (𝟙 _) (biproduct.π Y i ≫ biproduct.ι Y i)).trans (by simp [reassoc_of% b])⟩
    have k := F.frobenius (biproduct.ι X i) (biproduct.π X i ≫ f i ≫ biproduct.ι Y i + g) q
    rw [c] at k
    simpa [a, F.zero] using k

theorem dim_biproduct (X : ι → D) : F.dim (⨁ X) = ∑ i, F.dim (X i) :=
  .trans (congrArg F.r (by ext; simp)) (F.r_map fun i => 𝟙 (X i))

structure IsExact (f : A ⟶ B) (g : B ⟶ C) : Prop where
  zero : f ≫ g = 0
  add : F.r f + F.r g = F.dim B

theorem isExact (t : IsTri f g) : F.IsExact f g := ⟨t.zero, F.exact t⟩

theorem isExact_of_lift (z : f ≫ g = 0) (h : ∀ {X} (u : X ⟶ B), u ≫ g = 0 → ∃ v, v ≫ f = u) : F.IsExact f g := by
  obtain ⟨K, k, t⟩ := IsTri.cocone g
  obtain ⟨u, a⟩ := h k t.zero
  obtain ⟨v, b⟩ := t.lift f z
  exact ⟨z, le_antisymm (a ▸ F.right u f) (b ▸ F.right v k) ▸ F.exact t⟩

namespace IsExact

variable {F}

theorem desc (h : F.IsExact f g) (w : X ⟶ B) : F.r (biprod.desc f w) = F.r f + F.r (w ≫ g) := by
  have a := F.frobenius biprod.inl (biprod.desc f w) g
  have b : F.r (biprod.desc f w ≫ g) = F.r (w ≫ g) :=
    le_antisymm (F.le_of_eq_comp biprod.snd (𝟙 _) (by ext <;> simp [h.zero])) (F.le_of_eq_comp biprod.inr (𝟙 _))
  simp only [biprod.inl_desc, biprod.inl_desc_assoc, h.zero, F.zero] at a
  linarith [F.sylvester (biprod.desc f w) g, h.add]

theorem swap (h : F.IsExact f g) {u : X ⟶ B} {v : B ⟶ Y} (k : F.IsExact u v) : F.r f + F.r (u ≫ g) = F.r u + F.r (f ≫ v) := by
  rw [← h.desc, ← k.desc]
  apply le_antisymm <;> exact F.le_of_eq_comp (biprod.desc biprod.inr biprod.inl) (𝟙 _) (by ext <;> simp)

theorem ghost (h : F.IsExact f g) (u : X ⟶ B) (v : B ⟶ Y) : F.r (u ≫ v) ≤ F.r (u ≫ g) + F.r (f ≫ v) := by
  obtain ⟨K, k, t⟩ := IsTri.cocone (u ≫ g)
  have a : F.r (biprod.desc f (k ≫ u)) = F.r f := by rw [h.desc, Category.assoc, t.zero, F.zero, add_zero]
  have b := F.frobenius biprod.inl (biprod.desc f (k ≫ u)) v
  have c : F.r (k ≫ u ≫ v) ≤ F.r (biprod.desc f (k ≫ u) ≫ v) := F.le_of_eq_comp biprod.inr (𝟙 _)
  simp only [biprod.inl_desc, biprod.inl_desc_assoc] at b
  linarith [F.sylvester k (u ≫ v), F.exact t]

theorem map {X Y Z : ι → D} {f : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i} (h : ∀ i, F.IsExact (f i) (g i)) : F.IsExact (biproduct.map f) (biproduct.map g) :=
  ⟨biproduct.hom_ext _ _ fun i => by simp [(h i).zero], by simp only [r_map, dim_biproduct, ← Finset.sum_add_distrib, fun i => (h i).add]⟩

theorem of_comp {u : X ⟶ A} (h : F.IsExact (u ≫ f) g) (z : f ≫ g = 0) : F.IsExact f g :=
  ⟨z, by linarith [z ▸ F.sylvester f g, F.zero A C, h.add, F.right u f]⟩

end IsExact

end FormsAsCovers.Hall.Angles.RankFn
