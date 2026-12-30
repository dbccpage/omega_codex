import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.Pencil
import Gln.GaussianModel.Ramanujan.Field.LengthCategories

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Hall.Angles.Values

open CategoryTheory Limits RamanujanBound
open GaussianFoundations (Site)
open GaussianFoundations.Laurent (OpField OpHom Lies exists_lies)

variable {F : Type} [OpField F] {B C M N : Type*} [Category B] [Category C] [Category M] [Category N] [Abelian M] [Abelian N] {T : C ⥤ M}

variable (F T) in
def HasSpectators : Prop := ∃ ρ : ∀ X, F →+* End (T.obj X), (∀ X Y (f : X ⟶ Y) x, act (ρ X) x ≫ T.map f = T.map f ≫ act (ρ Y) x) ∧
  ∀ X (α : Type) [Finite α] (f : α → (X ⟶ X)) (S : Set Site), S.Countable → ∃ σ : F →+* End (T.obj X),
    (∀ a x, act σ x ≫ T.map (f a) = T.map (f a) ≫ act σ x) ∧ (∀ x, Lies S x → act σ x = act (ρ X) x) ∧ ∀ x, Lies Sᶜ x → ∃ b, act σ x = T.map b

namespace HasSpectators

theorem post (h : HasSpectators F T) (G : M ⥤ N) [G.Additive] : HasSpectators F (T ⋙ G) := by
  obtain ⟨ρ, n, h⟩ := h
  refine ⟨fun X => mapAction (ρ X) G, fun X Y f x => by simpa using G.congr_map (n X Y f x), fun X α _ f S c => ?_⟩
  obtain ⟨σ, u, v, w⟩ := h X α f S c
  exact ⟨mapAction σ G, fun a x => by simpa using G.congr_map (u a x), fun x l => G.congr_map (v x l), fun x l => (w x l).imp fun _ => G.congr_map⟩

theorem pre (h : HasSpectators F T) (G : B ⥤ C) [G.Full] : HasSpectators F (G ⋙ T) := by
  obtain ⟨ρ, n, h⟩ := h
  refine ⟨fun X => ρ (G.obj X), fun _ _ f => n _ _ (G.map f), fun X α _ f S c => ?_⟩
  obtain ⟨σ, u, v, w⟩ := h _ α (fun a => G.map (f a)) S c
  exact ⟨σ, u, v, fun x l => G.map_surjective.exists.1 (w x l)⟩

theorem neglect [Abelian C] [SemiLength C] [(NullSerreQuotient.Q C).Full] {T : NullSerreQuotient C ⥤ M} (h : HasSpectators F (NullSerreQuotient.Q C ⋙ T)) : HasSpectators F T := by
  obtain ⟨ρ, n, h⟩ := h
  refine ⟨fun X => ρ X.out, fun X Y f => ?_, fun X α _ f S c => ?_⟩ <;> obtain ⟨X, rfl⟩ := NullSerreQuotient.obj_surjective X
  · obtain ⟨Y, rfl⟩ := NullSerreQuotient.obj_surjective Y
    obtain ⟨f, rfl⟩ := (NullSerreQuotient.Q C).map_surjective f
    exact n X Y f
  · obtain ⟨f, rfl⟩ := (NullSerreQuotient.Q C).map_surjective.comp_left f
    obtain ⟨σ, u, v, w⟩ := h X α f S c
    exact ⟨σ, u, v, fun x l => (NullSerreQuotient.Q C).map_surjective.exists.2 (w x l)⟩

theorem family {K : Type} [Field K] {C D : LenCat K} {T : LenFunctor K C D 1} (h : HasSpectators F T.toFunctor) (𝒰 : Ultrafilter ℕ) :
    HasSpectators F (LenFunctor.family 𝒰 (fun _ => T) tendsto_const_nhds).toFunctor := by
  obtain ⟨ρ, n, h⟩ := h
  let pi (X : BddFamily 𝒰 fun _ => D) (ρ : ∀ i, F →+* End (X.obj i)) : F →+* End X :=
    .mk' ⟨⟨fun x => BddFamily.homMk fun i => ρ i x, BddFamily.hom_ext fun i => (ρ i).map_one⟩, fun _ _ => BddFamily.hom_ext fun i => (ρ i).map_mul ..⟩
      fun _ _ => BddFamily.hom_ext fun i => (ρ i).map_add ..
  refine ⟨fun X => pi _ fun i => ρ (X.obj i), fun _ _ f x => BddFamily.hom_ext fun i => n _ _ (f.hom i) x, fun X α _ f S c => ?_⟩
  choose σ u v b w using fun i => h (X.obj i) α (fun a => (f a).hom i) S c
  exact ⟨pi _ σ, fun a x => BddFamily.hom_ext (u · a x), fun x l => BddFamily.hom_ext (v · x l), fun x l => ⟨BddFamily.homMk (b · x l), BddFamily.hom_ext (w · x l)⟩⟩

end HasSpectators

section

variable {S : Set Site} {x : F}

theorem exists_copy (c : S.Countable) (l : Lies S x) (e : Site ↪ Site) : ∃ g : Equiv.Perm Site, (∀ s ∈ S, g s = e s) ∧ copyAlong e x = g • x :=
  (GaussianFoundations.Site.exists_extend c e.injective.injOn).imp fun _ h => ⟨h, copyAlong_eq l h⟩

theorem copy_congr (l : Lies S x) {e f : Site ↪ Site} (h : ∀ s ∈ S, e s = f s) : copyAlong e x = copyAlong f x := by
  obtain ⟨T, m, c, l⟩ := l.exists_countable
  obtain ⟨g, k, w⟩ := exists_copy c l e
  rw [w, copyAlong_eq l fun s t => (k s t).trans (h s (m t))]

theorem copy_copy (e f : Site ↪ Site) (x : F) : copyAlong f (copyAlong e x) = copyAlong (e.trans f) x := by
  obtain ⟨S, c, l⟩ := exists_lies x
  obtain ⟨g, h, u⟩ := exists_copy c l e
  obtain ⟨g', k, v⟩ := exists_copy (c.image g) (l.image g) f
  rw [u, v, smul_smul, copyAlong_eq (e := e.trans f) (g := g' * g) l fun s m => (k _ ⟨s, m, rfl⟩).trans (congrArg f (h s m))]

theorem copy_commute (l : Lies S x) {e f : Site ↪ Site} (h : ∀ s ∈ S, ∀ t, e s ≠ f t) (y : F) : Commute (copyAlong e x) (copyAlong f y) := by
  obtain ⟨T, m, c, l⟩ := l.exists_countable
  obtain ⟨g, k, w⟩ := exists_copy c l e
  refine w ▸ ((l.image g).apart (lies_copyAlong f y) (Set.disjoint_iff_forall_ne.2 ?_)).commute
  rintro _ ⟨s, p, rfl⟩ _ ⟨t, rfl⟩
  exact k s p ▸ h s (m p) t

end

open Space in
theorem exists_spectators (K : Type) [Field K] {R : Type} [OpField R] [Algebra K R] (φ : OpHom F R) :
    ∃ T : LenFunctor K (Space K R) (Space K R) 1, HasSpectators F T.toFunctor := by
  obtain ⟨cell⟩ : Nonempty (Site × Option Site ≃ Site) := Cardinal.eq.1 (by simp)
  let u₁ : Site ↪ Site := ⟨fun s => cell (s, some s), fun _ _ => by simp⟩
  let u₂ : Site ↪ Site := ⟨fun s => cell (s, none), fun _ _ => by simp⟩
  obtain ⟨T, τ, hτ⟩ : ∃ (T : LenFunctor K (Space K R) (Space K R) 1) (τ : R →+* End (T.obj (W K R))), ∀ x, T.map (op K x) = act τ (copyAlong u₁ x) := by
    obtain ⟨T, ι, h⟩ := Space.exists_functor ((op K (R := R)).toAlgHom.comp ⟨copyAlong u₁, copyAlong_algebraMap⟩) len_W
    exact ⟨T, (conjRingHom ι).comp (op K).toRingEquiv.toRingHom, fun x => ((Iso.eq_comp_inv _).2 (h x)).trans (Category.assoc ..)⟩
  have comm {x y} (h : Commute (copyAlong u₁ x) y) : T.map (op K x) ≫ act τ y = act τ y ≫ T.map (op K x) := by rw [hτ, act_comp, act_comp, h.eq]
  obtain ⟨ρ, hρ⟩ := Space.exists_natural T.toFunctor (τ.comp ((copyAlong u₂).comp φ.toRingHom)) fun a => (op K).surjective.forall.2 fun x =>
    comm (copy_commute (OpField.lies x) (by simp [u₁, u₂]) _)
  refine ⟨T, fun X => (appRingHom _ X).comp ρ, fun _ _ f x => (NatTrans.naturality (ρ x) f).symm, fun X α _ f S _ => ?_⟩
  obtain ⟨u, v, total⟩ := exists_frame (Nat.le_ceil (len X))
  let f' (a : Option α) := a.elim (𝟙 X) f
  obtain ⟨A, cA, lA⟩ := exists_lies fun a i j => (op K).symm (v i ≫ f' a ≫ u j)
  obtain ⟨w, out⟩ : ∃ w : Site ↪ Site, ∀ s, w s ∉ A := by
    obtain ⟨c, n⟩ := (Set.ne_univ_iff_exists_notMem ((fun s => (cell.symm s).1) '' A)).1 fun e => Set.not_countable_univ (e ▸ cA.image _)
    exact ⟨⟨fun s => cell (c, some s), fun _ _ => by simp⟩, fun s m => n ⟨_, m, by simp⟩⟩
  classical
  let mix : Site ↪ Site := ⟨fun s => if s ∈ S then u₂ s else u₁ (w s), fun _ _ => by dsimp only; split_ifs <;> simp [u₁, u₂]⟩
  let m (x : F) := act τ (copyAlong mix (φ x))
  let s (x : F) : T.obj X ⟶ T.obj X := ∑ i, T.map (u i) ≫ m x ≫ T.map (v i)
  have ext {p q : T.obj X ⟶ T.obj X} (h : ∀ i, T.map (v i) ≫ p = T.map (v i) ≫ q) : p = q := by
    rw [← cancel_epi (T.map (𝟙 X)), ← total]
    simp [Preadditive.sum_comp, h]
  have key (a i x) : T.map (v i) ≫ T.map (f' a) ≫ s x = m x ≫ T.map (v i) ≫ T.map (f' a) := by
    have k (j) := comm (copy_commute (((lA.apply a).apply i).apply j) (f := mix) (fun s h t => by
      by_cases k : t ∈ S <;> simp [mix, u₁, u₂, k, ne_of_mem_of_not_mem h (out t)]) (φ x))
    simp only [AlgEquiv.apply_symm_apply, Functor.map_comp, Category.assoc] at k
    conv_rhs => rw [← Category.comp_id (f' a), ← total]
    simp [s, m, Preadditive.comp_sum, reassoc_of% k]
  have one (i x) : T.map (v i) ≫ s x = m x ≫ T.map (v i) := by simpa [f'] using key none i x
  refine ⟨.mk' ⟨⟨s, ext (q := 𝟙 _) (by simp [one, m])⟩, fun x y => ext (q := s y ≫ s x) (by simp [one, reassoc_of% one, m])⟩
    fun x y => ext (p := s _) (q := s x + s y) (by simp [one, m]), fun a x => ext fun i => ?_, fun x l => ext fun i => ?_, fun x l => ?_⟩
  · exact ((reassoc_of% one i x) _).trans (key (some a) i x).symm
  · refine (one i x).trans (.trans ?_ (hρ x (v i)).symm)
    exact congrArg (act τ · ≫ _) (copy_congr (φ.lies_iff.2 l) fun _ h => ite_eq_left h)
  · refine ⟨∑ i, u i ≫ op K (copyAlong w (φ x)) ≫ v i, show s x = _ from ?_⟩
    simp only [s, m, Functor.map_sum, Functor.map_comp, hτ, copy_copy, copy_congr (e := mix) (f := w.trans u₁) (φ.lies_iff.2 l) fun _ h => ite_eq_right h]

end FormsAsCovers.Hall.Angles.Values
