import Mathlib
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.StableRange

variable {R : Type} [CommRing R] {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟]

structure Homol (F : 𝒞 ⥤ ModuleCat.{0} R) where
  F' : 𝒞 ⥤ ModuleCat.{0} R
  finitary : PreservesFilteredColimitsOfSize.{0, 0} F
  δ {A B C D : 𝒞} {f : A ⟶ B} {g : A ⟶ C} {u : B ⟶ D} {v : C ⟶ D} [Mono f] : IsPushout f g u v → (F.obj D ⟶ F'.obj A)
  nat {A B C D A' B' C' D' : 𝒞} {f : A ⟶ B} {g : A ⟶ C} {u : B ⟶ D} {v : C ⟶ D} [Mono f]
    {f' : A' ⟶ B'} {g' : A' ⟶ C'} {u' : B' ⟶ D'} {v' : C' ⟶ D'} [Mono f'] (s : IsPushout f g u v) (s' : IsPushout f' g' u' v')
    {a : A ⟶ A'} {b : B ⟶ B'} {c : C ⟶ C'} {d : D ⟶ D'} : f ≫ b = a ≫ f' → g ≫ c = a ≫ g' → u ≫ d = b ≫ u' → v ≫ d = c ≫ v' →
    ∀ x, F'.map a (δ s x) = δ s' (F.map d x)
  exact₁ {A B C D : 𝒞} {f : A ⟶ B} {g : A ⟶ C} {u : B ⟶ D} {v : C ⟶ D} [Mono f] (s : IsPushout f g u v) (x) :
    F'.map f x = 0 ∧ F'.map g x = 0 ↔ ∃ w, δ s w = x
  exact₂ {A B C D : 𝒞} {f : A ⟶ B} {g : A ⟶ C} {u : B ⟶ D} {v : C ⟶ D} [Mono f] : IsPushout f g u v → ∀ y z,
    F.map u y = F.map v z → ∃ x, F.map f x = y ∧ F.map g x = z
  exact₃ {A B C D : 𝒞} {f : A ⟶ B} {g : A ⟶ C} {u : B ⟶ D} {v : C ⟶ D} [Mono f] (s : IsPushout f g u v) (w) :
    δ s w = 0 ↔ ∃ y z, F.map u y + F.map v z = w

lemma map_sq (Φ : 𝒟 ⥤ 𝒞) {A B C D : 𝒟} {f : A ⟶ B} {g : A ⟶ C} {u : B ⟶ D} {v : C ⟶ D} (h : f ≫ u = g ≫ v) :
    Φ.map f ≫ Φ.map u = Φ.map g ≫ Φ.map v := by simp only [← Φ.map_comp, h]

lemma mm (F : 𝒞 ⥤ ModuleCat.{0} R) {A B C : 𝒞} (f : A ⟶ B) (g : B ⟶ C) (x) : F.map g (F.map f x) = F.map (f ≫ g) x := by simp
lemma mid (F : 𝒞 ⥤ ModuleCat.{0} R) {A : 𝒞} (x) : F.map (𝟙 A) x = x := by simp

def Homol.comap {F : 𝒞 ⥤ ModuleCat.{0} R} (h : Homol F) (Φ : 𝒟 ⥤ 𝒞) [PreservesColimitsOfSize.{0, 0} Φ] [Φ.PreservesMonomorphisms] :
    Homol (Φ ⋙ F) where
  F' := Φ ⋙ h.F'
  finitary := have := h.finitary; inferInstance
  δ s := h.δ (s.map Φ)
  nat s s' _ _ _ _ a b c d := h.nat (s.map Φ) (s'.map Φ) (map_sq Φ a) (map_sq Φ b) (map_sq Φ c) (map_sq Φ d)
  exact₁ s := h.exact₁ (s.map Φ)
  exact₂ s := h.exact₂ (s.map Φ)
  exact₃ s := h.exact₃ (s.map Φ)

open Filter

structure Approx (G : ℕ → 𝒞 ⥤ ModuleCat.{0} R) (F : 𝒞 ⥤ ModuleCat.{0} R) where
  ι (N) : G N ⟶ F
  rep {X} (N) : F.obj X → (G N).obj X
  ι_rep {X} (x : F.obj X) : ∀ᶠ N in atTop, (ι N).app X (rep N x) = x
  rep_map {X Y} (f : X ⟶ Y) (x) : ∀ᶠ N in atTop, (G N).map f (rep N x) = rep N (F.map f x)
  rep_zero (X) : ∀ᶠ N in atTop, rep (X := X) N 0 = 0

structure Colim (G : ℕ → 𝒞 ⥤ ModuleCat.{0} R) (s : ∀ N, G N ⟶ G (N + 1)) (F : 𝒞 ⥤ ModuleCat.{0} R) extends Approx G F where
  w (N X x) : (ι (N + 1)).app X ((s N).app X x) = (ι N).app X x
  ker {X} (P : ∀ N, (G N).obj X → Prop) : (∀ N, P N 0) → (∀ N x, P (N + 1) ((s N).app X x) → P N x) →
    ∀ N x, (ι N).app X x = 0 → P N x
  desc {E} (u : ∀ N, G N ⟶ E) : (∀ N, s N ≫ u (N + 1) = u N) → ∃ θ : F ⟶ E, ∀ N, ι N ≫ θ = u N
  finitary : (∀ N, PreservesFilteredColimitsOfSize.{0, 0} (G N)) → PreservesFilteredColimitsOfSize.{0, 0} F

lemma exists_colim' (G : ℕ ⥤ 𝒞 ⥤ ModuleCat.{0} R) (s : ∀ N, G.obj N ⟶ G.obj (N + 1))
    (hs : ∀ N, G.map (homOfLE (N.le_add_right 1)) = s N) : Nonempty (Colim G.obj s (colimit G)) := by
  have c (X) := isColimitOfPreserves ((evaluation _ _).obj X ⋙ forget (ModuleCat.{0} R)) (colimit.isColimit G)
  have surj (X) (x : (colimit G).obj X) : ∃ n y, (colimit.ι G n).app X y = x := Types.jointly_surjective_of_isColimit (c X) x
  have inj {X n m y z} (h : (colimit.ι G n).app X y = (colimit.ι G m).app X z) :
      ∃ (k : ℕ) (f : n ⟶ k) (g : m ⟶ k), (G.map f).app X y = (G.map g).app X z := (Types.FilteredColimit.isColimit_eq_iff _ (c X)).1 h
  have w {X n m} (f : n ⟶ m) (y) : (colimit.ι G m).app X ((G.map f).app X y) = (colimit.ι G n).app X y :=
    ConcreteCategory.congr_hom (congr_app (colimit.w G f) X) y
  have cp {X n m k} (f : n ⟶ m) (g : m ⟶ k) (e : n ⟶ k) (y) : (G.map e).app X y = (G.map g).app X ((G.map f).app X y) :=
    ConcreteCategory.congr_hom (congr_app (G.map_comp f g) X) y
  choose n y hy using surj
  obtain ⟨rep, key⟩ : ∃ rep : ∀ X N, (colimit G).obj X → (G.obj N).obj X, ∀ {X m z x}, (colimit.ι G m).app X z = x →
      ∀ᶠ N in atTop, ∃ f : m ⟶ N, rep X N x = (G.map f).app X z := by
    refine ⟨fun X N x => if h : n X x ≤ N then (G.map h.hom).app X (y X x) else 0, fun {X m z x} h => ?_⟩
    obtain ⟨k, f, g, e⟩ := inj ((hy X x).trans h.symm)
    filter_upwards [eventually_ge_atTop k] with N hN
    exact ⟨g ≫ hN.hom, by rw [dif_pos (f.le.trans hN), cp f hN.hom, cp g hN.hom, e]⟩
  refine ⟨⟨colimit.ι G, rep _, fun x => ?_, fun {X Y} f x => ?_, fun X => ?_⟩, fun N X x => hs N ▸ w _ x, ?_, fun {E} u hu => ?_, fun h => ?_⟩
  · filter_upwards [key (hy _ x)] with N ⟨f, e⟩
    rw [e, w, hy]
  · have := NatTrans.naturality_apply (colimit.ι G _) f (y X x)
    rw [hy] at this
    filter_upwards [key (hy _ x), key this] with N ⟨g, e⟩ ⟨g', e'⟩
    rw [e, e', NatTrans.naturality_apply, Subsingleton.elim g g']
  · filter_upwards [key (X := X) (m := 0) (map_zero _)] with N ⟨f, e⟩
    rw [e, map_zero]
  · intro X P h0 h N x hx
    obtain ⟨k, f, g, e⟩ := inj (m := 0) (hx.trans (map_zero _).symm)
    have : P k ((G.map f).app X x) := by rw [e, map_zero]; exact h0 k
    clear e g
    have hk := f.le
    induction k, hk using Nat.le_induction with
    | base => rwa [show f = 𝟙 _ from rfl, G.map_id] at this
    | succ k hk ih => exact ih hk.hom (h _ _ (by rwa [← hs, ← cp _ _ f]))
  · exact ⟨colimit.desc G ⟨E, NatTrans.ofSequence u fun N => by rw [hs]; exact hu N⟩, fun N => colimit.ι_desc _ _⟩
  · refine ⟨fun J _ _ => ?_⟩
    have : PreservesColimitsOfShape J G.flip := preservesColimitsOfShape_of_evaluation _ _ fun N => (h N).1 J
    exact preservesColimitsOfShape_of_natIso (colimitIsoFlipCompColim G).symm

lemma exists_colim (G : ℕ → 𝒞 ⥤ ModuleCat.{0} R) (s : ∀ N, G N ⟶ G (N + 1)) : ∃ F, Nonempty (Colim G s F) :=
  ⟨_, exists_colim' (Functor.ofSequence s) s (Functor.ofSequence_map_homOfLE_succ s)⟩

variable {T : 𝒞 ⥤ 𝒞} {g : ℤ → 𝒞 ⥤ ModuleCat.{0} R} (s : ∀ i X, (g i).obj X ⟶ (g (i + 1)).obj (T.obj X))

structure SequentialStabilization where
  H : ℤ → 𝒞 ⥤ ModuleCat.{0} R
  ι (i) : g i ⟶ H i
  θ (i X) : (H i).obj X ⟶ (H (i + 1)).obj (T.obj X)
  θ_nat (i) {X Y} (f : X ⟶ Y) (x) : θ i Y ((H i).map f x) = (H (i + 1)).map (T.map f) (θ i X x)
  θ_ι (i X x) : θ i X ((ι i).app X x) = (ι (i + 1)).app _ (s i X x)
  θ_bij (i X) : Function.Bijective (θ i X)
  ind (P : ∀ i X, (H i).obj X → Prop) : (∀ i X x, P i X ((ι i).app X x)) → (∀ i X x, P _ _ (θ i X x) → P i X x) → ∀ i X x, P i X x
  ker (P : ∀ i X, (g i).obj X → Prop) : (∀ i X, P i X 0) → (∀ i X x, P _ _ (s i X x) → P i X x) →
    ∀ i X x, (ι i).app X x = 0 → P i X x
  finitary (i) : PreservesFilteredColimitsOfSize.{0, 0} (H i)
  approx (i) : ∃ G, Nonempty (Approx G (H i) × ∀ N, Homol (G N))

theorem exists_sequentialStabilization [PreservesColimitsOfSize.{0, 0} T] [T.PreservesMonomorphisms] (hg : ∀ i, Homol (g i))
    (hs : ∀ i {X Y} (f : X ⟶ Y), (g i).map f ≫ s i Y = s i X ≫ (g (i + 1)).map (T.map f)) : Nonempty (SequentialStabilization s) := by
  let G (N : ℕ) : ℤ → 𝒞 ⥤ ModuleCat.{0} R := N.rec g fun _ G i => T ⋙ G (i + 1)
  let S (N : ℕ) : ∀ i, G N i ⟶ G (N + 1) i :=
    N.rec (fun i => ⟨s i, fun _ _ => hs i⟩) fun _ S i => Functor.whiskerLeft T (S (i + 1))
  have hG (N : ℕ) : ∀ i, Homol (G N i) := N.rec hg fun _ h i => (h (i + 1)).comap T
  choose H c using fun i => exists_colim (G · i) (S · i)
  replace c (i) := (c i).some
  have surj (i X) (x : (H i).obj X) : ∃ N y, ((c i).ι N).app X y = x := ((c i).ι_rep x).exists.imp fun N h => ⟨_, h⟩
  have ex (i) : ∃ θ : H i ⟶ T ⋙ H (i + 1), ∀ N X x, θ.app X (((c i).ι N).app X x) = ((c (i + 1)).ι N).app (T.obj X) ((S N i).app X x) :=
    ((c i).desc (fun N => S N i ≫ Functor.whiskerLeft T ((c (i + 1)).ι N)) fun N =>
      NatTrans.ext (funext fun X => ConcreteCategory.hom_ext _ _ fun x => (c (i + 1)).w N (T.obj X) ((S N i).app X x))).imp
      fun θ h N X x => ConcreteCategory.congr_hom (congr_app (h N) X) x
  choose θ hθ using ex
  have hθ' (i N X x) : (θ i).app X (((c i).ι (N + 1)).app X x) = ((c (i + 1)).ι N).app (T.obj X) x :=
    (hθ i (N + 1) X x).trans ((c (i + 1)).w N (T.obj X) x)
  refine ⟨H, fun i => (c i).ι 0, fun i => (θ i).app, fun i _ _ f x => NatTrans.naturality_apply (θ i) f x, fun i => hθ i 0,
    fun i X => ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun x => ?_⟩, fun P h0 h i X x => ?_, fun P h0 h i X => ?_,
    fun i => (c i).finitary fun N => (hG N i).finitary, fun i => ⟨_, ⟨(c i).toApprox, (hG · i)⟩⟩⟩
  · obtain ⟨N, y, rfl⟩ := surj _ _ x
    exact ((c i).w N X y).symm.trans ((c (i + 1)).ker (X := T.obj X) (fun N y => ((c i).ι (N + 1)).app X y = 0) (fun N => map_zero _)
      (fun N y => ((c i).w (N + 1) X y).symm.trans) N _ ((hθ i N X y).symm.trans hx))
  · obtain ⟨N, y, rfl⟩ := surj _ _ x
    exact ⟨_, hθ' i N X y⟩
  · obtain ⟨N, y, rfl⟩ := surj _ _ x
    induction N generalizing i X with
    | zero => exact h0 i X y
    | succ N ih => exact h _ _ _ ((congrArg (P (i + 1) (T.obj X)) (hθ' i N X y)).mpr (ih _ _ _))
  · let Q (N : ℕ) : ∀ i X, (G N i).obj X → Prop := N.rec P fun _ Q i X => Q (i + 1) (T.obj X)
    refine (c i).ker (Q · i X) (fun N => ?_) (fun N => ?_) 0
    · induction N generalizing i X with
      | zero => exact h0 i X
      | succ N ih => exact ih (i + 1) (T.obj X)
    · induction N generalizing i X with
      | zero => exact h i X
      | succ N ih => exact ih (i + 1) (T.obj X)

end ArtinAllFields.GammaSpaceModel.StableRange
