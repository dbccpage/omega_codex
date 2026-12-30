import Gln.GaussianModel.FormsAsCovers.HallTheorem.Gluing.RingActions

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Hall

open CategoryTheory Limits RamanujanBound Glue

attribute [local instance] Abelian.hasFiniteBiproducts

noncomputable section

universe w u v u₁ v₁

variable (K : Type*) [Ring K] (C : Type u₁) [Category.{v₁} C] [Abelian C] [SemiLength C] [Linear K C]

structure Extension where
  D : Type w
  [category : Category.{w} D]
  [abelian : Abelian D]
  [linear : Linear K D]
  [length : Length D]
  J : LenFunctor K C D 1

attribute [instance high] Extension.category Extension.abelian Extension.linear Extension.length

variable {K C} {A : Type u} [Category.{v} A] [Abelian A] [Linear K A]

namespace Glue

@[reducible] def sum (F G : A ⥤ C) : A ⥤ C where
  obj X := F.obj X ⊞ G.obj X
  map f := biprod.map (F.map f) (G.map f)

instance (F G : A ⥤ C) [F.Additive] [G.Additive] : (sum F G).Additive where

instance (F G : A ⥤ C) [F.Linear K] [G.Linear K] : (sum F G).Linear K := ⟨by intros; ext <;> simp⟩

variable (C) in
abbrev rescale (c : ℝ) (h : 0 ≤ c) : SemiLength C := ⟨fun X => c * len X, fun X => mul_nonneg h (len_nonneg X), isAdditive_len.const_mul c⟩

end Glue

theorem exists_extension_iso [SemiLength A] {c : ℝ} (Φ Φ' : LenFunctor K A C c) :
    ∃ E : Extension.{max u v u₁ v₁} K C, Nonempty (Φ.toFunctor ⋙ E.J.toFunctor ≅ Φ'.toFunctor ⋙ E.J.toFunctor) := by
  obtain ⟨g, gen⟩ := exists_generic K (sum (Pi.eval (fun _ : Bool => A) true ⋙ Φ.toFunctor) (Pi.eval _ false ⋙ Φ'.toFunctor))
    (sum (Pi.eval _ true ⋙ Φ'.toFunctor) (Pi.eval _ false ⋙ Φ.toFunctor))
  obtain ⟨t, iso, n⟩ : ∃ t : ∀ V, g.J.obj (Φ.obj V ⊞ Φ'.obj V) ⟶ g.J'.obj (Φ'.obj V ⊞ Φ.obj V), (∀ V, IsIso (t V)) ∧ ∀ {U V} (f f' : U ⟶ V),
      g.J.map (biprod.map (Φ.map f) (Φ'.map f')) ≫ t V = t U ≫ g.J'.map (biprod.map (Φ'.map f) (Φ.map f')) :=
    ⟨fun V => g.app fun _ => V, fun _ => gen.isIso (by simp [rank_map Φ.toFunctor, rank_map Φ'.toFunctor]) _,
      fun {U V} f f' => g.naturality (U := fun _ => U) (V := fun _ => V) (cond · f f')⟩
  have part {F F' : LenFunctor K A C c} (i : ∀ V, F.obj V ⟶ Φ.obj V ⊞ Φ'.obj V) (r : ∀ V, Φ'.obj V ⊞ Φ.obj V ⟶ F'.obj V) (m : ∀ V, Mono (i V))
      (e : ∀ V, ∃ (f f' : V ⟶ V) (j : _), i V ≫ biprod.map (Φ.map f) (Φ'.map f') = i V ∧ r V ≫ j = biprod.map (Φ'.map f) (Φ.map f'))
      (a : ∀ {U V} (f : U ⟶ V), F.map f ≫ i V = i U ≫ biprod.map (Φ.map f) (Φ'.map f))
      (b : ∀ {U V} (f : U ⟶ V), biprod.map (Φ'.map f) (Φ.map f) ≫ r V = r U ≫ F'.map f) : F.toFunctor ⋙ g.J.toFunctor ≅ F'.toFunctor ⋙ g.J'.toFunctor := by
    have iso' (V : A) : IsIso (g.J.map (i V) ≫ t V ≫ g.J'.map (r V)) := by
      obtain ⟨f, f', j, x, y⟩ := e V
      have : (g.J.map (i V) ≫ t V ≫ g.J'.map (r V)) ≫ g.J'.map j = g.J.map (i V) ≫ t V := by
        rw [Category.assoc, Category.assoc, ← Functor.map_comp, y, ← n, ← Functor.map_comp_assoc, x]
      have := mono_of_mono_fac this
      exact isIso_of_mono_of_len_le _ (by rw [len_obj g.J.toFunctor, len_obj g.J'.toFunctor, len_obj F.toFunctor, len_obj F'.toFunctor])
    refine NatIso.ofComponents (fun V => asIso (g.J.map (i V) ≫ t V ≫ g.J'.map (r V))) fun f => ?_
    dsimp; rw [← Functor.map_comp_assoc, a, Functor.map_comp_assoc, reassoc_of% n, ← Functor.map_comp, b]; simp
  have e₁ := part (F := Φ) (F' := Φ') (fun _ => biprod.inl) (fun _ => biprod.fst) inferInstance
    (fun _ => ⟨𝟙 _, 0, biprod.inl, by simp, by ext <;> simp⟩) (by simp) (by simp)
  have e₂ := part (F := Φ') (F' := Φ) (fun _ => biprod.inr) (fun _ => biprod.snd) inferInstance
    (fun _ => ⟨0, 𝟙 _, biprod.inr, by simp, by ext <;> simp⟩) (by simp) (by simp)
  obtain ⟨left, right, two⟩ : PreservesFiniteLimits (sum g.J.toFunctor g.J'.toFunctor) ∧ PreservesFiniteColimits (sum g.J.toFunctor g.J'.toFunctor) ∧
      ∀ X, len ((sum g.J.toFunctor g.J'.toFunctor).obj X) = 2 * len X :=
    let G : LenFunctor K C g.D 2 := .ofRank (sum g.J.toFunctor g.J'.toFunctor) fun f => by simp [rank_map g.J.toFunctor, rank_map g.J'.toFunctor, two_mul]
    ⟨G.leftExact, G.rightExact, G.scales.len_obj⟩
  let S := sum g.J.toFunctor g.J'.toFunctor
  have zero {X : g.D} (h : 2⁻¹ * len X = 0) : IsZero X := isZero_of_len (by simpa using h)
  let half : Length g.D := @Length.mk _ _ _ (rescale g.D 2⁻¹ (by simp)) zero
  refine ⟨@Extension.mk K _ C _ _ _ _ g.D _ _ _ half (@LenFunctor.mk K _ C g.D _ _ _ _ _ _ half.toSemiLength _ 1 S inferInstance inferInstance left
    right (@Scales.mk _ _ _ _ _ _ _ half.toSemiLength _ _ fun X => ?_)),
    ⟨NatIso.ofComponents (fun V => biprod.mapIso (e₁.app V) (e₂.app V).symm ≪≫ biprod.braiding _ _) fun f => ?_⟩⟩
  · exact (congrArg (2⁻¹ * ·) (two X)).trans (by ring)
  · have a := e₁.hom.naturality f; have b := e₂.inv.naturality f
    dsimp [S] at a b ⊢; ext <;> simp [a, b]

section

variable {D D' : Type*} [Category D] [Category D'] {J J' : C ⥤ D} {G : D ⥤ D'} (e : J' ⋙ G ≅ J ⋙ G) {U V U' V' : C}

omit [Abelian C] [SemiLength C] in
theorem Glue.map_comp_comm_extension {f : U ⟶ V} {f' : U' ⟶ V'} {σ : J.obj U ⟶ J'.obj U'} {τ} (h : J.map f ≫ τ = σ ≫ J'.map f') :
    G.map (J.map f) ≫ G.map τ ≫ e.hom.app V' = (G.map σ ≫ e.hom.app U') ≫ G.map (J.map f') := by
  rw [← G.map_comp_assoc, h, G.map_comp_assoc, Category.assoc]; exact _ ≫= e.hom.naturality f'

omit [Abelian C] [SemiLength C] in
theorem Glue.rank_comp_eq_rank_map [Abelian D] [SemiLength D] [Abelian D'] [SemiLength D'] [PreservesFiniteLimits G] [PreservesFiniteColimits G] [Scales G 1] (p : U ⟶ V)
    (τ : J.obj V ⟶ J'.obj U') (q : U' ⟶ V') : rank (J.map p ≫ τ ≫ J'.map q) = rank (G.map (J.map p) ≫ (G.map τ ≫ e.hom.app U') ≫ G.map (J.map q)) := by
  rw [← one_mul (rank _), ← rank_map G, ← rank_comp_mono _ (e.hom.app V')]
  simp only [G.map_comp, Category.assoc]; exact congrArg rank (_ ≫= _ ≫= e.hom.naturality q)

end

theorem exists_generic_self (K : Type*) [Ring K] [Linear K C] {P : Type u} [Category.{v} P] [Preadditive P] [HasFiniteBiproducts P] [Linear K P] (F F' : P ⥤ C)
    [F.Additive] [F.Linear K] [F'.Additive] [F'.Linear K] : ∃ (E : Extension.{max u v u₁ v₁} K C) (τ : F ⋙ E.J.toFunctor ⟶ F' ⋙ E.J.toFunctor),
      (Gluing.mk (F := F) (F' := F') ⟨E.D, E.J, E.J⟩ τ.app fun f => τ.naturality f).IsGeneric := by
  obtain ⟨g, h⟩ := exists_generic K F F'
  obtain ⟨E, ⟨e⟩⟩ := exists_extension_iso g.J' g.J
  refine ⟨⟨E.D, g.J.trans E.J⟩, ⟨fun V => E.J.map (g.app V) ≫ e.hom.app _, fun _ _ f => ?_⟩, fun {V _ _} p q c l => (h p q l).trans ?_⟩
  · exact map_comp_comm_extension e (g.naturality f)
  · exact (rank_comp_eq_rank_map e p (g.app V) q).le

theorem IsGenericMap.exists_self {B : Type*} [Ring B] {X X' : C} {ρ : B →+* End X} {ρ' : B →+* End X'} {g : Common.{w} K C C} {τ}
    (h : IsGenericMap ρ ρ' g.J.toFunctor g.J'.toFunctor τ) : ∃ (E : Extension.{max w u₁ v₁} K C) (τ : _), IsGenericMap ρ ρ' E.J.toFunctor E.J.toFunctor τ := by
  obtain ⟨E, ⟨e⟩⟩ := exists_extension_iso g.J' g.J
  refine ⟨⟨E.D, g.J.trans E.J⟩, E.J.map τ ≫ e.hom.app _, fun b => ?_, fun p q c l => (h.le_rank p q l).trans ?_⟩
  · exact map_comp_comm_extension e (h.comm b)
  · exact (rank_comp_eq_rank_map e p τ q).le

end

end FormsAsCovers.Hall
