import Mathlib
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology HomologicalComplex
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.DerivedAdjunctionRoofs

variable {𝒢 𝒮 𝒞 𝒟 ℋ : Type*} [Category* 𝒢] [Category* 𝒮] [Category* 𝒞] [Category* 𝒟] [Category* ℋ]

def Roofs (T : 𝒮 ⥤ 𝒟) : Prop := ∀ A B (φ : T.obj A ⟶ T.obj B), ∃ (C : _) (f : A ⟶ C) (s : B ⟶ C), IsIso (T.map s) ∧ φ ≫ T.map s = T.map f

def Inverts (T : 𝒮 ⥤ 𝒟) (F : 𝒮 ⥤ ℋ) : Prop := ∀ ⦃A B⦄ (f : A ⟶ B), IsIso (T.map f) → IsIso (F.map f)

variable (ℋ) in
structure IsLoc (T : 𝒮 ⥤ 𝒟) : Prop where
  roofs : Roofs T
  eq (F : 𝒮 ⥤ ℋ) : Inverts T F → ∀ {A B} (f g : A ⟶ B), T.map f = T.map g → F.map f = F.map g

lemma IsLoc.of_iso {T T' : 𝒮 ⥤ 𝒟} (h : IsLoc ℋ T) (e : T ≅ T') : IsLoc ℋ T' where
  roofs A B φ := by
    obtain ⟨C, f, s, hs, w⟩ := h.roofs A B (e.hom.app A ≫ φ ≫ e.inv.app B)
    exact ⟨C, f, s, (NatIso.isIso_map_iff e s).1 hs, by rw [← NatIso.naturality_1 e f, ← w]; simp⟩
  eq F hF _ _ f g w := h.eq F (fun _ _ s hs => hF s ((NatIso.isIso_map_iff e s).1 hs)) f g (by
    rw [← NatIso.naturality_2 e f, w, NatIso.naturality_2])

lemma IsLoc.comp {Q : 𝒞 ⥤ 𝒟} (h : IsLoc ℋ Q) (E : 𝒮 ⥤ 𝒞) [E.Full] [E.Faithful] (τ : 𝒞 ⥤ 𝒞) (ι : τ ⟶ 𝟭 _) (im : ∀ C, E.essImage (τ.obj C))
    (hτ : Inverts Q (τ ⋙ Q)) (hι : ∀ A, IsIso (ι.app (E.obj A))) : IsLoc ℋ (E ⋙ Q) := by
  obtain ⟨P, k, nat, hk, hP⟩ : ∃ (P : 𝒞 ⥤ 𝒮) (k : ∀ C, E.obj (P.obj C) ⟶ C), (∀ {C C'} (f : C ⟶ C'), E.map (P.map f) ≫ k _ = k _ ≫ f) ∧
      (∀ A, IsIso (k (E.obj A))) ∧ ∀ {C C'} (f : C ⟶ C'), IsIso (Q.map f) → IsIso (Q.map (E.map (P.map f))) := by
    obtain ⟨P, ⟨e⟩⟩ : ∃ P, Nonempty (P ⋙ E ≅ τ) := ⟨_, ⟨Functor.essImage.liftFunctorCompIso τ E im⟩⟩
    exact ⟨P, (e.hom ≫ ι).app, fun f => (e.hom ≫ ι).naturality f, fun A => (e.app _ ≪≫ asIso (ι.app (E.obj A))).isIso_hom,
      fun f hf => (NatIso.isIso_map_iff (Functor.isoWhiskerRight e Q) f).2 (hτ f hf)⟩
  refine ⟨fun A B (φ : Q.obj (E.obj A) ⟶ Q.obj (E.obj B)) => ?_, fun F hF A B f g w => ?_⟩
  · obtain ⟨C, f, s, hs, w⟩ := h.roofs _ _ φ
    have := hP s hs
    have : IsIso (Q.map (k C)) := IsIso.of_isIso_fac_left (Q.map_commSq ⟨nat s⟩).w
    have l {A} (f : E.obj A ⟶ C) : ∃ g, E.map g ≫ k C = f := ⟨E.preimage (inv (k _)) ≫ P.map f, by simp [nat]⟩
    obtain ⟨⟨f, rfl⟩, s, rfl⟩ := l f, l s
    simp only [Q.map_comp, ← Category.assoc, cancel_mono, isIso_comp_right_iff] at w hs
    exact ⟨_, f, s, hs, w⟩
  · have l (f : A ⟶ B) : f = E.preimage (inv (k _)) ≫ P.map (E.map f) ≫ E.preimage (k _) := E.map_injective (by simp [nat])
    have : F.map (P.map (E.map f)) = F.map (P.map (E.map g)) := h.eq (P ⋙ F) (fun _ _ s hs => hF _ (hP s hs)) _ _ w
    rw [l f, l g]; simp only [F.map_comp, this]

theorem bijective {l : 𝒢 ⥤ 𝒮} {r : 𝒮 ⥤ 𝒢} (adj : l ⊣ r) {L : 𝒢 ⥤ ℋ} {T : 𝒮 ⥤ 𝒟} (hL : Roofs L) (hT : IsLoc ℋ T) (hr : Inverts T (r ⋙ L))
    (Q : 𝒢 ⥤ 𝒢) (e : ∀ X, Q.obj X ⟶ X) (nat : ∀ {X Y} (f : X ⟶ Y), Q.map f ≫ e _ = e _ ≫ f) (he : ∀ X, IsIso (L.map (e X)))
    (flat : ∀ X, IsIso (T.map (l.map (e (Q.obj X))))) (c : ∀ {X Y}, (L.obj X ⟶ L.obj Y) → (T.obj (l.obj (Q.obj X)) ⟶ T.obj (l.obj (Q.obj Y))))
    (c₁ : ∀ {X Y} (f : X ⟶ Y), c (L.map f) = T.map (l.map (Q.map f)))
    (c₂ : ∀ {X Y Z} (f : L.obj X ⟶ L.obj Y) (g : _ ⟶ L.obj Z), c (f ≫ g) = c f ≫ c g) (X N) :
    Function.Bijective fun f : L.obj X ⟶ L.obj (r.obj N) => c f ≫ T.map (l.map (e _) ≫ adj.counit.app N) := by
  have ci {X Y} (f : L.obj X ⟶ L.obj Y) (_ : IsIso f) : IsIso (c f) := by
    have h (X) : c (𝟙 (L.obj X)) = 𝟙 _ := by simpa using c₁ (𝟙 X)
    exact ⟨c (inv f), by simp [← c₂, h]⟩
  have hr' {A B} (s : A ⟶ B) : IsIso (T.map s) → IsIso (L.map (r.map s)) := hr s
  let b {X N} := (adj.homEquiv X N).symm
  have b₁ {X Y N} (f : X ⟶ Y) (g : Y ⟶ r.obj N) : b (f ≫ g) = l.map f ≫ b g := adj.homEquiv_naturality_left_symm f g
  have b₂ {X M N} (g : X ⟶ r.obj M) (s : M ⟶ N) : b (g ≫ r.map s) = b g ≫ s := adj.homEquiv_naturality_right_symm g s
  have b₃ {X N} (f g : X ⟶ r.obj N) (h : T.map (b f) = T.map (b g)) : L.map f = L.map g := by
    have k (f : X ⟶ r.obj N) : f = b.symm (𝟙 _) ≫ r.map (b f) := b.injective (by simp [b₂])
    rw [k f, k g, L.map_comp, L.map_comp]; exact congrArg _ (hT.eq _ hr _ _ h)
  let Φ {X N} (f : L.obj X ⟶ L.obj (r.obj N)) := c f ≫ T.map (b (e _))
  show Function.Bijective (Φ (X := X) (N := N))
  have Φ₀ {X Y N} (f : L.obj X ⟶ L.obj Y) (g : _ ⟶ L.obj (r.obj N)) : Φ (f ≫ g) = c f ≫ Φ g := by simp only [Φ, c₂, Category.assoc]
  have Φ₁ {X N} (g : X ⟶ r.obj N) : Φ (L.map g) = T.map (b (e _ ≫ g)) := by simp only [Φ, c₁, ← T.map_comp, ← b₁, nat]
  have Φ₂ {X M N} (f : L.obj X ⟶ L.obj (r.obj M)) (s : M ⟶ N) : Φ (f ≫ L.map (r.map s)) = Φ f ≫ T.map s := by
    rw [Φ₀, Φ₁, b₂, T.map_comp, ← Category.assoc]
  clear_value Φ b
  have inj {X N} (f g : X ⟶ r.obj N) (h : Φ (L.map f) = Φ (L.map g)) : L.map f = L.map g := by
    rw [Φ₁, Φ₁] at h; simpa [cancel_epi] using b₃ _ _ h
  have surj {X N} (φ : _ ⟶ T.obj N) : ∃ (M : _) (g : Q.obj X ⟶ r.obj M) (s : N ⟶ M), IsIso (T.map s) ∧
      Φ (L.map g) = c (L.map (e X)) ≫ φ ≫ T.map s := by
    obtain ⟨M, g, s, hs, w⟩ := hT.roofs _ _ (inv (T.map (l.map (e (Q.obj X)))) ≫ c (L.map (e X)) ≫ φ)
    exact ⟨M, b.symm g, s, hs, by simp [Φ₁, b₁, ← w]⟩
  have strict {N} (f : L.obj X ⟶ L.obj (r.obj N)) : ∃ (M : _) (g : Q.obj X ⟶ r.obj M) (s : N ⟶ M), IsIso (L.map (r.map s)) ∧
      L.map g = L.map (e X) ≫ f ≫ L.map (r.map s) := by
    obtain ⟨Z, a, t, ht, w⟩ := hL _ _ f
    have := ci _ ht
    obtain ⟨M, g, s, hs, h⟩ := surj (inv (c (L.map t)) ≫ Φ (𝟙 _))
    have k := inj (Q.map t ≫ g) (e _ ≫ r.map s) (by
      rw [L.map_comp, Φ₀, h, ← Category.assoc, ← c₂, ← L.map_comp, nat]; simp [c₂, ← Φ₂, Φ₀])
    obtain ⟨γ, hγ⟩ : ∃ γ, L.map g = L.map (e _) ≫ γ := ⟨inv (L.map (e _)) ≫ L.map g, by simp⟩
    have m {Y} (a : Y ⟶ Z) : L.map (Q.map a ≫ g) = L.map (e _) ≫ L.map a ≫ γ := by rw [L.map_comp, hγ, ← L.map_comp_assoc, nat, L.map_comp_assoc]
    rw [m, L.map_comp, cancel_epi] at k
    exact ⟨M, Q.map a ≫ g, s, hr' s hs, by rw [m, ← w, ← k, Category.assoc]⟩
  refine ⟨fun f f' h => ?_, fun φ => ?_⟩
  · obtain ⟨M, g, s, _, w⟩ := strict f
    obtain ⟨M', g', s', _, w'⟩ := strict (f' ≫ L.map (r.map s))
    have := inj (g ≫ r.map s') g' (by rw [L.map_comp, w, w', Φ₂, Φ₀, Φ₂, Φ₀, Φ₂, Φ₂, h, Category.assoc])
    rwa [L.map_comp, w, w', Category.assoc, cancel_epi, cancel_mono, cancel_mono] at this
  · obtain ⟨M, g, s, hs, h⟩ := surj φ
    have := hr' s hs
    have := ci _ (he X)
    refine ⟨inv (L.map (e X)) ≫ L.map g ≫ inv (L.map (r.map s)), ?_⟩
    rw [← cancel_mono (T.map s), ← cancel_epi (c (L.map (e X))), ← h, ← Φ₂, ← Φ₀]; simp

variable (ℋ) (A : Type 1) [Category.{0} A] [Abelian A] [HasDerivedCategory.{1} A]
local notation "ε" => ComplexShape.embeddingDownNat

theorem isLoc_der : IsLoc ℋ (ComplexShape.Embedding.extendFunctor ε A ⋙ DerivedCategory.Q) := by
  refine IsLoc.comp ⟨fun K L φ => ?_, fun F hF K L f g w => ?_⟩ _ (ComplexShape.Embedding.truncLEFunctor ε A)
    (ComplexShape.Embedding.ιTruncLENatTrans ε A) (fun K => ⟨_, ⟨(truncLEIso K ε).symm⟩⟩) (fun K L f hf => ?_)
    fun K => inferInstanceAs (IsIso ((K.extend ε).ιTruncLE ε))
  · obtain ⟨C, f, s, hs, rfl⟩ := DerivedCategory.left_fac φ
    exact ⟨C, f, s, hs, by simp⟩
  · exact (AreEqualizedByLocalization.mk (quasiIso A (.up ℤ)) f g DerivedCategory.Q w).map_eq_of_isInvertedBy F
      fun _ _ s hs => hF s ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 hs)
  · exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 ((quasiIso_truncLEMap_iff f ε).2 fun _ j _ =>
      ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).1 hf).quasiIsoAt j)

variable {ℋ} in
lemma IsLoc.equiv {Q : 𝒞 ⥤ 𝒟} (h : IsLoc ℋ Q) (E : 𝒮 ⥤ 𝒞) [E.IsEquivalence] : IsLoc ℋ (E ⋙ Q) :=
  h.comp E (𝟭 _) (𝟙 _) (Functor.EssSurj.mem_essImage E) (fun _ _ _ h => h) fun _ => inferInstance

end ArtinAllFields.GammaSpaceModel.DerivedAdjunctionRoofs
