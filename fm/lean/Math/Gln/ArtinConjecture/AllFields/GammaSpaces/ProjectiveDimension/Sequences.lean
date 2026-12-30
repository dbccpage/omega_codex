import Gln.ArtinConjecture.AllFields.GammaSpaces.ProjectiveDimension.PrimePowerGroups
open CategoryTheory Limits Abelian
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.FiniteProjectiveDimension

variable {A B : Type 1} [Category.{0} A] [Abelian A] [Category.{0} B] [Abelian B]

lemma projDim_of_class [EnoughProjectives A] (P : A → Prop) (hP : ∀ S : ShortComplex A, S.ShortExact → Projective S.X₂ → P S.X₃ → P S.X₁)
    (r : ℕ) (Z : A) (hZ : P Z) (h : ∀ M, P M → Subsingleton (Ext.{1} Z M (r + 1))) : HasProjectiveDimensionLT Z (r + 1) := by
  induction r generalizing Z with
  | zero =>
    obtain ⟨S, hS, h2, rfl⟩ := exists_pres Z
    obtain ⟨b, hb⟩ := (ext_one_iff hS _).1 (h _ (hP S hS h2 hZ)) (𝟙 _)
    have := Retract.projective ⟨_, _, (ShortComplex.Splitting.ofExactOfRetraction S hS.exact b hb hS.epi_g).s_g⟩
    exact inferInstanceAs (HasProjectiveDimensionLT S.X₃ 1)
  | succ r ih =>
    obtain ⟨S, hS, h2, rfl⟩ := exists_pres Z
    refine (hS.hasProjectiveDimensionLT_X₃_iff r h2).2 (ih _ (hP S hS h2 hZ) fun M hM => subsingleton_of_forall_eq 0 fun x => ?_)
    obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₁ hS M x (n₁ := r + 1 + 1) (by omega) ((h M hM).elim _ _)
    rw [y.eq_zero_of_projective, Ext.comp_zero]

lemma injDim_of_equiv [EnoughInjectives A] (F : A ⥤ B) [F.IsEquivalence] (r : ℕ) (Z : A) (h : HasInjectiveDimensionLT (F.obj Z) (r + 1)) :
    HasInjectiveDimensionLT Z (r + 1) := by
  induction r generalizing Z with
  | zero =>
    have := (F.asEquivalence.map_injective_iff Z).1 ((injective_iff_hasInjectiveDimensionLT_one (X := F.obj Z)).2 h)
    exact inferInstanceAs (HasInjectiveDimensionLT Z 1)
  | succ r ih =>
    have hS := shortExact_coker (Injective.ι Z)
    have hI := Injective.injective_under Z
    exact (hS.hasInjectiveDimensionLT_X₃_iff r hI).1 (ih _
      (((hS.map_of_exact F).hasInjectiveDimensionLT_X₃_iff r ((F.asEquivalence.map_injective_iff _).2 hI)).2 h))

def nx (Z : ℕ ⥤ B) (j : ℕ) : Z.obj j ⟶ Z.obj (j + 1) := Z.map (homOfLE (j.le_add_right 1))

@[reassoc] lemma app_comp_nx {X Z : ℕ ⥤ B} (f : X ⟶ Z) (j) : f.app j ≫ nx Z j = nx X j ≫ f.app (j + 1) := (f.naturality _).symm

def Flabby (Z : ℕ ⥤ B) : Prop := ∀ (X : ℕ ⥤ B) (c : ∀ j, X.obj j ⟶ Z.obj (j + 1)),
  ∃ f : ∀ j, X.obj j ⟶ Z.obj j, ∀ j, f j ≫ nx Z j = c j + nx X j ≫ f (j + 1)

lemma flabby_of_injective (Z : ℕ ⥤ B) [Injective Z] : Flabby Z := by
  have key (E : ℕ → B) (e : ∀ j, E j ⟶ E (j + 1)) (i : ∀ j, Z.obj j ⟶ E j) (hi : ∀ j, Mono (i j)) (w : ∀ j, nx Z j ≫ i (j + 1) = i j ≫ e j) :
      ∃ r : ∀ j, E j ⟶ Z.obj j, (∀ j, r j ≫ nx Z j = e j ≫ r (j + 1)) ∧ ∀ j, i j ≫ r j = 𝟙 _ := by
    have h := Functor.ofSequence_map_homOfLE_succ e
    let u : Z ⟶ Functor.ofSequence e := NatTrans.ofSequence i fun j => (w j).trans (congrArg (i j ≫ ·) (h j).symm)
    have : Mono u := (NatTrans.mono_iff_mono_app u).2 hi
    obtain ⟨r, hr⟩ := Injective.factors (𝟙 Z) u
    exact ⟨r.app, fun j => (app_comp_nx r j).trans (congrArg (· ≫ r.app (j + 1)) (h j)), NatTrans.congr_app hr⟩
  intro X c
  obtain ⟨r, h1, h2⟩ := key (fun j => Z.obj j ⊞ X.obj j) (fun j => biprod.desc (nx Z j ≫ biprod.inl) (c j ≫ biprod.inl + nx X j ≫ biprod.inr))
    (fun _ => biprod.inl) (fun _ => inferInstance) (by simp)
  exact ⟨fun j => biprod.inr ≫ r j, fun j => by simp [h1, h2]⟩

lemma Flabby.injective {Z : ℕ ⥤ B} (h : Flabby Z) (hZ : ∀ j, Injective (Z.obj j)) : Injective Z := by
  refine ⟨fun {X Y} f i _ => ?_⟩
  choose u hu using fun j => Injective.factors (f.app j) (i.app j)
  have z (j) : i.app j ≫ (u j ≫ nx Z j - nx Y j ≫ u (j + 1)) = 0 := by simp [reassoc_of% hu, app_comp_nx_assoc, app_comp_nx, hu]
  have ex (j) : ∃ c, (cokernel.π i).app j ≫ c = u j ≫ nx Z j - nx Y j ≫ u (j + 1) :=
    ⟨_, ((shortExact_coker i).map_of_exact ((evaluation _ _).obj j)).exact.comp_descToInjective (J := Z.obj (j + 1)) _ (z j)⟩
  choose c hc using ex
  obtain ⟨v, hv⟩ := h _ c
  refine ⟨NatTrans.ofSequence (fun j => u j - (cokernel.π i).app j ≫ v j) fun j => ?_, NatTrans.ext (funext fun j => ?_)⟩
  · change nx Y j ≫ _ = _ ≫ nx Z j
    simp [hv, hc, app_comp_nx_assoc]
    abel
  · have : i.app j ≫ (cokernel.π i).app j = 0 := NatTrans.congr_app (cokernel.condition i) j
    simp [hu, reassoc_of% this]

variable [IsGrothendieckAbelian.{0} B]

lemma injective_obj (Z : ℕ ⥤ B) (h : Injective Z) (j : ℕ) : Injective (Z.obj j) :=
  have : (evaluationLeftAdjoint B j).PreservesMonomorphisms := ⟨fun f _ => (NatTrans.mono_iff_mono_app _).2 fun i =>
    have : HasFiniteBiproducts B := Abelian.hasFiniteBiproducts
    (inferInstance : Mono (Limits.Sigma.map fun _ : j ⟶ i => f))⟩
  (evaluationAdjunctionRight B j).map_injective Z h

lemma injDim_seq (r : ℕ) (Z : ℕ ⥤ B) (h : ∀ j, HasInjectiveDimensionLT (Z.obj j) (r + 1)) : HasInjectiveDimensionLT Z (r + 2) := by
  have pres (Z : ℕ ⥤ B) : ∃ S : ShortComplex (ℕ ⥤ B), S.ShortExact ∧ Injective S.X₂ ∧ S.X₁ = Z :=
    ⟨_, shortExact_coker (Injective.ι Z), Injective.injective_under Z, rfl⟩
  induction r generalizing Z with
  | zero =>
    obtain ⟨S, hS, hI, rfl⟩ := pres Z
    have sec (j) : ∃ s, s ≫ S.g.app j = 𝟙 _ := by
      have : Injective (S.map ((evaluation _ _).obj j)).X₁ := (injective_iff_hasInjectiveDimensionLT_one (X := S.X₁.obj j)).2 (h j)
      exact ⟨_, (hS.map_of_exact ((evaluation _ _).obj j)).splittingOfInjective.s_g⟩
    choose s hs using sec
    have := injective_obj _ hI
    have : Injective S.X₃ := Flabby.injective (fun X c => by
      obtain ⟨f, hf⟩ := flabby_of_injective S.X₂ X fun j => c j ≫ s _
      exact ⟨fun j => f j ≫ S.g.app j, fun j => by simp [app_comp_nx, reassoc_of% hf, hs]⟩) fun j => Retract.injective ⟨_, _, hs j⟩
    exact (hS.hasInjectiveDimensionLT_X₃_iff 0 hI).1 (inferInstanceAs (HasInjectiveDimensionLT S.X₃ 1))
  | succ r ih =>
    obtain ⟨S, hS, hI, rfl⟩ := pres Z
    exact (hS.hasInjectiveDimensionLT_X₃_iff _ hI).1 (ih _ fun j =>
      ((hS.map_of_exact ((evaluation _ _).obj j)).hasInjectiveDimensionLT_X₃_iff r (injective_obj _ hI j)).2 (h j))

theorem injDim_prod {J I : Type} [SmallCategory J] [SmallCategory I] (hJ : Nonempty (J ≌ Discrete Unit) ∨ Nonempty (J ≌ ℕ)) (r : ℕ)
    (Z : J × I ⥤ B) (h : ∀ j, HasInjectiveDimensionLT (Prod.sectR j I ⋙ Z) (r + 1)) : HasInjectiveDimensionLT Z (r + 2) := by
  rcases hJ with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ <;> refine injDim_of_equiv (Functor.currying.symm.trans e.congrLeft).functor _ _ ?_
  · let F := (evaluation (Discrete Unit) (I ⥤ B)).obj ⟨()⟩
    have : F.IsEquivalence := ⟨⟨fun e => NatTrans.ext (funext fun _ => e)⟩, ⟨fun f => ⟨Discrete.natTrans fun _ => f, rfl⟩⟩,
      ⟨fun X => ⟨(Functor.const _).obj X, ⟨Iso.refl _⟩⟩⟩⟩
    exact injDim_of_equiv F _ _ (hasInjectiveDimensionLT_of_ge (Prod.sectR (e.inverse.obj ⟨()⟩) I ⋙ Z) (r + 1) _ (by omega))
  · exact injDim_seq r _ fun j => h (e.inverse.obj j)

end ArtinAllFields.GammaSpaceModel.FiniteProjectiveDimension
