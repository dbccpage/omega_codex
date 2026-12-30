import Gln.AnabelianGeometry.ReciprocityLaw.Complements.JacobianStatements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

namespace RigidityLemma

theorem eq_of_isField {S P Z : Scheme.{0}} [Nonempty S] (hP : IsField Γ(P, ⊤)) {W : Z.Opens}
    (hW : IsAffineOpen W) {f g : P ⟶ Z} (hf : ∀ p, f p ∈ W) (hg : ∀ p, g p ∈ W) (s : S ⟶ P)
    (h : s ≫ f = s ≫ g) : f = g := by
  have hlift (f : P ⟶ Z) (hf : ∀ p, f p ∈ W) : ∃ f', f' ≫ W.ι = f :=
    ⟨_, IsOpenImmersion.lift_fac W.ι f (by simpa [Set.range_subset_iff] using hf)⟩
  obtain ⟨f, rfl⟩ := hlift f hf
  obtain ⟨g, rfl⟩ := hlift g hg
  rw [← Category.assoc, ← Category.assoc, cancel_mono] at h
  have : IsAffine W := hW
  have : Nonempty (⊤ : S.Opens) := ⟨Classical.arbitrary S, trivial⟩
  have : Mono s.appTop := ConcreteCategory.mono_of_injective _ <|
    let := hP.toField
    s.appTop.hom.injective
  rw [cancel_mono]
  refine ext_of_isAffine ((cancel_mono s.appTop).1 ?_)
  rw [← Scheme.Hom.comp_appTop, h, Scheme.Hom.comp_appTop]

variable {K : Type} [Field K] {X Y Z : Over (Spec (.of K))}

theorem range_whiskerLeft {T : Over (Spec (.of K))} (y : T ⟶ Y) :
    Set.range (X ◁ y).left = (snd X Y).left ⁻¹' Set.range y.left := by
  refine (Scheme.Pullback.range_map X.hom T.hom X.hom Y.hom (𝟙 _) y.left (𝟙 _) (by simp)
    (by simp)).trans (Set.inter_eq_right.2 fun p _ => ⟨_, rfl⟩)

variable [IsProper X.hom] [GeometricallyIntegral X.hom]

theorem comp_eq_of_isAffineOpen {F : Type} [Field F] {t : Spec (.of F) ⟶ Spec (.of K)}
    (f : X ⊗ Over.mk t ⟶ Z) {W : Z.left.Opens} (hW : IsAffineOpen W) (hf : ∀ p, f.left p ∈ W)
    (x x' : Over.mk t ⟶ X) : lift x (𝟙 _) ≫ f = lift x' (𝟙 _) ≫ f := by
  have : Nonempty (Over.mk t).left := inferInstanceAs (Nonempty (Spec (.of F)))
  have h : f = snd _ _ ≫ lift x' (𝟙 _) ≫ f := by
    refine Over.OverMorphism.ext (eq_of_isField (isField_of_universallyClosed F
      (pullback.snd X.hom t)) hW hf (fun _ => hf _) (lift x' (𝟙 _)).left ?_)
    exact congrArg (·.left) (show lift x' (𝟙 _) ≫ f = lift x' (𝟙 _) ≫ snd _ _ ≫ lift x' (𝟙 _) ≫ f by
      rw [lift_snd_assoc, Category.id_comp])
  conv_lhs => rw [h, lift_snd_assoc, Category.id_comp]

theorem exists_eq_snd_comp [IsIntegral (X ⊗ Y).left] [IsSeparated Z.hom] (ψ : X ⊗ Y ⟶ Z)
    (x₀ : 𝟙_ _ ⟶ X) (y₀ : 𝟙_ _ ⟶ Y) (z₀ : 𝟙_ _ ⟶ Z) (h : X ◁ y₀ ≫ ψ = toUnit _ ≫ z₀) :
    ∃ c, ψ = snd X Y ≫ c := by
  have : Unique (𝟙_ (Over (Spec (.of K)))).left := inferInstanceAs (Unique (Spec (.of K)))
  obtain ⟨_, ⟨W, hW, rfl⟩, hz, -⟩ := Z.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (z₀.left default)) isOpen_univ
  let ξ := genericPoint (X ⊗ Y).left
  have hfibre (p) (hp : (snd X Y).left p = (snd X Y).left ξ) : ψ.left p ∈ W := by
    by_contra hpW
    have : IsProper (snd X Y).left := inferInstanceAs (IsProper (pullback.snd X.hom Y.hom))
    obtain ⟨q, hqW, hq⟩ := ((genericPoint_specializes ((lift x₀ y₀).left default)).map
      (snd X Y).left.continuous).mem_closed
      ((snd X Y).left.isClosedMap _ (ψ.left ⁻¹ᵁ W).isOpen.isClosed_compl) ⟨p, hpW, hp⟩
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_snd] at hq
    obtain ⟨q, rfl⟩ := (range_whiskerLeft y₀).superset ⟨_, hq.symm⟩
    refine hqW (show (X ◁ y₀ ≫ ψ).left q ∈ W from ?_)
    rwa [h, Over.comp_left, Scheme.Hom.comp_apply,
      Unique.eq_default ((toUnit (X ⊗ 𝟙_ _)).left q)]
  obtain ⟨F, _, t, g, hg⟩ : ∃ (F : Type) (_ : Field F) (t : Spec (.of F) ⟶ Spec (.of K))
      (g : Over.mk t ⟶ X ⊗ Y), Set.range g.left = {ξ} :=
    ⟨(X ⊗ Y).left.residueField ξ, inferInstance, (X ⊗ Y).left.fromSpecResidueField ξ ≫ (X ⊗ Y).hom,
      Over.homMk ((X ⊗ Y).left.fromSpecResidueField ξ) rfl, Scheme.range_fromSpecResidueField ξ⟩
  have : IsDominant g.left := ⟨by rw [denseRange_iff_closure_range, hg, genericPoint_closure]⟩
  have key := comp_eq_of_isAffineOpen (X ◁ (g ≫ snd X Y) ≫ ψ) hW (fun p => by
    obtain ⟨u, hu⟩ := (range_whiskerLeft (g ≫ snd X Y)).subset ⟨p, rfl⟩
    exact hfibre _ (hu.symm.trans (congrArg (snd X Y).left (hg.subset ⟨u, rfl⟩))))
    (g ≫ fst X Y) (toUnit _ ≫ x₀)
  refine ⟨lift (toUnit _ ≫ x₀) (𝟙 _) ≫ ψ, Over.OverMorphism.ext
    (ext_of_isDominant_of_isSeparated Z.hom (by rw [Over.w, Over.w]) g.left ?_)⟩
  rw [← Over.comp_left, ← Over.comp_left]
  congr 1
  simpa [comp_lift_assoc] using key

end RigidityLemma

theorem rigidity : Rigidity := by
  intro K _ C _ _ A φ x₀ hφ
  have : IsIntegral C.left := GeometricallyIntegral.isIntegral_of_subsingleton C.hom
  have := LocallyOfFiniteType.isLocallyNoetherian C.hom
  have : IsIntegral (C ⊗ C).left := inferInstanceAs (IsIntegral (pullback C.hom C.hom))
  obtain ⟨β, hβ⟩ : ∃ β, C ◁ x₀ ≫ φ = fst _ _ ≫ β :=
    ⟨(ρ_ C).inv ≫ C ◁ x₀ ≫ φ, by rw [← rightUnitor_hom, Iso.hom_inv_id_assoc]⟩
  obtain ⟨c, hc⟩ := RigidityLemma.exists_eq_snd_comp ((fst C C ≫ β) / φ) x₀ x₀ 1
    (by rw [GrpObj.comp_div, hβ, whiskerLeft_fst_assoc, div_self', MonObj.comp_one])
  obtain rfl : β = c := by simpa [GrpObj.comp_div, hφ] using lift (𝟙 C) (𝟙 C) ≫= hc
  exact ⟨β, by rw [← hc, div_div_cancel]⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements
