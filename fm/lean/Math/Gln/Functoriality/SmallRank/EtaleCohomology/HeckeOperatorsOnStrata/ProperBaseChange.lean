import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.Main
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace MiddleDegreeVanishing
def ProperBaseChangeOfImage (Λ : Type) [CommRing Λ] (l : ℕ) : Prop := ∀ {κ : Type} [Field κ] [IsAlgClosed κ], (l : κ) ≠ 0 →
  ∀ {X Xb : SmallScheme₂} (f : X ⟶ Sp κ) (fb : Xb ⟶ Sp κ) (j : X ⟶ Xb) [IsOpenImmersion j], IsProj fb → j ≫ fb = f →
  ∀ (Z : SmallScheme₂) (i : Z ⟶ pullback f f) [IsClosedImmersion i], IsProper (i ≫ pullback.snd f f) →
  UniversalPushforwardBaseChange Λ (i ≫ pullback.snd f f)
namespace OpenProductInclusion
def openProdIncl {X Xb S : SmallScheme₂} (fb : Xb ⟶ S) (j : X ⟶ Xb) : pullback (j ≫ fb) (j ≫ fb) ⟶ pullback fb (j ≫ fb) :=
  pullback.lift (pullback.fst (j ≫ fb) (j ≫ fb) ≫ j) (pullback.snd (j ≫ fb) (j ≫ fb))
    (by rw [Category.assoc]; exact pullback.condition)
theorem openProdIncl_fst {X Xb S : SmallScheme₂} (fb : Xb ⟶ S) (j : X ⟶ Xb) :
    openProdIncl fb j ≫ pullback.fst fb (j ≫ fb) = pullback.fst (j ≫ fb) (j ≫ fb) ≫ j := pullback.lift_fst _ _ _
theorem openProdIncl_snd {X Xb S : SmallScheme₂} (fb : Xb ⟶ S) (j : X ⟶ Xb) :
    openProdIncl fb j ≫ pullback.snd fb (j ≫ fb) = pullback.snd (j ≫ fb) (j ≫ fb) := pullback.lift_snd _ _ _
theorem isPullback_openProdIncl {X Xb S : SmallScheme₂} (fb : Xb ⟶ S) (j : X ⟶ Xb) :
    IsPullback (openProdIncl fb j) (pullback.fst (j ≫ fb) (j ≫ fb)) (pullback.fst fb (j ≫ fb)) j :=
  IsPullback.of_right (h₁₂ := pullback.snd fb (j ≫ fb)) (h₂₂ := fb) (v₁₃ := j ≫ fb)
    (by rw [openProdIncl_snd]; exact (IsPullback.of_hasPullback (j ≫ fb) (j ≫ fb)).flip) (openProdIncl_fst fb j)
    (IsPullback.of_hasPullback fb (j ≫ fb)).flip
theorem isClosedImmersion_comp {Z P W T : SmallScheme₂} (i : Z ⟶ P) (J : P ⟶ W) (q : W ⟶ T) [IsClosedImmersion i]
    [IsOpenImmersion J] [IsSeparated q] (h : IsProper (i ≫ J ≫ q)) : IsClosedImmersion (i ≫ J) := by
  have : IsProper ((i ≫ J) ≫ q) := by rwa [Category.assoc]
  have : IsProper (i ≫ J) := IsProper.of_comp (i ≫ J) q
  exact .of_isPreimmersion _ (i ≫ J).isClosedMap.isClosed_range
end OpenProductInclusion
theorem properBaseChangeOfImage_holds {Λ : Type} [CommRing Λ] {l k : ℕ} [Coef Λ l k] : ProperBaseChangeOfImage Λ l := by
  intro κ _ _ hl X Xb f fb j _ hfb hf Z i _ hp
  subst hf
  have := hfb.isProper
  have hb : UniversalPushforwardBaseChange Λ (pullback.snd fb (j ≫ fb)) :=
    (properBaseChange_of_isProj (n := l ^ k) (by rw [Nat.cast_pow]; exact (isUnit_iff_ne_zero.2 hl).pow k) hfb).bc
      (IsPullback.of_hasPullback fb (j ≫ fb))
  have : IsOpenImmersion (OpenProductInclusion.openProdIncl fb j) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (OpenProductInclusion.isPullback_openProdIncl fb j).flip inferInstance
  rw [← OpenProductInclusion.openProdIncl_snd fb j] at hp ⊢
  have := OpenProductInclusion.isClosedImmersion_comp i _ _ hp
  have hc := (universalPushforwardBaseChange_integral (Λ := Λ) (i ≫ OpenProductInclusion.openProdIncl fb j)).comp hb
  rwa [Category.assoc] at hc
end MiddleDegreeVanishing
