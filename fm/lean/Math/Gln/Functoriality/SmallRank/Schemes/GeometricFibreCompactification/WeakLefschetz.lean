import Gln.Functoriality.SmallRank.Schemes.GeometricFibreCompactification.Statement
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Defs
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
def WeakLefschetz₂ : Prop := ∀ (Λ : Type) [Field Λ] (l n : ℕ) [EtaleCohomologyTheory.Coef Λ l 1], EtaleDuality.ProjectiveCorrespondenceStatement Λ l → ∀ (κ : Type) [Field κ]
  [IsAlgClosed κ], (l : κ) ≠ 0 → ∀ (Z : SmallScheme₂) (h : Z ⟶ Sp κ) [SmoothOfRelativeDimension n h] (U₀ : Z.Opens),
  IsFibreCompactification l n h U₀ → ∀ ⦃Y₀ : SmallScheme₂⦄ (i : Y₀ ⟶ Z) [IsClosedImmersion i], Set.range i = (U₀ : Set Z)ᶜ →
    ∀ b : ℤ, b < n → Function.Injective (EtaleCohomologyTheory.puL Λ i b)
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace DerivedPatching.WeakLefschetzImage
open EtaleCohomologyTheory
theorem inj_of_sub {Λ : Type} [CommRing Λ] {Y₀ Z : SmallScheme₂} (i : Y₀ ⟶ Z) [IsClosedImmersion i] {J P : D Λ Z}
    (R : Tri J (done Λ Z) P) (hR : IsRes (Set.range i) R.b) (b : ℤ) (hJ : Subsingleton (EtaleHypercohomology J b)) :
    Function.Injective (puL Λ i b) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨φ, hp, -, w⟩ := hR.exists_push i (χ := DerivedArrowOver.u i) (DerivedArrowOver.cst_isCartesianOfDegree (ModuleCat.of Λ Λ))
  have key : φ.act (R.b.act x b) b = 0 := by
    rw [DerivedArrowOver.act_act φ R.b x (ef := i) (d := 0) (Category.comp_id i) (zero_add b) (zero_add b) (zero_add 0), w]
    exact hx
  have h1 : φ.comp (R.b.act x b) i b = φ.comp (0 : EtaleHypercohomology P b) i b := by
    rw [← DerivedArrowOver.act_comp_u φ (R.b.act x b) (zero_add b), ← DerivedArrowOver.act_comp_u φ (0 : EtaleHypercohomology P b) (zero_add b), key, DerivedArrowOver.act_zero]
  have h2 : R.b.comp x (𝟙 Z) b = 0 := by
    rw [← DerivedArrowOver.act_id_map R.b x (zero_add b)]
    exact hp.inj_c3 (Category.comp_id i) (zero_add b) h1
  obtain ⟨y, rfl⟩ := R.ex₂ b _ x h2
  rw [Subsingleton.elim y 0, ← DerivedArrowOver.act_id_map _ _ (zero_add b), DerivedArrowOver.act_zero]
theorem smooth_image {κ : Type} [Field κ] {Z Zb : SmallScheme₂} {h : Z ⟶ Sp κ} {hb : Zb ⟶ Sp κ} (j : Z ⟶ Zb)
    [IsOpenImmersion j] (w : j ≫ hb = h) (n : ℕ) [SmoothOfRelativeDimension n h] (U₀ : Z.Opens) :
    SmoothOfRelativeDimension n ((j ''ᵁ U₀).ι ≫ hb) := by
  have e : (j ''ᵁ U₀).ι ≫ hb = ((j.isoImage U₀).inv ≫ U₀.ι) ≫ h := by
    rw [← w, Category.assoc, ← Scheme.Hom.isoImage_inv_ι j U₀]
    simp only [Category.assoc]
  rw [e]
  have := (inferInstance : SmoothOfRelativeDimension (0 + n) (((j.isoImage U₀).inv ≫ U₀.ι) ≫ h))
  rwa [zero_add] at this
end DerivedPatching.WeakLefschetzImage
end
end
section
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace DerivedPatching
theorem WeakLefschetzImage.image_eq {Z Zb : EtaleCohomologyTheory.SmallScheme₂} (j : Z ⟶ Zb) [IsOpenImmersion j] (V : Zb.Opens) :
    ((j ''ᵁ (j ⁻¹ᵁ V) : Zb.Opens) : Set Zb) = ((Set.range j)ᶜ ∪ (V : Set Zb)ᶜ)ᶜ := by
  change j '' (j ⁻¹' V) = _
  rw [Set.image_preimage_eq_range_inter, Set.compl_union, compl_compl, compl_compl]
theorem weakLefschetz_holds : UniformisedCompactification.WeakLefschetz₂ := by
  rintro Λ _ l n _ hV κ _ _ hl Z h _ U₀ ⟨Zb, hb, j, _, V, hP, hjh, rfl, hA, hT, hH⟩ Y₀ i _ hi b hbn
  have hs := WeakLefschetzImage.smooth_image j hjh n (j ⁻¹ᵁ V)
  have hc : IsClosed (((j ⁻¹ᵁ V : Z.Opens) : Set Z)ᶜ) := (j ⁻¹ᵁ V).isOpen.isClosed_compl
  obtain ⟨J, P, R, h1, h2, -, -⟩ := EtaleCohomologyTheory.exists_res_tri hc (EtaleCohomologyTheory.done Λ Z)
  exact WeakLefschetzImage.inj_of_sub i R (hi ▸ h2) b (hV κ hl hb hP (Set.range j)ᶜ (V : Set Zb)ᶜ (j ''ᵁ (j ⁻¹ᵁ V)) V
    (WeakLefschetzImage.image_eq j V) (compl_compl _).symm hA n hT (fun x hx m => hH x hx m.1 m.2) j (compl_compl _).symm R.a h1 b hbn)
end DerivedPatching
end
end
