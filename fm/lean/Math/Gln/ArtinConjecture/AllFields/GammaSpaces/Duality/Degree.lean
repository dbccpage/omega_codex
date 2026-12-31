import Gln.ArtinConjecture.AllFields.GammaSpaces.Duality.DegreeExistence
import Gln.ArtinConjecture.AllFields.GammaSpaces.HomotopyCategory.EilenbergMacLane
open CategoryTheory Limits Simplicial Opposite MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Dual

variable {p : ℕ} [Fact p.Prime] (S : StableTheory p)

theorem exists_square {R M T : GSp} (μ : T ⟶ M) (e : T ⟶ R) (h : IsEqv (ZMod p) μ) : ∃ (Z : GSp) (g : M ⟶ Z) (s : R ⟶ Z),
    IsEqv (ZMod p) s ∧ ∀ (Λ : Type) [CommRing Λ] (k : GSp ⥤ ModuleCat.{0} Λ), (∀ X Y (f : X ⟶ Y), IsEqv ℤ f → IsIso (k.map f)) →
      k.map (μ ≫ g) = k.map (e ≫ s) := by
  obtain ⟨C, i, j, r, m, rfl, jr, er⟩ : ∃ (C : GSp) (i : T ⟶ C) (j : M ⟶ C) (r : C ⟶ M), Mono i ∧ i ≫ r = μ ∧ j ≫ r = 𝟙 _ ∧ IsEqv ℤ r := by
    obtain ⟨C, i, j, r, m, ir, jr, er⟩ := exists_cylinder ((Functor.const ℕ).map μ)
    have inj (F : (ℕ ⥤ GSp) ⥤ Type) [PreservesColimitsOfShape (Discrete WalkingPair) F] [F.PreservesMonomorphisms] : Function.Injective (F.map i) := by
      rw [← mono_iff_injective, ← coprod.inl_desc i j, F.map_comp, ← coprodComparison_inl]; infer_instance
    exact ⟨C.obj 0, i.app 0, j.app 0, r.app 0,
      (GSp.mono_iff _).2 fun n K => inj ((evaluation ℕ GSp).obj 0 ⋙ (evaluation _ GammaSet₂).obj n ⋙ (evaluation _ Type).obj K),
      congr_app ir 0, congr_app jr 0, er 0⟩
  refine ⟨_, j ≫ pushout.inl i e, pushout.inr i e,
    (isEqv_pushout _ (.of_hasPushout i e)).1.1 ((isEqv_iff_isIso _ _).2 fun n => ?_), fun Λ _ k hk => ?_⟩
  · have := (DegreeExistence.good_H n).iso h
    have := (DegreeExistence.good_H n).iso (er.of_algebra ℤ (ZMod p))
    exact .of_isIso_fac_right ((H (ZMod p) n).map_comp i r).symm
  · have := hk _ _ r er
    have : k.map r ≫ k.map j = 𝟙 _ := by rw [← cancel_mono (k.map r), Category.assoc, ← k.map_comp, jr]; simp
    rw [← pushout.condition]; simp [reassoc_of% this]

theorem exists_degree (N : ℕ) (R : GSp) (hc : ∀ i < N, IsZero ((H ℤ i).obj R)) (hm : ∀ i, N < i → IsZero ((H (ZMod p) i).obj R))
    (r : (H ℤ N).obj R) (l : (H ℤ N).obj R →+ ℤ_[p]) :
    ∃ (j : ℤ) (σ : free ⋙ S.H 0 ⟶ cst ⋙ tensorRight R ⋙ S.H j) (τ : cst ⋙ tensorRight R ⋙ S.H j ⟶ free ⋙ S.H 0),
      ∀ (Z : GSp) (f s : R ⟶ Z), IsEqv (ZMod p) s → ∀ a : ℕ, ∃ r' y, (H ℤ N).map f r = (H ℤ N).map s r' + p ^ a • y ∧
        ∀ B x v, p ^ a • x = 0 → (S.H j).map (cst.obj B ◁ s) v = (S.H j).map (cst.obj B ◁ f) (σ.app B x) → τ.app B v = l r' • x :=
  (DegreeExistence.main S N R hc hm).imp fun _ d => d r l

end ArtinAllFields.GammaSpaceModel.Dual
