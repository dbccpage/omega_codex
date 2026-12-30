import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupGlobal
import Gln.AlgebraicGeometry.Resolution.Blowup.Prune
import Gln.AlgebraicGeometry.Resolution.Blowup.StrictTransform
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.ForMathlib.IdealSheafData
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

namespace Hironaka

namespace BlowupSeq

variable {X Y : Scheme.{u}}

private theorem nextStep_le_nextStep_aux (s : BlowupSeq X) (t : BlowupSeq Y)
    (hlen : s.length = t.length)
    (htriv : ∀ i, i < s.length → (s.center i = ⊤ ↔ t.center i = ⊤)) (a : ℕ) :
    s.nextStep a ≤ t.nextStep a := by
  refine s.nextStep_le (t.le_nextStep a) ?_
  rcases Nat.lt_or_ge (t.nextStep a) s.length with h | h
  · refine Or.inl ?_
    have hlt : t.nextStep a < t.length := by rw [← hlen]; exact h
    rcases t.nextStep_dichotomy a with hd | hd
    · intro hc
      exact hd ((htriv _ h).1 hc)
    · exact absurd hd (not_le.mpr hlt)
  · exact Or.inr h

theorem nextStep_congr_of_center_top_iff (s : BlowupSeq X) (t : BlowupSeq Y)
    (hlen : s.length = t.length)
    (htriv : ∀ i, i < s.length → (s.center i = ⊤ ↔ t.center i = ⊤)) (a : ℕ) :
    s.nextStep a = t.nextStep a := by
  refine le_antisymm (nextStep_le_nextStep_aux s t hlen htriv a) ?_
  refine nextStep_le_nextStep_aux t s hlen.symm ?_ a
  intro i hi
  have hi' : i < s.length := by rw [hlen]; exact hi
  exact (htriv i hi').symm

theorem retained_congr_of_center_top_iff (s : BlowupSeq X) (t : BlowupSeq Y)
    (hlen : s.length = t.length)
    (htriv : ∀ i, i < s.length → (s.center i = ⊤ ↔ t.center i = ⊤)) :
    s.retained = t.retained := by
  funext j
  induction j with
  | zero =>
      rw [retained_zero, retained_zero]
      exact nextStep_congr_of_center_top_iff s t hlen htriv 0
  | succ j ih =>
      rw [retained_succ, retained_succ, ih]
      exact nextStep_congr_of_center_top_iff s t hlen htriv _

private theorem prunedLength_le_aux (s : BlowupSeq X) (t : BlowupSeq Y)
    (hlen : s.length = t.length) (hret : s.retained = t.retained) :
    s.prunedLength ≤ t.prunedLength := by
  by_contra hc
  push Not at hc
  have h1 : s.retained t.prunedLength < s.length := s.retained_lt_length hc
  have h2 : t.length ≤ t.retained t.prunedLength := t.length_le_retained_prunedLength
  rw [← hret, ← hlen] at h2
  exact absurd h2 (not_le.mpr h1)

theorem prunedLength_congr_of_center_top_iff (s : BlowupSeq X) (t : BlowupSeq Y)
    (hlen : s.length = t.length)
    (htriv : ∀ i, i < s.length → (s.center i = ⊤ ↔ t.center i = ⊤)) :
    s.prunedLength = t.prunedLength := by
  have hret : s.retained = t.retained := retained_congr_of_center_top_iff s t hlen htriv
  exact le_antisymm (prunedLength_le_aux s t hlen hret)
    (prunedLength_le_aux t s hlen.symm hret.symm)

end BlowupSeq

private theorem preimage_inv_eq {P Q : Scheme.{u}} (m : P ⟶ Q) [IsIso m] {V : Q.Opens}
    {U : P.Opens} (h : m ⁻¹ᵁ V = U) : (inv m) ⁻¹ᵁ U = V := by
  rw [← h, ← Scheme.Hom.comp_preimage, IsIso.inv_hom_id, Scheme.Hom.id_preimage]

private theorem subschemeIso_of_isIso {A B C : Scheme.{u}} (e : C ⟶ B) [IsIso e] (π : B ⟶ A)
    (D : A.IdealSheafData) :
    ∃ m : (D.comap (e ≫ π)).subscheme ⟶ (D.comap π).subscheme,
      IsIso m ∧ m ≫ (D.comap π).subschemeι = (D.comap (e ≫ π)).subschemeι ≫ e := by
  rw [Scheme.IdealSheafData.comap_comp]
  exact Scheme.IdealSheafData.exists_iso_subscheme_comap_of_isIso e (D.comap π)

private theorem openPart_iso_of_isIso {A B C : Scheme.{u}} (e : C ⟶ B) [IsIso e] (π : B ⟶ A)
    (Z D : A.IdealSheafData) :
    ∃ φ : (strictTransformOpenPart (e ≫ π) Z D).toScheme ⟶
        (strictTransformOpenPart π Z D).toScheme,
      IsIso φ ∧ φ ≫ strictTransformMorphism π Z D
        = strictTransformMorphism (e ≫ π) Z D ≫ e := by
  obtain ⟨μ, hμiso, hμfac⟩ := subschemeIso_of_isIso e π D
  have := hμiso
  have hbase : ∀ T : Set B, ⇑μ.base ⁻¹' (⇑(D.comap π).subschemeι.base ⁻¹' T)
      = ⇑(D.comap (e ≫ π)).subschemeι.base ⁻¹' (⇑e.base ⁻¹' T) := by
    intro T
    have h := congrArg (fun m : (D.comap (e ≫ π)).subscheme ⟶ B => ⇑m.base ⁻¹' T) hμfac
    simpa [Set.preimage_comp] using h
  have hsupp : (((Z.comap (e ≫ π)).support.compl : C.Opens) : Set C)
      = ⇑e.base ⁻¹' (((Z.comap π).support.compl : B.Opens) : Set B) := by
    have h1 : (((Z.comap π).support : TopologicalSpace.Closeds B) : Set B)
        = ⇑π.base ⁻¹' (Z.support : Set A) := by
      rw [Scheme.IdealSheafData.support_comap]; rfl
    have h2 : (((Z.comap (e ≫ π)).support : TopologicalSpace.Closeds C) : Set C)
        = ⇑(e ≫ π).base ⁻¹' (Z.support : Set A) := by
      rw [Scheme.IdealSheafData.support_comap]; rfl
    show (((Z.comap (e ≫ π)).support : TopologicalSpace.Closeds C) : Set C)ᶜ
        = ⇑e.base ⁻¹' ((((Z.comap π).support : TopologicalSpace.Closeds B) : Set B)ᶜ)
    rw [h1, h2, Set.preimage_compl]
    simp [Set.preimage_comp]
  have hset : ⇑μ.base ⁻¹' ((strictTransformOpenPart π Z D :
        ((D.comap π).subscheme).Opens) : Set ((D.comap π).subscheme))
      = ((strictTransformOpenPart (e ≫ π) Z D :
        ((D.comap (e ≫ π)).subscheme).Opens) : Set ((D.comap (e ≫ π)).subscheme)) := by
    rw [strictTransformOpenPart_coe, strictTransformOpenPart_coe, hbase, hsupp]
  have hopens : μ ⁻¹ᵁ (strictTransformOpenPart π Z D)
      = strictTransformOpenPart (e ≫ π) Z D := TopologicalSpace.Opens.ext hset
  have hopens2 : (inv μ) ⁻¹ᵁ (strictTransformOpenPart (e ≫ π) Z D)
      = strictTransformOpenPart π Z D := preimage_inv_eq μ hopens
  refine ⟨μ.resLE (strictTransformOpenPart π Z D) (strictTransformOpenPart (e ≫ π) Z D)
      hopens.ge, ?_, ?_⟩
  · refine ⟨(inv μ).resLE (strictTransformOpenPart (e ≫ π) Z D)
      (strictTransformOpenPart π Z D) hopens2.ge, ?_, ?_⟩
    · rw [← cancel_mono (Scheme.Opens.ι (strictTransformOpenPart (e ≫ π) Z D)),
        Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.Hom.resLE_comp_ι,
        Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
    · rw [← cancel_mono (Scheme.Opens.ι (strictTransformOpenPart π Z D)),
        Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.Hom.resLE_comp_ι,
        Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]
  · rw [strictTransformMorphism_eq, strictTransformMorphism_eq, ← Category.assoc,
      Scheme.Hom.resLE_comp_ι, Category.assoc, hμfac, ← Category.assoc]

theorem strictTransform_top_center {A B : Scheme.{u}} (π : B ⟶ A) (D : A.IdealSheafData)
    [QuasiCompact (strictTransformMorphism π ⊤ D)] :
    strictTransform π ⊤ D = D.comap π := by
  have hs : (((⊤ : A.IdealSheafData).support : TopologicalSpace.Closeds A) : Set A) = ∅ := by
    simp
  have hsupp : ((((⊤ : A.IdealSheafData).comap π).support :
        TopologicalSpace.Closeds B) : Set B)
      = ⇑π.base ⁻¹' (((⊤ : A.IdealSheafData).support : TopologicalSpace.Closeds A) : Set A) := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  have hc : ((((⊤ : A.IdealSheafData).comap π).support.compl : B.Opens) : Set B) = Set.univ := by
    show (((((⊤ : A.IdealSheafData).comap π).support : TopologicalSpace.Closeds B) : Set B))ᶜ
        = Set.univ
    rw [hsupp, hs]
    simp
  have hU : ((strictTransformOpenPart π ⊤ D : ((D.comap π).subscheme).Opens) :
      Set ((D.comap π).subscheme)) = Set.univ := by
    rw [strictTransformOpenPart_coe, hc, Set.preimage_univ]
  have hrange : ∀ g : (D.comap π).subscheme ⟶ (D.comap π).subscheme,
      Set.range ⇑g.base
        ⊆ Set.range ⇑(Scheme.Opens.ι (strictTransformOpenPart π ⊤ D)).base := by
    intro g
    rw [Scheme.Opens.range_ι, hU]
    exact Set.subset_univ _
  have : IsIso (Scheme.Opens.ι (strictTransformOpenPart π ⊤ D)) := by
    refine ⟨IsOpenImmersion.lift (Scheme.Opens.ι (strictTransformOpenPart π ⊤ D)) (𝟙 _)
      (hrange (𝟙 _)), ?_, IsOpenImmersion.lift_fac _ _ _⟩
    rw [← cancel_mono (Scheme.Opens.ι (strictTransformOpenPart π ⊤ D)), Category.assoc,
      IsOpenImmersion.lift_fac, Category.comp_id, Category.id_comp]
  rw [strictTransform_eq_ker_morphism, strictTransformMorphism_eq,
    Scheme.Hom.ker_comp_of_isIso, Scheme.IdealSheafData.ker_subschemeι]

theorem strictTransform_comp_isIso {A B C : Scheme.{u}} [IsLocallyNoetherian B]
    [IsLocallyNoetherian C] (e : C ⟶ B) [IsIso e] (π : B ⟶ A) (Z D : A.IdealSheafData)
    (_hπ : IsBlowup π Z) :
    strictTransform (e ≫ π) Z D = (strictTransform π Z D).comap e := by
  have : QuasiCompact (strictTransformMorphism (e ≫ π) Z D) := inferInstance
  have : QuasiCompact (strictTransformMorphism (e ≫ π) Z D ≫ e) := inferInstance
  obtain ⟨φ, hφiso, hφfac⟩ := openPart_iso_of_isIso e π Z D
  have := hφiso
  have hker : (strictTransformMorphism (e ≫ π) Z D ≫ e).ker
      = (strictTransformMorphism π Z D).ker :=
    ker_eq_of_isIso_factor _ _ φ hφfac
  have h2 := comap_ker_comp_of_isOpenImmersion (strictTransformMorphism (e ≫ π) Z D) e
  rw [strictTransform_eq_ker_morphism, strictTransform_eq_ker_morphism, ← h2, hker]

end Hironaka
