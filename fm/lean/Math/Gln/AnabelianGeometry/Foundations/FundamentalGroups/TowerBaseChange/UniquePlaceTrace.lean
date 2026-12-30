import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerBaseChange.PlaceConjugacy
import Gln.AnabelianGeometry.Foundations.FieldTheory.CountableModels.ExtensionModel
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.PlaceExtension
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.LinearDisjointness
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerBaseChange.ConstantExtensionField

noncomputable section

namespace PadicSections.G
namespace CompositumPlaceTrace

open B GenBCGlue GenBCResConj

theorem linearIndependent_baseChange_of_finite {ka A' Lb L' : Type} [Field ka] [Field A'] [Field Lb] [Field L'] [Algebra ka Lb]
    [Algebra A' L'] (jL : Lb →+* L')
    (h : ∀ (m : ℕ) (v : Fin m → Lb), LinearIndependent ka v →
      LinearIndependent A' (fun i => jL (v i))) :
    ∀ (ι : Type) (b : ι → Lb), LinearIndependent ka b →
      LinearIndependent A' (fun i => jL (b i)) := by
  intro ι b hb
  rw [linearIndependent_iff_finset_linearIndependent] at hb ⊢
  intro s
  let e := s.equivFin
  have h1 := h s.card (fun i => b (e.symm i)) ((hb s).comp e.symm e.symm.injective)
  have h2 := h1.comp e e.injective
  convert h2 using 1
  funext z
  simp

end CompositumPlaceTrace
end PadicSections.G

namespace PadicSections.G
namespace CompositumPlaceTrace

open B GenBCGlue GenBCResConj

theorem towerPlacesSameTraceOnCompositum_holds : TowerPlacesSameTraceOnCompositum := by
  classical
  intro p l n g ka Lb Ab A' _ _ _ _ _ _ _ Sb hH L' A'' _ _ _ _ S' jL hC j hj i W₁ W₂ h₁ h₂ hc x hx
  obtain ⟨-, -, -, -, -, hka, hA', hcur⟩ := hH
  obtain ⟨hcur', hkc, htop, hover, hli⟩ := hC
  letI iLbL : Algebra Lb L' := jL.toAlgebra
  letI ikL : Algebra ka L' := ((algebraMap A' L').comp (algebraMap ka A')).toAlgebra
  haveI t1 : IsScalarTower ka A' L' := IsScalarTower.of_algebraMap_eq (fun c => rfl)
  haveI t2 : IsScalarTower ka Lb L' := IsScalarTower.of_algebraMap_eq (fun c => (hkc c).symm)
  have hliA := linearIndependent_baseChange_of_finite jL hli
  obtain ⟨t, ht, -⟩ := hcur.1.2.1
  have hM : UltralimitFunctionField.IsModel ka A' Lb L' :=
    ⟨hka, hA', hcur.1, hcur'.1, htop, t, GenBCConsA.transc_map hliA ht⟩
  obtain ⟨s, hs, hxs⟩ := IntermediateField.exists_finset_of_mem_adjoin hx
  have hex : ∀ y ∈ s, ∃ a, j a = y := fun y hy => hs hy
  choose! f hf using hex
  let E1 : IntermediateField Lb (twT ka Lb Ab l (Set.range Sb)) :=
    IntermediateField.adjoin Lb ((s.image f : Finset _) : Set (twT ka Lb Ab l (Set.range Sb)))
  haveI hgal := isGalois_proEllTower ka Lb Ab l (Set.range Sb)
  haveI : FiniteDimensional Lb E1 :=
    IntermediateField.finiteDimensional_adjoin (fun y _ => Algebra.IsIntegral.isIntegral y)
  let j1 : E1 →+* twT A' L' A'' l (Set.range S') := j.comp (algebraMap E1 _)
  have hj1 : ∀ y : Lb, j1 (algebraMap Lb E1 y) =
      algebraMap L' (twT A' L' A'' l (Set.range S')) (algebraMap Lb L' y) := fun y => hj y
  obtain ⟨t3, t4, hM1⟩ := FiniteExtensionModel.model (k1 := ka) (K := A') (L1 := Lb) (L := L')
    (A := twT A' L' A'' l (Set.range S')) (E1 := E1) hM j1 hj1
  set F := IntermediateField.adjoin L' (Set.range j1) with hFdef
  letI iKF : Algebra A' F := ((algebraMap L' F).comp (algebraMap A' L')).toAlgebra
  letI iEF : Algebra E1 F := (FiniteExtensionModel.jE j1).toAlgebra
  letI ikF : Algebra ka F := ((algebraMap L' F).comp (algebraMap ka L')).toAlgebra
  letI ikE : Algebra ka E1 := ((algebraMap Lb E1).comp (algebraMap ka Lb)).toAlgebra
  have hC1 := place_extension_of_linearDisjoint (linearIndependent_algebraMap_model hM1) hM1
  have hsub : ∀ W : ValuationSubring (twT A' L' A'' l (Set.range S')),
      twOverSet A' L' {S' i} _ W → ∀ y : L', algebraMap L' _ y ∈ W ↔ y ∈ (S' i).1 := by
    intro W hW y
    obtain ⟨V, hV, hVe⟩ := hW
    rw [Set.mem_singleton_iff] at hV
    subst hV
    rw [← hVe]
    rfl
  have mkP : ∀ W : ValuationSubring (twT A' L' A'' l (Set.range S')),
      twOverSet A' L' {S' i} _ W →
      ∃ P : HPlace A' F, P.1 = W.comap (algebraMap F _) := by
    intro W hW
    refine ⟨⟨W.comap (algebraMap F _), fun c => ?_, fun htop' => ?_⟩, rfl⟩
    · exact (hsub W hW _).2 ((S' i).2.1 c)
    · apply (S' i).2.2
      rw [eq_top_iff]
      intro y _
      have h0 : algebraMap L' F y ∈ W.comap (algebraMap F _) := htop' ▸ ValuationSubring.mem_top _
      exact (hsub W hW y).1 h0
  have notOff : ∀ W : ValuationSubring (twT A' L' A'' l (Set.range S')),
      twOverSet A' L' {S' i} _ W → ∀ P : HPlace A' F, P.1 = W.comap (algebraMap F _) →
      ¬ (∀ a : E1, algebraMap E1 F a ∈ P.1) := by
    intro W hW P hP hoff
    obtain ⟨u, hu⟩ : ∃ u : Lb, u ∉ (Sb i).1 := by
      by_contra hcon
      push_neg at hcon
      exact (Sb i).2.2 (eq_top_iff.2 fun y _ => hcon y)
    apply hu
    rw [← hover i]
    have h1 := hoff (algebraMap Lb E1 u)
    rw [hP] at h1
    have h2 : j1 (algebraMap Lb E1 u) ∈ W := h1
    rw [hj1] at h2
    exact (hsub W hW _).1 h2
  have hxF : x ∈ F := by
    refine IntermediateField.adjoin.mono L' _ _ ?_ hxs
    intro y hy
    refine ⟨⟨f y, IntermediateField.subset_adjoin Lb _ ?_⟩, hf y hy⟩
    simp only [Finset.coe_image]
    exact ⟨y, hy, rfl⟩
  obtain ⟨P1, hP1⟩ := mkP W₁ h₁
  obtain ⟨P2, hP2⟩ := mkP W₂ h₂
  rcases hC1.2 P1 with hO | ⟨y1, hy1⟩
  · exact absurd hO (notOff W₁ h₁ P1 hP1)
  rcases hC1.2 P2 with hO | ⟨y2, hy2⟩
  · exact absurd hO (notOff W₂ h₂ P2 hP2)
  have hcm : ∀ (P : HPlace A' F) (W : ValuationSubring (twT A' L' A'' l (Set.range S'))),
      P.1 = W.comap (algebraMap F _) →
      P.1.comap (algebraMap E1 F) = (W.comap j).comap (algebraMap E1 _) := by
    intro P W hP
    rw [hP]
    ext z
    exact Iff.rfl
  have hy1' : P1.1.comap (algebraMap E1 F) = y1.1 := hy1
  have hy2' : P2.1.comap (algebraMap E1 F) = y2.1 := hy2
  have hy : y1 = y2 := Subtype.ext (by rw [← hy1', ← hy2', hcm P1 W₁ hP1, hcm P2 W₂ hP2, hc])
  subst hy
  have hPP : P1 = P2 := (hC1.1 y1).unique hy1 hy2
  have key : (⟨x, hxF⟩ : F) ∈ P1.1 ↔ (⟨x, hxF⟩ : F) ∈ P2.1 := by rw [hPP]
  rw [hP1, hP2] at key
  exact key

end CompositumPlaceTrace
end PadicSections.G
