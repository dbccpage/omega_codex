import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TowerReduction.Statements
import Gln.AnabelianGeometry.Foundations.Curves.TowerReduction.UniqueValuationRing
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReductionPlaces.ReductionCriterion
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReductionGalois.UnramifiedLayer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.ChevalleyExtension
import Gln.AnabelianGeometry.Foundations.Assembly.GoodReduction.KummerTowerDown
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.InertiaAndParameters
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section
namespace PadicSections
namespace G
namespace LayerPlaceReduction

open PadicSections.B PadicSections.V

section
variable {E F A : Type} [Field E] [Field F] [Algebra E F] [Field A] [Algebra F A]
  {l : ℕ} {S0 : Set (HPlace E F)} {Tb : Type} [Field Tb]

def ra (B : ValuationSubring (twT E F A l S0)) (r : B →+* Tb) (M : IntermediateField F A)
    (hle : M ≤ twT E F A l S0) (W : ValuationSubring (twT E F A l S0))
    (V : ValuationSubring Tb) : Prop :=
  ∃ (f : B) (hf : ((f : twT E F A l S0) : A) ∈ M),
    (∀ P : ValuationSubring M, P ≠ ⊤ → (∀ c : E, algebraMap F M (algebraMap E F c) ∈ P) →
      P ≠ W.comap (IntermediateField.inclusion hle).toRingHom → (⟨_, hf⟩ : M) ∈ P) ∧ r f ∉ V

theorem redAt_iff [Algebra E A] [IsScalarTower E F A]
    {O : ValuationSubring E} (B : ValuationSubring (twT E F A l S0))
    (r : B →+* Tb) (M : IntermediateField F A)
    (hle : M ≤ twT E F A l S0) [Algebra M (twT E F A l S0)]
    (hEM : ∀ x : M, ((algebraMap M (twT E F A l S0) x : twT E F A l S0) : A) = (x : A))
    {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb] (Gr : GoodRed E O M Fb)
    (hA : Gr.A = B.comap (algebraMap M (twT E F A l S0)))
    (ψ : Fb →+* Tb)
    (hψ : ∀ (a : M) (h : a ∈ Gr.A),
      ψ (Gr.res ⟨a, h⟩) = r ⟨algebraMap M _ a, (mem_layer_ring_iff_algebraMap_mem B Gr hA a).1 h⟩)
    (W : ValuationSubring (twT E F A l S0)) (V : ValuationSubring Tb)
    (P : HPlace E M) (hP : P.1 = W.comap (algebraMap M (twT E F A l S0)))
    (Wb : HPlace (IsLocalRing.ResidueField O) Fb) (hWb : Wb.1 = V.comap ψ) :
    Gr.RedAt P Wb ↔ ra B r M hle W V := by
  have hinc : algebraMap M (twT E F A l S0) =
      (IntermediateField.inclusion hle).toRingHom := RingHom.ext fun x => Subtype.ext (hEM x)
  have hcst : ∀ (P' : ValuationSubring M), (∀ c : E, algebraMap F M (algebraMap E F c) ∈ P') →
      ∀ c : E, algebraMap E M c ∈ P' := by
    intro P' h c
    rw [IsScalarTower.algebraMap_apply E F M]
    exact h c
  rw [redAt_iff_exists_pole_residue_not_mem B r Gr hA ψ hψ P Wb V hWb]
  constructor
  · rintro ⟨e, he, hreg, hn⟩
    have hf : (((⟨_, he⟩ : B) : twT E F A l S0) : A) ∈ M := by
      show ((algebraMap M _ e : twT E F A l S0) : A) ∈ M
      rw [hEM]; exact e.2
    have he' : (⟨_, hf⟩ : M) = e := Subtype.ext (hEM e)
    refine ⟨⟨_, he⟩, hf, fun P' hP'1 hP'2 hP'3 => ?_, hn⟩
    rw [he']
    refine hreg ⟨P', hcst P' hP'2, hP'1⟩ fun h => hP'3 ?_
    have : P' = P.1 := congrArg Subtype.val h
    rw [this, hP, hinc]
  · rintro ⟨f, hf, hreg, hn⟩
    let e : M := ⟨_, hf⟩
    have he : algebraMap M (twT E F A l S0) e = f := Subtype.ext (hEM e)
    have hfB : algebraMap M (twT E F A l S0) e ∈ B := by rw [he]; exact f.2
    refine ⟨e, hfB, fun V' hV' => hreg V'.1 V'.2.2 (fun c => ?_) fun h => hV' ?_, ?_⟩
    · rw [← IsScalarTower.algebraMap_apply E F M]; exact V'.2.1 c
    · apply Subtype.ext
      rw [h, hP, hinc]
    · have : (⟨_, hfB⟩ : B) = f := Subtype.ext he
      rw [this]; exact hn

end

end LayerPlaceReduction
end G
end PadicSections

namespace PadicSections
namespace G
namespace LayerPlaceReduction
open PadicSections.B PadicSections.V

theorem pack {E F A : Type} [Field E] [Field F] [Algebra E F] [Field A] [Algebra F A]
    [Algebra E A] [IsScalarTower E F A] {l : ℕ} {S0 : Set (HPlace E F)}
    {O : ValuationSubring E} {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    {Tb : Type} [Field Tb] [Algebra Fb Tb]
    (hE : IsClosedEquicharRankOneValuedField E O) (hl : l.Prime) (hl0 : (l : IsLocalRing.ResidueField O) ≠ 0)
    (R : GoodReductionWithPlaces E O F Fb S0)
    (B : ValuationSubring (twT E F A l S0))
    (hBc : B.comap (algebraMap F (twT E F A l S0)) = R.Gr.A)
    (r : B →+* Tb)
    (hrk : ∀ b : B, r b = 0 ↔ B.valuation (b : twT E F A l S0) < 1)
    (hrF : ∀ (x : F) (h : algebraMap F (twT E F A l S0) x ∈ B),
      r ⟨_, h⟩ = algebraMap Fb Tb (R.Gr.red x))
    (M : IntermediateField F A) [FiniteDimensional F M] [IsGalois F M]
    (hdeg : ∃ a : ℕ, Module.finrank F M = l ^ a) (hunr : twUnramOff E F A S0 M)
    [Algebra M (twT E F A l S0)]
    (hEM : ∀ x : M, ((algebraMap M (twT E F A l S0) x : twT E F A l S0) : A) = (x : A)) :
    ∃ (Fb' : Type) (_ : Field Fb') (_ : Algebra Fb Fb')
      (_ : Algebra (IsLocalRing.ResidueField O) Fb')
      (_ : IsScalarTower (IsLocalRing.ResidueField O) Fb Fb')
      (R' : GoodReductionWithPlaces E O M Fb' (PlacesOverSet S0))
      (hA' : R'.Gr.A = B.comap (algebraMap M (twT E F A l S0))) (ψ : Fb' →+* Tb),
      (∀ (a : M) (h : a ∈ R'.Gr.A),
        ψ (R'.Gr.res ⟨a, h⟩) = r ⟨algebraMap M _ a, (mem_layer_ring_iff_algebraMap_mem B R'.Gr hA' a).1 h⟩) ∧
      (∀ c : Fb, ψ (algebraMap Fb Fb' c) = algebraMap Fb Tb c) ∧
      (∀ (P' : HPlace E M) (W' : HPlace (IsLocalRing.ResidueField O) Fb') (P : HPlace E F)
          (W : HPlace (IsLocalRing.ResidueField O) Fb), P.1 = P'.1.comap (algebraMap F M) →
          W.1 = W'.1.comap (algebraMap Fb Fb') → R'.Gr.RedAt P' W' → R.Gr.RedAt P W) := by
  have hEc : IsAlgClosed E := hE.1
  have hlE : (l : E) ≠ 0 := TowerValuationRingUnique.natCast_ne_zero_of_residueField₂ l hl0
  have hcu : IsUnramifiedOffPlaces S0 M :=
    (trivial_inertia_iff_unramified E F A l hEc R.Gr.fun_F hl hlE S0 M inferInstance inferInstance hdeg).1 hunr
  obtain ⟨Fb', i1, i2, i3, i4, R', hA1, hres, -, huniq, hred, -⟩ :=
    unramifiedTowerHasGoodReduction_holds E O F Fb S0 l hE hl hl0 R M hdeg hcu
  haveI : IsScalarTower F M (twT E F A l S0) :=
    IsScalarTower.of_algebraMap_eq fun c => Subtype.ext (by rw [hEM]; rfl)
  have hA' : R'.Gr.A = B.comap (algebraMap M (twT E F A l S0)) := by
    refine (huniq _ ?_).symm
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
    exact hBc
  obtain ⟨ψ, hψ⟩ := residue_hom_res_eq_algebraMap B r hrk R'.Gr hA'
  refine ⟨Fb', i1, i2, i3, i4, R', hA', ψ, hψ, fun c => ?_, hres⟩
  obtain ⟨⟨a, h⟩, rfl⟩ := R.Gr.res_surj c
  have h' : algebraMap F M a ∈ R'.Gr.A := by
    have : a ∈ R'.Gr.A.comap (algebraMap F M) := by rw [hA1]; exact h
    exact this
  have e2 : R'.Gr.res ⟨_, h'⟩ = algebraMap Fb Fb' (R.Gr.res ⟨a, h⟩) := by
    rw [← goodRed_red_eq_res, hred _ h, goodRed_red_eq_res _ _ h]
  have hB : algebraMap F (twT E F A l S0) a ∈ B := by
    have : a ∈ B.comap (algebraMap F (twT E F A l S0)) := by rw [hBc]; exact h
    exact this
  rw [← e2, hψ, ← goodRed_red_eq_res _ _ h, ← hrF a hB]
  exact congrArg r (Subtype.ext (IsScalarTower.algebraMap_apply F M _ a).symm)

end LayerPlaceReduction
end G
end PadicSections
