import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointPushingCusps.CuspReduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.Statement

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem ringEquiv_fixes_algebraMap_of_fixes_generators {K F M : Type} [Field K] [Field F] [Field M] [Algebra K F]
    [Algebra F M] (s : Set F) (hs : IntermediateField.adjoin K s = ⊤) (τ : M ≃+* M)
    (hK : ∀ b : K, τ (algebraMap F M (algebraMap K F b)) = algebraMap F M (algebraMap K F b))
    (hS : ∀ f ∈ s, τ (algebraMap F M f) = algebraMap F M f) (f : F) :
    τ (algebraMap F M f) = algebraMap F M f := by
  let T : IntermediateField K F :=
    Subfield.toIntermediateField ((τ.toRingHom.comp (algebraMap F M)).eqLocusField (algebraMap F M))
      (fun b => hK b)
  have hle : IntermediateField.adjoin K s ≤ T := IntermediateField.adjoin_le_iff.2 (fun x hx => hS x hx)
  rw [hs] at hle
  exact hle (IntermediateField.mem_top (x := f))

theorem exists_place_mem_iff_ringEquiv_mem {K F M : Type} [Field K] [Field F] [Field M] [Algebra K F]
    [Algebra F M] (e : M ≃+* M) (he : ∀ f : F, e (algebraMap F M f) = algebraMap F M f)
    (W : {W : ValuationSubring M // W ≠ ⊤ ∧ ∀ c : K, algebraMap F M (algebraMap K F c) ∈ W}) :
    ∃ W₂ : {W : ValuationSubring M // W ≠ ⊤ ∧ ∀ c : K, algebraMap F M (algebraMap K F c) ∈ W},
      ∀ m, m ∈ W₂.1 ↔ e m ∈ W.1 := by
  refine ⟨⟨W.1.comap e.toRingHom, fun htop => W.2.1 ?_, fun c => ?_⟩, fun m => Iff.rfl⟩
  · ext m
    simp only [ValuationSubring.mem_top, iff_true]
    have hm : e.symm m ∈ W.1.comap e.toRingHom := by rw [htop]; exact ValuationSubring.mem_top _
    have : e (e.symm m) = m := e.apply_symm_apply m
    rw [ValuationSubring.mem_comap] at hm
    simpa [this] using hm
  · show e (algebraMap F M (algebraMap K F c)) ∈ W.1
    rw [he]
    exact W.2.2 c

theorem inertiaOntoLowerTower_of_extension_of_placesOverPoints (hExt : TowerAutomorphismExtension) (hPt : TowerPlacesOverPoints) : InertiaOntoLowerTower := by
  intro k L A F AA _ _ _ _ _ _ _ _ _ _ _ _ l hB hAA hAl hl hl0 S hT io hio W hW W₀ hW₀ h hh
  have hSf : S.Finite := hT.2.2.2.2.2.2.2.1
  have hSS : ∀ V ∈ S, ∀ V' : HPlace k L, (∀ a a' : L, (RingEquiv.refl A) (algebraMap L A a) =
      algebraMap L A a' → (a ∈ V.1 ↔ a' ∈ V'.1)) → V' ∈ S := by
    intro V hV V' hVV
    have hVe : V' = V := Subtype.ext (ValuationSubring.ext (A := V'.1) (B := V.1) (fun a => (hVV a a rfl).symm))
    rw [hVe]
    exact hV
  obtain ⟨⟨τ, hτio, hτA⟩, -⟩ := hExt k L A F AA l hB hAA hAl hl hl0 S hSf io hio (RingEquiv.refl A)
    h.toRingEquiv (fun a => ⟨a, rfl, h.commutes a⟩) (fun a => ⟨a, rfl, h.symm.commutes a⟩)
    (fun c => ⟨c, rfl⟩) (fun c => ⟨c, rfl⟩) hSS
  have hF : ∀ f : F, τ (algebraMap F _ f) = algebraMap F _ f := by
    refine ringEquiv_fixes_algebraMap_of_fixes_generators (K := A) (Set.range (algebraMap L F)) hB.2.2.2.2.2.2 τ
      (fun b => hτA b) ?_
    rintro _ ⟨a, rfl⟩
    rw [← hio a, hτio]
    exact congrArg io (h.commutes a)
  let σ₀ : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S) := AlgEquiv.ofRingEquiv (f := τ) hF
  have hσ₀ : ∀ m, σ₀ m = τ m := fun _ => rfl
  obtain ⟨W₂, hW₂⟩ : ∃ W₂ : towerPlace A F AA l (ConstantAndGenericPlaces k L A F S), ∀ m, m ∈ W₂.1 ↔ σ₀.symm m ∈ W.1 :=
    exists_place_mem_iff_ringEquiv_mem (K := A) σ₀.symm.toRingEquiv (fun f => σ₀.symm.commutes f) W
  have hinv : ∀ y, σ₀.symm (io y) = io (h.symm y) := by
    intro y
    rw [AlgEquiv.symm_apply_eq, hσ₀, hτio]
    exact congrArg io (h.apply_symm_apply y).symm
  have h1 : W.1.comap io = W₀.1 := by
    ext y
    exact hW₀ y
  have h2 : W₂.1.comap io = W₀.1 := by
    ext y
    rw [ValuationSubring.mem_comap, hW₂, hinv, hW₀]
    have := hh (h.symm y)
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  obtain ⟨j, hjio, hjW⟩ := ((hPt k L A F AA l hB hAA hAl hl hl0 S hSf io hio).2 W₀).2 W W₂ h1 h2
  refine ⟨σ₀.trans j.symm, ?_, ?_⟩
  · intro a
    change j.symm (σ₀ a) ∈ W.1 ↔ a ∈ W.1
    rw [← hjW, AlgEquiv.apply_symm_apply, hW₂, AlgEquiv.symm_apply_apply]
  · intro y
    change j.symm (σ₀ (io y)) = io (h y)
    rw [hσ₀, hτio, AlgEquiv.symm_apply_eq]
    exact (hjio _).symm

theorem cusp_reduction_of_ext_of_place_conj (hUnr : TowerUnramifiedOutside) (hSep : InertiaGroupsSeparated) (hExt : TowerAutomorphismExtension)
    (hPt : TowerPlacesOverPoints) : CuspReductionOfTowerHyp :=
  cusp_reduction_of_inertia_onto hUnr hSep (inertiaOntoLowerTower_of_extension_of_placesOverPoints hExt hPt)

end G
end PadicSections
