import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Patching
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.ProjectiveTruncation
set_option autoImplicit false

namespace ArtinAllFieldsProofs.InducedTowerSupport
open CategoryTheory

theorem perf_model {A : Type} [CommRing A] {Y : ArtinAllFields.OperatorCalculus.Cx A} {u : A} (hY : ArtinAllFields.EF.Sh.Perf u Y)
    (top : ∃ b : ℤ, ∀ i > b, Subsingleton (Y.X i))
    (bot : ∃ (b k : ℕ), ∀ i < -(b : ℤ), ArtinAllFields.OperatorCalculus.RankAt (RingHom.id A) (u ^ k • 𝟙 Y) i 0) :
    ∃ Q : ArtinAllFields.OperatorCalculus.Cx (Localization.Away u), FinFree Q ∧
      ∃ (g : (ArtinAllFields.OperatorCalculus.tens (algebraMap A (Localization.Away u))).cx.obj Y ⟶ Q)
        (h : Q ⟶ (ArtinAllFields.OperatorCalculus.tens (algebraMap A (Localization.Away u))).cx.obj Y),
        ArtinAllFields.OperatorCalculus.Htpy (g ≫ h) (𝟙 _) ∧ ArtinAllFields.OperatorCalculus.Htpy (h ≫ g) (𝟙 _) := by
  obtain ⟨r, hr⟩ := hY
  obtain ⟨b₀, hb₀⟩ := top
  obtain ⟨b, k, hk⟩ := bot
  let φ := algebraMap A (Localization.Away u)
  let C : ArtinAllFields.OperatorCalculus.Coeff φ := ArtinAllFields.OperatorCalculus.tens φ
  let Z := C.cx.obj Y
  have hu : IsUnit (φ u) := IsLocalization.Away.algebraMap_isUnit u
  have bd : ∀ i > b₀, Subsingleton (Z.X i) := fun i hi =>
    haveI := hb₀ i hi
    ModuleCat.subsingleton_of_isZero (C.F.map_isZero (ModuleCat.isZero_of_subsingleton (Y.X i)))
  obtain ⟨P, ff, ⟨c, hc⟩, ⟨e⟩⟩ := (ArtinAllFields.EF.Sh.Betti.coeff hr C).exists_free hu ⟨b₀, bd⟩
  have low : ∀ i < -(b : ℤ), ArtinAllFields.OperatorCalculus.RankAt (RingHom.id _) (𝟙 P) i 0 := by
    intro i hi
    have h1 : ArtinAllFields.OperatorCalculus.RankAt (RingHom.id _) ((φ u) ^ k • 𝟙 Z) i 0 := by
      rw [← map_pow, ← C.cx.map_id, ← C.coeffComplex_map_smul]
      exact C.rankAt ((hk i hi).of_ker (fun a (e : a = 0) => by rw [e, map_zero]) fun _ u => u.map φ)
    have h2 : ArtinAllFields.OperatorCalculus.RankAt (RingHom.id _) (𝟙 Z) i 0 := h1.of_smul (hu.pow k)
    refine (ArtinAllFields.OperatorCalculus.RieszCalculus.near ?_).1 ((h2.postcomp e.inv).precomp e.hom)
    simpa using ArtinAllFields.OperatorCalculus.Htpy.null (RingHom.id _) ⟨e.homotopyHomInvId⟩ i
  obtain ⟨Q, ι, π, hιπ, hπι, lo⟩ := PerfModel.truncate P (-(b : ℤ)) low
  refine ⟨Q, PerfModel.finFree_retract ι π hιπ ff _ c lo hc, e.inv ≫ π, ι ≫ e.hom, ?_, ?_⟩
  · obtain ⟨H⟩ := hπι
    refine ⟨(Homotopy.ofEq ?_).trans (((H.compRight e.hom).compLeft e.inv).trans
      ((Homotopy.ofEq ?_).trans e.homotopyInvHomId))⟩
    · simp
    · simp
  · refine ⟨(Homotopy.ofEq ?_).trans (((e.homotopyHomInvId.compRight π).compLeft ι).trans (Homotopy.ofEq ?_))⟩
    · simp
    · simp [hιπ]

end ArtinAllFieldsProofs.InducedTowerSupport
