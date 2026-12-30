import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctorDefs
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.EndOfStep.DiscFaceFiniteness
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockEnds.TruncatedTwistedData
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
open CategoryTheory _root_.ArtinAllFields.Cx Sh IsLocalRing
open ArtinSoluble (Iwasawa IsFiniteZpModule)
variable {p n M N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W A : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] [CommRing A]
  {C : Ctx F W} {𝔯 : Rings p W} {𝔒 : Type} [CommRing 𝔒]

theorem exists_trunc {y : Datum (n + 1) (StageRingProduct 𝔯.R) C.S} (ok : y.Ok) (nb : y.Numbered) : ∃ y' : Datum n (StageRingProduct 𝔯.R) C.S, y'.Ok ∧ y'.Numbered ∧ y'.δ = Fin.init y.δ :=
  ArtinAllFieldsProofs.TruncatedTwistedDatum.exists_trunc ok nb

theorem Rings.IwasawaLimitData.datum_condition_and_last_delta (w : 𝔯.IwasawaLimitData (ClassGroupModTorsion C.S)) {y : Datum (n + 1) (StageRingProduct 𝔯.R) C.S} (ok : y.Ok) : (w.datum y).Ok ∧
    ∀ a, IsOfFinOrder a ∨ a ∈ C.S.U → ((w.datum y).δ (.last n) a).val = w.hom.sq (y.δ (.last n) a) := by
  refine ⟨⟨ok.deep, w.st, fun i => ⟨fun k a => ?_, fun v k => ?_⟩⟩, fun a ha => ?_⟩
  · have := (w.st i.1).isLocal
    have old (k : Fin (n + 1)) : IsNilpotent (w.hom.sq (y.δ k a) i - 1) := by
      have h := (ArtinAllFieldsProofs.TruncatedTwistedDatum.nil_of_not_isUnit (𝔯.st i.1) ((ok.small i).δ k a)).map (w.hom.φ i)
      rw [map_sub, map_one] at h
      exact h
    have new (g : ClassGroupModTorsion C.S) : IsNilpotent (𝔯.of (ClassGroupModTorsion C.S) g i - 1) := ArtinAllFieldsProofs.TruncatedTwistedDatum.of_sub_one_nilpotent i.1 (w.st i.1) g
    refine IsNilpotent.not_isUnit ?_
    induction k using Fin.lastCases with
    | cast k => simpa [Rings.IwasawaLimitData.datum, Datum.at_, Datum.map, Fin.init] using old k.castSucc
    | last =>
      let q : (StageRingProduct (𝔯.Grp (ClassGroupModTorsion C.S)))ˣ := (𝔯.of (ClassGroupModTorsion C.S)).toHomUnits (ClassGroupModTorsion.mk C.S (C.S.art a))
      let b : (StageRingProduct (𝔯.Grp (ClassGroupModTorsion C.S)))ˣ := Units.map w.hom.sq.toMonoidHom (y.δ (Fin.last n) a)
      have e : (((w.datum y).at_ i).δ (Fin.last n) a : 𝔯.Grp (ClassGroupModTorsion C.S) i.1) = (b / q).val i := by
        simp [Rings.IwasawaLimitData.datum, Datum.at_, Datum.map, b, q]
        rw [← map_div]
        rfl
      have e1 : (b / q).val i - 1 = (b.val i - q.val i) * (q⁻¹).val i := by
        have h1 : q.val i * (q⁻¹).val i = 1 := congrFun q.mul_inv i
        rw [div_eq_mul_inv, Units.val_mul, Pi.mul_apply, sub_mul, h1]
      have h := (Commute.all _ _).isNilpotent_sub (old (Fin.last n)) (new (ClassGroupModTorsion.mk C.S (C.S.art a)))
      rw [sub_sub_sub_cancel_right] at h
      rw [e, e1]
      exact (Commute.all _ _).isNilpotent_mul_right h
  · have := (w.st i.1).isLocal
    exact not_isUnit_zero
  · simp [Rings.IwasawaLimitData.datum, Datum.map, ArtinAllFieldsProofs.TruncatedTwistedDatum.mk_artin_eq_one a ha]

theorem Step.exists_end (P : Step C 𝔯 n M) (𝔡 : Disc C 𝔯 𝔒) (disc : IsUnit (P.at_ 𝔡.f).disc) (b : Bool) : ∃ (Y : CyclicPatchedModules.Cx (DiscRing₂ 𝔒)) (i : Y ⟶ 𝔡.cx P.B P.y P.π .univ),
    let res {𝔈 𝔈' : Set Bool} (h : 𝔈 ⊆ 𝔈') : 𝔡.cx P.B P.y P.π 𝔈' ⟶ 𝔡.cx P.B P.y P.π 𝔈 := (patchRes _ _ _ _ fun _ => allow_le _ _ h).app _
    (∃ r, Betti (p : DiscRing₂ 𝔒) Y r) ∧ CyclicPatchedModules.IsSplit i (res (Set.subset_univ {!b})) ∧ CyclicPatchedModules.IsSplit (i ≫ res (Set.subset_univ {b})) (res (Set.empty_subset _)) := by
  obtain ⟨c, hc, bt⟩ := ArtinAllFieldsProofs.DiscComplexOpenFace.betti_kernel_discRestriction P 𝔡 disc b
  obtain ⟨h₁, h₂, h₃⟩ := ArtinAllFieldsProofs.DiscComplexOpenFace.ends_of (ArtinAllFieldsProofs.DiscComplexOpenFace.discComplexRestriction 𝔡 P.B P.y P.π (Set.subset_univ {!b}))
    (ArtinAllFieldsProofs.DiscComplexOpenFace.discComplexRestriction 𝔡 P.B P.y P.π (Set.subset_univ {b})) (ArtinAllFieldsProofs.DiscComplexOpenFace.discComplexRestriction 𝔡 P.B P.y P.π (Set.empty_subset {b}))
    (ArtinAllFieldsProofs.DiscComplexOpenFace.discComplexRestriction 𝔡 P.B P.y P.π (Set.empty_subset {!b})) (by rw [ArtinAllFieldsProofs.DiscComplexOpenFace.discRestriction_comp, ArtinAllFieldsProofs.DiscComplexOpenFace.discRestriction_comp])
    (ArtinAllFieldsProofs.DiscComplexOpenFace.isSplitEpi_discRestriction P 𝔡 _) (ArtinAllFieldsProofs.DiscComplexOpenFace.isSplitEpi_discRestriction P 𝔡 _) (fun k => (ArtinAllFieldsProofs.DiscComplexOpenFace.discRestriction_kernel_bijective P 𝔡 b k).1)
    (fun k => (ArtinAllFieldsProofs.DiscComplexOpenFace.discRestriction_kernel_bijective P 𝔡 b k).2) hc bt
  refine ⟨_, Limits.kernel.ι (ArtinAllFieldsProofs.DiscComplexOpenFace.discComplexRestriction 𝔡 P.B P.y P.π (Set.subset_univ {!b})), ?_⟩
  intro res
  exact ⟨h₁, h₂, h₃⟩

end ArtinAllFields.EF.BlockStep₂
