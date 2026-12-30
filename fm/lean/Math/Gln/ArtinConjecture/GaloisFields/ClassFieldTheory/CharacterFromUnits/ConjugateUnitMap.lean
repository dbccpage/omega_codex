import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.CharacterFromUnits.LocalUnitMap
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField
open scoped Pointwise
noncomputable section
namespace ArtinGaloisProofs.LocalUnitMap

def sigK (k : Fld) (σ : G) (hs : ∀ x ∈ k, σ x ∈ k) : k →ₐ[ℚ] k where
  toFun a := ⟨σ a, hs _ a.2⟩
  map_one' := Subtype.ext (map_one σ)
  map_mul' _ _ := Subtype.ext (map_mul σ _ _)
  map_zero' := Subtype.ext (map_zero σ)
  map_add' _ _ := Subtype.ext (map_add σ _ _)
  commutes' r := Subtype.ext (σ.commutes r)

def restrictRingEquiv (k : Fld) [NumberField k] (σ : G) (hs : ∀ x ∈ k, σ x ∈ k) : k ≃+* k :=
  RingEquiv.ofBijective (sigK k σ hs) (Algebra.IsAlgebraic.algHom_bijective _)

theorem restrictRingEquiv_apply (k : Fld) [NumberField k] (σ : G) (hs : ∀ x ∈ k, σ x ∈ k) (a : k) :
    ((restrictRingEquiv k σ hs a : k) : Qb) = σ a := rfl

theorem under_smul {F : Fld} {σ : G} (hσ : σ ∈ Gal F) (P : Ideal Zb) :
    (σ • P).under (𝓞 F) = P.under (𝓞 F) := by
  ext x
  show algebraMap (𝓞 F) Zb x ∈ σ • P ↔ algebraMap (𝓞 F) Zb x ∈ P
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have : σ⁻¹ • (algebraMap (𝓞 F) Zb x) = algebraMap (𝓞 F) Zb x := by
    apply RingOfIntegers.ext
    exact mem_Gal.1 (inv_mem hσ) _ (x : F).2
  rw [this]

theorem sig_rel {F k : Fld} [NumberField F] [NumberField k] (hFk : F ≤ k) (v : HeightOneSpectrum (𝓞 F))
    (w w' : HeightOneSpectrum (𝓞 k)) (P : Ideal Zb) (σ : G) (hP : P.IsMaximal) (hv : P.under (𝓞 F) = v.asIdeal)
    (hw : P.under (𝓞 k) = w.asIdeal) (hσ : σ ∈ Gal F) (hs : ∀ x ∈ k, σ x ∈ k)
    (hw' : (σ • P).under (𝓞 k) = w'.asIdeal)
    (ν : (w.adicCompletionIntegers k)ˣ →* (v.adicCompletionIntegers F)ˣ)
    (ν' : (w'.adicCompletionIntegers k)ˣ →* (v.adicCompletionIntegers F)ˣ)
    (hν : ArtinGalois.Fam.GaloisReciprocityTransfer.CarriesReciprocity F k v w ν) (hν' : ArtinGalois.Fam.GaloisReciprocityTransfer.CarriesReciprocity F k v w' ν')
    (u u' : (𝓞 k)ˣ) (hu : ((u' : k) : Qb) = σ⁻¹ ((u : k) : Qb)) :
    ν' (ArtinGalois.Fam.GaloisReciprocityTransfer.gU w' u) = ν (ArtinGalois.Fam.GaloisReciprocityTransfer.gU w u') := by
  have hP' : (σ • P).IsMaximal := WeilDeligneTheory.max_smul σ hP
  have hv' : (σ • P).under (𝓞 F) = v.asIdeal := (under_smul hσ P).trans hv
  let x := pt F v P hP hv
  let y := pt k w P hP hw
  let x' := pt F v (σ • P) hP' hv'
  let y' := pt k w' (σ • P) hP' hw'
  have l : x.IsLocalExtension y := ⟨hFk, rfl⟩
  obtain ⟨gw, hg⟩ := rec.surj y (ArtinGalois.Fam.GaloisReciprocityTransfer.toK w (ArtinGalois.Fam.GaloisReciprocityTransfer.gU w u'))
  have hF : (gw : G) ∈ WW F P := by
    exact (Subgroup.mem_inf.1 ((weil.sub _ _ l).1.le gw.2)).1
  have e1 := hν.2 P hP hv hw gw hF gw.2 (ArtinGalois.Fam.GaloisReciprocityTransfer.gU w u') (congrArg Units.val hg).symm
  obtain ⟨Ek, tk⟩ := WeilDeligneTheory.A.exists_localTransport (x := y) (x' := y') (s := σ) (σ := restrictRingEquiv k σ hs) (fun a => rfl) rfl
  obtain ⟨g', hg'1, hg'2⟩ := tk.rc ClassFieldsTheory.classFieldTheory_of_reciprocity gw
  obtain ⟨EF, tF⟩ := WeilDeligneTheory.A.exists_localTransport (x := x) (x' := x') (s := σ) (σ := RingEquiv.refl F)
    (fun a => (mem_Gal.1 hσ _ a.2).symm) rfl
  obtain ⟨g'', hg''1, hg''2⟩ := tF.rc ClassFieldsTheory.classFieldTheory_of_reciprocity ⟨gw, hF⟩
  have hid : EF.toRingHom = RingHom.id _ := WeilDeligneTheory.F.Ex.uniq tF.ex ⟨continuous_id, fun _ => rfl⟩
  have hk'' : (g'' : G) ∈ WW k (σ • P) := by
    have e : (g'' : G) = g' := hg''1.trans hg'1.symm
    rw [e]; exact g'.2
  have e2 : (ArtinGalois.Fam.GaloisReciprocityTransfer.toK w' (ArtinGalois.Fam.GaloisReciprocityTransfer.gU w' u) : w'.adicCompletion k) =
      (weilReciprocityMap y' ⟨g'', hk''⟩ : w'.adicCompletion k) := by
    have e3 : (⟨g'', hk''⟩ : y'.W) = g' := Subtype.ext (hg''1.trans hg'1.symm)
    rw [e3, hg'2, hg]
    have e4 := tk.ex.2 (u' : k)
    change _ = Ek (algebraMap k (w.adicCompletion k) (u' : k))
    erw [e4]
    have e5 : restrictRingEquiv k σ hs (u' : k) = (u : k) := Subtype.ext (by
      rw [restrictRingEquiv_apply, hu]; exact σ.apply_symm_apply _)
    erw [e5]
    rfl
  have e6 := hν'.2 (σ • P) hP' hv' hw' g'' g''.2 hk'' (ArtinGalois.Fam.GaloisReciprocityTransfer.gU w' u) e2
  refine Units.ext (Subtype.ext ?_)
  have e7 : ((ArtinGalois.Fam.GaloisReciprocityTransfer.toK v (ν' (ArtinGalois.Fam.GaloisReciprocityTransfer.gU w' u))) : v.adicCompletion F) =
      (ArtinGalois.Fam.GaloisReciprocityTransfer.toK v (ν (ArtinGalois.Fam.GaloisReciprocityTransfer.gU w u')) : v.adicCompletion F) := by
    rw [e6, e1]
    have : (⟨(g'' : G), g''.2⟩ : x'.W) = g'' := rfl
    erw [hg''2]
    change EF.toRingHom _ = _
    rw [hid]
    rfl
  exact e7

end ArtinGaloisProofs.LocalUnitMap
