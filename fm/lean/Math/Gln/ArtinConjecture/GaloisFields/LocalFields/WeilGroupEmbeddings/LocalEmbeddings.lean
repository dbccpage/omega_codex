import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilGroupEmbeddings.PlaceStatement
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AxisArtinMap.EmbeddingRange
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.EmbeddingPlaces
open DworkFamily.St (Fld Qb AbsGaloisRat Gal)
open LocalCorrespondence (lf)
open ArtinGalois.Fam.EmbeddingPlaces (EmbPlace WDense)
open scoped Classical

lemma ext_f_eq {K L : Fld} [NumberField K] [NumberField L] [Algebra K L] {v : RamanujanSelberg.Pl K} {w : RamanujanSelberg.Pl L}
    (e e' : LocalCorrespondence.Ext (lf v) (lf w)) (he : e.Over) (he' : e'.Over) : e.f = e'.f := by
  have hd := HeightOneSpectrum.denseRange_algebraMap (R := 𝓞 K) K v
  exact RingHom.ext fun x => congrFun (hd.equalizer e.cont e'.cont (funext fun k => (he k).trans (he' k).symm)) x

lemma part1 (K L : Fld) [NumberField K] [NumberField L] (h : K ≤ L) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    ∀ (v : RamanujanSelberg.Pl K) (i : Qb →+* (lf v).Kb), RegularReciprocity.St.Over v i →
      ∀ (w : RamanujanSelberg.Pl L), ∀ e : LocalCorrespondence.Ext (lf v) (lf w), e.Over →
        ∃ s ∈ Gal K, RegularReciprocity.St.Over w (e.b.toRingHom.comp (i.comp (s : Qb →+* Qb))) := by
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  intro v i hi w e he
  let ιw : L →+* (lf w).Kb := (algebraMap (lf w).K (lf w).Kb).comp (algebraMap L (lf w).K)
  letI : Algebra L (lf w).Kb := ιw.toAlgebra
  haveI : Algebra.IsAlgebraic L Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) L
  haveI : Module.IsTorsionFree L (lf w).Kb := DivisionSemiring.to_moduleIsTorsionFree
  haveI : Module.IsTorsionFree L Qb := DivisionSemiring.to_moduleIsTorsionFree
  let iw : Qb →ₐ[L] (lf w).Kb := IsAlgClosed.lift
  have hw : ∀ a : L, iw (a : Qb) = ιw a := fun a => iw.commutes a
  let i1 : Qb →+* (lf v).Kb := e.b.symm.toRingHom.comp iw.toRingHom
  have hi1 : RegularReciprocity.St.Over v i1 := by
    intro a
    have h1 : iw ((a : K) : Qb) = ιw (algebraMap K L a) := hw (algebraMap K L a)
    show e.b.symm (iw ((a : K) : Qb)) = _
    rw [h1, e.b.symm_apply_eq]
    show _ = e.b (algebraMap (lf v).K (lf v).Kb (algebraMap K (lf v).K a))
    rw [e.comm, he a]
    rfl
  obtain ⟨τ, hτ, hτi⟩ := ArtinGalois.Fam.LocalArtinImage.embSame_holds K v i i1 hi hi1
  refine ⟨τ, hτ, fun a => ?_⟩
  show e.b (i (τ (a : Qb))) = _
  rw [← hτi, show i1 (a : Qb) = e.b.symm (iw (a : Qb)) from rfl, e.b.apply_symm_apply, hw a]
  rfl

lemma part2 (hP : EmbPlace) (hD : WDense) (K L : Fld) [NumberField K] [NumberField L] (h : K ≤ L) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    ∀ (v : RamanujanSelberg.Pl K) (i : Qb →+* (lf v).Kb), RegularReciprocity.St.Over v i →
      ∀ s ∈ Gal K, ∃ w : RamanujanSelberg.Pl L, w.under (𝓞 K) = v ∧ ∀ e : LocalCorrespondence.Ext (lf v) (lf w), e.Over →
        ∃ (u : (lf v).W) (g : AbsGaloisRat), RegularReciprocity.St.IsWeilGroupImage i u g ∧
          RegularReciprocity.St.Over w (e.b.toRingHom.comp (i.comp ((g⁻¹ * s : AbsGaloisRat) : Qb →+* Qb))) := by
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  intro v i hi s hs
  have hsK : ∀ a : K, s (a : Qb) = a := fun a => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hs a a.2
  let j : Qb →+* (lf v).Kb := i.comp (s : Qb →+* Qb)
  have hj : RegularReciprocity.St.Over v j := fun a => by
    show i (s (a : Qb)) = _
    rw [hsK a]
    exact hi a
  obtain ⟨w, hw, e₀, he₀, hO⟩ := hP K L h v j hj
  refine ⟨w, hw, fun e he => ?_⟩
  have hf : e₀.f = e.f := ext_f_eq e₀ e he₀ he
  let α : (lf v).Kb ≃ₐ[(lf v).K] (lf v).Kb := AlgEquiv.ofRingEquiv (f := e₀.b.trans e.b.symm) fun c => by
    show e.b.symm (e₀.b (algebraMap (lf v).K (lf v).Kb c)) = _
    rw [e₀.comm, hf, ← e.comm, e.b.symm_apply_apply]
  let b := Module.finBasis ℚ L
  obtain ⟨u₀, hu₀⟩ := hD (lf v) α (Finset.univ.image fun k => i (s ((b k : L) : Qb)))
  let u : (lf v).W := u₀⁻¹
  have hui : ∀ z, u₀.1.1 (u.1.1 z) = z := fun z => by
    show u₀.1.1 ((u₀.1.1)⁻¹ z) = z
    exact AlgEquiv.apply_symm_apply _ z
  let i' : Qb →+* (lf v).Kb := (u.1.1 : (lf v).Kb →+* (lf v).Kb).comp i
  have hi' : RegularReciprocity.St.Over v i' := fun a => by
    show u.1.1 (i (a : Qb)) = _
    rw [hi a, AlgEquiv.commutes]
  obtain ⟨g, -, hg⟩ := ArtinGalois.Fam.LocalArtinImage.embSame_holds K v i i' hi hi'
  refine ⟨u, g, fun z => (hg z).symm, fun a => ?_⟩
  let φ₁ : L →+* (lf v).Kb := (u₀.1.1 : (lf v).Kb →+* (lf v).Kb).comp (j.comp (algebraMap L Qb))
  let φ₂ : L →+* (lf v).Kb := (α : (lf v).Kb →+* (lf v).Kb).comp (j.comp (algebraMap L Qb))
  have h12 : φ₁ = φ₂ := by
    have hl := b.ext (f₁ := φ₁.toRatAlgHom.toLinearMap) (f₂ := φ₂.toRatAlgHom.toLinearMap) fun k => by
      show u₀.1.1 (i (s ((b k : L) : Qb))) = α (i (s ((b k : L) : Qb)))
      exact hu₀ _ (Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩)
    ext x
    exact LinearMap.congr_fun hl x
  have hy : i ((g⁻¹ * s) (a : Qb)) = α (i (s (a : Qb))) := by
    have e1 : i (g ((g⁻¹ * s) (a : Qb))) = u.1.1 (i ((g⁻¹ * s) (a : Qb))) := (hg _).symm
    have e2 : g ((g⁻¹ * s) (a : Qb)) = s (a : Qb) := by
      rw [AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
    rw [e2] at e1
    have e3 := congrArg (fun z => u₀.1.1 z) e1
    simp only [hui] at e3
    rw [← e3]
    exact RingHom.congr_fun h12 a
  show e.b (i ((g⁻¹ * s) (a : Qb))) = _
  rw [hy]
  show e.b (e.b.symm (e₀.b (i (s (a : Qb))))) = _
  rw [e.b.apply_symm_apply]
  exact hO a

theorem lEmb_of (hP : EmbPlace) (hD : WDense) : ArtinGalois.Fam.LocalInductionOfCharacter.LocalEmbeddingAtPlaceAbove := by
  intro K L _ _ h _ v i hi
  exact ⟨fun w _ => part1 K L h v i hi w, part2 hP hD K L h v i hi⟩

end ArtinGaloisProofs.EmbeddingPlaces
