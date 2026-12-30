import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.QuotientPigeonhole.MovingTranscendentals
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.QuotientPigeonhole.GaloisFixedShift
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisHomomorphism.Lemmas

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties IntermediateField

theorem genericRatiosFree_of (hXs : PlaceDivisorTenthStatement) : GenericRatiosFree := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT ν n N A ψ hpν hB hsep X hXg j₀ hj0
  set F := k0 K k Ω with hFdef
  let r : Fin N → Ω := fun j => ψ j X / ψ j₀ X
  let S : Finset Ω := Finset.univ.image r
  let Fs : IntermediateField F Ω := IntermediateField.adjoin F (S : Set Ω)
  have hrS : ∀ j, r j ∈ S := fun j => Finset.mem_image_of_mem r (Finset.mem_univ j)
  have h1 : ∀ a ∈ T.fl (ν • X), IsAlgebraic Fs a := by
    intro a ha
    by_contra hna
    obtain ⟨σ, hσk, hσS, hσa⟩ := exists_algEquiv_fixing_moving_transcendental hXs hp hU S a hna
    obtain ⟨c, hc⟩ := basePointFree_family_galois_proportional hp hU hT hB σ hσk X
    have hprop : ∀ j, ψ j (σ • X) = (c * σ (ψ j₀ X) / ψ j₀ X) * ψ j X := by
      intro j
      have e1 : ψ j X = r j * ψ j₀ X := by show _ = ψ j X / ψ j₀ X * ψ j₀ X; field_simp
      rw [hc j, e1, map_mul, hσS _ (hrS j)]
      field_simp
    have h2 := hsep X (σ • X) ⟨_, hprop⟩
    have h3 : σ • (ν • X) - ν • X ∈ T.Λ := by
      have e : σ • (ν • X) - ν • X = ν • (σ • X - X) := by rw [smul_sub, smul_comm]
      rw [e]; exact h2
    exact hσa (hT.o5f (ν • X) σ h3 a ha)
  have h2 : ∀ a ∈ T.fl X, IsAlgebraic Fs a := by
    intro a ha
    have hs := hT.o12 ν hpν X a ha
    exact isAlgebraic_trans_of_forall_mem Fs (T.fl (ν • X)) h1 a hs.isIntegral.isAlgebraic
  let Ac : IntermediateField Fs Ω := algebraicClosure Fs Ω
  let E : IntermediateField F Ω := IntermediateField.adjoin F (T.fl X : Set Ω)
  have hEAc : ∀ x ∈ E, x ∈ Ac := by
    intro x hx
    have hle : E ≤ Ac.restrictScalars F := by
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      exact (IntermediateField.mem_restrictScalars F).2 (mem_algebraicClosure_iff.2 (h2 y hy))
    exact (IntermediateField.mem_restrictScalars F).1 (hle hx)
  let ι : E →ₐ[F] Ac :=
    { toFun := fun x => ⟨x.1, hEAc x.1 x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  have hι : Function.Injective ι := fun x y hxy => Subtype.ext (by have := congrArg Subtype.val hxy; exact this)
  have hE : Algebra.trdeg F E = h := hXg
  have le_preimage_slice_box : Algebra.trdeg F E ≤ Algebra.trdeg F Ac := trdeg_le_of_injective ι hι
  haveI : FaithfulSMul Fs Ac := (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap Fs Ac).injective
  haveI : FaithfulSMul F Fs := (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap F Fs).injective
  have hAcFs : Algebra.trdeg F Fs = Algebra.trdeg F Ac :=
    PadicSections.G.TranscendenceDegreeCharP.trdeg_eq_of_alg F Fs Ac
  let s : Set Fs := (Subtype.val : Fs → Ω) ⁻¹' (S : Set Ω)
  haveI halg : Algebra.IsAlgebraic (Algebra.adjoin F s) Fs := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    refine ⟨fun x => ?_⟩
    have hS' : Subtype.val '' s = (S : Set Ω) := by
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩; exact hz
      · intro hy; exact ⟨⟨y, IntermediateField.subset_adjoin F _ hy⟩, hy, rfl⟩
    have htop : IntermediateField.adjoin F s = ⊤ := IntermediateField.lift_injective _ (by
      rw [IntermediateField.lift_adjoin, hS', IntermediateField.lift_top])
    have hx : x ∈ IntermediateField.adjoin F s := by rw [htop]; trivial
    exact isAlgebraic_algebraMap (⟨x, hx⟩ : IntermediateField.adjoin F s)
  obtain ⟨t, hts, htb⟩ := exists_isTranscendenceBasis_subset (R := F) (A := Fs) s
  have hcard : Cardinal.mk t = Algebra.trdeg F Fs := htb.cardinalMk_eq_trdeg
  have hht : (h : Cardinal) ≤ Cardinal.mk t := by
    rw [hcard, hAcFs, ← hE]; exact le_preimage_slice_box
  rw [← Cardinal.mk_fin h, Cardinal.le_def] at hht
  obtain ⟨g⟩ := hht
  have hgS : ∀ a : Fin h, ∃ j, r j = ((g a : t) : Fs) := by
    intro a
    have : (((g a : t) : Fs) : Ω) ∈ (S : Set Ω) := hts (g a).2
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 this
    exact ⟨j, hj⟩
  choose i hi using hgS
  refine ⟨i, ?_⟩
  have hind : AlgebraicIndependent F (fun a : Fin h => ((g a : t) : Fs)) :=
    htb.1.comp g g.injective
  have hind2 := hind.map' (f := Fs.val) Subtype.val_injective
  have hfun : (fun a => ψ (i a) X / ψ j₀ X) = (Fs.val ∘ fun a : Fin h => ((g a : t) : Fs)) := by
    funext a; exact hi a
  rw [hfun]; exact hind2

end PadicSections.G.ZarhinThetaJacobians
