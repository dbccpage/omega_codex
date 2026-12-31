import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.LocalNoninvariance.RootOfUnityNorm
set_option autoImplicit false
open DworkFamily.St
noncomputable section
namespace ArtinGaloisProofs.LocalNonInvariantCharacter
open WeilDeligneTheory

theorem main : ArtinGalois.AutomorphyLiftingGlobalData.LocNonInv := by
  unfold ArtinGalois.AutomorphyLiftingGlobalData.LocNonInv
  intro p _ k y χ hk hχ _ f hf hram hw
  obtain ⟨w, hw1, hw2⟩ := hw
  by_contra H
  push Not at H
  have fd : FiniteDimensional ℚ k :=
    haveI := y.fd
    Module.Finite.of_injective (IntermediateField.inclusion hk).toLinearMap
      (IntermediateField.inclusion hk).injective
  let x : Pt := WeilDeligneTheory.ptP k fd y.P y.max
  have hle : x.IsLocalExtension y := ⟨hk, rfl⟩
  have R : WeilDeligneTheory.T.Rec := WeilDeligneTheory.rec' ClassFieldsTheory.classFieldTheory_of_reciprocity WeilDeligneTheory.weil
  let f' : x.D →* Multiplicative (ZMod p) := f
  have hf' : ∀ g : x.D, f' g = 1 ↔ (g : AbsGaloisRat) ∈ y.D := fun g =>
    ⟨fun h => ⟨g.2.1, (hf g).1 h⟩, fun h => (hf g).2 h.2⟩
  have hab : x.Ab y := ⟨hle, fun a ha b hb => by
    have := (hf' ⟨a * b * a⁻¹ * b⁻¹, by
      exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)⟩).1
    apply this
    have e : (⟨a * b * a⁻¹ * b⁻¹, mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)⟩ : x.D) =
        (⟨a, ha⟩ : x.D) * ⟨b, hb⟩ * (⟨a, ha⟩ : x.D)⁻¹ * (⟨b, hb⟩ : x.D)⁻¹ := rfl
    rw [e, map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (f' ⟨a, ha⟩)]
    group⟩
  obtain ⟨g₀, -, hg₀⟩ := hram
  have wx : (w : AbsGaloisRat) ∈ x.W := (((WeilDeligneTheory.weil.sub x y hle).1 ▸ w.2 : (w : AbsGaloisRat) ∈ x.W ⊓ Gal y.k)).1
  let w₀ : x.W := ⟨w, wx⟩
  have hn := R.norm x y hle w₀ w rfl
  rw [localNorm_rootOfUnity_eq_one R x y hle hab f' hf' g₀ hg₀ _ hw1] at hn
  have h1 : weilReciprocityMap x w₀ = 1 := Units.ext hn
  have wD : (w : AbsGaloisRat) ∈ x.D := (WeilDeligneTheory.weil.le x).2 wx
  have hs := R.spec x w₀ ⟨w, wD⟩ rfl
  rw [h1, map_one, eq_comm, inv_eq_one] at hs
  have hcl : (⟨w, wD⟩ : x.D) ∈ (commutator x.D).topologicalClosure :=
    (QuotientGroup.eq_one_iff _).1 hs
  have key := closure_one (L := Ql p) f' (fun g => (χ g).val 0 0) ?_ ?_ ?_ ?_ ?_ _ hcl
  · apply hw2
    ext i j
    fin_cases i; fin_cases j
    simpa using key
  · intro a b ha hb
    rw [hf'] at ha hb
    show (χ (a * b : AbsGaloisRat)).val 0 0 = _
    rw [hχ.1 _ ha.2 _ hb.2]
    simp [Matrix.mul_apply]
  · intro a _
    have := (χ a).isUnit
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one] at this
    exact this.ne_zero
  · intro g a ha
    rw [hf'] at ha
    show (χ ((g : AbsGaloisRat) * a * (g : AbsGaloisRat)⁻¹)).val 0 0 = (χ a).val 0 0
    rw [H g g.2 a ha]
  · have : {g : x.D | f' g = 1} = Subtype.val ⁻¹' (Gal y.k : Set AbsGaloisRat) := by
      ext g; exact ((hf' g).trans ⟨fun h => h.2, fun h => ⟨g.2.1, h⟩⟩)
    rw [this]
    haveI := y.fd
    exact (IntermediateField.fixingSubgroup_isClosed y.k).preimage continuous_subtype_val
  · have hc := hχ.2
    have e : ContinuousOn (fun g : x.D => (χ g).val) {g : x.D | f' g = 1} :=
      hc.comp continuous_subtype_val.continuousOn (fun g hg => ((hf' g).1 hg).2)
    exact ((continuous_apply 0).comp (continuous_apply 0)).comp_continuousOn e

end ArtinGaloisProofs.LocalNonInvariantCharacter

theorem ArtinGalois.AutomorphyLiftingGlobalData.locNonInv_holds : ArtinGalois.AutomorphyLiftingGlobalData.LocNonInv := ArtinGaloisProofs.LocalNonInvariantCharacter.main
