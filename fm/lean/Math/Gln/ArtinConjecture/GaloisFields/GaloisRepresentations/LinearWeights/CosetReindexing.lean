import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LinearWeights.OppositeCondition
import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.CompositumProperties

set_option autoImplicit false

open scoped Classical Pointwise NumberField
open DworkFamily.St
open ArtinGalois.Data (LieOverSamePlace Over sqrtF I1 I2 I3 I4 I5 I6 I7 I8 Cosets IsCMSubfield UnrIn)
open ArtinGaloisProofs.InducedHodgeTateWeightStep (gal_iff gal_sup gal_le)

noncomputable section
namespace ArtinGaloisProofs.VertexWeightTable

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4}

lemma coset_iff {d6 : I6 d5} (d7 : I7 d6) {s g : AbsGaloisRat} (hs : s ∈ Gal d7.kk) (hg : g ∈ Gal d7.kk) :
    s⁻¹ * g ∈ Gal d7.frakKCompositumM ↔ d6.c g = d6.c s := by
  have kp := ArtinGaloisProofs.InducedRepresentationBreaks.plusField_le_extensionField d7
  have hs' : s ∈ Gal d2.kp := gal_le kp hs
  have hx : s⁻¹ * g ∈ Gal d7.kk := mul_mem (inv_mem hs) hg
  have hx' : s⁻¹ * g ∈ Gal d2.kp := gal_le kp hx
  have e : d6.c g = d6.c s + (d2.ω s : ZMod p) * d6.c (s⁻¹ * g) := by
    rw [← d6.cocyc _ hs' _ hx', mul_inv_cancel_left]
  show s⁻¹ * g ∈ Gal (d7.kk ⊔ d6.M) ↔ _
  rw [gal_sup, d6.hM]
  constructor
  · rintro ⟨_, _, h0⟩
    rw [e, h0, mul_zero, add_zero]
  · intro h
    refine ⟨hx, hx', ?_⟩
    have h1 : (d2.ω s : ZMod p) * d6.c (s⁻¹ * g) = 0 := by
      rw [e] at h; linear_combination h
    have := congrArg (fun z => (d2.ω s : ZMod p) * z) h1
    simpa [← mul_assoc, omega_sq] using this

lemma pieceC_one {d6 : I6 d5} (d7 : I7 d6) {s : Fin p → AbsGaloisRat} (hs : Cosets d7.kk d7.frakKCompositumM s) :
    ∃ s' : Fin p → AbsGaloisRat, Cosets d7.kk d7.frakKCompositumM s' ∧ ∀ a : Fin p, d6.c (s' a) = ((a : ℕ) : ZMod p) := by
  have hπ : Function.Injective fun a => toFin (d6.c (s a)) := by
    intro a b h
    exact hs.2.1 a b ((coset_iff d7 (hs.1 a) (hs.1 b)).2 (toFin_inj h).symm)
  let e : Fin p ≃ Fin p := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hπ)
  refine ⟨fun a => s (e.symm a), ⟨fun a => hs.1 _, fun a b h => e.symm.injective (hs.2.1 _ _ h), fun g hg => ?_⟩,
    fun a => ?_⟩
  · obtain ⟨a0, ha0⟩ := hs.2.2 g hg
    exact ⟨e a0, by simpa using ha0⟩
  · have h1 : toFin (d6.c (s (e.symm a))) = a := e.apply_symm_apply a
    show d6.c (s (e.symm a)) = _
    calc d6.c (s (e.symm a)) = ((toFin (d6.c (s (e.symm a))) : ℕ) : ZMod p) := (toFin_cast _).symm
      _ = ((a : ℕ) : ZMod p) := by rw [h1]

theorem pieceC_of (h : ArtinGalois.BNodes17.CosAll) : PieceC := by
  intro p _ d1 d2 d3 d4 d5 d6 d7
  obtain ⟨s, hs⟩ := h p d1 d2 d3 d4 d5 d6 d7
  exact pieceC_one d7 hs

end ArtinGaloisProofs.VertexWeightTable
