import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.QuadraticRankTwo.Defs
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.TriangularModMaximalIdeal

set_option autoImplicit false

open scoped NumberField
open IsDedekindDomain NumberField WeilDeligneTheory.F PhiModuleTheory.PadicCompletionRank

noncomputable section
namespace ArtinGaloisProofs.b1_rank2

def LocDim : Prop := ∀ (L : Type) [Field L] [NumberField L] (p : ℕ) [Fact p.Prime]
  (w : HeightOneSpectrum (𝓞 L)) (h : (p : 𝓞 L) ∈ w.asIdeal),
  ∃ u : Fin (letI := completionPadicAlgebra h; Module.finrank ℚ_[p] (FinitePlaceCompletion w)) → (FinitePlaceCompletion w)ˣ, (∀ j, Valued.v ((u j : FinitePlaceCompletion w)) = 1) ∧
    ∀ f : (FinitePlaceCompletion w)ˣ → ℚ_[p], (∀ x y, f (x * y) = f x + f y) → Continuous f → (∀ j, f (u j) = 0) →
      ∀ x : (FinitePlaceCompletion w)ˣ, Valued.v (x : FinitePlaceCompletion w) = 1 → f x = 0

theorem unitsAt_of (hl : LocDim) : UnitsAt := by
  intro L _ _ p _
  let T := PlacesOverHom (algebraMap ℚ L) (ratPlaceAt p)
  let d : T → ℕ := fun u => letI := completionPadicAlgebra (PhiModuleTheory.LocalDegreeSum.mem_T.1 u.2); Module.finrank ℚ_[p] (FinitePlaceCompletion u.1)
  let ι := Σ u : T, Fin (d u)
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let w' : ι → HeightOneSpectrum (𝓞 L) := fun i => i.1.1
  let u' : ∀ i : ι, ((w' i).adicCompletion L)ˣ := fun i =>
    (hl L p i.1.1 (PhiModuleTheory.LocalDegreeSum.mem_T.1 i.1.2)).choose i.2
  refine ⟨Fintype.card ι, fun j => w' (e.symm j), fun j => u' (e.symm j), ?_, ?_, ?_⟩
  · rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact (PhiModuleTheory.LocalDegreeSum.sum_rank (l := p) (L := L)).le
  · intro j
    exact (hl L p _ (PhiModuleTheory.LocalDegreeSum.mem_T.1 (e.symm j).1.2)).choose_spec.1 _
  · intro f hadd hc h0 v hv x hx
    have h1 : ∀ i : ι, f (w' i) (u' i) = 0 := fun i => by
      have := h0 (e i)
      simp only [] at this
      rwa [Equiv.symm_apply_apply] at this
    let uT : T := ⟨v, PhiModuleTheory.LocalDegreeSum.mem_T.2 hv⟩
    exact (hl L p v (PhiModuleTheory.LocalDegreeSum.mem_T.1 uT.2)).choose_spec.2 (f v) (hadd v) (hc v)
      (fun i => h1 ⟨uT, i⟩) x hx

end ArtinGaloisProofs.b1_rank2
