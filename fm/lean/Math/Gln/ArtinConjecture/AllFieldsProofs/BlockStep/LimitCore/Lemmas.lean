import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctorDefs
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.LawsTransfer
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ClassFunctionLimit
open ArtinAllFields CategoryTheory _root_.ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ IsLocalRing

variable {p : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E}

theorem lev_mono (D : Num F) {S T : F.Lev} (h : S ≤ T) (k : ℕ) : D.lev S k ⊆ D.lev T k := by
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨v, ?_, rfl⟩
  simp only [Fld.Lev.primes, Finset.mem_coe, Set.Finite.mem_toFinset] at hv ⊢
  exact h hv

theorem isLim_ae {R : ℕ → Type} [∀ j, CommRing (R j)] {Λ : Type} [CommRing Λ] [IsLocalRing Λ] {x : StageRingProduct R →+* Λ} (h : Pat.IsLim StageUltrafilter₃ x)
    {a : StageRingProduct R} (ha : ∀ᶠ i in (StageUltrafilter₃ : Filter StageIndex₂), a i = 0) : x a = 0 := by
  obtain ⟨r, g, -, hk⟩ := h.ker
  exact (hk a).2 fun n => ha.mono fun i hi => by rw [hi]; exact Submodule.zero_mem _

end ArtinAllFieldsProofs.ClassFunctionLimit
