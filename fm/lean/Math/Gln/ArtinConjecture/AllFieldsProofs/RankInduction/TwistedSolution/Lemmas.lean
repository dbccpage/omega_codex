import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SquareZeroCorrection
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA

theorem isCont_of_lc {T R : Type} [CommRing R] [TopologicalSpace T] {h : T → R} (hh : IsLocallyConstant h) : IsCont R h :=
  ⟨⊤, Module.Finite.fg_top, fun _ => Submodule.mem_top, fun _ t => ((IsLocallyConstant.iff_eventually_eq _).1 hh t).mono
    fun s e => by rw [e, sub_self]; exact zero_mem _⟩

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {E : ImagQuad p} {F : Fld E} {n : ℕ}

theorem η_mem_sols (S : F.Lev) {w : TamePrime F} (h : w.1 ∉ S.primes) (k : Fin (n + 1)) : (uS O F n).η w k ∈ sols O n S := by
  simp only [sols, Ser.cut, Submodule.mem_iInf]
  intro B _ _ _ f _ hf
  exact congrFun (hf.η_zero w h) k

end ArtinAllFieldsProofs.SquareZeroCorrection
