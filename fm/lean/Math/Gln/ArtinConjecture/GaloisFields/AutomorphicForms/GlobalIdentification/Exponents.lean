import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GlobalIdentification.LocalStep
import Gln.ArtinConjecture.GaloisFields.Statements.CuspForms.LocalIsomorphismGlobal
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GlobalParameterIdentity

theorem dK_eq_finrank₂ (K : Type) [Field K] [NumberField K] : AutomorphicRepresentationsGL.dK K = Module.finrank ℚ K := by
  rw [← NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K]
  unfold AutomorphicRepresentationsGL.dK NumberField.InfinitePlace.nrRealPlaces NumberField.InfinitePlace.nrComplexPlaces
  congr 1
  · convert rfl
  · congr 1; convert rfl

theorem card_blk {n : ℕ} (l : UnitaryConverseTheorem.Lev n) (j : Fin l.β.r) :
    (Finset.univ.filter fun a => l.β.blk a = j).card = l.m j := by
  rw [← Fintype.card_fin (l.m j), ← Fintype.card_congr (l.e j).toEquiv, Fintype.card_subtype]

theorem card_gt {n : ℕ} (l : UnitaryConverseTheorem.Lev n) (i : Fin l.β.r) :
    (Finset.univ.filter fun a => i < l.β.blk a).card = ∑ j with i < j, l.m j := by
  rw [Finset.card_eq_sum_card_fiberwise (f := l.β.blk) (t := Finset.univ.filter fun j => i < j)
    (fun a ha => by simpa using ha)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← card_blk l j, Finset.filter_filter]
  exact congrArg Finset.card (Finset.filter_congr fun a _ =>
    ⟨fun h => h.2, fun h => ⟨h ▸ (Finset.mem_filter.1 hj).2, h⟩⟩)

theorem card_lt {n : ℕ} (l : UnitaryConverseTheorem.Lev n) (i : Fin l.β.r) :
    (Finset.univ.filter fun a => l.β.blk a < i).card = ∑ j with j < i, l.m j := by
  rw [Finset.card_eq_sum_card_fiberwise (f := l.β.blk) (t := Finset.univ.filter fun j => j < i)
    (fun a ha => by simpa using ha)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← card_blk l j, Finset.filter_filter]
  exact congrArg Finset.card (Finset.filter_congr fun a _ =>
    ⟨fun h => h.2, fun h => ⟨h ▸ (Finset.mem_filter.1 hj).2, h⟩⟩)

theorem rP_eq_rho₂ {n : ℕ} (l : UnitaryConverseTheorem.Lev n) (i : Fin l.β.r) : TwistedTraceFormula.S.halfModulusExponent₃ l i = l.β.rho i := by
  unfold TwistedTraceFormula.S.halfModulusExponent₃ SymplecticTransfer.Blocks.rho
  rw [card_gt, card_lt]

theorem z_eq (K : Type) [Field K] [NumberField K] {n : ℕ} (l : UnitaryConverseTheorem.Lev n) (s : Fin l.β.r → ℂ) (i : Fin l.β.r) :
    s i / ((Module.finrank ℚ K : ℂ) * l.m i) - TwistedTraceFormula.S.halfModulusExponent₃ l i = ArtinGalois.AutomorphicHeckeAnalysis.zOf K l s i := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.zOf
  rw [rP_eq_rho₂, dK_eq_finrank₂, Fintype.card_fin]
  push_cast
  rw [mul_comm]

end ArtinGaloisProofs.GlobalParameterIdentity
