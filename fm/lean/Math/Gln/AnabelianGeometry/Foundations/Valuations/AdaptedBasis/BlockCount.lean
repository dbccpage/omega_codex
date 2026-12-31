import Gln.AnabelianGeometry.Foundations.Valuations.AdaptedBasis.BlockIndices

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

section
variable {F L : Type} [Field F] [Field L] [Algebra F L] {A : ValuationSubring F}
  {S : Finset (ValuationSubring L)} {hS : ∀ O', O' ∈ S ↔ O'.comap (algebraMap F L) = A}
  {e : ValuationSubring L → ℕ}

theorem nthValuationRingAbove_equiv (O' : ValuationSubring L) (h : O' ∈ S) : nthValuationRingAbove S (S.equivFin ⟨O', h⟩) = O' := by
  rw [nthValuationRingAbove, Equiv.symm_apply_apply]

theorem card_blockNumber_eq_ramificationIdx (hpos : ∀ O' ∈ S, 0 < residueDegreeAbove A S hS O') (O' : ValuationSubring L) (h : O' ∈ S) :
    ((Finset.univ.image (indexBlockNumber (A := A) (S := S) (hS := hS) (e := e))).filter
      (fun m => tvO S e m = O')).card = e O' := by
  set kO := S.equivFin ⟨O', h⟩ with hkO
  let f : Fin (e O') → ℕ := fun j => kO.1 * (S.sup e + 1) + (S.sup e - j.1)
  have hf : Function.Injective f := by
    intro j j' hjj
    have h1 : j.1 ≤ S.sup e := (Nat.le_of_lt j.2).trans (Finset.le_sup (f := e) h)
    have h2 : j'.1 ≤ S.sup e := (Nat.le_of_lt j'.2).trans (Finset.le_sup (f := e) h)
    have : S.sup e - j.1 = S.sup e - j'.1 := by simpa [f] using hjj
    exact Fin.ext (by omega)
  rw [← Finset.card_fin (e O'), ← Finset.card_image_of_injective Finset.univ hf]
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨x, rfl⟩, hxo⟩
    rw [tvO_indexBlockNumber] at hxo
    have hk : x.1.1 = kO := by
      apply nthValuationRingAbove_inj S
      rw [hkO, nthValuationRingAbove_equiv O' h]; exact hxo
    have hlt : indexLevel x < e O' := by rw [← hxo]; exact x.2.1
    refine ⟨⟨indexLevel x, hlt⟩, ?_⟩
    simp only [f, indexBlockNumber, hk]
  · rintro ⟨j, rfl⟩
    have hB : nthValuationRingAbove S kO = O' := by rw [hkO, nthValuationRingAbove_equiv O' h]
    have hj1 : j.1 < e (nthValuationRingAbove S kO) := by rw [hB]; exact j.2
    have hl1 : 0 < residueDegreeAbove A S hS (nthValuationRingAbove S kO) := by rw [hB]; exact hpos O' h
    let x : TvI A S hS e := ⟨(kO, ⟨j.1, Nat.lt_succ_of_le ((Nat.le_of_lt j.2).trans
      (Finset.le_sup (f := e) h))⟩, ⟨0, Nat.succ_pos _⟩), hj1, hl1⟩
    refine ⟨⟨x, rfl⟩, ?_⟩
    show tvO S e (indexBlockNumber x) = O'
    rw [tvO_indexBlockNumber]; exact hB

end
