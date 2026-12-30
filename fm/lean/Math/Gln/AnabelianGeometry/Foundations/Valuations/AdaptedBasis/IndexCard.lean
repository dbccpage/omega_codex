import Gln.AnabelianGeometry.Foundations.Valuations.AdaptedBasis.IndexSet

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

section
variable {F L : Type} [Field F] [Field L] [Algebra F L] (A : ValuationSubring F)
  (S : Finset (ValuationSubring L)) (hS : ∀ O', O' ∈ S ↔ O'.comap (algebraMap F L) = A)
  (e : ValuationSubring L → ℕ)

def adaptedIndexEquivSigma : TvI A S hS e ≃
    Σ k : Fin S.card, Fin (e (nthValuationRingAbove S k)) × Fin (residueDegreeAbove A S hS (nthValuationRingAbove S k)) where
  toFun x := ⟨x.1.1, ⟨x.1.2.1.1, x.2.1⟩, ⟨x.1.2.2.1, x.2.2⟩⟩
  invFun y := ⟨(y.1, ⟨y.2.1.1, Nat.lt_succ_of_le ((Nat.le_of_lt y.2.1.2).trans
      (Finset.le_sup (f := e) (nthValuationRingAbove_mem S y.1)))⟩,
    ⟨y.2.2.1, Nat.lt_succ_of_le ((Nat.le_of_lt y.2.2.2).trans
      (Finset.le_sup (f := residueDegreeAbove A S hS) (nthValuationRingAbove_mem S y.1)))⟩), y.2.1.2, y.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_adaptedIndex_eq_sum_ramification_mul_inertia :
    Fintype.card (TvI A S hS e) =
      ∑ O' ∈ S.attach, e O'.1 * residueDegreeOver A O'.1 ((hS O'.1).1 O'.2) := by
  rw [Fintype.card_congr (adaptedIndexEquivSigma A S hS e), Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fin]
  have h1 : ∀ x : {x // x ∈ S}, e x.1 * residueDegreeAbove A S hS x.1 =
      e x.1 * residueDegreeOver A x.1 ((hS x.1).1 x.2) := fun x => by rw [residueDegreeAbove, dif_pos x.2]
  calc ∑ k : Fin S.card, e (nthValuationRingAbove S k) * residueDegreeAbove A S hS (nthValuationRingAbove S k)
      = ∑ x : {x // x ∈ S}, e x.1 * residueDegreeAbove A S hS x.1 :=
        Fintype.sum_equiv S.equivFin.symm _ _ (fun k => rfl)
    _ = ∑ x : {x // x ∈ S}, e x.1 * residueDegreeOver A x.1 ((hS x.1).1 x.2) :=
        Finset.sum_congr rfl (fun x _ => h1 x)
    _ = _ := by rw [Finset.attach_eq_univ]

end
