import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GroupRingFunctions

noncomputable section

namespace PadicSections
namespace G
namespace CcGEightK

open HR Polynomial

def emb : Qb →+* ℂ :=
  haveI : Algebra.IsAlgebraic ℚ Qb := AlgebraicClosure.isAlgebraic ℚ
  (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := Qb)).toRingHom

theorem exists_multiset_power_sum_eq_roots (ι : Qb →+* ℂ) (P : Polynomial ℤ) (hP : P.Monic) (Q : ℕ) (hQ : Q ≠ 0)
    (hR : ∀ α ∈ (P.map (Int.castRingHom ℂ)).roots, ‖α‖ ^ 2 = (Q : ℝ)) :
    ∃ A : Multiset Qbˣ, A.card = P.natDegree ∧ ∀ k : ℕ,
      ι ((A.map fun a : Qbˣ => (a : Qb) ^ k).sum) = ((P.map (Int.castRingHom ℂ)).roots.map (· ^ k)).sum := by
  set R := (P.map (Int.castRingHom Qb)).roots with hRdef
  have hmap : P.map (Int.castRingHom ℂ) = (P.map (Int.castRingHom Qb)).map ι := by
    rw [Polynomial.map_map]; congr 1; exact RingHom.ext_int _ _
  have hroots : (P.map (Int.castRingHom ℂ)).roots = R.map ι := by
    rw [hmap]; exact (IsAlgClosed.splits _).roots_map ι
  have hne : ∀ a ∈ R, a ≠ 0 := by
    intro a ha h0
    have h1 : (0 : ℂ) ∈ (P.map (Int.castRingHom ℂ)).roots := by
      rw [hroots]; exact Multiset.mem_map.2 ⟨a, ha, by rw [h0, map_zero]⟩
    have := hR 0 h1
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
    exact hQ (by exact_mod_cast this.symm)
  refine ⟨R.attach.map (fun a => Units.mk0 a.1 (hne a.1 a.2)), ?_, fun k => ?_⟩
  · rw [Multiset.card_map, Multiset.card_attach, hRdef, IsAlgClosed.card_roots_eq_natDegree,
      hP.natDegree_map]
  · have e1 : ((R.attach.map (fun a => Units.mk0 a.1 (hne a.1 a.2))).map fun a : Qbˣ => (a : Qb) ^ k) =
        R.map (· ^ k) := by
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.attach_map_val R, Multiset.map_map]
      rfl
    rw [e1, hroots, map_multiset_sum, Multiset.map_map, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl (fun a _ => by simp)

end CcGEightK
end G
end PadicSections

end
