import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.RootsOfUnity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic

noncomputable section

namespace PadicSections
namespace G
namespace KummerRootsOfConstants

open B

theorem roots_at {k : Type} [Field k] [IsAlgClosed k] {l : ℕ} (hl : l.Prime) (hl0 : (l : k) ≠ 0)
    {b : ℕ} (hb : 1 ≤ b) {ζ : k} (hζ : IsPrimitiveRoot ζ (l ^ b)) :
    ∃ z : ℕ → k, twRoots k l z ∧ z b = ζ := by
  obtain ⟨z0, hz0⟩ := exists_compatible_roots_of_unity₂ (k := k) l hl hl0
  have hpos : 0 < l ^ b := pow_pos hl.pos b
  haveI : NeZero (l ^ b) := ⟨hpos.ne'⟩
  obtain ⟨i, -, hi⟩ := (hz0 b).1.eq_pow_of_pow_eq_one hζ.pow_eq_one
  have hcop : i.Coprime (l ^ b) := ((hz0 b).1.pow_iff_coprime hpos i).1 (hi ▸ hζ)
  have hcl : i.Coprime l := Nat.Coprime.coprime_dvd_right (dvd_pow_self l (by omega)) hcop
  refine ⟨fun a => z0 a ^ i, fun a => ⟨(hz0 a).1.pow_of_coprime i (Nat.Coprime.pow_right a hcl), ?_⟩, hi⟩
  rw [← pow_mul, mul_comm, pow_mul, (hz0 a).2]

theorem root_const {k L E : Type} [Field k] [Field L] [Algebra k L] [Field E] [Algebra L E]
    [IsAlgClosed k] {N : ℕ} (hN : 1 ≤ N) (w : E) (c : k)
    (hw : w ^ N = algebraMap L E (algebraMap k L c)) :
    ∃ c' : k, w = algebraMap L E (algebraMap k L c') := by
  set φ : k →+* E := (algebraMap L E).comp (algebraMap k L) with hφ
  set P : Polynomial k := Polynomial.X ^ N - Polynomial.C c with hP
  have hP0 : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by omega) c
  have hPm : P.map φ ≠ 0 := Polynomial.map_ne_zero hP0
  have hroot : w ∈ (P.map φ).roots := by
    rw [Polynomial.mem_roots hPm, Polynomial.IsRoot, Polynomial.eval_map, hP]
    simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, hw, hφ]
  rw [(IsAlgClosed.splits P).roots_map φ] at hroot
  obtain ⟨c', -, hc'⟩ := Multiset.mem_map.1 hroot
  exact ⟨c', hc'.symm⟩

end KummerRootsOfConstants
end G
end PadicSections
