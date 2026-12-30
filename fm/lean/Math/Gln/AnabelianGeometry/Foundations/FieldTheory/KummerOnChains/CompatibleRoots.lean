import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ChainFixers.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.DecompositionGroup.StabiliserClosed
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.RootsOfUnity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.RootsInTower

noncomputable section

namespace PadicSections
namespace G
namespace ChainFixerKummerGenerator

open MoebiusChainField ChainFixerTower GenusZeroSpecialisation HR B

theorem roots_through {k : Type} [Field k] [IsAlgClosed k] {l : ℕ} (hl : l.Prime) (hl0 : (l : k) ≠ 0)
    {b : ℕ} (hb : 1 ≤ b) (ze : k) (hze : IsPrimitiveRoot ze (l ^ b)) :
    ∃ zz : ℕ → k, twRoots k l zz ∧ zz b = ze := by
  obtain ⟨w, hw⟩ := exists_compatible_roots_of_unity₂ l hl hl0
  have : NeZero (l ^ b) := ⟨pow_ne_zero _ hl.ne_zero⟩
  obtain ⟨j, -, hj⟩ := (hw b).1.eq_pow_of_pow_eq_one hze.pow_eq_one
  have hcop : Nat.Coprime j (l ^ b) := ((hw b).1.pow_iff_coprime (pow_pos hl.pos b) j).mp (hj ▸ hze)
  have hcl : Nat.Coprime j l := Nat.Coprime.coprime_dvd_right (dvd_pow_self l (by omega)) hcop
  refine ⟨fun a => w a ^ j, fun a => ⟨(hw a).1.pow_of_coprime j (Nat.Coprime.pow_right a hcl), ?_⟩, hj⟩
  show (w (a + 1) ^ j) ^ l = w a ^ j
  rw [← pow_mul, mul_comm, pow_mul, (hw a).2]

theorem isOpen_fx_subgroup {k : Type} [Field k] {l n : ℕ} (a : Fin n → Option k) (z : AlgebraicClosure (RatFunc k)) :
    IsOpen ((fx l a z : Subgroup (MarkedLineGaloisGroup l a)) : Set (MarkedLineGaloisGroup l a)) := by
  by_cases hz : z ∈ (MarkedLineTower l a : IntermediateField _ _)
  · have h := PlaceStabilizerClosed.isOpen_eq (K0 := RatFunc k) (M := MarkedLineTower l a) 1 ⟨z, hz⟩
    convert h using 1
    ext σ
    constructor
    · intro hσ; exact hσ hz
    · intro hσ hz'; exact hσ
  · convert isOpen_univ using 1
    ext σ
    simp only [Set.mem_univ, iff_true]
    intro hz'; exact absurd hz' hz

end ChainFixerKummerGenerator
end G
end PadicSections
