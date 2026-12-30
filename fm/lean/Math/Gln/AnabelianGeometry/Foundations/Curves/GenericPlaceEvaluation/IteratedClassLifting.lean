import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.KummerPairingStatements
import Gln.AnabelianGeometry.Foundations.Curves.HenselNormLifting.ClassesFromPoints
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero

noncomputable section

namespace PadicSections
namespace G
namespace IteratedClassLifting

open PadicSections.B PadicSections.V

theorem lift_iter (hCl : PrincipalReductionClassLifting) {E : Type} [Field E] (O : ValuationSubring E)
    {F : Type} [Field F] [Algebra E F] {Fb : Type} [Field Fb]
    [Algebra (IsLocalRing.ResidueField O) Fb] (hset : IsClosedEquicharRankOneValuedField E O) (hall : AllDegOne E F)
    (G : GoodRed E O F Fb) (hnd : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique) (l : ℕ) (hl : l.Prime)
    (hlk : (l : IsLocalRing.ResidueField O) ≠ 0) :
    ∀ c : ℕ, ∀ D : HDiv E F, D ∈ DegreeZeroDivisors E F → G.redDiv2 h D ∈ Prin (IsLocalRing.ResidueField O) Fb →
      ∃ E2 : HDiv E F, D - (l ^ c : ℕ) • E2 ∈ Prin E F := by
  haveI : IsAlgClosed E := hset.1
  intro c
  induction c with
  | zero =>
    intro D _ _
    exact ⟨D, by simp [zero_mem]⟩
  | succ c ih =>
    intro D hD hr
    obtain ⟨E2, hE2, hE2r⟩ := hCl E O F Fb hset hall G hnd h l hl hlk D hD hr
    have hE20 : E2 ∈ DegreeZeroDivisors E F := by
      have h1 : degHom E F (D - l • E2) = 0 := PadicSections.K.deg_principal_eq_zero E F G.fun_F _ hE2
      have hD0 : degHom E F D = 0 := hD
      rw [map_sub, map_nsmul, hD0, zero_sub, neg_eq_zero, nsmul_eq_mul] at h1
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact absurd (by exact_mod_cast h2) hl.ne_zero
      · exact h2
    obtain ⟨E3, hE3⟩ := ih E2 hE20 hE2r
    refine ⟨E3, ?_⟩
    have e : D - (l ^ (c + 1) : ℕ) • E3 = (D - l • E2) + l • (E2 - (l ^ c : ℕ) • E3) := by
      rw [pow_succ, mul_comm, mul_smul, smul_sub]; abel
    rw [e]
    exact add_mem hE2 (nsmul_mem hE3 l)

end IteratedClassLifting
end G
end PadicSections
