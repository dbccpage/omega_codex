import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.HenselNormLifting.CountStatementEqualDegree
import Gln.AnabelianGeometry.Foundations.Curves.HenselNormLifting.HasseDerivatives
import Gln.AnabelianGeometry.Foundations.Valuations.MultivariateHensel.Main

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

section
variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem goodRed_red_add (G : GoodRed E O F Fb) {x y : F} (hx : x ∈ G.A) (hy : y ∈ G.A) :
    G.red (x + y) = G.red x + G.red y := by
  rw [Defs_red_mem G hx, Defs_red_mem G hy, Defs_red_mem G (G.A.add_mem _ _ hx hy), ← map_add]
  rfl

theorem goodRed_red_mul (G : GoodRed E O F Fb) {x y : F} (hx : x ∈ G.A) (hy : y ∈ G.A) :
    G.red (x * y) = G.red x * G.red y := by
  rw [Defs_red_mem G hx, Defs_red_mem G hy, Defs_red_mem G (G.A.mul_mem _ _ hx hy), ← map_mul]
  rfl

theorem sum_mul_mem_and_red_eq_zero (G : GoodRed E O F Fb) {s : ℕ} (ph : Fin (s + 1) → F)
    (hph : ∀ r, ph r ∈ G.A) (c : Fin s → O) (hc : ∀ r, IsLocalRing.residue O (c r) = 0)
    (S : Finset (Fin s)) :
    (∑ r ∈ S, algebraMap E F (c r : E) * ph r.succ) ∈ G.A ∧
      G.red (∑ r ∈ S, algebraMap E F (c r : E) * ph r.succ) = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using G.A.zero_mem, ?_⟩
    rw [Finset.sum_empty, Defs_red_mem G G.A.zero_mem]
    exact map_zero G.res
  | insert r S hr ih =>
    have hcA : algebraMap E F (c r : E) ∈ G.A := (G.int_iff _).2 (c r).2
    have hm : algebraMap E F (c r : E) * ph r.succ ∈ G.A := G.A.mul_mem _ _ hcA (hph _)
    rw [Finset.sum_insert hr]
    refine ⟨G.A.add_mem _ _ hm ih.1, ?_⟩
    rw [goodRed_red_add G hm ih.1, ih.2, add_zero, goodRed_red_mul G hcA (hph _),
      Defs_red_mem G hcA, G.res_const _ (c r).2]
    have : IsLocalRing.residue O ⟨(c r : E), (c r).2⟩ = 0 := hc r
    rw [this, map_zero, zero_mul]

theorem affineFunctionFamily_mem_and_red_eq (G : GoodRed E O F Fb) {s : ℕ} (ph : Fin (s + 1) → F)
    (hph : ∀ r, ph r ∈ G.A) (c : Fin s → O) (hc : ∀ r, IsLocalRing.residue O (c r) = 0) :
    AffineFunctionFamily ph (fun r => (c r : E)) ∈ G.A ∧
      G.red (AffineFunctionFamily ph (fun r => (c r : E))) = G.red (ph 0) := by
  obtain ⟨h1, h2⟩ := sum_mul_mem_and_red_eq_zero G ph hph c hc Finset.univ
  unfold AffineFunctionFamily
  refine ⟨G.A.add_mem _ _ (hph 0) h1, ?_⟩
  rw [goodRed_red_add G (hph 0) h1, h2, add_zero]

theorem affineFunctionFamily_mem_lSp {s : ℕ} (ph : Fin (s + 1) → F) (D : HDiv E F) (hph : ∀ r, ph r ∈ LSp D)
    (c : Fin s → E) : AffineFunctionFamily ph c ∈ LSp D := by
  unfold AffineFunctionFamily
  refine Submodule.add_mem _ (hph 0) (Submodule.sum_mem _ fun r _ => ?_)
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (hph _)

end

end G
end PadicSections
