import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionDimension.GoodFamilies

noncomputable section

universe u

namespace PadicSections
namespace K

open B V

variable {E : Type u} [Field E] {O : ValuationSubring E} {F : Type u} [Field F] [Algebra E F]
  {Fb : Type u} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

open Classical in
def ResidueOrZero₃ (O : ValuationSubring E) (d : E) : IsLocalRing.ResidueField O :=
  if h : d ∈ O then IsLocalRing.residue O ⟨d, h⟩ else 0

theorem residueOrZero_of_mem₂ {d : E} (h : d ∈ O) : ResidueOrZero₃ O d = IsLocalRing.residue O ⟨d, h⟩ := by
  unfold ResidueOrZero₃; rw [dif_pos h]

theorem reduction_zero (G : GoodRed E O F Fb) : G.red 0 = 0 := by
  rw [Defs_red_mem G G.A.zero_mem]
  exact map_zero G.res

theorem reduction_add_of_mem (G : GoodRed E O F Fb) {f g : F} (hf : f ∈ G.A) (hg : g ∈ G.A) :
    G.red (f + g) = G.red f + G.red g := by
  rw [Defs_red_mem G (add_mem hf hg), Defs_red_mem G hf, Defs_red_mem G hg, ← map_add]
  rfl

theorem reduction_mul_of_mem (G : GoodRed E O F Fb) {f g : F} (hf : f ∈ G.A) (hg : g ∈ G.A) :
    G.red (f * g) = G.red f * G.red g := by
  rw [Defs_red_mem G (mul_mem hf hg), Defs_red_mem G hf, Defs_red_mem G hg, ← map_mul]
  rfl

theorem goodRed_smul_mem (G : GoodRed E O F Fb) {c : E} (hc : c ∈ O) {f : F} (hf : f ∈ G.A) :
    c • f ∈ G.A := by
  rw [Algebra.smul_def]
  exact mul_mem ((G.int_iff c).2 hc) hf

theorem reduction_smul_eq_residueOrZero_smul (G : GoodRed E O F Fb) {c : E} (hc : c ∈ O) {f : F} (hf : f ∈ G.A) :
    G.red (c • f) = ResidueOrZero₃ O c • G.red f := by
  rw [Algebra.smul_def, reduction_mul_of_mem G ((G.int_iff c).2 hc) hf, Defs_red_mem G ((G.int_iff c).2 hc),
    G.res_const c hc, residueOrZero_of_mem₂ hc, Algebra.smul_def]

theorem goodRed_sum_mem (G : GoodRed E O F Fb) {ι : Type*} (s : Finset ι) (f : ι → F)
    (h : ∀ i ∈ s, f i ∈ G.A) : (∑ i ∈ s, f i) ∈ G.A :=
  sum_mem h

theorem reduction_sum_of_mem (G : GoodRed E O F Fb) {ι : Type*} (s : Finset ι) (f : ι → F)
    (h : ∀ i ∈ s, f i ∈ G.A) : G.red (∑ i ∈ s, f i) = ∑ i ∈ s, G.red (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using reduction_zero G
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      reduction_add_of_mem G (h a (Finset.mem_insert_self a s))
        (sum_mem fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

end K
end PadicSections
