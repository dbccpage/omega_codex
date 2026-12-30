import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.JetDeterminant.DifferentialDivisor
import Gln.AnabelianGeometry.Foundations.Curves.JetDeterminant.DimensionPart04

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O PadicSections.Z

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem sum_pow_smul_forms_expansion {p : ℕ} [CharP k p] (hp : p.Prime) (t : F) {ι : Type} [Fintype ι]
    (ω : ι → KaehlerDifferential k F) (a : ι → Fin p → F)
    (ha : ∀ i, ω i = (∑ j : Fin p, a i j ^ p * t ^ (j : ℕ)) • dd (k := k) t) (b : ι → k) :
    ∑ i, (b i) ^ p • ω i =
      (∑ s : Fin p, (∑ i, algebraMap k F (b i) * a i s) ^ p * t ^ (s : ℕ)) • dd (k := k) t := by
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  have : Fact p.Prime := ⟨hp⟩
  have h1 : ∀ i, (b i) ^ p • ω i =
      (∑ s : Fin p, (algebraMap k F (b i) * a i s) ^ p * t ^ (s : ℕ)) • dd (k := k) t := by
    intro i
    rw [ha i, ← algebraMap_smul F, smul_smul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [map_pow, mul_pow]
    ring
  rw [Finset.sum_congr rfl (fun i _ => h1 i), ← Finset.sum_smul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [← Finset.sum_mul, sum_pow_char]

theorem sum_pow_smul_forms_ne_zero {ι : Type} [Fintype ι] {p : ℕ} (hp : p.Prime)
    (ω : ι → KaehlerDifferential k F) (hind : LinearIndependent k ω) (b : ι → k) (hb : b ≠ 0) :
    ∑ i, (b i) ^ p • ω i ≠ 0 := by
  intro h0
  apply hb
  funext i
  have := Fintype.linearIndependent_iff.1 hind (fun i => b i ^ p) h0 i
  exact pow_eq_zero_iff hp.ne_zero |>.1 this

theorem formIn_sum_pow_smul [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime) (hF : IsFunField k F)
    {ι : Type} [Fintype ι] (ω : ι → KaehlerDifferential k F) (E : HDiv k F)
    (hform : ∀ i, FormIn E (ω i)) (b : ι → k) : FormIn E (∑ i, (b i) ^ p • ω i) := by
  have hS := VDetBase_formInSpan p k F hp hF
  refine (hS E _).1 (Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ ((hS E _).2 (hform i))))

end G
end PadicSections
