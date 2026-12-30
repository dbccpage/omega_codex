import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierGenerators.SpecialGeneratorSpan

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem spanElementSumOfPowers_holds : SpanElementSumOfPowers := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C₁ C₂ S U hS hGd h8 n hn L Ψ hΨ hspan
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := hU.1
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have hCl : IsAlgClosedFiniteTrdeg L := hΨ.1
  have : IsAlgClosed L := hCl.1
  have hkL : k0 K k Ω ≤ L := baseField_le_of_closed hU hCl
  obtain ⟨m, f, g, hg⟩ := Submodule.mem_span_set'.1 hspan
  choose d hd using fun i => IsAlgClosed.exists_pow_nat_eq (f i) hp.pos
  set G : Finset Ω := Finset.univ.image fun i => ((d i : L) : Ω)
  set V : Submodule (k0 K k Ω) Ω := Submodule.span (k0 K k Ω) (G : Set Ω)
  have : FiniteDimensional (k0 K k Ω) V := FiniteDimensional.span_finset _ G
  have : Module.Free (k0 K k Ω) V := Module.Free.of_divisionRing _ V
  set bV := Module.finBasis (k0 K k Ω) V
  set r := Module.finrank (k0 K k Ω) V
  set β : Fin r → Ω := fun j => (bV j : Ω)
  have hli : LinearIndependent (k0 K k Ω) β := bV.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
  have hVL : ∀ y ∈ V, y ∈ L := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem e he =>
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
      exact (d i).2
    | zero => exact zero_mem _
    | add u v _ _ hu hv => exact add_mem hu hv
    | smul a u _ hu => rw [intermediateField_smul_eq_mul]; exact mul_mem (hkL a.2) hu
  have hexp : ∀ i, ∃ a : Fin r → Ω, (∀ j, a j ∈ k0 K k Ω) ∧ ((d i : L) : Ω) = ∑ j, a j * β j := by
    intro i
    have he : ((d i : L) : Ω) ∈ V := Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    refine ⟨fun j => (bV.repr ⟨_, he⟩ j : Ω), fun j => (bV.repr ⟨_, he⟩ j).2, ?_⟩
    have h1 := congrArg Subtype.val (bV.sum_repr ⟨_, he⟩)
    rw [Submodule.coe_sum] at h1
    simp only [Submodule.coe_smul, intermediateField_smul_eq_mul] at h1
    exact h1.symm
  choose a ha hae using hexp
  refine ⟨r, β, fun j => ∑ i, (⟨a i j ^ p, pow_mem (ha i j) p⟩ : k0 K k Ω) • (g i : S.X → Ω),
    fun j => hVL _ (bV j).2, hli, fun j => Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (g i).2, ?_⟩
  intro x
  rw [← hg, Finset.sum_apply]
  have e1 : ∀ i, ((f i : L) : Ω) = ∑ j, a i j ^ p * β j ^ p := by
    intro i
    rw [← hd i]
    push_cast
    rw [hae i, sum_pow_char]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow]
  simp only [Pi.smul_apply, intermediateField_smul_eq_mul, Finset.sum_apply, e1, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

end PadicSections.G.Mv
