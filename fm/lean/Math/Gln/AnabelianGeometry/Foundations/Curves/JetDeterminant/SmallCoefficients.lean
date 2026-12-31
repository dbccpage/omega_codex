import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.JetDeterminant.FormCombination
import Gln.AnabelianGeometry.Foundations.Curves.OddCharacteristic.ExactFormsDefs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O PadicSections.Z

variable {k F : Type} [Field k] [Field F] [Algebra k F]

open Classical in
theorem sum_single_one_apply_of_injective {N : ℕ} (ws : Fin N → HPlace k F) (hinj : Function.Injective ws)
    (V : HPlace k F) :
    (∑ j, Finsupp.single (ws j) (1 : ℤ) : HDiv k F) V = if ∃ j, ws j = V then 1 else 0 := by
  rw [Finsupp.finsetSum_apply]
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      rw [Finsupp.single_eq_of_ne (fun h => hj' (hinj h).symm)]
    · simp
  · refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [Finsupp.single_eq_of_ne (fun h' => h ⟨j, h'.symm⟩)]

open Classical in
theorem form_combination_small_coeffs_at_places [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime) (hF : IsFunField k F)
    (t : F) (E : HDiv k F) {ι : Type} [Fintype ι]
    (ω : ι → KaehlerDifferential k F) (hind : LinearIndependent k ω)
    (hform : ∀ i, FormIn ((p : ℤ) • E) (ω i)) (a : ι → Fin p → F)
    (ha : ∀ i, ω i = (∑ j : Fin p, a i j ^ p * t ^ (j : ℕ)) • dd (k := k) t)
    (ha0 : ∀ i (j : Fin p), (j : ℕ) = p - 1 → a i j = 0)
    {N : ℕ} (ws : Fin N → HPlace k F) (hinj : Function.Injective ws)
    (hgt : ∀ j, (ws j).1.valuation t ≤ 1)
    (hgμ : ∀ j (π : F), IsUnif (ws j) π → ∃ μ : F, dd (k := k) t = μ • dd (k := k) π ∧
      (ws j).1.valuation μ ≤ 1)
    (b : ι → k) (hb : b ≠ 0)
    (hbd : ∀ j, ∃ π : F, IsUnif (ws j) π ∧ ∀ s : Fin p,
      (ws j).1.valuation (∑ i, algebraMap k F (b i) * a i s) ≤ (ws j).1.valuation π ^ (-(E (ws j)) + 1)) :
    HasExactFormDivisorGe (k := k) ((p : ℤ) • ((∑ j, Finsupp.single (ws j) (1 : ℤ)) - E)) := by
  set A : Fin p → F := fun s => ∑ i, algebraMap k F (b i) * a i s
  have hcomb := sum_pow_smul_forms_expansion hp t ω a ha b
  obtain ⟨g, hg⟩ := exists_differential_eq_of_top_coeff_eq_zero (k := k) hp t A (fun j hj => by
    simp only [A]
    exact Finset.sum_eq_zero (fun i _ => by rw [ha0 i j hj, mul_zero]))
  refine ⟨g, ?_, ?_⟩
  · rw [hg, ← hcomb]
    exact sum_pow_smul_forms_ne_zero hp ω hind b hb
  rw [hg, ← hcomb]
  have h4 := formIn_sum_pow_smul hp hF ω _ hform b
  intro V τ hτ
  have hval : (-((p : ℤ) • ((∑ j, Finsupp.single (ws j) (1 : ℤ)) - E)) : HDiv k F) V =
      (p : ℤ) * E V - (p : ℤ) * (if ∃ j, ws j = V then 1 else 0) := by
    rw [Finsupp.neg_apply, Finsupp.smul_apply, Finsupp.sub_apply, sum_single_one_apply_of_injective ws hinj V,
      smul_eq_mul]
    ring
  rw [hval]
  split_ifs with hV
  · obtain ⟨j, rfl⟩ := hV
    obtain ⟨π, hπ, hA⟩ := hbd j
    obtain ⟨μ, hμ, hμv⟩ := hgμ j π hπ
    obtain ⟨g', hg', hv'⟩ := VDetLoc_upper hπ A (hgt j) hμ hμv _ hA
    have hn : -((p : ℤ) * E (ws j) - (p : ℤ) * 1) = (p : ℤ) * (-(E (ws j)) + 1) := by ring
    rw [hn]
    exact VDetLoc_transfer hp hF hπ hτ _ g' _ (hcomb.trans hg') hv'
  · have := h4 V τ hτ
    simpa [Finsupp.smul_apply] using this

end G
end PadicSections
