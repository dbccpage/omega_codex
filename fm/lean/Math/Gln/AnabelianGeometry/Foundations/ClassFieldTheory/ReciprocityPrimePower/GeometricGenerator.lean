import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityPrimePower.ValuationRingChoice

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

variable {K : Type} [Field K] {l : ℕ} [Fact l.Prime]

def constantExtGeometricSubgroup (p : ℕ) (K : Type) [Field K] : Subgroup (GK K) where
  carrier := GeometricGroupOfSubfield (constantExtensionSubfield p K)
  mul_mem' := mul_mem_geometricGroupOfSubfield
  one_mem' := fun _ _ => rfl
  inv_mem' := inv_mem_geometricGroupOfSubfield

theorem exists_geometric_generator_of_prime_pow_order {p : ℕ} (hp : p.Prime) (et : GK K →* (PadicAlgCl l)ˣ)
    (hord : ∃ e : ℕ, ∀ g, et g ^ (p ^ e) = 1) :
    ∃ σ ∈ GeometricGroupOfSubfield (constantExtensionSubfield p K), ∀ s ∈ GeometricGroupOfSubfield (constantExtensionSubfield p K), ∃ k : ℕ, et s = et σ ^ k := by
  obtain ⟨e, he⟩ := hord
  set H : Subgroup (PadicAlgCl l)ˣ := (constantExtGeometricSubgroup p K).map et
  have hle : H ≤ rootsOfUnity (p ^ e) (PadicAlgCl l) := by
    rintro _ ⟨s, -, rfl⟩
    rw [mem_rootsOfUnity]; exact he s
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : Finite H := Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
  obtain ⟨⟨g, hg⟩, hgen⟩ := IsCyclic.exists_generator (α := H)
  obtain ⟨σ, hσ, rfl⟩ := Subgroup.mem_map.1 hg
  refine ⟨σ, hσ, fun s hs => ?_⟩
  have hsH : et s ∈ H := Subgroup.mem_map.2 ⟨s, hs, rfl⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hgen ⟨et s, hsH⟩)
  have hk' : et σ ^ k = et s := by
    have := congrArg Subtype.val hk
    simpa using this
  have hfin : IsOfFinOrder (et σ) := isOfFinOrder_iff_pow_eq_one.2
    ⟨p ^ e, pow_pos hp.pos e, he σ⟩
  have hz : et s ∈ Subgroup.zpowers (et σ) := Subgroup.mem_zpowers_iff.2 ⟨k, hk'⟩
  obtain ⟨n, hn⟩ := hfin.mem_powers_iff_mem_zpowers.2 hz
  exact ⟨n, hn.symm⟩

end FunctionFieldLFunctionRoots
end G
end PadicSections
