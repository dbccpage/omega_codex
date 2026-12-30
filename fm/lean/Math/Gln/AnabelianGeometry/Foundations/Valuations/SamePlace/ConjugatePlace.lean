import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceLevels.FrobeniusConjugation

noncomputable section

namespace PadicSections
namespace G
namespace PlaceStabilizerPowers
open HE

variable {E : Type} [Field E]

theorem keeps_pow {x : GK E} {W : ValuationSubring (Cl E)} (h : ∀ a, x a ∈ W ↔ a ∈ W) :
    ∀ n : ℕ, ∀ a, (x ^ n) a ∈ W ↔ a ∈ W
  | 0, a => by simp
  | n + 1, a => by
    rw [pow_succ, AlgEquiv.mul_apply, keeps_pow h n (x a), h a]

def mv (c : GK E) (W : ValuationSubring (Cl E)) : ValuationSubring (Cl E) :=
  W.comap ((c⁻¹ : GK E) : Cl E →+* Cl E)

theorem mem_mv (c : GK E) (W : ValuationSubring (Cl E)) (a : Cl E) :
    a ∈ mv c W ↔ (c⁻¹ : GK E) a ∈ W := Iff.rfl

theorem keeps_conj {y : GK E} {W : ValuationSubring (Cl E)} (h : ∀ a, y a ∈ W ↔ a ∈ W)
    (c : GK E) : ∀ a, (c * y * c⁻¹) a ∈ mv c W ↔ a ∈ mv c W := by
  intro a
  rw [mem_mv, mem_mv]
  have : (c⁻¹ : GK E) ((c * y * c⁻¹) a) = y ((c⁻¹ : GK E) a) := by
    simp only [AlgEquiv.mul_apply]
    show ((c⁻¹ : GK E) * c) (y ((c⁻¹ : GK E) a)) = y ((c⁻¹ : GK E) a)
    rw [inv_mul_cancel]; rfl
  rw [this, h]

theorem mv_ne_top {W : ValuationSubring (Cl E)} (hW : W ≠ ⊤) (c : GK E) : mv c W ≠ ⊤ := by
  intro h
  apply hW
  rw [eq_top_iff]
  intro a _
  have : (c a) ∈ mv c W := by rw [h]; trivial
  rw [mem_mv] at this
  simpa using this

theorem ne_top_of_inert {x : GK E} {W : ValuationSubring (Cl E)} (hx : x ≠ 1) (h : InertAt x W) :
    W ≠ ⊤ := by
  rintro rfl
  apply hx
  ext a
  have h1 := h.2 a trivial
  rw [FrobeniusOnConstants.val_lt_one_iff] at h1
  rcases h1 with h1 | h1
  · simpa [sub_eq_zero] using h1
  · exact absurd trivial h1

end PlaceStabilizerPowers
end G
end PadicSections

namespace PadicSections
namespace G
namespace PlaceStabilizerPowers
open HE

variable {E : Type} [Field E]

theorem proL_pow {l : ℕ} {g : GK E} (h : IsProLElement l g) (n : ℕ) : IsProLElement l (g ^ n) := by
  intro N hN
  obtain ⟨a, ha⟩ := h N hN
  exact ⟨a, by rw [← pow_mul, mul_comm, pow_mul]; exact N.pow_mem ha n⟩

theorem proL_conj {l : ℕ} {y : GK E} (h : IsProLElement l y) (c : GK E) : IsProLElement l (c * y * c⁻¹) := by
  intro N hN
  let N' : Subgroup (GK E) := N.comap (MulAut.conj c).toMonoidHom
  have hc : Continuous fun g : GK E => c * g * c⁻¹ :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hN' : IsOpen (N' : Set (GK E)) := hN.preimage hc
  obtain ⟨a, ha⟩ := h N' hN'
  refine ⟨a, ?_⟩
  rw [conj_pow]
  exact ha

theorem const_fix (p : ℕ) [Fact p.Prime] [CharP E p] {g : GK E} {s : ValuationSubring (Cl E)}
    (h : InertAt g s) : ∀ c ∈ kSet (K := E) p, g c = c := by
  intro c hc
  have hd : g c - c ∈ kSet (K := E) p := FrobeniusOnConstants.sub_mem_kSet₃ p (FrobeniusOnConstants.map_mem_kSet₂ p g hc) hc
  have h1 := h.2 c (FrobeniusOnConstants.mem_valuationSubring_of_mem_kSet p s hc)
  rw [FrobeniusOnConstants.val_lt_one_iff] at h1
  rcases h1 with h1 | h1
  · exact sub_eq_zero.mp h1
  · exact absurd (FrobeniusOnConstants.mem_valuationSubring_of_mem_kSet p s (FrobeniusOnConstants.inv_mem_kSet p hd)) h1

end PlaceStabilizerPowers
end G
end PadicSections
