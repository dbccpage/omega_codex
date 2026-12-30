import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductPicard.DivisorLift

noncomputable section

namespace PadicSections
namespace G
namespace ApproximateSpecialisationHom

open UltralimitFunctionField

theorem psi_exists {ka k0 : Type} [Field ka] [Field k0] (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ Filter.cofinite) (r : ka → ℕ → k0)
    (hr : ∀ s : Finset ka, ∀ᶠ i in Filter.cofinite, ∃ φ : Subring.closure (s : Set ka) →+* k0,
      ∀ (a : ka) (ha : a ∈ Subring.closure (s : Set ka)), φ ⟨a, ha⟩ = r a i) :
    ∃ ψ : ka →+* UP U (fun _ : ℕ => k0), ∀ a, ψ a = mk U (r a) := by
  classical
  have key : ∀ s : Finset ka, ∀ᶠ i in (U : Filter ℕ), ∃ φ : Subring.closure (s : Set ka) →+* k0,
      ∀ (a : ka) (ha : a ∈ Subring.closure (s : Set ka)), φ ⟨a, ha⟩ = r a i := fun s => hU (hr s)
  have mem : ∀ (s : Finset ka) (a : ka), a ∈ s → a ∈ Subring.closure (s : Set ka) :=
    fun s a h => Subring.subset_closure (Finset.mem_coe.2 h)
  refine ⟨⟨⟨⟨fun a => mk U (r a), ?_⟩, ?_⟩, ?_, ?_⟩, fun a => rfl⟩
  · show mk U (r 1) = mk U 1
    rw [LimitDivisorLift.mk_eq_iff]
    filter_upwards [key {1}] with i hi
    obtain ⟨φ, hφ⟩ := hi
    rw [← hφ 1 (mem _ _ (by simp))]
    exact (congrArg φ (Subtype.ext rfl : (⟨1, mem _ _ (by simp)⟩ : Subring.closure _) = 1)).trans
      φ.map_one
  · intro a b
    show mk U (r (a * b)) = mk U (r a) * mk U (r b)
    rw [← map_mul, LimitDivisorLift.mk_eq_iff]
    filter_upwards [key {a, b}] with i hi
    obtain ⟨φ, hφ⟩ := hi
    have ha := mem {a, b} a (by simp)
    have hb := mem {a, b} b (by simp)
    rw [← hφ (a * b) (Subring.mul_mem _ ha hb), Pi.mul_apply, ← hφ a ha, ← hφ b hb, ← map_mul]
    rfl
  · show mk U (r 0) = mk U 0
    rw [LimitDivisorLift.mk_eq_iff]
    filter_upwards [key {0}] with i hi
    obtain ⟨φ, hφ⟩ := hi
    rw [← hφ 0 (mem _ _ (by simp))]
    exact (congrArg φ (Subtype.ext rfl : (⟨0, mem _ _ (by simp)⟩ : Subring.closure _) = 0)).trans
      φ.map_zero
  · intro a b
    show mk U (r (a + b)) = mk U (r a) + mk U (r b)
    rw [← map_add, LimitDivisorLift.mk_eq_iff]
    filter_upwards [key {a, b}] with i hi
    obtain ⟨φ, hφ⟩ := hi
    have ha := mem {a, b} a (by simp)
    have hb := mem {a, b} b (by simp)
    rw [← hφ (a + b) (Subring.add_mem _ ha hb), Pi.add_apply, ← hφ a ha, ← hφ b hb, ← map_add]
    rfl

theorem ne_zero_ev {ka k0 : Type} [Field ka] [Field k0] (r : ka → ℕ → k0)
    (hr : ∀ s : Finset ka, ∀ᶠ i in Filter.cofinite, ∃ φ : Subring.closure (s : Set ka) →+* k0,
      ∀ (a : ka) (ha : a ∈ Subring.closure (s : Set ka)), φ ⟨a, ha⟩ = r a i)
    {c : ka} (hc : c ≠ 0) : ∀ᶠ i in Filter.cofinite, r c i ≠ 0 := by
  classical
  have mem : ∀ (s : Finset ka) (a : ka), a ∈ s → a ∈ Subring.closure (s : Set ka) :=
    fun s a h => Subring.subset_closure (Finset.mem_coe.2 h)
  filter_upwards [hr {c, c⁻¹}] with i hi
  obtain ⟨φ, hφ⟩ := hi
  have h1 := mem {c, c⁻¹} c (by simp)
  have h2 := mem {c, c⁻¹} c⁻¹ (by simp)
  intro h0
  have e : (⟨c, h1⟩ : Subring.closure _) * ⟨c⁻¹, h2⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hc)
  have := congrArg φ e
  rw [map_mul, map_one, hφ c h1, h0, zero_mul] at this
  exact zero_ne_one this

end ApproximateSpecialisationHom
end G
end PadicSections
