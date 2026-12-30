import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaceCount.Fibers

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FiberStabilizerCount

set_option linter.unusedSectionVars false

variable {Γ X Y : Type} [Group Γ] [Fintype Γ] [MulAction Γ X]

theorem card_P (Φ : X → X) (hΦ : Function.Injective Φ) (x : X) (g0 : Γ) (hg0 : Φ (g0 • x) = x) :
    Fintype.card {γ : Γ // Φ (γ⁻¹ • x) = x} = Fintype.card {g : Γ // g • x = x} := by
  classical
  refine Fintype.card_congr (Equiv.subtypeEquiv ((Equiv.inv Γ).trans (Equiv.mulLeft g0⁻¹)) ?_)
  intro γ
  simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulLeft]
  constructor
  · intro h
    have : γ⁻¹ • x = g0 • x := hΦ (h.trans hg0.symm)
    rw [mul_smul, this, ← mul_smul, inv_mul_cancel, one_smul]
  · intro h
    have : γ⁻¹ • x = g0 • x := by
      rw [mul_smul] at h
      calc γ⁻¹ • x = g0 • (g0⁻¹ • γ⁻¹ • x) := by rw [smul_inv_smul]
        _ = g0 • x := by rw [h]
    rw [this, hg0]

theorem card_stab (x0 x : X) (h : Γ) (hx : h • x0 = x) :
    Fintype.card {g : Γ // g • x = x} = Fintype.card {g : Γ // g • x0 = x} := by
  classical
  refine Fintype.card_congr (Equiv.subtypeEquiv (Equiv.mulRight h) ?_)
  intro g
  simp only [Equiv.coe_mulRight, mul_smul, hx]

theorem count (Φ : X → X) (hΦ : Function.Injective Φ) (π : X → Y)
    (hπ : ∀ (g : Γ) x, π (g • x) = π x) (Yv : Set Y) (hYv : Yv.Finite)
    (htr : ∀ x x', π x ∈ Yv → π x = π x' → ∃ g : Γ, g • x = x')
    (hsurj : ∀ y ∈ Yv, ∃ x, π x = y)
    (hΦπ : ∀ z, π z ∈ Yv → π (Φ z) = π z) :
    ∑ γ : Γ, {x | π x ∈ Yv ∧ Φ (γ⁻¹ • x) = x}.ncard = Yv.ncard * Fintype.card Γ := by
  classical
  have hXf := finite_preimage_of_transitive_on_fibers π hπ Yv hYv htr
  set XF := hXf.toFinset with hXF
  have h1 : ∀ γ : Γ, {x | π x ∈ Yv ∧ Φ (γ⁻¹ • x) = x}.ncard =
      (XF.filter (fun x => Φ (γ⁻¹ • x) = x)).card := by
    intro γ
    have : {x | π x ∈ Yv ∧ Φ (γ⁻¹ • x) = x} = ↑(XF.filter (fun x => Φ (γ⁻¹ • x) = x)) := by
      ext x
      simp [XF]
    rw [this, Set.ncard_coe_finset]
  simp_rw [h1, Finset.card_filter]
  rw [Finset.sum_comm]
  have h2 : ∀ x ∈ XF, (∑ γ : Γ, if Φ (γ⁻¹ • x) = x then 1 else 0) =
      Fintype.card {g : Γ // g • x = x} := by
    intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    obtain ⟨g0, hg0⟩ := ex_pre Φ hΦ π hπ Yv htr hΦπ x hx
    rw [← card_P Φ hΦ x g0 hg0, Fintype.card_subtype, Finset.card_filter]
  rw [Finset.sum_congr rfl h2]
  have hmaps : ∀ x ∈ XF, π x ∈ hYv.toFinset := by
    intro x hx
    rw [Set.Finite.mem_toFinset] at hx ⊢; exact hx
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have h3 : ∀ y ∈ hYv.toFinset,
      (∑ x ∈ XF.filter (fun x => π x = y), Fintype.card {g : Γ // g • x = x}) = Fintype.card Γ := by
    intro y hy
    rw [Set.Finite.mem_toFinset] at hy
    obtain ⟨x0, rfl⟩ := hsurj y hy
    have h4 : ∀ x ∈ XF.filter (fun x => π x = π x0),
        Fintype.card {g : Γ // g • x = x} = (Finset.univ.filter (fun g : Γ => g • x0 = x)).card := by
      intro x hx
      rw [Finset.mem_filter] at hx
      obtain ⟨h, hh⟩ := htr x0 x hy hx.2.symm
      rw [card_stab x0 x h hh, Fintype.card_subtype]
    rw [Finset.sum_congr rfl h4]
    have hm : ∀ g ∈ (Finset.univ : Finset Γ), g • x0 ∈ XF.filter (fun x => π x = π x0) := by
      intro g _
      rw [Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨by show π (g • x0) ∈ Yv; rw [hπ]; exact hy, hπ g x0⟩
    rw [← Finset.card_eq_sum_card_fiberwise hm, Finset.card_univ]
  rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card Yv hYv]

end FiberStabilizerCount
end G
end PadicSections
