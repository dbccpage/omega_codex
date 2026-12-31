import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ConstantCusps.GroupStatements

noncomputable section

namespace PadicSections
namespace G
namespace HR

theorem inertAt_inv_mul_of_frobenius₂ {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP (HE.Cl K) p]
    {g1 g2 : HE.GK K} {u : ValuationSubring (HE.Cl K)} {n : ℕ} (h1 : HE.Fr p g1 u n)
    (h2 : HE.Fr p g2 u n) : HE.InertAt (g1⁻¹ * g2) u := by
  have hb : ∀ a, (g1⁻¹ * g2) a = g1.symm (g2 a) := fun a => rfl
  have hg1 : ∀ b, g1 (g1.symm b) = b := fun b => g1.apply_symm_apply b
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · rw [hb, ← h1.2.1, hg1, h2.2.1]
  · rw [hb]
    set b := g1.symm (g2 a) with hbdef
    have hbu : b ∈ u := by rw [← h1.2.1, hg1, h2.2.1]; exact ha
    have e1 := h1.2.2 b hbu
    have e2 := h2.2.2 a ha
    rw [hg1] at e1
    have e3 : u.valuation (b ^ (p ^ n) - a ^ (p ^ n)) < 1 := by
      have : b ^ (p ^ n) - a ^ (p ^ n) = (g2 a - a ^ (p ^ n)) - (g2 a - b ^ (p ^ n)) := by ring
      rw [this]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt e2 e1)
    rw [← sub_pow_char_pow, map_pow] at e3
    by_contra hne
    push_neg at hne
    exact absurd e3 (not_lt.2 (one_le_pow₀ hne))

def outerEqOn {E : Type} [Group E] (F : Subgroup E) (e e' : E) : Prop :=
  ∃ f ∈ F, ∀ x ∈ F, e * x * e⁻¹ = f * (e' * x * e'⁻¹) * f⁻¹

theorem outerEqOn_refl {E : Type} [Group E] (F : Subgroup E) (e : E) : outerEqOn F e e :=
  ⟨1, F.one_mem, fun x _ => by group⟩

theorem outerEqOn_trans {E : Type} [Group E] {F : Subgroup E} (hN : F.Normal) {e1 e2 e3 : E}
    (h1 : outerEqOn F e1 e2) (h2 : outerEqOn F e2 e3) : outerEqOn F e1 e3 := by
  obtain ⟨f1, hf1, H1⟩ := h1
  obtain ⟨f2, hf2, H2⟩ := h2
  refine ⟨f1 * f2, F.mul_mem hf1 hf2, fun x hx => ?_⟩
  rw [H1 x hx, H2 x hx]; group

theorem outerEqOn_symm {E : Type} [Group E] {F : Subgroup E} (hN : F.Normal) {e1 e2 : E}
    (h : outerEqOn F e1 e2) : outerEqOn F e2 e1 := by
  obtain ⟨f, hf, H⟩ := h
  refine ⟨f⁻¹, F.inv_mem hf, fun x hx => ?_⟩
  rw [H x hx]; group

theorem outerEqOn_of_mul {E : Type} [Group E] {F : Subgroup E} (hN : F.Normal) (e h : E)
    (hh : ∃ f ∈ F, ∀ x ∈ F, h * x * h⁻¹ = f * x * f⁻¹) : outerEqOn F (e * h) e := by
  obtain ⟨f, hf, H⟩ := hh
  refine ⟨e * f * e⁻¹, hN.conj_mem f hf e, fun x hx => ?_⟩
  calc e * h * x * (e * h)⁻¹ = e * (h * x * h⁻¹) * e⁻¹ := by group
    _ = e * (f * x * f⁻¹) * e⁻¹ := by rw [H x hx]
    _ = e * f * e⁻¹ * (e * x * e⁻¹) * (e * f * e⁻¹)⁻¹ := by group

theorem outerEqOn_pow {E : Type} [Group E] {F : Subgroup E} (hN : F.Normal) {e e' : E}
    (h : outerEqOn F e e') : ∀ r : ℕ, outerEqOn F (e ^ r) (e' ^ r)
  | 0 => by simpa using outerEqOn_refl F 1
  | r + 1 => by
    obtain ⟨f, hf, H⟩ := h
    obtain ⟨g, hg, G⟩ := outerEqOn_pow hN ⟨f, hf, H⟩ r
    refine ⟨g * (e' ^ r * f * (e' ^ r)⁻¹), F.mul_mem hg (hN.conj_mem f hf _), fun x hx => ?_⟩
    have hx' : e' * x * e'⁻¹ ∈ F := hN.conj_mem x hx e'
    calc e ^ (r + 1) * x * (e ^ (r + 1))⁻¹ = e ^ r * (e * x * e⁻¹) * (e ^ r)⁻¹ := by group
      _ = e ^ r * (f * (e' * x * e'⁻¹) * f⁻¹) * (e ^ r)⁻¹ := by rw [H x hx]
      _ = g * (e' ^ r * (f * (e' * x * e'⁻¹) * f⁻¹) * (e' ^ r)⁻¹) * g⁻¹ := by
          rw [G _ (F.mul_mem (F.mul_mem hf hx') (F.inv_mem hf))]
      _ = g * (e' ^ r * f * (e' ^ r)⁻¹) * (e' ^ (r + 1) * x * (e' ^ (r + 1))⁻¹) *
            (g * (e' ^ r * f * (e' ^ r)⁻¹))⁻¹ := by group

theorem outerEqOn_conj {E : Type} [Group E] {F : Subgroup E} (hN : F.Normal) {e e' : E} (w : E)
    (h : outerEqOn F e e') : outerEqOn F (w * e * w⁻¹) (w * e' * w⁻¹) := by
  obtain ⟨f, hf, H⟩ := h
  refine ⟨w * f * w⁻¹, hN.conj_mem f hf w, fun x hx => ?_⟩
  have hx' : w⁻¹ * x * w⁻¹⁻¹ ∈ F := hN.conj_mem x hx w⁻¹
  have := H _ hx'
  calc w * e * w⁻¹ * x * (w * e * w⁻¹)⁻¹ = w * (e * (w⁻¹ * x * w⁻¹⁻¹) * e⁻¹) * w⁻¹ := by group
    _ = w * (f * (e' * (w⁻¹ * x * w⁻¹⁻¹) * e'⁻¹) * f⁻¹) * w⁻¹ := by rw [this]
    _ = w * f * w⁻¹ * (w * e' * w⁻¹ * x * (w * e' * w⁻¹)⁻¹) * (w * f * w⁻¹)⁻¹ := by group

end HR
end G
end PadicSections
