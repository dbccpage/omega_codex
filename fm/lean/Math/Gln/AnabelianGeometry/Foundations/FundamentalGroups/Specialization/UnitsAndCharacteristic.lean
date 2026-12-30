import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace HR

section Cmp
variable {M₁ M₂ : Type} [Field M₁] [Field M₂] (f : M₁ →+* M₂) (w : ValuationSubring M₂)

theorem comap_valuation_le_iff₂ (a b : M₁) :
    (w.comap f).valuation a ≤ (w.comap f).valuation b ↔ w.valuation (f a) ≤ w.valuation (f b) := by
  by_cases hb : b = 0
  · subst hb
    simp only [map_zero, le_zero_iff, Valuation.zero_iff]
    constructor
    · rintro rfl; simp
    · intro h; exact (map_eq_zero f).1 h
  have hfb : f b ≠ 0 := (map_ne_zero f).2 hb
  have h1 : (w.comap f).valuation a ≤ (w.comap f).valuation b ↔ a / b ∈ w.comap f := by
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀,
      div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb))]
  have h2 : w.valuation (f a) ≤ w.valuation (f b) ↔ f a / f b ∈ w := by
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀,
      div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hfb))]
  rw [h1, h2, ValuationSubring.mem_comap, map_div₀]

theorem comap_valuation_eq_iff₂ (a b : M₁) :
    (w.comap f).valuation a = (w.comap f).valuation b ↔ w.valuation (f a) = w.valuation (f b) := by
  rw [le_antisymm_iff, le_antisymm_iff, comap_valuation_le_iff₂, comap_valuation_le_iff₂]

theorem comap_valuation_le_one_iff (a : M₁) : (w.comap f).valuation a ≤ 1 ↔ w.valuation (f a) ≤ 1 := by
  have := comap_valuation_le_iff₂ f w a 1
  rwa [map_one, map_one, map_one] at this

theorem comap_valuation_lt_one_iff₉ (a : M₁) : (w.comap f).valuation a < 1 ↔ w.valuation (f a) < 1 := by
  have := comap_valuation_le_iff₂ f w 1 a
  rw [map_one, map_one, map_one] at this
  rw [← not_le, ← not_le, this]

end Cmp

theorem exists_ringEquiv_restrict_algebraMap {L T : Type} [Field L] [Field T] [Algebra L T] (gh : T ≃+* T)
    (h1 : ∀ x : L, ∃ y : L, gh (algebraMap L T x) = algebraMap L T y)
    (h2 : ∀ x : L, ∃ y : L, gh.symm (algebraMap L T x) = algebraMap L T y) :
    ∃ φ : L ≃+* L, ∀ x, gh (algebraMap L T x) = algebraMap L T (φ x) := by
  choose f hf using h1
  choose g0 hg0 using h2
  have hinj := (algebraMap L T).injective
  have hl : ∀ x, g0 (f x) = x := fun x => hinj (by rw [← hg0, ← hf, RingEquiv.symm_apply_apply])
  have hr : ∀ x, f (g0 x) = x := fun x => hinj (by rw [← hf, ← hg0, RingEquiv.apply_symm_apply])
  have hm : ∀ x y, f (x * y) = f x * f y := fun x y => hinj (by
    rw [← hf, map_mul, map_mul, map_mul, hf, hf])
  have ha : ∀ x y, f (x + y) = f x + f y := fun x y => hinj (by
    rw [← hf, map_add, map_add, map_add, hf, hf])
  exact ⟨RingEquiv.mk (Equiv.mk f g0 hl hr) hm ha, hf⟩

theorem exists_iterate_eq_self_of_finite_orbit {X : Type} (s : X → X) (hs : Function.Injective s) (y : X)
    (h : {z | ∃ m : ℕ, s^[m] y = z}.Finite) : ∃ N : ℕ, 1 ≤ N ∧ s^[N] y = y := by
  obtain ⟨a, b, hab, he⟩ := h.exists_lt_map_eq_of_forall_mem (f := fun m => s^[m] y)
    (fun m => (⟨m, rfl⟩ : s^[m] y ∈ {z | ∃ m : ℕ, s^[m] y = z}))
  refine ⟨b - a, by omega, ?_⟩
  apply (hs.iterate a)
  rw [← Function.iterate_add_apply, show a + (b - a) = b by omega]
  exact he.symm

theorem valuation_natCast_eq_one_of_isLocalHom {k E : Type} [Field k] [Field E] (O : ValuationSubring k) (pt : O →+* E)
    [IsLocalHom pt] (N : ℕ) (hN : (N : E) ≠ 0) : O.valuation (N : k) = 1 := by
  have hu : IsUnit ((N : ℕ) : O) := by
    apply isUnit_of_map_unit pt
    rw [map_natCast]; exact hN.isUnit
  have := (ValuationSubring.valuation_eq_one_iff O _).1 hu
  simpa using this

theorem valuation_map_eq_one_of_mem_iff {k M : Type} [Field k] [Field M] (cM : k →+* M) (w : ValuationSubring M)
    (O : ValuationSubring k) (hO : ∀ c, cM c ∈ w ↔ c ∈ O) (c : k) (hc : O.valuation c = 1) :
    w.valuation (cM c) = 1 := by
  have hc0 : c ≠ 0 := by intro h; rw [h, map_zero] at hc; exact zero_ne_one hc
  have h1 : c ∈ O := (ValuationSubring.valuation_le_one_iff O c).1 hc.le
  have h2 : c⁻¹ ∈ O := (ValuationSubring.valuation_le_one_iff O _).1 (by rw [map_inv₀, hc, inv_one])
  have e1 : w.valuation (cM c) ≤ 1 := (ValuationSubring.valuation_le_one_iff w _).2 ((hO c).2 h1)
  have e2 : w.valuation (cM c⁻¹) ≤ 1 := (ValuationSubring.valuation_le_one_iff w _).2 ((hO _).2 h2)
  rw [map_inv₀, map_inv₀] at e2
  have hv0 : w.valuation (cM c) ≠ 0 := (Valuation.ne_zero_iff _).2 ((map_ne_zero cM).2 hc0)
  exact le_antisymm e1 (by
    by_contra h; push Not at h
    have := one_lt_inv_iff₀.2 ⟨zero_lt_iff.2 hv0, h⟩
    exact absurd e2 (not_le.2 this))

theorem charP_closure_of_algebra₂ {ka K : Type} [Field ka] [Field K] [Algebra ka K] (p : ℕ) [CharP ka p] :
    CharP (HE.Cl K) p := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  exact charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p

end HR
end G
end PadicSections
