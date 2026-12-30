import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DualCohomology.Dimension
import Gln.AnabelianGeometry.Foundations.Curves.PoleOrders.Statements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def HasOrderGeOn (S : Set (HPlace k F)) (E : HDiv k F) (f : F) : Prop :=
  ∀ (V : HPlace k F) (t : F), V ∈ S → IsUnif V t → V.1.valuation f ≤ V.1.valuation t ^ (-(E V))

theorem valuation_uniformizer_eq {V : HPlace k F} {t u : F} (ht : IsUnif V t) (hu : IsUnif V u) :
    V.1.valuation t = V.1.valuation u := le_antisymm (hu.2 t ht.1) (ht.2 u hu.1)

theorem valuation_unif_zpow_le_of_le {V : HPlace k F} {t : F} (ht : IsUnif V t) {a b : ℤ} (h : a ≤ b) :
    V.1.valuation t ^ b ≤ V.1.valuation t ^ a :=
  zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 (Voc_unif_ne_zero V ht)) ht.1.le h

theorem valuation_le_zpow_succ_of_lt {V : HPlace k F} {u y : F} (hu : IsUnif V u) {n : ℤ}
    (h : V.1.valuation y < V.1.valuation u ^ n) : V.1.valuation y ≤ V.1.valuation u ^ (n + 1) := by
  have hv0 := Voc_unif_ne_zero V hu
  have hu0 : u ≠ 0 := fun h0 => hv0 (by rw [h0, map_zero])
  obtain ⟨z, hz⟩ : ∃ z : F, z = y * u ^ (-n) := ⟨_, rfl⟩
  have hy : y = z * u ^ n := by
    rw [hz, mul_assoc, ← zpow_add₀ hu0, neg_add_cancel, zpow_zero, mul_one]
  have hvy : V.1.valuation y = V.1.valuation z * V.1.valuation u ^ n := by
    rw [hy, map_mul, map_zpow₀]
  have hz1 : V.1.valuation z < 1 := by
    by_contra hc
    push_neg at hc
    have : V.1.valuation u ^ n ≤ V.1.valuation y := by
      rw [hvy]; exact le_mul_of_one_le_left' hc
    exact absurd h (not_lt.2 this)
  rw [hvy, zpow_add₀ hv0, zpow_one, mul_comm (V.1.valuation u ^ n)]
  exact mul_le_mul' (hu.2 z hz1) le_rfl

theorem hasOrderGeOn_mono {S : Set (HPlace k F)} {G G' : HDiv k F} (hG : ∀ V, G V ≤ G' V) {f : F}
    (hf : HasOrderGeOn S G f) : HasOrderGeOn S G' f := fun V t hV ht =>
  (hf V t hV ht).trans (valuation_unif_zpow_le_of_le ht (by have := hG V; omega))

theorem hasOrderGeOn_zero {S : Set (HPlace k F)} {G : HDiv k F} : HasOrderGeOn S G (0 : F) := by
  intro V t _ _
  rw [map_zero]
  exact zero_le

theorem hasOrderGeOn_sub {S : Set (HPlace k F)} {G : HDiv k F} {f g : F} (hf : HasOrderGeOn S G f)
    (hg : HasOrderGeOn S G g) : HasOrderGeOn S G (f - g) := fun V t hV ht =>
  (Valuation.map_sub _ f g).trans (max_le (hf V t hV ht) (hg V t hV ht))

theorem hasOrderGeOn_add {S : Set (HPlace k F)} {G : HDiv k F} {f g : F} (hf : HasOrderGeOn S G f)
    (hg : HasOrderGeOn S G g) : HasOrderGeOn S G (f + g) := fun V t hV ht =>
  (Valuation.map_add _ f g).trans (max_le (hf V t hV ht) (hg V t hV ht))

theorem mem_riemannRochAddLocalSubmodule_iff_compl_left {C : Set (HPlace k F)} {E : HDiv k F} {f : F} :
    f ∈ riemannRochAddLocalSubmodule k C E ↔ ∃ a b, HasOrderGeOn Cᶜ E a ∧ HasOrderGeOn C E b ∧ a + b = f := by
  unfold riemannRochAddLocalSubmodule
  constructor
  · intro h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h
    exact ⟨a, b, mem_span_boundedOff_iff.1 ha, mem_span_boundedOn_iff.1 hb, rfl⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact Submodule.mem_sup.2 ⟨a, mem_span_boundedOff_iff.2 ha, b, mem_span_boundedOn_iff.2 hb, rfl⟩

theorem mem_riemannRochAddLocalSubmodule_iff_compl_right {C : Set (HPlace k F)} {E : HDiv k F} {f : F} :
    f ∈ riemannRochAddLocalSubmodule k C E ↔ ∃ a b, HasOrderGeOn C E a ∧ HasOrderGeOn Cᶜ E b ∧ a + b = f := by
  rw [mem_riemannRochAddLocalSubmodule_iff_compl_left]
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨b, a, hb, ha, add_comm b a⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨b, a, hb, ha, add_comm b a⟩

theorem hasOrderGeOn_mul_pow {S : Set (HPlace k F)} {D E : HDiv k F} {H f : F} {q : ℕ} (hq : 1 ≤ q)
    (hH : InL (((q : ℤ) - 1) • D) H) (hDE : ∀ V, D V ≤ E V) (hf : HasOrderGeOn S (-E) f) :
    HasOrderGeOn S (-E) (H * f ^ q) := by
  intro V t hV ht
  have hv0 := Voc_unif_ne_zero V ht
  have h1 := hH V t ht
  have h2 := hf V t hV ht
  simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.neg_apply, neg_neg] at h1 h2 ⊢
  rw [map_mul, map_pow]
  have hq' : (1 : ℤ) ≤ q := by exact_mod_cast hq
  calc V.1.valuation H * V.1.valuation f ^ q
      ≤ V.1.valuation t ^ (-(((q : ℤ) - 1) * D V)) * (V.1.valuation t ^ (E V)) ^ q :=
        mul_le_mul' h1 (pow_le_pow_left' h2 q)
    _ = V.1.valuation t ^ (-(((q : ℤ) - 1) * D V) + E V * q) := by
        rw [← zpow_natCast, ← zpow_mul, zpow_add₀ hv0]
    _ ≤ V.1.valuation t ^ (E V) := valuation_unif_zpow_le_of_le ht (by
        nlinarith [mul_nonneg (sub_nonneg.2 hq') (sub_nonneg.2 (hDE V))])

end G
end PadicSections
