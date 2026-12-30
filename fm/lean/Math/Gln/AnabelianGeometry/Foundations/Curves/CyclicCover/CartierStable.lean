import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCover.CartierNewForms

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

theorem BSplitC_gen {p l : ℕ} {k F E : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E] (hp : p.Prime) (hl : l.Prime)
    (hlp : l ≠ p) (c : KummerCyclicCover (k := k) (F := F) l E)
    (CF : KaehlerDifferential k F →+ KaehlerDifferential k F)
    (CE : KaehlerDifferential k E →+ KaehlerDifferential k E) (hCE : IsCartier p CE)
    (hpull : ∀ η, CE (pull E η) = pull E (CF η)) {j : ℕ} (hj0 : 0 < j) (hjl : j < l)
    (η : KaehlerDifferential k F) : CE (c.y ^ j • pull E η) ∈ c.newForms := by
  obtain ⟨j', a, hj'0, hj'l, he⟩ := BSplitB_idx hp hl hlp hj0 hjl
  have hy := kummerCyclicCover_generator_ne_zero hl c
  have hf : algebraMap F E c.f ≠ 0 := by rw [← c.pow]; exact pow_ne_zero _ hy
  have key : c.y ^ j = (c.y ^ j') ^ p * algebraMap F E ((c.f ^ a)⁻¹) := by
    rw [← pow_mul, mul_comm j' p, he, pow_add, pow_mul, c.pow, map_inv₀, map_pow, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hf), mul_one]
  have e2 : c.y ^ j • pull E η = (c.y ^ j') ^ p • pull E ((c.f ^ a)⁻¹ • η) := by
    rw [key, mul_smul, LinearMap.map_smul, algebraMap_smul]
  rw [e2, hCE.semi, hpull]
  exact Submodule.subset_span ⟨j', hj'0, hj'l, _, rfl⟩

theorem BSplitC_stab {p l : ℕ} {k F E : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E] (hp : p.Prime) (hl : l.Prime)
    (hlp : l ≠ p) (c : KummerCyclicCover (k := k) (F := F) l E)
    (CF : KaehlerDifferential k F →+ KaehlerDifferential k F)
    (CE : KaehlerDifferential k E →+ KaehlerDifferential k E) (hCE : IsCartier p CE)
    (hpull : ∀ η, CE (pull E η) = pull E (CF η)) :
    ∀ ω ∈ c.newForms, CE ω ∈ c.newForms := by
  intro ω hω
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj0, hjl, η, rfl⟩ := hx
    exact BSplitC_gen hp hl hlp c CF CE hCE hpull hj0 hjl η
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    obtain ⟨b, hb⟩ := BSplitB_csmul hp CE hCE a x
    rw [hb]; exact Submodule.smul_mem _ b hx

end G
end PadicSections
