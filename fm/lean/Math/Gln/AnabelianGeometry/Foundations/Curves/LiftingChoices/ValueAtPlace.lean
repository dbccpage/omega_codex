import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LiftingChoices.SimplePoleFunction

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V
open Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem isDivOf_one_zero₃ : IsDivOf k F (1 : F) 0 := fun V t _ => by simp

theorem exists_sub_const_mem_lSp_sub_single [IsAlgClosed k] (hK : IsFunField k F) {g : ℕ} (hg : IsGenus k F g)
    (G : HDiv k F) (W : HPlace k F) (hG0 : ∀ V, 0 ≤ G V) (hGW : G W = 0)
    (hdeg : 2 * (g : ℤ) ≤ HDiv.deg G) {f : F} (hf : f ∈ LSp G) :
    ∃ c : k, f - algebraMap k F c ∈ LSp (G - Finsupp.single W 1) := by
  obtain ⟨-, hunif, hdiv, -, -, hall, -⟩ := CBaseT_base k F hK
  have hfd := finiteDimensional_lSp_of_isGenus hg
  set A := LSp (G - Finsupp.single W 1) with hA
  have h1A : (1 : F) ∉ A := by
    intro h
    have := (mem_riemannRochSpace_iff_add_nonneg hunif isDivOf_one_zero₃).1 h W
    simp [hGW] at this
  have h1G : (1 : F) ∈ LSp G := (mem_riemannRochSpace_iff_add_nonneg hunif isDivOf_one_zero₃).2 fun V => by
    simpa using hG0 V
  have hAG : A ≤ LSp G := riemannRochSpace_mono₃ hunif hdiv fun V => by
    have : 0 ≤ (Finsupp.single W (1 : ℤ)) V := by
      rw [Finsupp.single_apply]; split_ifs <;> omega
    simp only [Finsupp.coe_sub, Pi.sub_apply]; omega
  have hsupG : (A ⊔ Submodule.span k {(1 : F)} : Submodule k F) ≤ LSp G :=
    sup_le hAG ((Submodule.span_singleton_le_iff_mem _ _).2 h1G)
  have hlt : A < (A ⊔ Submodule.span k {(1 : F)} : Submodule k F) :=
    lt_of_le_of_ne le_sup_left fun h => h1A (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self 1))
  have : FiniteDimensional k (A ⊔ Submodule.span k {(1 : F)} : Submodule k F) :=
    Submodule.finiteDimensional_of_le hsupG
  have hr1 := Submodule.finrank_lt_finrank_of_lt hlt
  have hdA : HDiv.deg (G - Finsupp.single W 1) = HDiv.deg G - 1 := by
    rw [hDiv_deg_sub, hDiv_deg_single_eq_of_deg_one hall]
  have hrA := riemannRoch_finrank_LSp_of_isGenus hK hg (G - Finsupp.single W 1) (by rw [hdA]; omega)
  have hrG := riemannRoch_finrank_LSp_of_isGenus hK hg G (by omega)
  rw [hdA] at hrA
  have heq : (A ⊔ Submodule.span k {(1 : F)} : Submodule k F) = LSp G :=
    Submodule.eq_of_le_of_finrank_le hsupG (by rw [← hA] at hrA; omega)
  rw [← heq] at hf
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hf
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  refine ⟨c, ?_⟩
  rw [Algebra.algebraMap_eq_smul_one, ← hyz, add_sub_cancel_right]
  exact hy

end G
end PadicSections
