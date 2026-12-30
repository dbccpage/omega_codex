import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LiftingChoices.ZeroDivisor

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V
open Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem exists_function_effective_divisor_avoiding_places [IsAlgClosed k] (hK : IsFunField k F) {g : ℕ} (hg : IsGenus k F g)
    (D1 : HDiv k F) (hdeg : 2 * (g : ℤ) ≤ HDiv.deg D1) (S : Finset (HPlace k F)) :
    ∃ ψ : F, ψ ≠ 0 ∧ ∃ Bb : HDiv k F, IsDivOf k F ψ (Bb - D1) ∧ (∀ V, 0 ≤ Bb V) ∧
      ∀ V ∈ S, Bb V = 0 := by
  obtain ⟨-, hunif, hdiv, -, -, hall, -⟩ := CBaseT_base k F hK
  have hfd := finiteDimensional_lSp_of_isGenus hg
  have hr := riemannRoch_finrank_LSp_of_isGenus hK hg D1 (by omega)
  let U : Option S → Submodule k F := fun x => match x with
    | none => ⊥
    | some P => LSp (D1 - Finsupp.single P.1 1)
  have hU : ∀ x, ¬ LSp D1 ≤ U x := by
    rintro (_ | P)
    · show ¬ LSp D1 ≤ ⊥
      exact submodule_not_le_of_finrank_lt (by rw [finrank_bot]; omega)
    · show ¬ LSp D1 ≤ LSp (D1 - Finsupp.single P.1 1)
      have := hfd (D1 - Finsupp.single P.1 1)
      have hd : HDiv.deg (D1 - Finsupp.single P.1 1) = HDiv.deg D1 - 1 := by
        rw [hDiv_deg_sub, hDiv_deg_single_eq_of_deg_one hall]
      have hr2 := riemannRoch_finrank_LSp_of_isGenus hK hg _ (by rw [hd]; omega)
      rw [hd] at hr2
      exact submodule_not_le_of_finrank_lt (by omega)
  have hinfk : Infinite k := IsAlgClosed.instInfinite
  obtain ⟨ψ, hψ, hav⟩ := exists_mem_forall_not_mem_submodule (LSp D1) U hU
  have hψ0 : ψ ≠ 0 := fun h => hav none (by rw [h]; exact Submodule.zero_mem _)
  obtain ⟨Y, hY⟩ := hdiv ψ hψ0
  have h1 := (mem_riemannRochSpace_iff_add_nonneg hunif hY).1 hψ
  refine ⟨ψ, hψ0, Y + D1, by rwa [add_sub_cancel_right], fun V => ?_, fun V hV => ?_⟩
  · have := h1 V; simp only [Finsupp.coe_add, Pi.add_apply]; omega
  · have a := h1 V
    simp only [Finsupp.coe_add, Pi.add_apply]
    by_contra hne
    apply hav (some ⟨V, hV⟩)
    show ψ ∈ LSp (D1 - Finsupp.single V 1)
    refine (mem_riemannRochSpace_iff_add_nonneg hunif hY).2 fun V' => ?_
    have b := h1 V'
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
    split_ifs with hV'
    · subst hV'; omega
    · omega

theorem exists_linearIndependent_mem_head_eq (M : Submodule k F) [FiniteDimensional k M] {s : ℕ}
    (hM : Module.finrank k M = s + 1) {x : F} (hx : x ∈ M) (hx0 : x ≠ 0) :
    ∃ fb : Fin (s + 1) → F, LinearIndependent k fb ∧ (∀ r, fb r ∈ M) ∧ fb 0 = x := by
  have key : ∀ n, n + 1 ≤ Module.finrank k M → ∃ v : Fin (n + 1) → M,
      LinearIndependent k v ∧ v 0 = ⟨x, hx⟩ := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨fun _ => ⟨x, hx⟩, ?_, rfl⟩
      have : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
      rw [linearIndependent_unique_iff]
      intro h
      exact hx0 (congrArg Subtype.val h)
    | succ n ih =>
      intro hn
      obtain ⟨v, hv, hv0⟩ := ih (by omega)
      obtain ⟨y, hy⟩ := exists_linearIndependent_snoc_of_lt_finrank hv (by omega)
      refine ⟨Fin.snoc v y, hy, ?_⟩
      have : (0 : Fin (n + 1 + 1)) = Fin.castSucc (0 : Fin (n + 1)) := rfl
      rw [this, Fin.snoc_castSucc, hv0]
  obtain ⟨v, hv, hv0⟩ := key s (by omega)
  refine ⟨fun r => (v r : F), hv.map' M.subtype (Submodule.ker_subtype M), fun r => (v r).2, ?_⟩
  simp [hv0]

end G
end PadicSections
