import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.ValuationReduction
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.RiemannInequality
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Residues.LaurentExpansion
import Gln.AnabelianGeometry.Foundations.Curves.DualCohomology.RiemannRochSpaces
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.ConstantFunctions
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFields.SinglePoleFunction

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace RiemannRochSpaceMembership

open B

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]

theorem isDivOf_functionDivisor (hL : IsFunField k L) {f : L} (hf : f ≠ 0) : IsDivOf k L f (FunctionFieldLFunctionRoots.dvF k f) := by
  have h : ∃ D : HDiv k L, IsDivOf k L f D := (PadicSections.V.CBaseT_base k L hL).2.2.1 f hf
  unfold FunctionFieldLFunctionRoots.dvF; rw [dif_pos h]; exact h.choose_spec

theorem mem_iff (hL : IsFunField k L) {E : HDiv k L} {z : HPlace k L} (hz : E z = 0) {f : L} (hf : f ≠ 0)
    (hfE : f ∈ LSp E) (i : ℤ) : f ∈ LSp (E - Finsupp.single z i) ↔ i ≤ FunctionFieldLFunctionRoots.dvF k f z := by
  have hD := isDivOf_functionDivisor hL hf
  obtain ⟨t, ht⟩ := (PadicSections.V.CBaseT_base k L hL).2.1 z
  rw [mem_LSp_iff_inL]
  constructor
  · intro h
    have a := h z t ht
    rw [hD z t ht, Finsupp.sub_apply, Finsupp.single_eq_same, hz, zero_sub, neg_neg,
      ResidueValueDivisor.zpow_unif_le_iff ht] at a
    exact a
  · intro hi V s hs
    by_cases hV : V = z
    · obtain rfl := hV
      rw [hD V s hs, Finsupp.sub_apply, Finsupp.single_eq_same, hz, zero_sub, neg_neg,
        ResidueValueDivisor.zpow_unif_le_iff hs]
      exact hi
    · rw [Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm hV), sub_zero]
      exact mem_LSp_iff_inL.1 hfE V s hs

theorem deg_sub_single (hL : IsFunField k L) (E : HDiv k L) (z : HPlace k L) (m : ℤ) :
    HDiv.deg (E - Finsupp.single z m) = HDiv.deg E - m := by
  have := (B.degHom (K := k) (F := L)).map_sub E (Finsupp.single z m)
  change HDiv.deg (E - Finsupp.single z m) = HDiv.deg E - HDiv.deg (Finsupp.single z m) at this
  rw [this, FunctionFieldNonGapPole.deg_single hL]

end RiemannRochSpaceMembership

open B RiemannRochSpaceMembership in
theorem SubspaceValuationAtPlaceProof.subspaceValuationAtPlace_holds : FunctionFieldLFunctionRoots₂.SubspaceValuationAtPlace := by
  intro k L _ _ _ _ g z E U n hL hg hz hU hdim
  obtain ⟨-, -, -, h1, -, -, -⟩ := PadicSections.V.CBaseT_base k L hL
  let Vs : ℕ → Submodule k L := fun i => LSp (E - Finsupp.single z (i : ℤ))
  let W : ℕ → Submodule k L := fun i => U ⊓ Vs i
  have hfdV : ∀ i, FiniteDimensional k (Vs i) := fun i => (hg.1 _).1
  have hfdW : ∀ i, FiniteDimensional k (W i) := fun i => by
    have := hfdV i; exact Submodule.finiteDimensional_of_le inf_le_right
  have hV0 : Vs 0 = LSp E := by simp [Vs]
  have hVmono : ∀ i, Vs (i + 1) ≤ Vs i := fun i => LSp_mono_divisor (by
    rw [Finsupp.le_def]; intro V
    simp only [Finsupp.sub_apply, Finsupp.single_apply]
    split_ifs <;> push_cast <;> omega)
  have hVstep : ∀ i, Module.finrank k (Vs i) ≤ Module.finrank k (Vs (i + 1)) + 1 := by
    intro i
    have h := PadicSections.V.finrank_add_single_le_succ PadicSections.V.CBaseT_base PadicSections.V.laurentExpansion_at_places hL (E - Finsupp.single z ((i + 1 : ℕ) : ℤ)) z
    have e : E - Finsupp.single z ((i + 1 : ℕ) : ℤ) + Finsupp.single z 1 = E - Finsupp.single z (i : ℤ) := by
      ext V; simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply]
      split_ifs <;> push_cast <;> ring
    rw [e] at h; exact h
  have hVbot : Vs (E.deg.toNat + 1) = ⊥ := LSp_eq_bot_of_deg_neg₂ hL (by rw [deg_sub_single hL]; omega)
  have hWmono : ∀ i, W (i + 1) ≤ W i := fun i => inf_le_inf_left U (hVmono i)
  have hWstep : ∀ i, Module.finrank k (W i) ≤ Module.finrank k (W (i + 1)) + 1 := by
    intro i
    have := hfdV i; have := hfdV (i + 1); have := hfdW i
    have e : W (i + 1) = W i ⊓ Vs (i + 1) := by
      show U ⊓ Vs (i + 1) = U ⊓ Vs i ⊓ Vs (i + 1)
      rw [inf_assoc, inf_eq_right.mpr (hVmono i)]
    have hs := Submodule.finrank_sup_add_finrank_inf_eq (W i) (Vs (i + 1))
    have hle : W i ⊔ Vs (i + 1) ≤ Vs i := sup_le inf_le_right (hVmono i)
    have h2 := Submodule.finrank_mono hle
    rw [← e] at hs
    have h3 := hVstep i
    omega
  have hcount : ∀ m, ((Finset.range m).filter (fun i => ¬ W i ≤ W (i + 1))).card + Module.finrank k (W m) =
      Module.finrank k (W 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.range_add_one, Finset.filter_insert]
      have hnm : m ∉ (Finset.range m).filter (fun i => ¬ W i ≤ W (i + 1)) := by simp
      split_ifs with hc
      · have heq : W (m + 1) = W m := le_antisymm (hWmono m) hc
        rw [heq]; exact ih
      · rw [Finset.card_insert_of_notMem hnm]
        have := hfdW m
        have hlt : W (m + 1) < W m := lt_of_le_of_ne (hWmono m) (fun h => hc (h ▸ le_rfl))
        have h4 := Submodule.finrank_lt_finrank_of_lt hlt
        have h5 := hWstep m
        omega
  have hW0 : W 0 = U := inf_eq_left.mpr (hV0 ▸ hU)
  have hchar : ∀ i : ℕ, (∀ f ∈ U, f ≠ 0 → FunctionFieldLFunctionRoots.dvF k f z ≠ (i : ℤ)) ↔ W i ≤ W (i + 1) := by
    intro i
    constructor
    · intro h f hf
      rw [Submodule.mem_inf] at hf
      by_contra hf1
      have hne : f ≠ 0 := by rintro rfl; exact hf1 (Submodule.zero_mem _)
      have hfE : f ∈ LSp E := hU hf.1
      have h6 := (mem_iff hL hz hne hfE i).1 hf.2
      have h7 : ¬ ((i + 1 : ℕ) : ℤ) ≤ FunctionFieldLFunctionRoots.dvF k f z := fun h' =>
        hf1 (Submodule.mem_inf.mpr ⟨hf.1, (mem_iff hL hz hne hfE _).2 h'⟩)
      exact h f hf.1 hne (by push_cast at h7; omega)
    · intro h f hfU hne heq
      have hfE := hU hfU
      have hfi : f ∈ W i := Submodule.mem_inf.mpr ⟨hfU, (mem_iff hL hz hne hfE i).2 (le_of_eq heq.symm)⟩
      have h8 := (Submodule.mem_inf.mp (h hfi)).2
      rw [mem_iff hL hz hne hfE] at h8
      push_cast at h8
      omega
  have hdeg0 : HDiv.deg (0 : HDiv k L) = 0 := by simp [HDiv.deg]
  have hg0 := (hg.1 0).2
  rw [h1, hdeg0] at hg0
  by_cases hN : E.deg < 0
  · rw [show {i : ℕ | (i : ℤ) ≤ E.deg ∧ ∀ f ∈ U, f ≠ 0 → FunctionFieldLFunctionRoots.dvF k f z ≠ i} = ∅ from
      Set.eq_empty_of_forall_notMem (fun i hi => by have := hi.1; omega), Set.ncard_empty]
    push_cast; omega
  · have hS : {i : ℕ | (i : ℤ) ≤ E.deg ∧ ∀ f ∈ U, f ≠ 0 → FunctionFieldLFunctionRoots.dvF k f z ≠ i} =
        ↑((Finset.range (E.deg.toNat + 1)).filter (fun i => W i ≤ W (i + 1))) := by
      ext i
      simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_range]
      rw [hchar]
      constructor <;> (rintro ⟨a, b⟩; exact ⟨by omega, b⟩)
    rw [hS, Set.ncard_coe_finset]
    have hc := hcount (E.deg.toNat + 1)
    have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.range (E.deg.toNat + 1))
      (fun i => W i ≤ W (i + 1))
    rw [Finset.card_range] at hsplit
    have hWbot : Module.finrank k (W (E.deg.toNat + 1)) = 0 := by
      have e : W (E.deg.toNat + 1) = ⊥ := by
        show U ⊓ Vs (E.deg.toNat + 1) = ⊥
        rw [hVbot, inf_bot_eq]
      rw [e, finrank_bot]
    rw [hW0, hWbot] at hc
    have hLE := (hg.1 E).2
    omega

end G
end PadicSections
