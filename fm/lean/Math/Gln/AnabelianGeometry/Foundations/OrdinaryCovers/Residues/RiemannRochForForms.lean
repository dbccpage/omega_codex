import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.Residues.FunctionMultiples

noncomputable section

namespace PadicSections
namespace Z

open B V

section Gen

variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem le_of_zpow_le_zpow_of_lt_one₂ {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a : Γ} (h0 : a ≠ 0)
    (h1 : a < 1) {m n : ℤ} (h : a ^ m ≤ a ^ n) : n ≤ m := by
  by_contra hc
  push_neg at hc
  obtain ⟨k, hk⟩ := Int.le.dest hc.le
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; omega
  have : a ^ n < a ^ m := by
    rw [← hk, zpow_add₀ h0, zpow_natCast]
    exact mul_lt_of_lt_one_right (zpow_pos (zero_lt_iff.2 h0) _) (pow_lt_one₀ zero_le h1 hk0)
  exact absurd h (not_le.2 this)

theorem isGenus_unique₁₆ {g g' : ℤ} (h : IsGenus K L g) (h' : IsGenus K L g') : g = g' := by
  obtain ⟨D, hD⟩ := h.2
  obtain ⟨D', hD'⟩ := h'.2
  have a := (h'.1 D).2
  have b := (h.1 D').2
  omega

theorem finrank_riemannRochSpace_neg_eq_zero (hk : IsAlgClosed K) (hF : IsFunField K L) (E : HDiv K L)
    (P : HPlace K L) (hP : 1 ≤ E P) (hE : 0 ≤ E) : Module.finrank K (LSp (-E)) = 0 := by
  have hB := CBaseT_base K L hF
  suffices h : LSp (-E) = ⊥ by rw [h, finrank_bot]
  refine Submodule.span_eq_bot.2 fun f hf => ?_
  have hf0 : InL 0 f := fun V t ht => by
    refine (hf V t ht).trans ?_
    have := zpow_le_zpow_of_le_one_of_ne_zero₃ (Voc_unif_ne_zero V ht) ht.1.le (show (0 : ℤ) ≤ E V from hE V)
    simpa using this
  have h1 : (1 : L) ∈ LSp (0 : HDiv K L) :=
    Submodule.subset_span (fun V t ht => by simp)
  have hne : (⟨1, h1⟩ : LSp (0 : HDiv K L)) ≠ 0 := by
    intro h; exact one_ne_zero (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 hB.2.2.2.1
    ⟨f, Submodule.subset_span hf0⟩
  have hfc : f = algebraMap K L c := by
    have := congrArg Subtype.val hc
    simp only [SetLike.val_smul] at this
    rw [← this, Algebra.algebraMap_eq_smul_one]
  obtain ⟨t, ht⟩ := hB.2.1 P
  by_contra hf1
  have hc0 : c ≠ 0 := by rintro rfl; exact hf1 (by rw [hfc, map_zero])
  have hv := hf P t ht
  rw [hfc, RResPairGlue_vconst P hc0, Finsupp.neg_apply, neg_neg] at hv
  have h2 := zpow_le_zpow_of_le_one_of_ne_zero₃ (Voc_unif_ne_zero P ht) ht.1.le hP
  rw [zpow_one] at h2
  exact absurd (hv.trans h2) (not_le.2 ht.1)

end Gen

theorem finrank_boundedPoleForms_eq (hRRK : RiemannRochCanonical₂.{0}) {k F : Type} [Field k] [IsAlgClosed k] [Field F]
    [Algebra k F] (hF : IsFunField k F) {g : ℤ} (hg : IsGenus k F g) (D : HDiv k F) :
    FiniteDimensional k (PadicSections.O.BoundedPoleForms k F D) ∧
      (Module.finrank k (PadicSections.O.BoundedPoleForms k F D) : ℤ) = D.deg + g - 1 + Module.finrank k (LSp (-D)) := by
  have hB := CBaseT_base k F hF
  obtain ⟨g0, hg0⟩ := hB.1
  have hgg : (g0 : ℤ) = g := isGenus_unique₁₆ hg0 hg
  obtain ⟨K, ω0, hω0, hK, hdK, hrr⟩ := hRRK k F hF g0 hg0
  let μ : F →ₗ[k] KaehlerDifferential k F :=
    (LinearMap.toSpanSingleton F (KaehlerDifferential k F) ω0).restrictScalars k
  have hμ : ∀ f, μ f = f • ω0 := fun f => rfl
  have hinj : Function.Injective μ := by
    intro a b hab; rw [hμ, hμ] at hab; exact smul_left_injective F hω0 hab
  have key : ∀ f : F, PadicSections.O.FormIn D (f • ω0) ↔ InL (K + D) f := by
    intro f
    by_cases hf : f = 0
    · subst hf
      simp only [zero_smul]
      constructor
      · intro _ V t ht; simp
      · intro _ V t _; exact ⟨0, by simp, by simp⟩
    obtain ⟨Df, hd⟩ := hB.2.2.1 f hf
    rw [formIn_smul_iff₂ hf hd, hK]
    constructor
    · intro hle V t ht
      rw [hd V t ht]
      refine zpow_le_zpow_of_le_one_of_ne_zero₃ (Voc_unif_ne_zero V ht) ht.1.le ?_
      have := hle V
      simp only [Finsupp.coe_neg, Pi.neg_apply, Finsupp.coe_add, Pi.add_apply] at this ⊢
      omega
    · intro hL V
      obtain ⟨t, ht⟩ := hB.2.1 V
      have h2 := hL V t ht
      rw [hd V t ht] at h2
      have h3 := le_of_zpow_le_zpow_of_lt_one₂ (Voc_unif_ne_zero V ht) ht.1 h2
      simp only [Finsupp.coe_neg, Pi.neg_apply, Finsupp.coe_add, Pi.add_apply] at h3 ⊢
      omega
  have heq : PadicSections.O.BoundedPoleForms k F D = (LSp (K + D)).map μ := by
    apply le_antisymm
    · refine Submodule.span_le.2 fun η hη => ?_
      obtain ⟨f, rfl⟩ : ∃ f : F, η = f • ω0 := by
        obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' ω0 hω0).1 hB.2.2.2.2.2.2 η
        exact ⟨c, hc.symm⟩
      exact ⟨f, Submodule.subset_span ((key f).1 hη), rfl⟩
    · rw [Submodule.map_le_iff_le_comap]
      intro f hf
      exact Submodule.subset_span ((key f).2 (inL_of_mem_riemannRochSpace hf))
  haveI : FiniteDimensional k (LSp (K + D)) := (hg0.1 (K + D)).1
  have hfin : Module.finrank k (PadicSections.O.BoundedPoleForms k F D) = Module.finrank k (LSp (K + D)) := by
    rw [heq]; exact (Submodule.equivMapOfInjective μ hinj _).finrank_eq.symm
  refine ⟨by rw [heq]; infer_instance, ?_⟩
  have h1 := hrr (K + D)
  rw [show K - (K + D) = -D by abel] at h1
  have hdeg : HDiv.deg (K + D) = HDiv.deg K + HDiv.deg D := map_add (degHom k F) K D
  rw [hfin]
  rw [hdeg, hdK] at h1
  rw [← hgg]
  linarith

end Z
end PadicSections
