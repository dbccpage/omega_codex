import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.DefinableFunctions.BasisOrders
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductGenus.RiemannRochHypotheses

noncomputable section

namespace PadicSections
namespace G
namespace OnePlaceRiemannRochSpace

open B HR UltralimitFunctionField DefinableFunctionsPart1

variable {K F : Type} [Field K] [Field F] [Algebra K F]

def PoleOrderBoundedSubmodule (V : HPlace K F) (a : ℤ) : Submodule K F where
  carrier := {f | ∀ t, IsUnif V t → V.1.valuation f ≤ V.1.valuation t ^ (-a)}
  zero_mem' := by
    intro t ht
    rw [map_zero]; exact zero_le
  add_mem' := by
    intro f g hf hg t ht
    exact (V.1.valuation.map_add _ _).trans (max_le (hf t ht) (hg t ht))
  smul_mem' := by
    intro c f hf t ht
    change V.1.valuation (c • f) ≤ _
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 (V.2.1 c))).trans (hf t ht)

theorem single_smul (V : HPlace K F) (o : ℤ) :
    (o • Finsupp.single V (1 : ℤ) : HDiv K F) = Finsupp.single V o := by
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

theorem mem_L_iff (V : HPlace K F) (o : ℤ) (f : F) :
    f ∈ LSp (o • Finsupp.single V (1 : ℤ) : HDiv K F) ↔
      (∀ W t, IsUnif W t → W ≠ V → W.1.valuation f ≤ 1) ∧
        ∀ t, IsUnif V t → V.1.valuation f ≤ V.1.valuation t ^ (-o) := by
  classical
  rw [single_smul, mem_riemannRochSpace_iff_inL₃]
  constructor
  · intro h
    refine ⟨fun W t ht hW => ?_, fun t ht => ?_⟩
    · have := h W t ht
      rwa [Finsupp.single_apply, if_neg (Ne.symm hW), neg_zero, zpow_zero] at this
    · have := h V t ht
      rwa [Finsupp.single_apply, if_pos rfl] at this
  · rintro ⟨h1, h2⟩ W t ht
    by_cases hW : W = V
    · subst hW; rw [Finsupp.single_apply, if_pos rfl]; exact h2 t ht
    · rw [Finsupp.single_apply, if_neg (Ne.symm hW), neg_zero, zpow_zero]; exact h1 W t ht hW

theorem const_of_noPole (hK : IsAlgClosed K) (hF : IsFunField K F) {f : F}
    (h : ∀ W : HPlace K F, W.1.valuation f ≤ 1) : ∃ c : K, f = algebraMap K F c := by
  have := hK
  obtain ⟨-, -, -, hL0, -, -, -⟩ := PadicSections.V.CBaseT_base K F hF
  by_cases ha : IsAlgebraic K f
  · obtain ⟨c, hc⟩ := hF.2.2 f ha; exact ⟨c, hc.symm⟩
  · obtain ⟨W, hW⟩ := exists_pole_of_not_isAlgebraic hL0 ha
    exact absurd (h W) (not_le.2 hW)

theorem le_one_iff {W : HPlace K F} {t : F} (ht : IsUnif W t) (e : ℤ) :
    W.1.valuation t ^ e ≤ 1 ↔ 0 ≤ e := by
  have := zpow_le_iff ht (a := e) (b := 0)
  rwa [zpow_zero] at this

theorem ordIs_of_mem (hK : IsAlgClosed K) (hF : IsFunField K F) {V : HPlace K F} {o : ℤ} {f : F}
    (h1 : f ∈ LSp (o • Finsupp.single V (1 : ℤ) : HDiv K F))
    (h2 : f ∉ LSp ((o - 1) • Finsupp.single V (1 : ℤ) : HDiv K F)) : OrdIs V f (-o) := by
  have := hK
  obtain ⟨-, hu, hdiv, -, -, -, -⟩ := PadicSections.V.CBaseT_base K F hF
  have hf0 : f ≠ 0 := by rintro rfl; exact h2 (Submodule.zero_mem _)
  obtain ⟨E, hE⟩ := hdiv f hf0
  obtain ⟨t, ht⟩ := hu V
  rw [ordIs_iff ht]
  rw [mem_L_iff] at h1 h2
  have hV := h1.2 t ht
  rw [hE V t ht, zpow_le_iff ht] at hV
  have hEV : E V = -o := by
    by_contra hne
    apply h2
    refine ⟨h1.1, fun t' ht' => ?_⟩
    rw [hE V t' ht', zpow_le_iff ht']; omega
  rw [hE V t ht, hEV]

theorem mem_LSp_and_notMem_of_order_of_fdeg (hK : IsAlgClosed K) (hF : IsFunField K F) {g : ℤ} (hg : IsGenus K F g)
    {V : HPlace K F} {o : ℕ} {f : F} (hd : functionDegree₂ K F f = o) (ho : OrdIs V f (-(o : ℤ))) :
    f ∈ LSp ((o : ℤ) • Finsupp.single V (1 : ℤ) : HDiv K F) ∧
      f ∉ LSp (((o : ℤ) - 1) • Finsupp.single V (1 : ℤ) : HDiv K F) := by
  classical
  have := hK
  obtain ⟨-, hu, hdiv, -, -, hd1, -⟩ := PadicSections.V.CBaseT_base K F hF
  have hf0 := ordIs_ne_zero ho
  obtain ⟨E, hE⟩ := hdiv f hf0
  have hEV : E V = -(o : ℤ) := ordIs_unique (ordIs_of_div (hu V) hE) ho
  have hpv : ∀ U, poleDiv E U = max 0 (-(E U)) := fun U => by simp [poleDiv]
  rw [mem_L_iff, mem_L_iff]
  refine ⟨⟨fun W t ht hW => ?_, fun t ht => ?_⟩, fun h => ?_⟩
  · rw [hE W t ht, le_one_iff ht]
    rcases lt_or_ge (E W) 0 with hneg | hok
    swap; · exact hok
    have hle : ∀ U, (Finsupp.single V (o : ℤ) + Finsupp.single W (-(E W)) : HDiv K F) U ≤ poleDiv E U := by
      intro U
      rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply, hpv U]
      by_cases h1 : V = U
      · subst h1
        rw [if_pos rfl, if_neg (fun h => hW h), hEV]
        exact le_max_of_le_right (by omega)
      · rw [if_neg h1]
        by_cases h2 : W = U
        · subst h2; rw [if_pos rfl]; exact le_max_of_le_right (by omega)
        · rw [if_neg h2]; exact le_max_of_le_left (by omega)
    have hdeg := divisor_deg_mono hle
    rw [divisor_deg_add₁₃, divisor_deg_single₇, divisor_deg_single₇, hd1 V, hd1 W] at hdeg
    have h1 : 1 ≤ (poleDiv E).deg := by push_cast at hdeg; omega
    have := fdeg_eq_deg_poleDivisor K F g hK hF hg f (poleDiv E) hf0 ⟨E, hE, rfl⟩ h1
    have h2 : (functionDegree₂ K F f : ℤ) = (poleDiv E).deg := this
    rw [hd] at h2
    push_cast at hdeg; omega
  · rw [hE V t ht, hEV]
  · have := h.2 _ ((hu V).choose_spec)
    rw [hE V _ ((hu V).choose_spec), hEV, zpow_le_iff ((hu V).choose_spec)] at this
    omega

theorem fdeg_eq_of_mem_LSp_of_notMem (hK : IsAlgClosed K) (hF : IsFunField K F) {g : ℤ} (hg : IsGenus K F g)
    {V : HPlace K F} {o : ℕ} {f : F}
    (h1 : f ∈ LSp ((o : ℤ) • Finsupp.single V (1 : ℤ) : HDiv K F))
    (h2 : f ∉ LSp (((o : ℤ) - 1) • Finsupp.single V (1 : ℤ) : HDiv K F)) : functionDegree₂ K F f = o := by
  classical
  have ho := ordIs_of_mem hK hF h1 h2
  have := hK
  obtain ⟨-, hu, hdiv, -, -, hd1, -⟩ := PadicSections.V.CBaseT_base K F hF
  have hf0 := ordIs_ne_zero ho
  obtain ⟨E, hE⟩ := hdiv f hf0
  have hEV : E V = -(o : ℤ) := ordIs_unique (ordIs_of_div (hu V) hE) ho
  rw [mem_L_iff] at h1
  have hW : ∀ W, W ≠ V → 0 ≤ E W := by
    intro W hW
    obtain ⟨t, ht⟩ := hu W
    have := h1.1 W t ht hW
    rwa [hE W t ht, le_one_iff ht] at this
  rcases Nat.eq_zero_or_pos o with h0 | hpos
  · subst h0
    obtain ⟨c, hc⟩ := const_of_noPole hK hF (fun W => by
      obtain ⟨t, ht⟩ := hu W
      rw [hE W t ht, le_one_iff ht]
      by_cases hWV : W = V
      · subst hWV; rw [hEV]; simp
      · exact hW W hWV)
    rw [hc]; exact functionDegree_eq_zero_of_isAlgebraic₂ hF (isAlgebraic_algebraMap c)
  · have hP : poleDiv E = Finsupp.single V (o : ℤ) := by
      ext U
      rw [show poleDiv E U = max 0 (-(E U)) from by simp [poleDiv], Finsupp.single_apply]
      by_cases h : V = U
      · subst h; rw [if_pos rfl, hEV]; omega
      · rw [if_neg h]; have := hW U (Ne.symm h); omega
    have hdg : (poleDiv E).deg = o := by rw [hP, divisor_deg_single₇, hd1 V]; simp
    have := fdeg_eq_deg_poleDivisor K F g hK hF hg f (poleDiv E) hf0 ⟨E, hE, rfl⟩ (by rw [hdg]; omega)
    have h3 : (functionDegree₂ K F f : ℤ) = (poleDiv E).deg := this
    rw [hdg] at h3
    exact_mod_cast h3

theorem linInd {V : HPlace K F} {t : F} (ht : IsUnif V t) {M : ℕ} (w : Fin M → F) (d : Fin M → ℤ)
    (hd : Function.Injective d) (hw : ∀ j, V.1.valuation (w j) = V.1.valuation t ^ d j) :
    LinearIndependent K w := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  obtain ⟨j, hj⟩ := hne
  obtain ⟨j₀, hj₀, hmin⟩ :=
    (Finset.univ.filter (fun j => c j ≠ 0)).exists_min_image d ⟨j, by simp [hj]⟩
  have hj₀' : c j₀ ≠ 0 := by simpa using hj₀
  have := val_sum_min ht w d hd hw c j₀ hj₀' (fun j hj => hmin j (by simp [hj]))
  rw [hc, map_zero] at this
  exact zpow_ne_zero _ (B.Voc_unif_ne_zero V ht) this.symm

theorem span_filter {V : HPlace K F} {t : F} (ht : IsUnif V t) {M : ℕ} (w : Fin M → F) (d : Fin M → ℤ)
    (hd : Function.Injective d) (hw : ∀ j, V.1.valuation (w j) = V.1.valuation t ^ d j) (a : ℤ) {f : F}
    (hf : f ∈ Submodule.span K (Set.range w)) (hfa : V.1.valuation f ≤ V.1.valuation t ^ (-a)) :
    f ∈ Submodule.span K (w '' {j | -a ≤ d j}) := by
  classical
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hf
  have hz : ∀ j, d j < -a → c j = 0 := by
    intro j hj
    by_contra hcj
    obtain ⟨j₀, hj₀, hmin⟩ :=
      (Finset.univ.filter (fun j => c j ≠ 0)).exists_min_image d ⟨j, by simp [hcj]⟩
    have hj₀' : c j₀ ≠ 0 := by simpa using hj₀
    have hv := val_sum_min ht w d hd hw c j₀ hj₀' (fun j hj => hmin j (by simp [hj]))
    rw [hv, zpow_le_iff ht] at hfa
    have := hmin j (by simp [hcj])
    omega
  refine Submodule.sum_mem _ (fun j _ => ?_)
  by_cases hj : -a ≤ d j
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  · rw [hz j (lt_of_not_ge hj), zero_smul]; exact Submodule.zero_mem _

theorem exists_poleOrder_riemannRochSpace_of_mem (hK : IsAlgClosed K) (hF : IsFunField K F) {V : HPlace K F} {e : ℕ} {f : F} {d : ℤ}
    (h : f ∈ LSp ((e : ℤ) • Finsupp.single V (1 : ℤ) : HDiv K F)) (hd : OrdIs V f d) :
    ∃ o : ℕ, d = -(o : ℤ) ∧ o ≤ e ∧ f ∈ LSp ((o : ℤ) • Finsupp.single V (1 : ℤ) : HDiv K F) ∧
      f ∉ LSp (((o : ℤ) - 1) • Finsupp.single V (1 : ℤ) : HDiv K F) := by
  have := hK
  obtain ⟨-, hu, -, -, -, -, -⟩ := PadicSections.V.CBaseT_base K F hF
  obtain ⟨t, ht⟩ := hu V
  have hv : V.1.valuation f = V.1.valuation t ^ d := (ordIs_iff ht f d).1 hd
  rw [mem_L_iff] at h
  have hVe := h.2 t ht
  rw [hv, zpow_le_iff ht] at hVe
  have hd0 : d ≤ 0 := by
    by_contra hpos
    obtain ⟨c, hc⟩ := const_of_noPole hK hF (fun W => by
      by_cases hWV : W = V
      · subst hWV; rw [hv, le_one_iff ht]; omega
      · obtain ⟨t', ht'⟩ := hu W; exact h.1 W t' ht' hWV)
    have hc0 : c ≠ 0 := by rintro rfl; exact ordIs_ne_zero hd (by rw [hc, map_zero])
    rw [hc, val_const V hc0] at hv
    have h1 : V.1.valuation t ^ d = V.1.valuation t ^ (0 : ℤ) := by rw [← hv, zpow_zero]
    have := zpow_inj ht h1
    omega
  refine ⟨(-d).toNat, by omega, by omega, ?_, ?_⟩
  · rw [mem_L_iff]
    refine ⟨h.1, fun t' ht' => ?_⟩
    rw [(ordIs_iff ht' f d).1 hd]
    apply le_of_eq; congr 1; omega
  · intro h'
    rw [mem_L_iff] at h'
    have := h'.2 t ht
    rw [hv, zpow_le_iff ht] at this
    omega

theorem span_eq (hK : IsAlgClosed K) (hF : IsFunField K F) {g : ℤ} (hg : IsGenus K F g) {V : HPlace K F}
    {M : ℕ} (Y : Fin M → F) (od : Fin M → ℕ) (hod : Function.Injective od) {e : ℕ}
    (hY : ∀ j, Y j ∈ LSp ((od j : ℤ) • Finsupp.single V (1 : ℤ) : HDiv K F) ∧
      Y j ∉ LSp (((od j : ℤ) - 1) • Finsupp.single V (1 : ℤ) : HDiv K F))
    (hle : ∀ j, od j ≤ e) (hM : (M : ℤ) = e + 1 - g) (hge : 2 * g - 1 ≤ e) :
    Submodule.span K (Set.range Y) = LSp ((e : ℤ) • Finsupp.single V (1 : ℤ) : HDiv K F) := by
  have := hK
  obtain ⟨-, hu, -, -, -, hd1, -⟩ := PadicSections.V.CBaseT_base K F hF
  obtain ⟨t, ht⟩ := hu V
  have hsub : Submodule.span K (Set.range Y) ≤ LSp ((e : ℤ) • Finsupp.single V (1 : ℤ) : HDiv K F) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have h1 := (mem_L_iff _ _ _).1 (hY j).1
    exact (mem_L_iff _ _ _).2 ⟨h1.1, fun t' ht' =>
      (h1.2 t' ht').trans ((zpow_le_iff ht').2 (by have := hle j; omega))⟩
  have hind : LinearIndependent K Y := linInd ht Y (fun j => -(od j : ℤ))
    (fun a b hab => hod (by simpa using hab))
    (fun j => (ordIs_iff ht _ _).1 (ordIs_of_mem hK hF (hY j).1 (hY j).2))
  have := (hg.1 ((e : ℤ) • Finsupp.single V (1 : ℤ))).1
  have hdeg : HDiv.deg ((e : ℤ) • Finsupp.single V (1 : ℤ) : HDiv K F) = e := by
    rw [single_smul, divisor_deg_single₇, hd1 V]; simp
  have hrr := riemannRochLargeDegree_holds K F hK hF g hg ((e : ℤ) • Finsupp.single V (1 : ℤ)) (by rw [hdeg]; exact hge)
  rw [hdeg] at hrr
  apply Submodule.eq_of_le_of_finrank_eq hsub
  rw [finrank_span_eq_card hind, Fintype.card_fin]
  exact_mod_cast hM.trans hrr.symm

theorem mem_riemannRochSpace_of_poleOrderBounded {n : ℕ} (S : Fin n → HPlace K F) (c₀ : Fin n) (e₀ e₁ : ℕ) {f : F}
    (h1 : f ∈ LSp ((e₁ : ℤ) • ∑ c, Finsupp.single (S c) (1 : ℤ) : HDiv K F))
    (h2 : ∀ c, f ∈ PoleOrderBoundedSubmodule (S c) (if c = c₀ then (e₀ : ℤ) else 0)) :
    f ∈ LSp ((e₀ : ℤ) • Finsupp.single (S c₀) (1 : ℤ) : HDiv K F) := by
  classical
  rw [mem_L_iff]
  refine ⟨fun W t ht hW => ?_, fun t ht => ?_⟩
  · by_cases hc : ∃ c, S c = W
    · obtain ⟨c, rfl⟩ := hc
      have hne : c ≠ c₀ := fun h => hW (by rw [h])
      have := h2 c t ht
      rwa [if_neg hne, neg_zero, zpow_zero] at this
    · push Not at hc
      have := (mem_riemannRochSpace_iff_inL₃.1 h1) W t ht
      have h0 : ((e₁ : ℤ) • ∑ c, Finsupp.single (S c) (1 : ℤ) : HDiv K F) W = 0 := by
        simp [hc]
      rwa [h0, neg_zero, zpow_zero] at this
  · have := h2 c₀ t ht
    rwa [if_pos rfl] at this

end OnePlaceRiemannRochSpace
end G
end PadicSections
