import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PoleNumbers.PoleOrders

noncomputable section

namespace PadicSections
namespace G
namespace PoleOrderDivisor

open B PoleOrderAtPlace

set_option linter.unusedSectionVars false

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

theorem isDivOf_mul {f h : F} {E E' : HDiv k F} (hf : IsDivOf k F f E) (hh : IsDivOf k F h E') :
    IsDivOf k F (f * h) (E + E') := fun V t ht => by
  rw [map_mul, hf V t ht, hh V t ht, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]

theorem mem_iff_div (hF : IsFunField k F) {D E : HDiv k F} {f : F} (hf : IsDivOf k F f E) :
    f ∈ LSp D ↔ ∀ V, -(D V) ≤ E V := by
  obtain ⟨-, hu, -⟩ := PadicSections.V.CBaseT_base k F hF
  rw [mem_riemannRochSpace_iff_inL₃]
  constructor
  · intro h V
    obtain ⟨t, ht⟩ := hu V
    have := h V t ht
    rwa [hf V t ht, PadicSections.G.ResidueValueDivisor.zpow_unif_le_iff ht] at this
  · intro h V t ht
    rw [hf V t ht, PadicSections.G.ResidueValueDivisor.zpow_unif_le_iff ht]
    exact h V

theorem poleEx_iff (hF : IsFunField k F) {c : HPlace k F} {j : ℕ} {f : F} {E : HDiv k F}
    (hf : IsDivOf k F f E) : HR.PoleEx c j f ↔ E c = -(j : ℤ) ∧ ∀ V, V ≠ c → 0 ≤ E V := by
  unfold HR.PoleEx
  rw [mem_iff_div hF hf, mem_iff_div hF hf]
  simp only [smul_single_apply]
  constructor
  · rintro ⟨h1, h2⟩
    have hV : ∀ V, V ≠ c → 0 ≤ E V := fun V hV => by
      have := h1 V; rwa [if_neg (Ne.symm hV), neg_zero] at this
    refine ⟨?_, hV⟩
    have hc := h1 c
    rw [if_pos rfl] at hc
    by_contra hne
    apply h2
    intro V
    by_cases hcV : c = V
    · subst hcV; rw [if_pos rfl]; omega
    · rw [if_neg hcV, neg_zero]; exact hV V (Ne.symm hcV)
  · rintro ⟨hc, hV⟩
    refine ⟨fun V => ?_, fun h => ?_⟩
    · by_cases hcV : c = V
      · subst hcV; rw [if_pos rfl]; omega
      · rw [if_neg hcV, neg_zero]; exact hV V (Ne.symm hcV)
    · have := h c
      rw [if_pos rfl] at this
      omega

theorem poleEx_mul (hF : IsFunField k F) {c : HPlace k F} {i j : ℕ} {f h : F}
    (hf : HR.PoleEx c i f) (hh : HR.PoleEx c j h) : HR.PoleEx c (i + j) (f * h) := by
  obtain ⟨-, -, hdiv, -⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨E, hE⟩ := hdiv f (poleEx_ne_zero hf)
  obtain ⟨E', hE'⟩ := hdiv h (poleEx_ne_zero hh)
  have h1 := (poleEx_iff hF hE).1 hf
  have h2 := (poleEx_iff hF hE').1 hh
  refine (poleEx_iff hF (isDivOf_mul hE hE')).2 ⟨?_, fun V hV => ?_⟩
  · rw [Finsupp.add_apply, h1.1, h2.1]; push_cast; ring
  · rw [Finsupp.add_apply]; exact add_nonneg (h1.2 V hV) (h2.2 V hV)

theorem exists_poleEx (hF : IsFunField k F) {c : HPlace k F} {n : ℤ} {f : F}
    (hf : f ∈ LSp (PlaceMultipleDivisor₄ c n)) (h0 : f ≠ 0) (hreg : f ∉ LSp (PlaceMultipleDivisor₄ c (-1))) :
    ∃ j : ℕ, (j : ℤ) ≤ n ∧ HR.PoleEx c j f := by
  obtain ⟨-, -, hdiv, -⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨E, hE⟩ := hdiv f h0
  have hm := (mem_iff_div hF hE).1 hf
  simp only [smul_single_apply] at hm
  have hc := hm c
  rw [if_pos rfl] at hc
  have hV : ∀ V, V ≠ c → 0 ≤ E V := fun V hV => by
    have := hm V; rwa [if_neg (Ne.symm hV), neg_zero] at this
  have hneg : E c ≤ 0 := by
    by_contra hpos
    apply hreg
    refine (mem_iff_div hF hE).2 fun V => ?_
    simp only [smul_single_apply]
    by_cases hcV : c = V
    · subst hcV; rw [if_pos rfl]; omega
    · rw [if_neg hcV, neg_zero]; exact hV V (Ne.symm hcV)
  refine ⟨(-E c).toNat, by omega, (poleEx_iff hF hE).2 ⟨by omega, hV⟩⟩

theorem val_const (V : HPlace k F) {a : k} (ha : a ≠ 0) : V.1.valuation (algebraMap k F a) = 1 := by
  have h1 : V.1.valuation (algebraMap k F a) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 a)
  have h2 : V.1.valuation (algebraMap k F a⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 a⁻¹)
  have h3 : V.1.valuation (algebraMap k F a) * V.1.valuation (algebraMap k F a⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ ha, map_one, map_one]
  by_contra hne
  have hlt : V.1.valuation (algebraMap k F a) < 1 := lt_of_le_of_ne h1 hne
  have : V.1.valuation (algebraMap k F a) * V.1.valuation (algebraMap k F a⁻¹) < 1 :=
    mul_lt_one_of_lt_of_le hlt h2
  rw [h3] at this
  exact lt_irrefl _ this

theorem one_mem_zero (hF : IsFunField k F) : (1 : F) ∈ LSp (0 : HDiv k F) :=
  (mem_iff_div hF (E := 0) (fun V t ht => by simp)).2 (fun V => by simp)

theorem const_of_mem_zero (hF : IsFunField k F) {f : F} (hf : f ∈ LSp (0 : HDiv k F)) :
    ∃ a : k, f = algebraMap k F a := by
  obtain ⟨-, -, -, h1, -⟩ := PadicSections.V.CBaseT_base k F hF
  have hv : (⟨1, one_mem_zero hF⟩ : LSp (0 : HDiv k F)) ≠ 0 := fun h => one_ne_zero (congrArg Subtype.val h)
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' _ hv).1 h1 ⟨f, hf⟩
  refine ⟨a, ?_⟩
  have := congrArg Subtype.val ha
  simp only [SetLike.val_smul] at this
  rw [← this, Algebra.smul_def, mul_one]

theorem riemannRochSpace_neg_one (hF : IsFunField k F) (c : HPlace k F) {f : F} (hf : f ∈ LSp (PlaceMultipleDivisor₄ c (-1))) : f = 0 := by
  by_contra h0
  obtain ⟨-, hu, hdiv, -⟩ := PadicSections.V.CBaseT_base k F hF
  have hf0 : f ∈ LSp (0 : HDiv k F) := by
    have := mono c (show (-1 : ℤ) ≤ 0 by omega) hf
    rwa [PlaceMultipleDivisor₄, zero_smul] at this
  obtain ⟨a, rfl⟩ := const_of_mem_zero hF hf0
  have ha : a ≠ 0 := by rintro rfl; exact h0 (map_zero _)
  obtain ⟨E, hE⟩ := hdiv _ h0
  have hm := (mem_iff_div hF hE).1 hf c
  rw [smul_single_apply, if_pos rfl] at hm
  obtain ⟨t, ht⟩ := hu c
  have h1 := hE c t ht
  rw [val_const c ha, ← zpow_zero (c.1.valuation t)] at h1
  have := PadicSections.G.ResidueValueDivisor.zpow_unif_inj ht h1
  omega

end PoleOrderDivisor
end G
end PadicSections
