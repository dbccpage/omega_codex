import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.Statements

universe u

namespace PadicSections
namespace O
open PadicSections.B

def PlaceHasUniformizer₂ : Prop :=
  ∀ (k F : Type u) [Field k] [Field F] [Algebra k F] [IsAlgClosed k], IsFunField k F →
    ∀ V : HPlace k F, ∃ t : F, IsUnif V t

def PlaceResidueFieldConstant : Prop :=
  ∀ (k F : Type u) [Field k] [Field F] [Algebra k F] [IsAlgClosed k], IsFunField k F →
    ∀ (V : HPlace k F) (z : F), z ∈ V.1 → ∃ c : k, V.1.valuation (z - algebraMap k F c) < 1

def FunctionZerosFinite : Prop :=
  ∀ (k F : Type u) [Field k] [Field F] [Algebra k F] [IsAlgClosed k], IsFunField k F →
    ∀ f : F, f ≠ 0 → {V : HPlace k F | V.1.valuation f < 1}.Finite

def FunctionFieldImperfect : Prop :=
  ∀ (q : ℕ) (k F : Type u) [Field k] [Field F] [Algebra k F] [IsAlgClosed k] [CharP k q],
    q.Prime → IsFunField k F → ∃ x : F, ∀ y : F, y ^ q ≠ x

section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem valuation_algebraMap_eq_one_of_ne_zero₈ (V : HPlace k F) {c : k} (hc : c ≠ 0) :
    V.1.valuation (algebraMap k F c) = 1 := by
  have h1 : V.1.valuation (algebraMap k F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 : V.1.valuation (algebraMap k F c)⁻¹ ≤ 1 := by
    rw [← map_inv₀]; exact (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
  have ha : algebraMap k F c ≠ 0 := (map_ne_zero _).2 hc
  refine le_antisymm h1 ?_
  by_contra hlt
  push Not at hlt
  have h3 := mul_le_mul' (le_refl (V.1.valuation (algebraMap k F c))) h2
  rw [← map_mul, mul_inv_cancel₀ ha, map_one, mul_one] at h3
  exact absurd h3 (not_le.2 hlt)

theorem strictAnti_valuation_uniformizer_zpow (V : HPlace k F) {t : F} (ht : IsUnif V t) :
    StrictAnti fun n : ℤ => V.1.valuation t ^ n :=
  zpow_right_strictAnti₀ (zero_lt_iff.2 (Voc_unif_ne_zero V ht)) ht.1

theorem eq_or_eq_of_single_add_single_eq {α : Type*} (a b c d : α)
    (h : Finsupp.single a (1 : ℤ) + Finsupp.single b 1 = Finsupp.single c 1 + Finsupp.single d 1) :
    c = b ∨ d = b := by
  classical
  have h1 := congrArg (fun D => D b) h
  simp only [Finsupp.add_apply, Finsupp.single_apply, if_pos] at h1
  by_cases hc : c = b
  · exact Or.inl hc
  by_cases hd : d = b
  · exact Or.inr hd
  rw [if_neg hc, if_neg hd] at h1
  split_ifs at h1 <;> omega

theorem place_deg_le_one_of_residue_const (hR : ∀ (V : HPlace k F) (z : F), z ∈ V.1 →
      ∃ c : k, V.1.valuation (z - algebraMap k F c) < 1) (V : HPlace k F) : V.deg ≤ 1 := by
  unfold HPlace.deg
  have h1 : (1 : F) ∈ V.ring := V.1.one_mem
  refine finrank_le_one (Submodule.Quotient.mk ⟨1, h1⟩) ?_
  intro w
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  obtain ⟨c, hc⟩ := hR V z hz
  refine ⟨c, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
  change V.1.valuation (c • (1 : F) - z) < 1
  rw [← Algebra.algebraMap_eq_smul_one, Valuation.map_sub_swap]
  exact hc

theorem deg_single_add_single_le_two (hR : ∀ (V : HPlace k F) (z : F), z ∈ V.1 →
      ∃ c : k, V.1.valuation (z - algebraMap k F c) < 1) (a b : HPlace k F) :
    HDiv.deg (Finsupp.single a (1 : ℤ) + Finsupp.single b 1 : HDiv k F) ≤ 2 := by
  have e : ∀ V : HPlace k F, HDiv.deg (Finsupp.single V (1 : ℤ) : HDiv k F) = (V.deg : ℤ) := by
    intro V
    unfold HDiv.deg
    rw [Finsupp.sum_single_index (by simp), one_mul]
  have hadd : HDiv.deg (Finsupp.single a (1 : ℤ) + Finsupp.single b 1 : HDiv k F) =
      degHom k F (Finsupp.single a 1) + degHom k F (Finsupp.single b 1) :=
    map_add (degHom k F) _ _
  rw [hadd]
  change HDiv.deg (Finsupp.single a (1 : ℤ) : HDiv k F) + HDiv.deg (Finsupp.single b (1 : ℤ) : HDiv k F) ≤ 2
  rw [e, e]
  have := place_deg_le_one_of_residue_const hR a
  have := place_deg_le_one_of_residue_const hR b
  omega

end

section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem effective_eq_of_deg_le_two_of_sub_mem_prin (hU : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) {g : ℤ} (hg : IsGenus k F g)
    (hN : NoFunctionDegreeLeTwo k F) (D D' : HDiv k F) (hD : ∀ V, 0 ≤ D V) (hD' : ∀ V, 0 ≤ D' V)
    (hdeg : D.deg ≤ 2) (h : D' - D ∈ Prin k F) : D = D' := by
  obtain ⟨f, hf0, hfD⟩ := h
  by_contra hne
  have hfL : f ∈ LSp D := by
    refine Submodule.subset_span ?_
    intro V t ht
    rw [hfD V t ht]
    refine (strictAnti_valuation_uniformizer_zpow V ht).antitone ?_
    have := hD' V
    simp only [Finsupp.sub_apply]
    omega
  have h1L : (1 : F) ∈ LSp D := by
    refine Submodule.subset_span ?_
    intro V t ht
    rw [map_one, ← zpow_zero (V.1.valuation t)]
    refine (strictAnti_valuation_uniformizer_zpow V ht).antitone ?_
    have := hD V
    omega
  have hfc : ∀ c : k, f ≠ algebraMap k F c := by
    intro c hc
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hf0 (by rw [hc, map_zero])
    apply hne
    ext V
    obtain ⟨t, ht⟩ := hU V
    have e := hfD V t ht
    rw [hc, valuation_algebraMap_eq_one_of_ne_zero₈ V hc0, ← zpow_zero (V.1.valuation t)] at e
    have e2 := (strictAnti_valuation_uniformizer_zpow V ht).injective e
    simp only [Finsupp.sub_apply] at e2
    omega
  have : FiniteDimensional k (LSp D) := (hg.1 D).1
  have hli : LinearIndependent k ![(⟨1, h1L⟩ : LSp D), ⟨f, hfL⟩] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have e : s • (1 : F) + t • f = 0 := by
      have := congrArg Subtype.val hst
      simpa using this
    rw [Algebra.smul_def, Algebra.smul_def, mul_one] at e
    have ht0 : t = 0 := by
      by_contra ht0
      have hat : algebraMap k F t ≠ 0 := (map_ne_zero _).2 ht0
      apply hfc (-s / t)
      rw [map_div₀, map_neg, eq_div_iff hat]
      linear_combination e
    subst ht0
    refine ⟨?_, rfl⟩
    rw [map_zero, zero_mul, add_zero] at e
    exact (map_eq_zero_iff _ (algebraMap k F).injective).1 e
  have h2 := hli.fintype_card_le_finrank
  have h3 := hN D hD hdeg
  simp at h2
  omega

theorem finite_fixed_places_of_map_ne_pow (hR : ∀ (V : HPlace k F) (z : F), z ∈ V.1 →
      ∃ c : k, V.1.valuation (z - algebraMap k F c) < 1)
    (hZ : ∀ f : F, f ≠ 0 → {V : HPlace k F | V.1.valuation f < 1}.Finite)
    (q : ℕ) [Fact q.Prime] [CharP F q] (β : ConstantPreservingAut₃ k F) (κ : ℕ)
    (hβ : ∀ c : k, β.σ (algebraMap k F c) = algebraMap k F (c ^ (q ^ κ)))
    (z : F) (hz : β.σ z ≠ z ^ (q ^ κ)) : {V : HPlace k F | HPlace.push β V = V}.Finite := by
  have hqk : q ^ κ ≠ 0 := pow_ne_zero _ (Fact.out : q.Prime).ne_zero
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hz (by rw [map_zero, zero_pow hqk])
  have hw : β.σ z - z ^ (q ^ κ) ≠ 0 := sub_ne_zero.2 hz
  refine ((hZ z⁻¹ (inv_ne_zero hz0)).union (hZ _ hw)).subset ?_
  intro V hV
  simp only [Set.mem_ofPred_eq] at hV
  by_cases hzV : z ∈ V.1
  · right
    obtain ⟨c, hc⟩ := hR V z hzV
    set m := z - algebraMap k F c with hm
    have hzm : z = algebraMap k F c + m := by rw [hm]; ring
    have hbm : V.1.valuation (β.σ m) < 1 := by
      have h := (HPlace.push_lt_iff β V (β.σ m) 1).2 (by simpa using hc)
      rw [hV] at h
      simpa using h
    have hmq : V.1.valuation (m ^ (q ^ κ)) < 1 := by
      rw [map_pow]
      exact pow_lt_one₀ zero_le hc hqk
    have hwe : β.σ z - z ^ (q ^ κ) = β.σ m - m ^ (q ^ κ) := by
      rw [hzm, map_add, add_pow_char_pow, hβ, map_pow]
      ring
    show V.1.valuation (β.σ z - z ^ (q ^ κ)) < 1
    rw [hwe]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hbm hmq)
  · left
    show V.1.valuation z⁻¹ < 1
    have h1 : 1 < V.1.valuation z := by
      rw [← not_le, V.1.valuation_le_one_iff]; exact hzV
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ h1

end

theorem single_one_add_single_one_apply_nonneg {α : Type*} (a b : α) (W : α) :
    0 ≤ ((Finsupp.single a (1 : ℤ) + Finsupp.single b 1 : α →₀ ℤ) W) := by
  classical
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  split_ifs <;> norm_num

theorem TExFib_of (hU : PlaceHasUniformizer₂.{u}) (hR : PlaceResidueFieldConstant.{u}) (hZ : FunctionZerosFinite.{u})
    (hP : FunctionFieldImperfect.{u}) : DifferenceClassFibresFinite.{u} := by
  intro q k F _ _ _ _ _ hq hF g hg _ hN β κ hβ hx C
  have : Fact q.Prime := ⟨hq⟩
  have : CharP F q := charP_of_injective_algebraMap (algebraMap k F).injective q
  have hR' := hR k F hF
  obtain ⟨z, hz⟩ : ∃ z : F, β.σ z ≠ z ^ (q ^ κ) := by
    rcases Nat.eq_zero_or_pos κ with h0 | hκ
    · obtain ⟨x, hx⟩ := hx
      exact ⟨x, by rw [h0, pow_zero, pow_one]; exact hx⟩
    · obtain ⟨x, hx⟩ := hP q k F hq hF
      by_contra hall
      push Not at hall
      apply hx ((β.σ.symm x) ^ (q ^ (κ - 1)))
      rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hκ, ← hall, RingEquiv.apply_symm_apply]
  have hfix := finite_fixed_places_of_map_ne_pow hR' (hZ k F hF) q β κ hβ z hz
  set S := {V : HPlace k F |
    Finsupp.single (HPlace.push β V) 1 - Finsupp.single V 1 - C ∈ Prin k F} with hS
  rcases S.eq_empty_or_nonempty with he | ⟨V0, hV0⟩
  · rw [he]; exact Set.finite_empty
  refine (hfix.insert V0).subset ?_
  intro V hV
  have hmem : (Finsupp.single (HPlace.push β V) (1 : ℤ) + Finsupp.single V0 1) -
      (Finsupp.single (HPlace.push β V0) 1 + Finsupp.single V 1) ∈ Prin k F := by
    have := (Prin k F).sub_mem hV hV0
    convert this using 1
    abel
  have heq := effective_eq_of_deg_le_two_of_sub_mem_prin (hU k F hF) hg hN _ _ (fun W => single_one_add_single_one_apply_nonneg _ _ W) (fun W => single_one_add_single_one_apply_nonneg _ _ W)
    (deg_single_add_single_le_two hR' _ _) hmem
  rcases eq_or_eq_of_single_add_single_eq _ _ _ _ heq with h | h
  · exact Or.inr h
  · exact Or.inl h.symm

end O
end PadicSections
