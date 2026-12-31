import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverFibres.Automorphism
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverFibres.LocalPoleBound

namespace PadicSections
namespace G

open PadicSections.B

theorem sum_primitiveRoot_inv_mul_pow_eq_ite {K : Type} [Field K] {l : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ l) {i i' : ℕ}
    (hi : i < l) (hi' : i' < l) :
    ∑ j ∈ Finset.range l, ((ζ ^ i)⁻¹ * ζ ^ i') ^ j = if i' = i then (l : K) else 0 := by
  have hl : 0 < l := lt_of_le_of_lt (Nat.zero_le _) hi
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hl.ne'
  split_ifs with h
  · subst h
    rw [inv_mul_cancel₀ (pow_ne_zero _ hζ0)]
    simp
  · have hμ : (ζ ^ i)⁻¹ * ζ ^ i' ≠ 1 := by
      intro h1
      have : ζ ^ i' = ζ ^ i := by
        rw [inv_mul_eq_one₀ (pow_ne_zero _ hζ0)] at h1; exact h1.symm
      exact h (hζ.pow_inj hi' hi this)
    rw [geom_sum_eq hμ]
    have : ((ζ ^ i)⁻¹ * ζ ^ i') ^ l = 1 := by
      rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm i l, mul_comm i' l, pow_mul, pow_mul,
        hζ.pow_eq_one]
      simp
    rw [this, sub_self, zero_div]

variable {k F F₁ : Type} [Field k] [Field F] [Field F₁] [Algebra k F] [Algebra F F₁] [Algebra k F₁]
  [IsScalarTower k F F₁]

theorem exists_eq_const_of_valuation_le_one (hL0 : Module.finrank k (LSp (0 : HDiv k F₁)) = 1) {z : F₁}
    (hz : ∀ W : HPlace k F₁, W.1.valuation z ≤ 1) : ∃ c : k, z = algebraMap k F₁ c := by
  have hmem : ∀ w : F₁, (∀ W : HPlace k F₁, W.1.valuation w ≤ 1) → w ∈ LSp (0 : HDiv k F₁) :=
    fun w hw => Submodule.subset_span (fun W t _ => by simpa using hw W)
  have h1 : (⟨1, hmem 1 (fun W => by simp)⟩ : LSp (0 : HDiv k F₁)) ≠ 0 := by
    intro h; have := congrArg Subtype.val h; simp at this
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ h1).1 hL0 ⟨z, hmem z hz⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simp only [SetLike.val_smul] at this
  rw [← this, Algebra.smul_def, mul_one]


theorem pow_ne_of_reduced_divisor (hu : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
    (hdiv : ∀ x : F, x ≠ 0 → ∃ D : HDiv k F, IsDivOf k F x D) {l : ℕ} (hl : l.Prime) {f : F}
    {E : HDiv k F} (hE : IsDivOf k F f E) (hred : IsReducedDivisor E) (hE0 : E ≠ 0) :
    ∀ b : F, b ^ l ≠ f := by
  intro b hb
  obtain ⟨V, hV⟩ : ∃ V, E V ≠ 0 := by
    by_contra h; push Not at h; exact hE0 (Finsupp.ext h)
  obtain ⟨t, ht⟩ := hu V
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_pow hl.ne_zero] at hb
    have h := hE V t ht
    rw [← hb, map_zero] at h
    exact zpow_ne_zero _ (Voc_unif_ne_zero V ht) h.symm
  obtain ⟨Db, hDb⟩ := hdiv b hb0
  have h := hE V t ht
  rw [← hb, map_pow, hDb V t ht, ← zpow_natCast, ← zpow_mul] at h
  have h2 := valuation_unif_zpow_inj₂ ht h
  have hs : E V = 1 ∨ E V = -1 := by
    rcases hred V with h3 | h3 | h3
    · exact Or.inr h3
    · exact absurd h3 hV
    · exact Or.inl h3
  exact false_of_mul_prime_eq_one_or_neg_one hl hs h2

theorem exists_eq_const_add_const_mul_of_valuation_le_max (hu : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
    (hu₁ : ∀ W : HPlace k F₁, ∃ t : F₁, IsUnif W t)
    (hdiv : ∀ x : F, x ≠ 0 → ∃ D : HDiv k F, IsDivOf k F x D)
    (hdiv₁ : ∀ x : F₁, x ≠ 0 → ∃ D : HDiv k F₁, IsDivOf k F₁ x D)
    (hL0 : Module.finrank k (LSp (0 : HDiv k F₁)) = 1) [Nonempty (HPlace k F)]
    {l : ℕ} (hl : l.Prime) (hlk : (l : k) ≠ 0) {ζ : k} (hζ : IsPrimitiveRoot ζ l)
    {f : F} {y : F₁} (hy : y ^ l = algebraMap F F₁ f) (hdim : Module.finrank F F₁ = l)
    {E : HDiv k F} (hE : IsDivOf k F f E) (hred : IsReducedDivisor E) (hE0 : E ≠ 0) {x : F₁}
    (hx : ∀ W : HPlace k F₁, W.1.valuation x ≤ max 1 (W.1.valuation y)) :
    ∃ a b : k, x = algebraMap k F₁ a + algebraMap k F₁ b * y := by
  classical
  have hf' := pow_ne_of_reduced_divisor hu hdiv hl hE hred hE0
  have hadj := adjoin_kummerRoot_eq_top_of_finrank hl hy hf' hdim
  set ζ₁ := algebraMap k F₁ ζ with hζ₁def
  have hζ₁ : IsPrimitiveRoot ζ₁ l := hζ.map_of_injective (algebraMap k F₁).injective
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hl.ne_zero
  obtain ⟨σ, hσ⟩ := exists_algEquiv_apply_eq_rootOfUnity_mul hl hy hf' hdim (ζ := ζ₁) hζ₁.pow_eq_one
  obtain ⟨g, hg⟩ := kummer_exists_eq_sum_mul_pow hl hy hf' hdim x
  let c : ℕ → F₁ := fun i => algebraMap F F₁ (g i) * y ^ i
  have hpow : ∀ j, (σ ^ j) x = ∑ i ∈ Finset.range l, (ζ₁ ^ i) ^ j * c i := by
    intro j
    rw [hg, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, AlgEquiv.commutes, map_pow, kummerAut_pow_apply_generator σ hσ j]
    simp only [c]; ring
  have hfour : ∀ i < l, ∑ j ∈ Finset.range l, ((ζ₁ ^ i)⁻¹) ^ j * (σ ^ j) x = (l : F₁) * c i := by
    intro i hi
    simp_rw [hpow, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ i' ∈ Finset.range l, ∑ j ∈ Finset.range l, ((ζ₁ ^ i)⁻¹) ^ j * ((ζ₁ ^ i') ^ j * c i')
        = (if i' = i then (l : F₁) else 0) * c i' := by
      intro i' hi'
      rw [← sum_primitiveRoot_inv_mul_pow_eq_ite hζ₁ hi (Finset.mem_range.1 hi'), Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow]; ring
    rw [Finset.sum_congr rfl this]
    simp [Finset.mem_range.2 hi]
  have hbi : ∀ i < l, ∀ W : HPlace k F₁, W.1.valuation (c i) ≤ max 1 (W.1.valuation y) := by
    intro i hi W
    have h1 : W.1.valuation ((l : F₁) * c i) ≤ max 1 (W.1.valuation y) := by
      rw [← hfour i hi]
      refine Valuation.map_sum_le _ fun j _ => ?_
      rw [map_mul]
      refine le_trans (mul_le_of_le_one_left' ?_) (valuation_kummerAut_pow_le_max_one σ hζ0 hσ hx j W)
      rw [show ((ζ₁ ^ i)⁻¹) ^ j = algebraMap k F₁ (((ζ ^ i)⁻¹) ^ j) by rw [hζ₁def]; simp]
      exact (ValuationSubring.valuation_le_one_iff _ _).2 (W.2.1 _)
    rwa [map_mul, ← map_natCast (algebraMap k F₁), cover_valuation_const_eq_one W hlk, one_mul] at h1
  have hloc := fun i (hi : i < l) => valuation_coeff_le_one_of_mul_pow_le_max hu hu₁ hdiv hdiv₁ hl hy hadj hE hred hi (hbi i hi)
  obtain ⟨W₀, hW₀⟩ : ∃ W : HPlace k F₁, 1 < W.1.valuation y := by
    by_contra h
    push Not at h
    obtain ⟨c0, hc0⟩ := exists_eq_const_of_valuation_le_one hL0 h
    have hfc : f = algebraMap k F (c0 ^ l) := by
      apply (algebraMap F F₁).injective
      rw [← hy, hc0, ← map_pow, IsScalarTower.algebraMap_apply k F F₁]
    by_cases hc00 : c0 = 0
    · rw [hc00, zero_pow hl.ne_zero, map_zero] at hfc
      exact ne_zero_of_isDivOf₃ hu hE hfc
    · have h0 : IsDivOf k F f 0 := by rw [hfc]; exact isDivOf_algebraMap_zero₃ (pow_ne_zero _ hc00)
      exact hE0 (isDivOf_unique₄ hu hE h0)
  have hzero : ∀ i < l, 2 ≤ i → c i = 0 := by
    intro i hi h2
    obtain ⟨ci, hci⟩ := exists_eq_const_of_valuation_le_one hL0 (fun W => (hloc i hi W).1)
    have hlt := (hloc i hi W₀).2 h2 hW₀
    by_cases hci0 : ci = 0
    · simp only [c, hci, hci0, map_zero, zero_mul]
    · rw [hci, cover_valuation_const_eq_one W₀ hci0] at hlt
      exact absurd hlt (lt_irrefl 1)
  obtain ⟨a, ha⟩ := exists_eq_const_of_valuation_le_one hL0 (fun W => (hloc 0 hl.pos W).1)
  obtain ⟨b, hb⟩ := exists_eq_const_of_valuation_le_one hL0 (fun W => (hloc 1 hl.one_lt W).1)
  refine ⟨a, b, ?_⟩
  have hsub : Finset.range 2 ⊆ Finset.range l := Finset.range_subset_range.2 hl.two_le
  rw [hg, ← Finset.sum_subset hsub (fun i hi hi2 => hzero i (Finset.mem_range.1 hi)
    (by simp at hi2; omega))]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  show algebraMap F F₁ (g 0) * y ^ 0 + algebraMap F F₁ (g 1) * y ^ 1 = _
  rw [pow_zero, mul_one, pow_one, ha, hb]

end G
end PadicSections
