import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.DescentOfClasses

universe u

namespace PadicSections
namespace V

open B

section DescPA

variable {K k F₀ F : Type u} [Field K] [Field k] [Field F₀] [Field F] [Algebra K k]
  [Algebra k F] [Algebra F₀ F] [Algebra K F₀] [Algebra K F] [IsScalarTower K k F]
  [IsScalarTower K F₀ F]

theorem CPDescP_int_mem (B : ValuationSubring F) (hK : ∀ c : K, algebraMap K F c ∈ B) {x : F}
    (hx : IsIntegral K x) : x ∈ B := by
  obtain ⟨f, hm, hf⟩ := hx
  rw [← B.valuation_le_one_iff]
  by_cases hn : f.natDegree = 0
  · rw [Polynomial.natDegree_eq_zero] at hn
    obtain ⟨c, rfl⟩ := hn
    have hc : c = 1 := by simpa [Polynomial.Monic, Polynomial.leadingCoeff_C] using hm
    subst hc
    rw [Polynomial.eval₂_C, map_one] at hf
    exact absurd hf one_ne_zero
  simp only [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, map_one,
    one_mul, add_eq_zero_iff_eq_neg] at hf
  have hf2 := congrArg B.valuation hf
  rw [Valuation.map_neg, map_pow] at hf2
  by_contra hlt
  rw [not_le] at hlt
  refine ne_of_lt (B.valuation.map_sum_lt ?_ ?_) hf2
  · exact pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hlt))
  · simp only [Finset.mem_range, map_mul, map_pow]
    intro i hi
    have h1 : B.valuation (algebraMap K F (f.coeff i)) ≤ 1 :=
      (B.valuation_le_one_iff _).2 (hK _)
    exact mul_lt_of_le_one_of_lt h1 (pow_lt_pow_right₀ hlt hi)

omit [Algebra K F] [IsScalarTower K F₀ F] in
theorem CPDescP_ext (V₀ : HPlace K F₀) :
    ∃ B : ValuationSubring F, ∀ b : F₀, algebraMap F₀ F b ∈ B ↔ b ∈ V₀.1 := by
  let f : V₀.1 →+* F := (algebraMap F₀ F).comp V₀.1.subtype
  obtain ⟨B, hB⟩ := (LocalSubring.range f).exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := LocalSubring.le_def.mp hB
  have hmem : ∀ b : F₀, b ∈ V₀.1 → algebraMap F₀ F b ∈ B := fun b hb =>
    hle (show algebraMap F₀ F b ∈ f.range from ⟨⟨b, hb⟩, rfl⟩)
  refine ⟨B, fun b => ⟨fun hb => ?_, hmem b⟩⟩
  by_contra hbV
  have hb0 : b ≠ 0 := fun h => hbV (h ▸ V₀.1.zero_mem)
  have hinv : b⁻¹ ∈ V₀.1 := (V₀.1.mem_or_inv_mem b).resolve_left hbV
  let x : (LocalSubring.range f).toSubring :=
    ⟨algebraMap F₀ F b⁻¹, show algebraMap F₀ F b⁻¹ ∈ f.range from ⟨⟨b⁻¹, hinv⟩, rfl⟩⟩
  have hxu : IsUnit (Subring.inclusion hle x) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨algebraMap F₀ F b, hb⟩, ?_⟩
    apply Subtype.ext
    show algebraMap F₀ F b⁻¹ * algebraMap F₀ F b = 1
    rw [← map_mul, inv_mul_cancel₀ hb0, map_one]
  have hxu' : IsUnit x := (hloc.map_nonunit x) hxu
  obtain ⟨y, hy⟩ := hxu'.exists_right_inv
  obtain ⟨z, hz⟩ : (y : F) ∈ f.range := y.2
  have hyz := congrArg Subtype.val hy
  simp only [Subring.coe_mul, Subring.coe_one, x] at hyz
  rw [← hz] at hyz
  simp only [f, RingHom.coe_comp, Function.comp_apply, ← map_mul] at hyz
  have h2 : b⁻¹ * (z : F₀) = 1 := (algebraMap F₀ F).injective (by rw [map_one]; exact hyz)
  have h3 : (z : F₀) = b := by
    field_simp at h2
    exact h2
  exact hbV (h3 ▸ z.2)

theorem CPDescP_const (hAlg : Algebra.IsAlgebraic K k) (V₀ : HPlace K F₀)
    (B : ValuationSubring F) (hB : ∀ b : F₀, algebraMap F₀ F b ∈ B ↔ b ∈ V₀.1) (c : k) :
    algebraMap k F c ∈ B := by
  refine CPDescP_int_mem (K := K) B ?_ ?_
  · intro c'
    rw [IsScalarTower.algebraMap_apply K F₀ F]
    exact (hB _).2 (V₀.2.1 c')
  · have h := IsIntegral.map (R := K) (A := K) (IsScalarTower.toAlgHom K k F)
      (hAlg.isAlgebraic c).isIntegral
    simpa using h

omit [Algebra K F] [IsScalarTower K F₀ F] in
theorem CPDescP_ne_top (V₀ : HPlace K F₀) (B : ValuationSubring F)
    (hB : ∀ b : F₀, algebraMap F₀ F b ∈ B ↔ b ∈ V₀.1) : B ≠ ⊤ := by
  intro htop
  apply V₀.2.2
  rw [eq_top_iff]
  intro b _
  rw [← hB, htop]
  exact ValuationSubring.mem_top _

end DescPA

section DescPB

variable {K k F₀ F : Type u} [Field K] [Field k] [Field F₀] [Field F] [Algebra K k]
  [Algebra k F] [Algebra F₀ F] [Algebra K F₀] [Algebra K F] [IsScalarTower K k F]
  [IsScalarTower K F₀ F]

theorem CPDescP_span (hAlg : Algebra.IsAlgebraic K k)
    (hgen : IntermediateField.adjoin k (Set.range (algebraMap F₀ F)) = ⊤) (x : F) :
    x ∈ Submodule.span F₀ (Set.range (algebraMap k F)) := by
  have halg : ∀ y ∈ Set.range (algebraMap k F), IsAlgebraic F₀ y := by
    rintro _ ⟨c, rfl⟩
    have h1 : IsAlgebraic K (algebraMap k F c) := by
      have h := IsIntegral.map (R := K) (A := K) (IsScalarTower.toAlgHom K k F)
        (hAlg.isAlgebraic c).isIntegral
      simpa using h.isAlgebraic
    exact h1.tower_top (L := F₀)
  have htop : IntermediateField.adjoin F₀ (Set.range (algebraMap k F)) = ⊤ := by
    rw [eq_top_iff]
    have h1 : (⊤ : IntermediateField k F).toSubfield ≤
        (IntermediateField.adjoin F₀ (Set.range (algebraMap k F))).toSubfield := by
      rw [← hgen, IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.mpr ?_
      rintro y (⟨c, rfl⟩ | ⟨b, rfl⟩)
      · exact IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩
      · exact (IntermediateField.adjoin F₀ _).algebraMap_mem b
    intro y _
    exact h1 (show y ∈ (⊤ : IntermediateField k F) from trivial)
  have hx : x ∈ (IntermediateField.adjoin F₀ (Set.range (algebraMap k F))).toSubalgebra := by
    rw [htop]; simp
  rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg] at hx
  have hx2 : x ∈ Subalgebra.toSubmodule (Algebra.adjoin F₀ (Set.range (algebraMap k F))) := hx
  rw [Algebra.adjoin_eq_span] at hx2
  have hcl : (Submonoid.closure (Set.range (algebraMap k F)) : Set F) =
      Set.range (algebraMap k F) := by
    have : Set.range (algebraMap k F) =
        (MonoidHom.mrange ((algebraMap k F : k →+* F) : k →* F) : Set F) := by
      ext; simp
    rw [this, Submonoid.closure_eq]
  rw [hcl] at hx2
  exact hx2

theorem CPDescP_rep (hAlg : Algebra.IsAlgebraic K k)
    (hgen : IntermediateField.adjoin k (Set.range (algebraMap F₀ F)) = ⊤) (x : F) :
    ∃ (n : ℕ) (a : Fin n → k) (b : Fin n → F₀), LinearIndependent K a ∧
      x = ∑ i, algebraMap k F (a i) * algebraMap F₀ F (b i) := by
  obtain ⟨m, f, g, hfg⟩ := Submodule.mem_span_set'.mp (CPDescP_span hAlg hgen x)
  choose c hc using fun i => (g i).2
  let W := Submodule.span K (Set.range c)
  have : FiniteDimensional K W := FiniteDimensional.span_of_finite K (Set.finite_range c)
  let e := Module.finBasis K W
  have hmem : ∀ i, c i ∈ W := fun i => Submodule.subset_span ⟨i, rfl⟩
  refine ⟨Module.finrank K W, fun l => (e l : k),
    fun l => ∑ i, (e.repr ⟨c i, hmem i⟩ l) • f i, ?_, ?_⟩
  · exact e.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  · have hci : ∀ i, algebraMap k F (c i) =
        ∑ l, algebraMap K F (e.repr ⟨c i, hmem i⟩ l) * algebraMap k F (e l) := by
      intro i
      have h := e.sum_repr ⟨c i, hmem i⟩
      have h2 := congrArg (fun w : W => algebraMap k F (w : k)) h
      simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum] at h2
      rw [← h2]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
    rw [← hfg]
    simp only [Algebra.smul_def, ← hc, hci, map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
    rw [← IsScalarTower.algebraMap_apply K F₀ F]
    ring

end DescPB

section DescPC

variable {K k F₀ F : Type u} [Field K] [Field k] [Field F₀] [Field F] [Algebra K k]
  [Algebra k F] [Algebra F₀ F] [Algebra K F₀] [Algebra K F] [IsScalarTower K k F]
  [IsScalarTower K F₀ F]

omit [Algebra K k] [IsScalarTower K k F] [IsScalarTower K F₀ F] [Algebra K F] in
theorem valuationSubring_valuation_const_eq_one₂ (Q : ValuationSubring F) (hk : ∀ c : k, algebraMap k F c ∈ Q)
    (c : k) (hc : c ≠ 0) : Q.valuation (algebraMap k F c) = 1 := by
  have h1 : Q.valuation (algebraMap k F c) ≤ 1 := (Q.valuation_le_one_iff _).2 (hk c)
  have h2 : Q.valuation (algebraMap k F c⁻¹) ≤ 1 := (Q.valuation_le_one_iff _).2 (hk c⁻¹)
  rw [map_inv₀, map_inv₀] at h2
  have hne : Q.valuation (algebraMap k F c) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]; exact (map_ne_zero _).2 hc
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.mpr hne)).mp h2)

omit [Algebra K k] [IsScalarTower K k F] [IsScalarTower K F₀ F] [Algebra K F] in
theorem valuation_algebraMap_lt_one_of_lies_over (V₀ : HPlace K F₀) (Q : ValuationSubring F)
    (hQ : ∀ b : F₀, algebraMap F₀ F b ∈ Q ↔ b ∈ V₀.1) {b : F₀}
    (hb : V₀.1.valuation b < 1) : Q.valuation (algebraMap F₀ F b) < 1 := by
  by_cases hb0 : b = 0
  · simp [hb0]
  have hv0 : V₀.1.valuation b ≠ 0 := by simpa using hb0
  have h1 : b⁻¹ ∉ V₀.1 := by
    rw [← V₀.1.valuation_le_one_iff, map_inv₀, not_le]
    exact (one_lt_inv₀ (zero_lt_iff.mpr hv0)).mpr hb
  have h2 : algebraMap F₀ F b⁻¹ ∉ Q := fun h => h1 ((hQ _).1 h)
  rw [← Q.valuation_le_one_iff, not_le, map_inv₀, map_inv₀] at h2
  have hne : Q.valuation (algebraMap F₀ F b) ≠ 0 := by simp [hb0]
  exact (one_lt_inv₀ (zero_lt_iff.mpr hne)).mp h2

theorem CPDescP_unit (V₀ : HPlace K F₀) (hV₀ : V₀.deg = 1) (Q : ValuationSubring F)
    (hQ : ∀ b : F₀, algebraMap F₀ F b ∈ Q ↔ b ∈ V₀.1) (hk : ∀ c : k, algebraMap k F c ∈ Q)
    {n : ℕ} (a : Fin n → k) (ha : LinearIndependent K a) (b : Fin n → F₀)
    (hb : ∀ i, b i ∈ V₀.1) (j : Fin n) (hj : V₀.1.valuation (b j) = 1) :
    Q.valuation (∑ i, algebraMap k F (a i) * algebraMap F₀ F (b i)) = 1 := by
  have hle : Q.valuation (∑ i, algebraMap k F (a i) * algebraMap F₀ F (b i)) ≤ 1 := by
    rw [Q.valuation_le_one_iff]
    exact Q.sum_mem fun i _ => Q.mul_mem _ _ (hk _) ((hQ _).2 (hb i))
  refine le_antisymm hle ?_
  by_contra hlt
  rw [not_le] at hlt
  have hres : ∀ i, ∃ c : K, V₀.1.valuation (b i - algebraMap K F₀ c) < 1 := fun i =>
    CPDesc_residue V₀ hV₀ (b i) ((V₀.1.valuation_le_one_iff _).2 (hb i))
  choose c hc using hres
  have hsplit : ∑ i, algebraMap k F (a i) * algebraMap F₀ F (b i) =
      algebraMap k F (∑ i, c i • a i) +
        ∑ i, algebraMap k F (a i) * algebraMap F₀ F (b i - algebraMap K F₀ (c i)) := by
    rw [map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sub, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply K k F,
      ← IsScalarTower.algebraMap_apply K F₀ F]
    ring
  have hsmall : Q.valuation (∑ i, algebraMap k F (a i) *
      algebraMap F₀ F (b i - algebraMap K F₀ (c i))) < 1 := by
    refine Q.valuation.map_sum_lt one_ne_zero fun i _ => ?_
    rw [map_mul]
    exact mul_lt_of_le_one_of_lt ((Q.valuation_le_one_iff _).2 (hk _))
      (valuation_algebraMap_lt_one_of_lies_over V₀ Q hQ (hc i))
  have hz : Q.valuation (algebraMap k F (∑ i, c i • a i)) < 1 := by
    have e : algebraMap k F (∑ i, c i • a i) =
        ∑ i, algebraMap k F (a i) * algebraMap F₀ F (b i) -
          ∑ i, algebraMap k F (a i) * algebraMap F₀ F (b i - algebraMap K F₀ (c i)) := by
      rw [hsplit]; ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hlt hsmall)
  have hz0 : ∑ i, c i • a i = 0 := by
    by_contra h0
    rw [valuationSubring_valuation_const_eq_one₂ Q hk _ h0] at hz
    exact lt_irrefl _ hz
  have hcj : c j = 0 := Fintype.linearIndependent_iff.mp ha c hz0 j
  have h3 := hc j
  rw [hcj, map_zero, sub_zero, hj] at h3
  exact lt_irrefl _ h3

end DescPC

end V
end PadicSections
