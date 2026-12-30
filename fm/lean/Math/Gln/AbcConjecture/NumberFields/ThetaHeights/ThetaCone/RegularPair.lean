module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaCone.Forms
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.Depth
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaForms.TransversalProductsRadical

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

variable {g M : ℕ}

private theorem exists_mem_ne_zero_forall_notMem {E : Type*} [AddCommGroup E] [Module ℚ E]
    (V : Submodule ℚ E) (F : Finset (Submodule ℚ E)) (hV : V ≠ ⊥) (hF : ∀ U ∈ F, ¬ V ≤ U) :
    ∃ c ∈ V, c ≠ 0 ∧ ∀ U ∈ F, c ∉ U := by
  classical
  let p : {U // U ∈ insert ⊥ F} → Submodule ℚ V := fun U => U.1.comap V.subtype
  have hp : ∀ U, p U ≠ ⊤ := by
    rintro ⟨U, hU⟩ h
    have hle : V ≤ U := Submodule.comap_subtype_eq_top.mp h
    rcases Finset.mem_insert.mp hU with rfl | hU
    · exact hV (le_bot_iff.mp hle)
    · exact hF U hU hle
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  refine ⟨x, x.2, fun h0 => hx ⟨⊥, Finset.mem_insert_self _ _⟩ ?_,
    fun U hU hxU => hx ⟨U, Finset.mem_insert_of_mem hU⟩ hxU⟩
  change (x : E) ∈ (⊥ : Submodule ℚ E)
  rw [h0]
  exact Submodule.zero_mem _

private theorem exists_transversalElement_ne_zero (hrad : TransversalRadical g M) :
    ∃ σ₀ : Characteristic g 2 → Characteristic g M, IsParityTransversal σ₀ ∧ (transversalElement M σ₀).1 ≠ 0 := by
  obtain ⟨t, ht⟩ := nonempty_setOf_siegel (g := g)
  obtain ⟨σ₀, hσ₀, hne⟩ := hrad.2 _ ht
  obtain ⟨x, hxτ, hx1⟩ := exists_baseOpen ht 1
  refine ⟨σ₀, hσ₀, fun h => hne ?_⟩
  have hv : AbcNumberFields.Preliminaries₃.smoothRing.value x (transversalElement M σ₀).1 = 0 := by rw [h, map_zero]
  have hprod : (transversalElement M σ₀).1 = ∏ s, thetaNull M (σ₀ s) := by
    simp [transversalElement]
  rw [hprod, map_prod] at hv
  rw [← hv, transversalProduct, ← hxτ]
  refine Finset.prod_congr rfl fun s _ => ?_
  change _ = (thetaNull M (σ₀ s)).1 x
  rw [thetaNull_apply, hx1, one_mul]

theorem ThetaPresentation.exists_regular_pair (hN2 : Ring.NormalCodimTwoRegular) (hrad : TransversalRadical g M)
    (P : ThetaPresentation g M)
    (hQ : ∀ Q : Ideal P.ring, Q.IsPrime →
      (∀ σ, IsParityTransversal σ → ∀ x : P.ring,
        (x : BaseField g) = algebraMap (BaseRing g) (BaseField g) (transversalElement M σ).1 → x ∈ Q) →
      2 ≤ Q.height) :
    ∃ (σ₀ : Characteristic g 2 → Characteristic g M) (n₂ : (Characteristic g 2 → Characteristic g M) → ℤ),
      IsParityTransversal σ₀ ∧ (∀ σ, n₂ σ ≠ 0 → IsParityTransversal σ) ∧ (transversalElement M σ₀).1 ≠ 0 ∧
      chiCombinationForm M n₂ ≠ 0 ∧ ∀ x₁ x₂ : P.ring,
        (x₁ : BaseField g) = algebraMap (BaseRing g) (BaseField g) (transversalElement M σ₀).1 →
        (x₂ : BaseField g) = algebraMap (BaseRing g) (BaseField g) (chiCombinationForm M n₂) →
        IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂) := by
  classical
  have hmem : ∀ σ, algebraMap (BaseRing g) (BaseField g) (transversalElement M σ).1 ∈ P.ring := fun σ => by
    rw [← P.aeval_transversalPoly σ]
    exact P.aeval_mem_ring _
  have : IsNoetherianRing P.ring := isNoetherianRing_of_fg ⟨Finset.univ.image P.allGen, by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rfl⟩
  have : IsIntegrallyClosed P.ring := P.normal
  let χ : {σ : Characteristic g 2 → Characteristic g M // IsParityTransversal σ} → P.ring :=
    fun σ => ⟨_, hmem σ.1⟩
  obtain ⟨σ₀, hσ₀, h₀⟩ := exists_transversalElement_ne_zero (M := M) hrad
  have hχV : ∀ i, χ i ∈ Submodule.span ℚ (Set.range χ) := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hχ0 : χ ⟨σ₀, hσ₀⟩ ≠ 0 := by
    intro h
    apply h₀
    apply IsFractionRing.injective (BaseRing g) (BaseField g)
    rw [map_zero]
    exact congrArg Subtype.val h
  have hprime : ∀ Q : Ideal P.ring, Q.IsPrime → Ideal.span (Set.range χ) ≤ Q → 2 ≤ Q.height := by
    intro Q hQp hle
    refine hQ Q hQp fun σ hσ x hx => ?_
    rw [show x = χ ⟨σ, hσ⟩ from Subtype.ext hx]
    exact hle (Ideal.subset_span ⟨_, rfl⟩)
  obtain ⟨F, hFV, hreg, -⟩ := hN2 ℚ P.ring χ hprime (χ ⟨σ₀, hσ₀⟩) (hχV _) hχ0
  obtain ⟨x, hxV, hx0, hxF⟩ := exists_mem_ne_zero_forall_notMem (Submodule.span ℚ (Set.range χ)) F
    (fun h => hχ0 ((Submodule.mem_bot ℚ).mp (h ▸ hχV _))) hFV
  obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hxV
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ) Finset.univ q
  choose m hm using fun i => hb i (Finset.mem_univ i)
  have hb0 : ((b : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.coe_ne_zero b)
  let n₂ : (Characteristic g 2 → Characteristic g M) → ℤ := fun σ =>
    if h : IsParityTransversal σ then m ⟨σ, h⟩ else 0
  let c : P.ring := ((b : ℤ) : ℚ) • x
  have hcV : c ∈ Submodule.span ℚ (Set.range χ) := Submodule.smul_mem _ _ hxV
  have hcF : ∀ U ∈ F, c ∉ U := fun U hU hc => hxF U hU ((U.smul_mem_iff hb0).mp hc)
  have hc0 : c ≠ 0 := smul_ne_zero hb0 hx0
  have hmi : ∀ i, ((b : ℤ) : ℚ) * q i = (m i : ℚ) := fun i => by
    rw [← zsmul_eq_mul, ← hm i, eq_intCast]
  have e1 : (c : BaseField g) = ∑ i, ((m i : ℤ) : BaseField g) *
      algebraMap (BaseRing g) (BaseField g) (transversalElement M i.1).1 := by
    have hc : (c : BaseField g) = P.ring.val (∑ i, ((b : ℤ) : ℚ) • q i • χ i) := by
      rw [← Finset.smul_sum, hq]
      rfl
    rw [hc, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, smul_smul, hmi, Int.cast_smul_eq_zsmul, zsmul_eq_mul]
    rfl
  have e2 : algebraMap (BaseRing g) (BaseField g) (chiCombinationForm M n₂) = ∑ i, ((m i : ℤ) : BaseField g) *
      algebraMap (BaseRing g) (BaseField g) (transversalElement M i.1).1 := by
    rw [chiCombinationForm, map_sum, ← Fintype.sum_subtype_add_sum_subtype IsParityTransversal]
    have hz : ∀ i : {σ // ¬ IsParityTransversal σ},
        algebraMap (BaseRing g) (BaseField g) ((n₂ i.1 : BaseRing g) * (transversalElement M i.1).1) = 0 :=
      fun i => by rw [show n₂ i.1 = 0 from dite_eq_right_iff.mpr fun h => absurd h i.2, Int.cast_zero, zero_mul, map_zero]
    rw [Finset.sum_eq_zero fun i _ => hz i, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show n₂ i.1 = m i from dite_eq_left_of_eq_true (eq_true i.2), map_mul, map_intCast]
  have hcval : (c : BaseField g) = algebraMap (BaseRing g) (BaseField g) (chiCombinationForm M n₂) := e1.trans e2.symm
  refine ⟨σ₀, n₂, hσ₀, fun σ hσ => ?_, h₀, fun h => hc0 ?_, fun x₁ x₂ h₁ h₂ => ?_⟩
  · by_contra hp
    exact hσ (by simp [n₂, hp])
  · apply Subtype.ext
    rw [hcval, h, map_zero]
    rfl
  · have e₁ : x₁ = χ ⟨σ₀, hσ₀⟩ := Subtype.ext h₁
    have e₂ : x₂ = c := Subtype.ext (h₂.trans hcval.symm)
    subst e₁ e₂
    rw [← Ideal.Quotient.algebraMap_eq]
    exact (isSMulRegular_algebraMap_iff _).mpr (hreg c hcV hcF)

end AbcNumberFields.ThetaHeights
