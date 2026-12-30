import Gln.ArtinConjecture.GaloisFields.Families.LevelZeroPoints.FiniteOrderEmbedding
set_option autoImplicit false
open Filter Topology Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ArithmeticCharacterValues
open ArtinGalois.Fam ArtinGaloisProofs.ComplexRankBound ArtinGaloisProofs.GroupRingAugmentation₂ ArtinGaloisProofs.h0lvl0n
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B}

theorem finiteDimensional_valF (c : Coef B) (χ : Arith D) : FiniteDimensional ℚ_[B.p] (characterValueField₂ c χ) := by
  obtain ⟨s, hs⟩ := ArtinSoluble.IsFiniteZpModule.fg (p := B.p) (G := WeightGroup D)
  have := c.fin
  let S : Set (Ql B.p) := (fun g => (χ.μ g : Ql B.p)) '' (s : Set (WeightGroup D)) ∪ Set.range fun g => (χ.δ g : Ql B.p)
  have : Finite ↑S := ((s.finite_toSet.image _).union (finite_range χ.δ χ.fδ)).to_subtype
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ_[B.p]) (S := S)
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  let V : IntermediateField ℚ_[B.p] (Ql B.p) := c.Ep ⊔ IntermediateField.adjoin ℚ_[B.p] S
  have hV : FiniteDimensional ℚ_[B.p] V := IntermediateField.finiteDimensional_sup _ _
  have : FiniteDimensional ℚ_[B.p] V.toSubalgebra.toSubmodule := hV
  have hcl : IsClosed (V.toSubalgebra.toSubmodule : Set (Ql B.p)) := Submodule.closed_of_finiteDimensional _
  have hall : ∀ g, (χ.μ g : Ql B.p) ∈ V := by
    intro g
    refine hs.induction (P := fun g => (χ.μ g : Ql B.p) ∈ V) (fun g hg => ?_) (hcl.preimage χ.cμ) g
    replace hg : g ∈ Subgroup.closure (s : Set (WeightGroup D)) := hg
    induction hg using Subgroup.closure_induction with
    | mem x hx => exact le_sup_right (a := c.Ep) (IntermediateField.subset_adjoin _ _ (Or.inl ⟨x, hx, rfl⟩))
    | one => simp
    | mul x y _ _ hx hy => rw [map_mul, Units.val_mul]; exact mul_mem hx hy
    | inv x _ hx => rw [map_inv, Units.val_inv_eq_inv_val]; exact inv_mem hx
  have hle : characterValueField₂ c χ ≤ V := by
    refine sup_le le_sup_left (IntermediateField.adjoin_le_iff.2 ?_)
    rintro x (⟨g, rfl⟩ | hx)
    · exact hall g
    · exact le_sup_right (a := c.Ep) (IntermediateField.subset_adjoin _ _ (Or.inr hx))
  exact Module.Finite.of_injective (IntermediateField.inclusion hle).toLinearMap (IntermediateField.inclusion hle).injective

theorem mem_valF_of_extW (χ : Arith D) {f : WeightIwasawaAlgebra D c →+* Ql B.p} (hf : IsIwasawaCharacterExtension χ f) (x : WeightIwasawaAlgebra D c) : f x ∈ characterValueField₂ c χ := by
  have := finiteDimensional_valF c χ
  have : FiniteDimensional ℚ_[B.p] (characterValueField₂ c χ).toSubalgebra.toSubmodule := this
  have hcl : IsClosed ((characterValueField₂ c χ).toSubalgebra.toSubmodule : Set (Ql B.p)) := Submodule.closed_of_finiteDimensional _
  refine hcl.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (inv_prime_lt_one₇ (B := B))
  obtain ⟨v, hv, h, -⟩ := exists_characterValueField_approx χ hf hf x k
  exact ⟨v, hv, by rw [dist_eq_norm]; exact lt_of_le_of_lt h hk⟩

theorem isCompact_arithmeticValueRing (χ : Arith D) : IsCompact (CharacterValueRing c χ : Set (Ql B.p)) := by
  have := finiteDimensional_valF c χ
  exact compact_unit (characterValueField₂ c χ)

theorem mu_le (χ : Arith D) (g : WeightGroup D) : ‖(χ.μ g : Ql B.p)‖ ≤ 1 := by
  obtain ⟨M, hM⟩ := (isCompact_range (continuous_norm.comp χ.cμ)).bddAbove
  refine le_of_not_gt fun h => ?_
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M h
  have h2 := hM ⟨g ^ n, rfl⟩
  simp only [Function.comp_apply, map_pow, Units.val_pow_eq_pow_val, norm_pow] at h2
  linarith

theorem mu_norm (χ : Arith D) (g : WeightGroup D) : ‖(χ.μ g : Ql B.p)‖ = 1 := by
  refine le_antisymm (mu_le χ g) ?_
  have h := mu_le χ g⁻¹
  rw [map_inv, Units.val_inv_eq_inv_val, norm_inv, inv_le_one₀ (norm_pos_iff.2 (Units.ne_zero _))] at h
  exact h

set_option maxHeartbeats 400000 in
theorem mu_sub_lt (χ : Arith D) {F : WeightIwasawaAlgebra D c →+* Ql B.p} (hF : IsIwasawaCharacterExtension χ F) (g : WeightGroup D) :
    ‖(χ.μ g : Ql B.p) - 1‖ < 1 := by
  obtain ⟨U, hU⟩ := hF.2.2 1
  obtain ⟨n, hn⟩ := ArtinSoluble.IsFiniteZpModule.pow_mem (p := B.p) U g
  have h1 : ‖(χ.μ g : Ql B.p) ^ B.p ^ n - 1‖ < 1 := by
    have h := hU _ (of_sub_one (O := c.O) U _ hn)
    have e : F (ArtinSoluble.Iwasawa.of c.O (g ^ B.p ^ n)) = (χ.μ g : Ql B.p) ^ B.p ^ n :=
      (hF.2.1 _).trans (by rw [map_pow, Units.val_pow_eq_pow_val])
    have e' : F (ArtinSoluble.Iwasawa.of c.O (g ^ B.p ^ n) - 1) = F (ArtinSoluble.Iwasawa.of c.O (g ^ B.p ^ n)) - 1 :=
      (map_sub F _ _).trans (congrArg _ (map_one F))
    rw [e', e, pow_one] at h
    exact lt_of_le_of_lt h inv_prime_lt_one₇
  have hz1 : (χ.μ g : Ql B.p) - 1 ∈ ball B := sub_mem (le_of_eq (mu_norm χ g)) (one_mem _)
  generalize (χ.μ g : Ql B.p) = z at h1 hz1 ⊢
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq B.fp.out (⟨z - 1, hz1⟩ : ball B) 1 n
  have e := congrArg (fun x : ball B => (x : Ql B.p)) hr
  simp only [Subring.coe_add, Subring.coe_mul, SubmonoidClass.coe_pow, Subring.coe_one, SubringClass.coe_natCast,
    one_pow, sub_add_cancel, mul_one] at e
  obtain ⟨r', hr', e'⟩ : ∃ r' : Ql B.p, ‖r'‖ ≤ 1 ∧ (z - 1) ^ B.p ^ n = (z ^ B.p ^ n - 1) + -((B.p : Ql B.p) * r') := by
    refine ⟨((z - 1) * (r : Ql B.p)), ?_, ?_⟩
    · rw [norm_mul]; exact mul_le_one₀ hz1 (norm_nonneg _) r.2
    · linear_combination -e
  by_contra hc
  have h2 : ‖(z - 1) ^ B.p ^ n‖ = 1 := by
    rw [norm_pow, le_antisymm hz1 (not_lt.1 hc), one_pow]
  have h3 : ‖(z - 1) ^ B.p ^ n‖ < 1 := by
    rw [e']
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h1 ?_)
    rw [norm_neg, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hr') norm_p_lt
  linarith

theorem exists_rho (χ : Arith D) {F : WeightIwasawaAlgebra D c →+* Ql B.p} (hF : IsIwasawaCharacterExtension χ F) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ((B.p : ℝ)⁻¹) ≤ ρ ∧ ∀ g, ‖(χ.μ g : Ql B.p) - 1‖ ≤ ρ := by
  obtain ⟨g0, -, hg⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := WeightGroup D))
    ((continuous_norm.comp (χ.cμ.sub (continuous_const (y := (1 : Ql B.p))))).continuousOn)
  exact ⟨max (B.p : ℝ)⁻¹ ‖(χ.μ g0 : Ql B.p) - 1‖, le_trans pinv_nonneg (le_max_left _ _),
    max_lt inv_prime_lt_one₇ (mu_sub_lt χ hF g0), le_max_left _ _,
    fun g => le_trans (isMaxOn_iff.1 hg g (Set.mem_univ g)) (le_max_right _ _)⟩

set_option maxHeartbeats 400000 in
theorem mem_KV_and_norm_sub_aug_le (χ : Arith D) {F : WeightIwasawaAlgebra D c →+* Ql B.p} (hF : IsIwasawaCharacterExtension χ F) (x : WeightIwasawaAlgebra D c) :
    F x ∈ CharacterValueRing c χ ∧ ∀ ρ : ℝ, ((B.p : ℝ)⁻¹) ≤ ρ → (∀ g, ‖(χ.μ g : Ql B.p) - 1‖ ≤ ρ) →
      ‖F x - ((iwasawaAugmentation₂ x : c.O) : Ql B.p)‖ ≤ ρ := by
  obtain ⟨U, hU⟩ := hF.2.2 1
  have ev : ∀ (a : c.O) (g : WeightGroup D), F (algebraMap c.O _ a * ArtinSoluble.Iwasawa.of c.O g) = (a : Ql B.p) * χ.μ g :=
    fun a g => (map_mul F _ _).trans (congrArg₂ (· * ·) (hF.1 a) (hF.2.1 g))
  have ha : ∀ a : c.O, ‖(a : Ql B.p)‖ ≤ 1 := fun a => ((Oof_mem c).1 a.2).2
  have h1 : ∀ (a : c.O) (g : WeightGroup D), ‖F (algebraMap c.O _ a * ArtinSoluble.Iwasawa.of c.O g)‖ ≤ 1 := fun a g => by
    rw [ev, norm_mul, mu_norm χ g, mul_one]; exact ha a
  refine ⟨⟨mem_valF_of_extW χ hF x, ?_⟩, fun ρ h0 h => ?_⟩
  · exact (gen_le F (Oof B c.Ep).subtype U _ 1 hU (by rw [pow_one]; exact inv_prime_lt_one₇.le)
      (by rw [pow_one]; exact inv_prime_lt_one₇.le) h1 (fun a g => by
        refine le_trans (norm_sub_le_max_of_ultrametric₄ _ _) (max_le (h1 a g) (ha a))) x).1
  · exact (gen_le F (Oof B c.Ep).subtype U _ ρ hU (by rw [pow_one]; exact inv_prime_lt_one₇.le)
      (by rw [pow_one]; exact h0) h1 (fun a g => by
        show ‖F _ - (a : Ql B.p)‖ ≤ ρ
        rw [ev, ← mul_sub_one, norm_mul]
        exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (ha a)) (h g)) x).2

theorem f0_bounds (χ : Arith D) {f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p} (hf : EvS χ 0 f0) :
    (∀ x, f0 x ∈ CharacterValueRing c χ) ∧ ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ n, ∀ x ∈ aI D c n, ‖f0 x‖ ≤ ρ ^ n := by
  have hK : ∀ x, f0 x ∈ CharacterValueRing c χ := by
    intro x
    obtain ⟨a, rfl⟩ := algebraMap_levelZero_surjective₂ x
    exact (mem_KV_and_norm_sub_aug_le χ hf.1 a).1
  refine ⟨hK, ?_⟩
  obtain ⟨ρ, h0, h1, hp, hg⟩ := exists_rho χ hf.1
  refine ⟨ρ, h0, h1, fun n => ?_⟩
  let J : ∀ ε : ℝ, 0 ≤ ε → Ideal (LevelWeightDiamondAlgebra D c 0) := fun ε hε =>
    { carrier := {x | ‖f0 x‖ ≤ ε}
      zero_mem' := by simp [hε]
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq, map_add] at hx hy ⊢
        exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le hx hy)
      smul_mem' := fun x y hy => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, norm_mul] at hy ⊢
        exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (hK x).2) hy }
  have hk : ∀ m : ℕ, RingHom.ker (levelAlgebraAugmentation D c 0) ^ m ≤ J (ρ ^ m) (pow_nonneg h0 m) := by
    intro m
    induction m with
    | zero =>
      intro x _
      show ‖f0 x‖ ≤ ρ ^ 0
      rw [pow_zero]; exact (hK x).2
    | succ m ih =>
      rw [pow_succ, Ideal.mul_le]
      intro x hx y hy
      show ‖f0 (x * y)‖ ≤ ρ ^ (m + 1)
      rw [map_mul, norm_mul, pow_succ]
      refine mul_le_mul (ih hx) ?_ (norm_nonneg _) (pow_nonneg h0 m)
      obtain ⟨a, rfl⟩ := algebraMap_levelZero_surjective₂ y
      have := (mem_KV_and_norm_sub_aug_le χ hf.1 a).2 ρ hp hg
      rwa [← resS_algebraMap_eq_iwasawaAugmentation, RingHom.mem_ker.1 hy, ZeroMemClass.coe_zero, sub_zero] at this
  show aI D c n ≤ J (ρ ^ n) (pow_nonneg h0 n)
  refine sup_le ((Ideal.span_singleton_le_iff_mem _).2 ?_) (hk n)
  show ‖f0 ((B.p : LevelWeightDiamondAlgebra D c 0) ^ n)‖ ≤ ρ ^ n
  rw [map_pow, map_natCast, norm_pow, p_inv]
  exact pow_le_pow_left₀ pinv_nonneg hp n

end ArtinGaloisProofs.ArithmeticCharacterValues
