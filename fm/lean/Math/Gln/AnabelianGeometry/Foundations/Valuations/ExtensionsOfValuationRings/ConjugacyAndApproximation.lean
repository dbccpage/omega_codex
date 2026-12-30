import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ExtensionsOfValuationRings.Centre

noncomputable section
namespace PadicSections
namespace G
namespace PlaceCenterApproximation

open IntegralClosureFractions IntegralClosureCenter
open scoped Pointwise

variable {F F' : Type} [Field F] [Field F'] [Algebra F F'] (V : ValuationSubring F)

theorem le_of_cen [Algebra.IsAlgebraic F F'] (W1 W2 : ValuationSubring F')
    (h1 : W1.comap (algebraMap F F') = V) (h2 : W2.comap (algebraMap F F') = V)
    (hle : cen V W2 h2 ≤ cen V W1 h1) : W1 ≤ W2 := by
  intro x hx
  obtain ⟨s, hs, hsx, hsv⟩ := frac V W1 h1 x (Algebra.IsAlgebraic.isAlgebraic x) hx
  have hs2 : W2.valuation s = 1 := by
    refine le_antisymm (int_le V W2 h2 hs) (not_lt.1 fun hlt => ?_)
    have := hle ((mem_cen V W2 h2 ⟨s, (mem_integralClosure_iff _ _).2 hs⟩).2 hlt)
    rw [mem_cen] at this
    exact lt_irrefl (1 : _) (hsv ▸ this)
  have hs0 : s ≠ 0 := by rintro rfl; simp at hsv
  have hsx2 : s * x ∈ W2 := int_mem V W2 h2 hsx
  have hsi : s⁻¹ ∈ W2 := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, hs2, inv_one]
  have : x = s * x * s⁻¹ := by field_simp
  rw [this]; exact W2.mul_mem _ _ hsx2 hsi

theorem cen_inj [Algebra.IsAlgebraic F F'] (W1 W2 : ValuationSubring F')
    (h1 : W1.comap (algebraMap F F') = V) (h2 : W2.comap (algebraMap F F') = V)
    (he : cen V W1 h1 = cen V W2 h2) : W1 = W2 :=
  le_antisymm (le_of_cen V W1 W2 h1 h2 he.ge) (le_of_cen V W2 W1 h2 h1 he.le)

theorem cen_ne_le [Algebra.IsAlgebraic F F'] (W1 W2 : ValuationSubring F')
    (h1 : W1.comap (algebraMap F F') = V) (h2 : W2.comap (algebraMap F F') = V)
    (hne : W1 ≠ W2) : ¬ cen V W1 h1 ≤ cen V W2 h2 := fun hle =>
  hne (cen_inj V W1 W2 h1 h2 ((cen_max V W1 h1).eq_of_le (cen_prime V W2 h2).ne_top hle))

theorem int_map (σ : F' ≃ₐ[F] F') {b : F'} (hb : IsIntegral V b) : IsIntegral V (σ b) :=
  hb.map ((σ : F' →ₐ[F] F').restrictScalars V)

instance act : MulSemiringAction (F' ≃ₐ[F] F') (integralClosure V F') where
  smul σ b := ⟨σ b, (mem_integralClosure_iff _ _).2 (int_map V σ (isInt V b))⟩
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext rfl
  smul_zero σ := Subtype.ext (map_zero σ)
  smul_add σ _ _ := Subtype.ext (map_add σ _ _)
  smul_one σ := Subtype.ext (map_one σ)
  smul_mul σ _ _ := Subtype.ext (map_mul σ _ _)

theorem coe_smul (σ : F' ≃ₐ[F] F') (b : integralClosure V F') :
    ((σ • b : integralClosure V F') : F') = σ b := rfl

instance comm : SMulCommClass (F' ≃ₐ[F] F') V (integralClosure V F') where
  smul_comm σ a b := by
    apply Subtype.ext
    change σ (a • (b : F')) = a • σ b
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply V F F',
      AlgEquiv.commutes]

instance inv [FiniteDimensional F F'] [IsGalois F F'] :
    Algebra.IsInvariant V (integralClosure V F') (F' ≃ₐ[F] F') where
  isInvariant b hb := by
    have hfix : ∀ σ : F' ≃ₐ[F] F', σ (b : F') = b := fun σ => congrArg Subtype.val (hb σ)
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.1 ((IsGalois.mem_bot_iff_fixed _).2 hfix)
    have hyi : IsIntegral V y := by
      refine (isIntegral_algHom_iff (IsScalarTower.toAlgHom V F F')
        (algebraMap F F').injective).1 ?_
      change IsIntegral V (algebraMap F F' y)
      rw [hy]; exact isInt V b
    obtain ⟨a, ha⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V) (K := F)).1 hyi
    refine ⟨a, Subtype.ext ?_⟩
    change algebraMap F F' (algebraMap V F a) = _
    rw [ha, hy]

def cj (σ : F' ≃ₐ[F] F') (W : ValuationSubring F') : ValuationSubring F' :=
  W.comap σ.toRingEquiv.symm.toRingHom

theorem mem_cj_iff_symm_mem (σ : F' ≃ₐ[F] F') (W : ValuationSubring F') (x : F') :
    x ∈ cj σ W ↔ σ.symm x ∈ W := Iff.rfl

theorem comap_conjugate_valuationSubring (σ : F' ≃ₐ[F] F') (W : ValuationSubring F') (hW : W.comap (algebraMap F F') = V) :
    (cj σ W).comap (algebraMap F F') = V := by
  rw [← hW]; ext x
  rw [ValuationSubring.mem_comap, mem_cj_iff_symm_mem, ValuationSubring.mem_comap, AlgEquiv.commutes]

theorem cj_valuation_lt_one_iff (σ : F' ≃ₐ[F] F') (W : ValuationSubring F') (y : F') :
    (cj σ W).valuation y < 1 ↔ W.valuation (σ.symm y) < 1 := by
  rw [lt_one_iff, lt_one_iff, mem_cj_iff_symm_mem, map_inv₀, map_eq_zero_iff _ σ.symm.injective]

theorem conjugate_valuation_eq_one_iff (σ : F' ≃ₐ[F] F') (W : ValuationSubring F') (y : F') :
    (cj σ W).valuation y = 1 ↔ W.valuation (σ.symm y) = 1 := by
  have h1 : (cj σ W).valuation y ≤ 1 ↔ W.valuation (σ.symm y) ≤ 1 := by
    rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff, mem_cj_iff_symm_mem]
  rw [le_antisymm_iff, le_antisymm_iff, h1, ← not_lt (a := (cj σ W).valuation y),
    ← not_lt (a := W.valuation (σ.symm y)), cj_valuation_lt_one_iff]

theorem smul_cen (σ : F' ≃ₐ[F] F') (W : ValuationSubring F') (hW : W.comap (algebraMap F F') = V) :
    σ • cen V W hW = cen V (cj σ W) (comap_conjugate_valuationSubring V σ W hW) := by
  ext b
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, mem_cen, mem_cen, cj_valuation_lt_one_iff]
  rfl

theorem trans [FiniteDimensional F F'] [IsGalois F F'] (W W1 : ValuationSubring F')
    (hW : W.comap (algebraMap F F') = V) (h1 : W1.comap (algebraMap F F') = V) :
    ∃ σ : F' ≃ₐ[F] F', W1 = cj σ W := by
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq V (integralClosure V F')
    (F' ≃ₐ[F] F') (cen V W hW) (cen V W1 h1)
    (by rw [Ideal.under_def, Ideal.under_def, cen_comap, cen_comap])
  refine ⟨g, cen_inj V W1 (cj g W) h1 (comap_conjugate_valuationSubring V g W hW) ?_⟩
  rw [hg, smul_cen]

theorem approx [Algebra.IsAlgebraic F F'] {ι : Type} (s : Finset ι) (Wf : ι → ValuationSubring F')
    (hf : ∀ i, (Wf i).comap (algebraMap F F') = V) (W : ValuationSubring F')
    (hW : W.comap (algebraMap F F') = V) (hne : ∀ i ∈ s, Wf i ≠ W) (t : F')
    (ht1 : W.valuation t < 1) (ht0 : W.valuation t ≠ 0)
    (htu : ∀ z, W.valuation z < 1 → W.valuation z ≤ W.valuation t) :
    ∃ y : F', W.valuation y = W.valuation t ∧ ∀ i ∈ s, (Wf i).valuation y = 1 := by
  have ht : t ∈ W := (W.valuation_le_one_iff _).1 ht1.le
  obtain ⟨s0, hs0, hs0t, hs0v⟩ := frac V W hW t (Algebra.IsAlgebraic.isAlgebraic t) ht
  have hbv : W.valuation (s0 * t) = W.valuation t := by rw [map_mul, hs0v, one_mul]
  have hnot : ¬ (s.prod fun i => cen V (Wf i) (hf i)) ≤ cen V W hW := by
    rw [(cen_prime V W hW).prod_le]
    rintro ⟨i, hi, hle⟩
    exact cen_ne_le V (Wf i) W (hf i) hW (hne i hi) hle
  obtain ⟨a, ha, han⟩ := SetLike.not_le_iff_exists.1 hnot
  have hai : ∀ i ∈ s, a ∈ cen V (Wf i) (hf i) := fun i hi =>
    (Finset.inf_le hi : s.inf (fun i => cen V (Wf i) (hf i)) ≤ _) (Ideal.prod_le_inf ha)
  have hav : W.valuation (a : F') = 1 :=
    le_antisymm (int_le V W hW (isInt V a)) (not_lt.1 fun h => han ((mem_cen V W hW a).2 h))
  obtain ⟨c, hc, hci⟩ : ∃ c : integralClosure V F', c ∈ cen V W hW ∧
      ∀ i ∈ s, c ∉ cen V (Wf i) (hf i) := by
    rcases s.eq_empty_or_nonempty with rfl | ⟨i0, _⟩
    · exact ⟨0, (cen V W hW).zero_mem, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    have hsub : ¬ ((cen V W hW : Set (integralClosure V F')) ⊆
        ⋃ i ∈ (s : Set ι), (cen V (Wf i) (hf i) : Set (integralClosure V F'))) := by
      rw [Ideal.subset_union_prime i0 i0 (fun i _ _ _ => cen_prime V (Wf i) (hf i))]
      rintro ⟨i, hi, hle⟩
      exact cen_ne_le V W (Wf i) hW (hf i) (hne i hi).symm hle
    obtain ⟨c, hc, hcn⟩ := Set.not_subset.1 hsub
    refine ⟨c, hc, fun i hi hci => hcn ?_⟩
    exact Set.mem_iUnion₂.2 ⟨i, hi, hci⟩
  refine ⟨(a : F') * (s0 * t) + (c : F') ^ 2, ?_, fun i hi => ?_⟩
  · have hcv : W.valuation (c : F') ≤ W.valuation t := htu _ ((mem_cen V W hW c).1 hc)
    have hlt : W.valuation ((c : F') ^ 2) < W.valuation ((a : F') * (s0 * t)) := by
      rw [map_mul, hav, one_mul, hbv, map_pow]
      calc W.valuation (c : F') ^ 2 ≤ W.valuation t ^ 2 := pow_le_pow_left₀ zero_le hcv 2
        _ < W.valuation t := by
          rw [pow_two]; exact mul_lt_of_lt_one_left (zero_lt_iff.2 ht0) ht1
    rw [Valuation.map_add_eq_of_lt_left _ hlt, map_mul, hav, one_mul, hbv]
  · have hc1 : (Wf i).valuation (c : F') = 1 :=
      le_antisymm (int_le V (Wf i) (hf i) (isInt V c))
        (not_lt.1 fun h => hci i hi ((mem_cen V (Wf i) (hf i) c).2 h))
    have hlt : (Wf i).valuation ((a : F') * (s0 * t)) < (Wf i).valuation ((c : F') ^ 2) := by
      rw [map_pow, hc1, one_pow, map_mul]
      exact mul_lt_one_of_lt_of_le ((mem_cen V (Wf i) (hf i) a).1 (hai i hi))
        (int_le V (Wf i) (hf i) hs0t)
    rw [Valuation.map_add_eq_of_lt_right _ hlt, map_pow, hc1, one_pow]

end PlaceCenterApproximation
end G
end PadicSections
