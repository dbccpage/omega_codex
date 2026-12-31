import Gln.ArtinConjecture.GaloisFields.Families.HomotopyActions.FormDimensionBound
import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.WeightGroupNeighborhoods
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Topology WithZero
open scoped WithZeroTopology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FormOccurrence
open ArtinGalois.Fam
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B}

lemma emb_res_inj (v : RamanujanSelberg.Pl D.F) : Function.Injective (Emb.res (D := D) (v := v)) := fun σ σ' h =>
  Subtype.ext (RingHom.ext fun x =>
    congrFun ((HeightOneSpectrum.denseRange_algebraMap (R := 𝓞 D.F) D.F v).equalizer σ.2 σ'.2
      (funext fun k => DFunLike.congr_fun h k)) x)

lemma exists_emb_res {τ : D.F →+* Ql B.p} {v : RamanujanSelberg.Pl D.F} (h : Ind τ v) : ∃ σ : Emb (D := D) v, σ.res = τ := by
  have hint : ∀ a : 𝓞 D.F, ‖τ a‖ ≤ 1 := fun a => by
    have h0 : Valued.v (τ a) ≤ 1 := Valuation.Integers.mem_of_integral
      (Valuation.integer.integers (Valued.v : Valuation (Ql B.p) NNReal))
      (x := τ a) (map_isIntegral_int τ a.isIntegral_coe).tower_top
    rw [PadicAlgCl.valuation_def] at h0
    exact_mod_cast h0
  have hpn : ‖(B.p : Ql B.p)‖ = ‖(B.p : ℚ_[B.p])‖ := by
    rw [← map_natCast (algebraMap ℚ_[B.p] (Ql B.p)), norm_algebraMap']
  have hp1 : ‖(B.p : Ql B.p)‖ < 1 := hpn.trans_lt Padic.norm_p_lt_one
  have hp0 : 0 < ‖(B.p : Ql B.p)‖ := norm_pos_iff.2 (by exact_mod_cast B.fp.out.ne_zero)
  have h1 : ∀ x : D.F, v.valuation D.F x < 1 → ‖τ x‖ ≤ 1 := fun x hx => by
    obtain ⟨a, d, e⟩ := v.exists_primeCompl_mul_eq_of_integer x hx.le
    have h2 := congrArg (fun y => ‖τ y‖) e
    have hd : 1 ≤ ‖τ (d : 𝓞 D.F)‖ := not_lt.1 (mt (h _).2 d.2)
    simp only [map_mul, norm_mul] at h2
    exact (le_mul_of_one_le_right (norm_nonneg _) hd).trans (h2.trans_le (hint a))
  let b := Module.finBasis ℚ D.F
  let E := IntermediateField.adjoin ℚ_[B.p] (Set.range fun i => τ (b i))
  have : FiniteDimensional ℚ_[B.p] E := IntermediateField.finiteDimensional_adjoin fun x _ =>
    Algebra.IsIntegral.isIntegral x
  have : CompleteSpace E := FiniteDimensional.complete ℚ_[B.p] E
  have hE : ∀ x, τ x ∈ E := fun x => by
    rw [← b.sum_repr x, map_sum]
    refine sum_mem fun i _ => ?_
    rw [Rat.smul_def, map_mul, map_ratCast]
    exact mul_mem (SubfieldClass.ratCast_mem _ _) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  let g : WithVal (v.valuation D.F) →+* E := (τ.codRestrict E hE).comp (WithVal.equiv _).toRingHom
  have hg : Continuous g := by
    refine continuous_of_continuousAt_zero g (Metric.tendsto_nhds.2 fun ε hε => ?_)
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hp1
    have hc0 : Continuous (Valued.v : WithVal (v.valuation D.F) → _) :=
      Valued.continuous_valuation_of_surjective (.of_comp (g := (WithVal.equiv _).symm) (v.valuation_surjective D.F))
    have v0 : v.valuation D.F ((B.p : D.F) ^ k) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (pow_ne_zero _ (by exact_mod_cast B.fp.out.ne_zero))
    refine Filter.mem_of_superset ((hc0.tendsto' 0 0 (by simp))
      (WithZeroTopology.Iio_mem_nhds_zero v0)) fun x hx => ?_
    have hx : v.valuation D.F (WithVal.equiv _ x) < v.valuation D.F ((B.p : D.F) ^ k) := hx
    have h2 := h1 (WithVal.equiv _ x / (B.p : D.F) ^ k) (by rwa [map_div₀, div_lt_one₀ (zero_lt_iff.2 v0)])
    rw [map_div₀, norm_div, map_pow, norm_pow, map_natCast, div_le_one (pow_pos hp0 _)] at h2
    rw [Set.mem_ofPred_eq, map_zero, dist_zero_right]
    exact h2.trans_lt hk
  exact ⟨⟨E.val.toRingHom.comp ((UniformSpace.Completion.extensionHom g hg).comp
    (HeightOneSpectrum.adicCompletion.equiv D.F v).toRingHom),
    continuous_subtype_val.comp (UniformSpace.Completion.continuous_extension.comp
      (HeightOneSpectrum.adicCompletion.continuous_toCompletion D.F v))⟩,
    RingHom.ext fun e => congrArg Subtype.val
      (UniformSpace.Completion.extensionHom_coe g hg ((WithVal.equiv _).symm e))⟩

theorem muZero_holds : MuZero := by
  intro B D χ hμ τ
  by_cases hex : ∀ v ∈ D.P, ¬ Ind τ v
  · exact χ.m0 τ hex
  push Not at hex
  obtain ⟨v, hvP, hI⟩ := hex
  have hp := ArtinGaloisProofs.NebentypusWeightPart.p_mem_of_P hvP
  obtain ⟨σ0, rfl⟩ := exists_emb_res hI
  have : Finite (Emb (D := D) v) := Finite.of_injective _ (emb_res_inj v)
  have := Fintype.ofFinite (Emb (D := D) v)
  have hv1 : Valued.v ((B.p + 1 : ℕ) : v.adicCompletion D.F) = 1 := by
    rw [← map_natCast (algebraMap D.F (v.adicCompletion D.F))]
    refine ((v.valuedAdicCompletion_eq_valuation' _).trans ?_)
    rw [← map_natCast (algebraMap (𝓞 D.F) D.F), Algebra.algebraMap_self, RingHom.id_apply,
      HeightOneSpectrum.valuation_of_algebraMap]
    refine le_antisymm (v.intValuation_le_one _) (not_lt.1 fun hlt => ?_)
    have hm := (v.intValuation_lt_one_iff_mem _).1 hlt
    rw [Nat.cast_add, Nat.cast_one] at hm
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ((Submodule.add_mem_iff_right _ hp).1 hm))
  let x0 : v.adicCompletionIntegers D.F := ((B.p + 1 : ℕ) : v.adicCompletionIntegers D.F)
  have hx0 : IsUnit x0 := by
    have hne : ((B.p + 1 : ℕ) : v.adicCompletion D.F) ≠ 0 := fun e => by
      rw [e, map_zero] at hv1; exact zero_ne_one hv1
    have hinv : ((B.p + 1 : ℕ) : v.adicCompletion D.F)⁻¹ ∈ v.adicCompletionIntegers D.F := by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_inv₀, hv1, inv_one]
    refine isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext ?_⟩
    show ((x0 : v.adicCompletion D.F)) * ((B.p + 1 : ℕ) : v.adicCompletion D.F)⁻¹ = 1
    rw [show ((x0 : v.adicCompletion D.F)) = ((B.p + 1 : ℕ) : v.adicCompletion D.F) from map_natCast (v.adicCompletionIntegers D.F).subtype _]
    exact mul_inv_cancel₀ hne
  obtain ⟨k, hk, hμk⟩ := isOfFinOrder_iff_pow_eq_one.1 hμ
  obtain ⟨k', hk', hχk⟩ := isOfFinOrder_iff_pow_eq_one.1 (χ.fχ ⟨v, hvP⟩)
  have hμx : (χ.μ (QuotientGroup.mk (atv ⟨v, hvP⟩ hx0.unit)) : Ql B.p) ^ (k * k') = 1 := by
    rw [pow_mul, ← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, hμk, MonoidHom.one_apply, Units.val_one, one_pow]
  have hχx : (χ.χ ⟨v, hvP⟩ hx0.unit : Ql B.p) ^ (k * k') = 1 := by
    rw [mul_comm, pow_mul, ← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, hχk, MonoidHom.one_apply, Units.val_one,
      one_pow]
  have he : ∏ σ : Emb (D := D) v, (((B.p + 1 : ℕ) : Ql B.p) ^ χ.m σ.res)⁻¹ =
      ∏ᶠ σ : Emb (D := D) v, σ.1 ((hx0.unit : v.adicCompletionIntegers D.F) : v.adicCompletion D.F) ^ (-(χ.m σ.res : ℤ)) := by
    rw [finprod_eq_prod_of_fintype]
    refine Finset.prod_congr rfl fun σ _ => ?_
    rw [IsUnit.unit_spec, show ((x0 : v.adicCompletion D.F)) = ((B.p + 1 : ℕ) : v.adicCompletion D.F) from map_natCast (v.adicCompletionIntegers D.F).subtype _, map_natCast, zpow_neg,
      zpow_natCast]
  have heq := χ.eq ⟨v, hvP⟩ hx0.unit
  rw [← he, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum] at heq
  have h1 := congrArg (fun z => z ^ (k * k')) heq
  simp only [mul_pow, hμx, hχx, one_mul, inv_pow, ← pow_mul] at h1
  have h2 : (B.p + 1) ^ ((∑ σ : Emb (D := D) v, χ.m σ.res) * (k * k')) = 1 := by
    exact_mod_cast (inv_eq_one.1 h1.symm)
  have h3 : (∑ σ : Emb (D := D) v, χ.m σ.res) = 0 := by
    have h7 := B.h7
    rcases Nat.pow_eq_one.1 h2 with h | h
    · omega
    · rcases Nat.mul_eq_zero.1 h with h | h
      · exact h
      · exact absurd h (Nat.mul_ne_zero hk.ne' hk'.ne')
  exact (Finset.sum_eq_zero_iff.1 h3) σ0 (Finset.mem_univ _)

end ArtinGaloisProofs.FormOccurrence
