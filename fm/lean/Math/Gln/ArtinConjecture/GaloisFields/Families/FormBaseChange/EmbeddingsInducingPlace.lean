import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.EmbeddingCountStatement
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Topology WithZero
open scoped WithZeroTopology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PlaceEmbeddingCount
open ArtinGalois.Fam
open DworkFamily.St (Fld Ql)

abbrev CompletionContinuousEmbedding (A : Type) [Field A] [NumberField A] (v : HeightOneSpectrum (𝓞 A)) (p : ℕ) [Fact p.Prime] : Type :=
  {σ : v.adicCompletion A →+* Ql p // Continuous σ}

variable {p : ℕ} [Fact p.Prime]

def restrictCompletionEmbedding {A : Type} [Field A] [NumberField A] {v : HeightOneSpectrum (𝓞 A)} (σ : CompletionContinuousEmbedding A v p) : A →+* Ql p :=
  σ.1.comp (algebraMap A (v.adicCompletion A))

lemma cres_injective {A : Type} [Field A] [NumberField A] (v : HeightOneSpectrum (𝓞 A)) :
    Function.Injective (restrictCompletionEmbedding (p := p) (v := v)) := fun σ σ' h =>
  Subtype.ext (RingHom.ext fun x =>
    congrFun ((HeightOneSpectrum.denseRange_algebraMap (R := 𝓞 A) A v).equalizer σ.2 σ'.2
      (funext fun k => DFunLike.congr_fun h k)) x)

lemma norm_lt_of_mem {A : Type} [Field A] [NumberField A] {v : HeightOneSpectrum (𝓞 A)} (σ : CompletionContinuousEmbedding A v p)
    {x : 𝓞 A} (hx : x ∈ v.asIdeal) : ‖restrictCompletionEmbedding σ (x : A)‖ < 1 := by
  have h1 : ‖algebraMap A (v.adicCompletion A) (x : A)‖ < 1 := by
    refine (Valued.toNormedField.norm_lt_one_iff).2 ?_
    change Valued.v ((x : A) : v.adicCompletion A) < 1
    rw [HeightOneSpectrum.adicCompletion.valued_coe]
    exact (v.valuation_lt_one_iff_mem x).2 hx
  have ht : Tendsto (fun n : ℕ => (restrictCompletionEmbedding σ (x : A)) ^ n) atTop (𝓝 0) := by
    have h2 := (σ.2.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h1)
    rw [map_zero] at h2
    refine h2.congr fun n => ?_
    simp [restrictCompletionEmbedding, map_pow]
  exact tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 ht

lemma not_lt_of_not_mem {A : Type} [Field A] [NumberField A] {v : HeightOneSpectrum (𝓞 A)} (σ : CompletionContinuousEmbedding A v p)
    {x : 𝓞 A} (hx : x ∉ v.asIdeal) : ¬ ‖restrictCompletionEmbedding σ (x : A)‖ < 1 := by
  intro hlt
  haveI := v.isMaximal
  letI : Fintype (𝓞 A ⧸ v.asIdeal) := Fintype.ofFinite _
  letI : Field (𝓞 A ⧸ v.asIdeal) := Ideal.Quotient.field _
  have hq1 : 1 < Fintype.card (𝓞 A ⧸ v.asIdeal) := Fintype.one_lt_card
  have hq : Ideal.Quotient.mk v.asIdeal x ≠ 0 := by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  have h1 := FiniteField.pow_card_sub_one_eq_one _ hq
  have hmem : 1 - x ^ (Fintype.card (𝓞 A ⧸ v.asIdeal) - 1) ∈ v.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_pow, h1, sub_self]
  have ha := norm_lt_of_mem σ hmem
  have hb : ‖restrictCompletionEmbedding σ ((x ^ (Fintype.card (𝓞 A ⧸ v.asIdeal) - 1) : 𝓞 A) : A)‖ < 1 := by
    push_cast
    rw [map_pow, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hlt (by omega)
  have hsum : restrictCompletionEmbedding σ (((1 - x ^ (Fintype.card (𝓞 A ⧸ v.asIdeal) - 1) : 𝓞 A)) : A) +
      restrictCompletionEmbedding σ (((x ^ (Fintype.card (𝓞 A ⧸ v.asIdeal) - 1) : 𝓞 A)) : A) = 1 := by
    rw [← map_add]; push_cast; simp
  have h3 := IsUltrametricDist.norm_add_le_max (restrictCompletionEmbedding σ ((1 - x ^ (Fintype.card (𝓞 A ⧸ v.asIdeal) - 1) : 𝓞 A) : A))
    (restrictCompletionEmbedding σ ((x ^ (Fintype.card (𝓞 A ⧸ v.asIdeal) - 1) : 𝓞 A) : A))
  rw [hsum, norm_one] at h3
  exact absurd h3 (not_le.2 (max_lt ha hb))

lemma cres_induces_place {A : Fld} [NumberField A] {v : RamanujanSelberg.Pl A} (σ : CompletionContinuousEmbedding A v p) : Ind (restrictCompletionEmbedding σ) v := fun x =>
  ⟨fun hx => norm_lt_of_mem σ hx, fun h => by_contra fun hx => not_lt_of_not_mem σ hx h⟩

lemma exists_cres_eq_of_induces_place {A : Fld} [NumberField A] {τ : A →+* Ql p} {v : RamanujanSelberg.Pl A} (h : Ind τ v) :
    ∃ σ : CompletionContinuousEmbedding A v p, restrictCompletionEmbedding σ = τ := by
  have hpp : p.Prime := Fact.out
  have hint : ∀ a : 𝓞 A, ‖τ a‖ ≤ 1 := fun a => by
    have h0 : Valued.v (τ a) ≤ 1 := Valuation.Integers.mem_of_integral
      (Valuation.integer.integers (Valued.v : Valuation (Ql p) NNReal))
      (x := τ a) (map_isIntegral_int τ a.isIntegral_coe).tower_top
    rw [PadicAlgCl.valuation_def] at h0
    exact_mod_cast h0
  have hpn : ‖(p : Ql p)‖ = ‖(p : ℚ_[p])‖ := by
    rw [← map_natCast (algebraMap ℚ_[p] (Ql p)), norm_algebraMap']
  have hp1 : ‖(p : Ql p)‖ < 1 := hpn.trans_lt Padic.norm_p_lt_one
  have hp0 : 0 < ‖(p : Ql p)‖ := norm_pos_iff.2 (by exact_mod_cast hpp.ne_zero)
  have h1 : ∀ x : A, v.valuation A x < 1 → ‖τ x‖ ≤ 1 := fun x hx => by
    obtain ⟨a, d, e⟩ := v.exists_primeCompl_mul_eq_of_integer x hx.le
    have h2 := congrArg (fun y => ‖τ y‖) e
    have hd : 1 ≤ ‖τ (d : 𝓞 A)‖ := not_lt.1 (mt (h _).2 d.2)
    simp only [map_mul, norm_mul] at h2
    exact (le_mul_of_one_le_right (norm_nonneg _) hd).trans (h2.trans_le (hint a))
  let b := Module.finBasis ℚ A
  let E := IntermediateField.adjoin ℚ_[p] (Set.range fun i => τ (b i))
  have : FiniteDimensional ℚ_[p] E := IntermediateField.finiteDimensional_adjoin fun x _ =>
    Algebra.IsIntegral.isIntegral x
  have : CompleteSpace E := FiniteDimensional.complete ℚ_[p] E
  have hE : ∀ x, τ x ∈ E := fun x => by
    rw [← b.sum_repr x, map_sum]
    refine sum_mem fun i _ => ?_
    rw [Rat.smul_def, map_mul, map_ratCast]
    exact mul_mem (SubfieldClass.ratCast_mem _ _) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  let g : WithVal (v.valuation A) →+* E := (τ.codRestrict E hE).comp (WithVal.equiv _).toRingHom
  have hg : Continuous g := by
    refine continuous_of_continuousAt_zero g (Metric.tendsto_nhds.2 fun ε hε => ?_)
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hp1
    have hc0 : Continuous (Valued.v : WithVal (v.valuation A) → _) :=
      Valued.continuous_valuation_of_surjective (.of_comp (g := (WithVal.equiv _).symm) (v.valuation_surjective A))
    have v0 : v.valuation A ((p : A) ^ k) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (pow_ne_zero _ (by exact_mod_cast hpp.ne_zero))
    refine Filter.mem_of_superset ((hc0.tendsto' 0 0 (by simp))
      (WithZeroTopology.Iio_mem_nhds_zero v0)) fun x hx => ?_
    have hx : v.valuation A (WithVal.equiv _ x) < v.valuation A ((p : A) ^ k) := hx
    have h2 := h1 (WithVal.equiv _ x / (p : A) ^ k) (by rwa [map_div₀, div_lt_one₀ (zero_lt_iff.2 v0)])
    rw [map_div₀, norm_div, map_pow, norm_pow, map_natCast, div_le_one (pow_pos hp0 _)] at h2
    rw [Set.mem_ofPred_eq, map_zero, dist_zero_right]
    exact h2.trans_lt hk
  exact ⟨⟨E.val.toRingHom.comp ((UniformSpace.Completion.extensionHom g hg).comp
    (HeightOneSpectrum.adicCompletion.equiv A v).toRingHom),
    continuous_subtype_val.comp (UniformSpace.Completion.continuous_extension.comp
      (HeightOneSpectrum.adicCompletion.continuous_toCompletion A v))⟩,
    RingHom.ext fun e => congrArg Subtype.val
      (UniformSpace.Completion.extensionHom_coe g hg ((WithVal.equiv _).symm e))⟩

lemma card_ind {A : Fld} [NumberField A] (v : RamanujanSelberg.Pl A) :
    Nat.card {ι : A →+* Ql p // Ind ι v} = Nat.card (CompletionContinuousEmbedding A v p) := by
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun σ => ⟨restrictCompletionEmbedding σ, cres_induces_place σ⟩)
    ⟨fun a b hab => cres_injective v (congrArg Subtype.val hab), fun τ => ?_⟩)
  obtain ⟨σ, hσ⟩ := exists_cres_eq_of_induces_place τ.2
  exact ⟨σ, Subtype.ext hσ⟩

end ArtinGaloisProofs.PlaceEmbeddingCount
