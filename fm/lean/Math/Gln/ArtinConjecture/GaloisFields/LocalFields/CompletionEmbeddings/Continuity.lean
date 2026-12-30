import Mathlib
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.Completions
import Gln.ArtinConjecture.GaloisFields.LocalFields.CompletionEmbeddings.DivisibleUnits
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped WithZeroTopology Topology WithZero
noncomputable section
namespace ArtinGaloisProofs.CompletionEmbeddingUniformizer
open WeilDeligneTheory.F

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  {c : K →+* L} {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)}

lemma val_one_add {M : Type*} [Field M] [Valued M ℤᵐ⁰] (e : FinitePlaceCompletion v →+* M) {t : FinitePlaceCompletion v}
    (ht : ‖t - 1‖ < 1) : Valued.v (e t) = 1 := by
  obtain ⟨l, hl, h⟩ := roots ht
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  refine val_eq_one hl ((map_ne_zero e).2 ht0) fun k => ?_
  obtain ⟨s, hs⟩ := h k
  exact ⟨e s, by rw [← map_pow, hs]⟩

lemma val_e (h : PlaceLiesOverAlong₂ c v w) (e : FinitePlaceCompletion v →+* FinitePlaceCompletion w)
    (he : ∀ a, e (algebraMap K _ a) = algebraMap L _ (c a)) :
    ∃ E : ℕ, E ≠ 0 ∧ ∀ x, Valued.v (e x) = Valued.v x ^ E := by
  obtain ⟨E, hE, hval⟩ := h.val
  refine ⟨E, hE, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx, zero_pow hE]
  obtain ⟨a, ha⟩ : ∃ a : K, ‖x - algebraMap K (FinitePlaceCompletion v) a‖ < ‖x‖ := by
    obtain ⟨a, ha⟩ := Metric.denseRange_iff.1 (HeightOneSpectrum.denseRange_algebraMap K v) x ‖x‖
      (norm_pos_iff.2 hx)
    exact ⟨a, by rwa [dist_eq_norm] at ha⟩
  have hx1 : ‖x‖ ≤ ‖algebraMap K (FinitePlaceCompletion v) a‖ := by
    have := IsUltrametricDist.norm_add_le_max (x - algebraMap K (FinitePlaceCompletion v) a) (algebraMap K (FinitePlaceCompletion v) a)
    rw [sub_add_cancel] at this
    rcases le_max_iff.1 this with h1 | h1
    · exact absurd (h1.trans_lt ha) (lt_irrefl _)
    · exact h1
  have ha0 : algebraMap K (FinitePlaceCompletion v) a ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hx1; exact hx (norm_le_zero_iff.1 hx1)
  set t := x / algebraMap K (FinitePlaceCompletion v) a with ht_def
  have htn : ‖t - 1‖ < 1 := by
    have : t - 1 = (x - algebraMap K (FinitePlaceCompletion v) a) / algebraMap K (FinitePlaceCompletion v) a := by
      rw [ht_def]; field_simp
    rw [this, norm_div, div_lt_one (norm_pos_iff.2 ha0)]
    exact ha.trans_le hx1
  have hxt : x = algebraMap K (FinitePlaceCompletion v) a * t := by rw [ht_def]; field_simp
  have hva : Valued.v (algebraMap L (FinitePlaceCompletion w) (c a)) = Valued.v (algebraMap K (FinitePlaceCompletion v) a) ^ E := by
    rw [val_alg, val_alg, hval]
  have h1 : Valued.v t = 1 := val_one_add (RingHom.id _) htn
  rw [hxt, map_mul, map_mul, map_mul, he, hva, val_one_add e htn, h1, mul_one, mul_one]

lemma cont_e {e : FinitePlaceCompletion v →+* FinitePlaceCompletion w} {E : ℕ} (hE : E ≠ 0) (hval : ∀ x, Valued.v (e x) = Valued.v x ^ E) :
    Continuous e := by
  refine continuous_of_continuousAt_zero e fun s hs => ?_
  rw [map_zero] at hs
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.1 hs
  have hc : Continuous fun x : FinitePlaceCompletion v => Valued.v (x ^ E) := (cont_val v).comp (continuous_pow E)
  have := (hc.tendsto' 0 0 (by simp [hE]))
    (WithZeroTopology.Iio_mem_nhds_zero (γ := MonoidWithZeroHom.ValueGroup₀.embedding γ.val) (by simp))
  refine Filter.mem_map.2 (Filter.mem_of_superset (Filter.mem_map.1 this) fun x hx => hγ ?_)
  rw [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding]
  rw [hval, ← map_pow]; exact hx

end ArtinGaloisProofs.CompletionEmbeddingUniformizer
