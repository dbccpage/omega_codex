import Mathlib
set_option autoImplicit false
open IsDedekindDomain NumberField Topology Filter
open scoped WithZero Multiplicative Classical
noncomputable section
namespace ArtinGaloisProofs.GaloisAdelicLocalComponents

section pow
variable {L : Type} [Field L] [Valued L ℤᵐ⁰]

theorem tendsto_pow_of_lt {y : L} (hy : Valued.v y < 1) :
    Tendsto (fun n : ℕ => y ^ n) atTop (𝓝 0) := by
  intro s hs
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.1 hs
  rw [Filter.mem_map, Filter.mem_atTop_sets]
  have hc : (MonoidWithZeroHom.ValueGroup₀.embedding γ.1 : ℤᵐ⁰) ≠ 0 := by
    simp
  obtain ⟨k, hk⟩ := exists_pow_lt₀ hy (Units.mk0 _ hc)
  refine ⟨k, fun n hn => hγ ?_⟩
  show Valued.v.restrict (y ^ n) < γ.1
  rw [Valuation.restrict_lt_iff_lt_embedding, map_pow]
  calc Valued.v y ^ n ≤ Valued.v y ^ k := pow_le_pow_right_of_le_one' hy.le hn
    _ < _ := hk

theorem lt_of_tendsto_pow {y : L} (h : Tendsto (fun n : ℕ => y ^ n) atTop (𝓝 0)) :
    Valued.v y < 1 := by
  have hs : {z : L | Valued.v z < 1} ∈ 𝓝 (0 : L) := by
    rw [Valued.mem_nhds_zero]
    exact ⟨1, fun z hz => by simpa using hz⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h hs)
  by_contra hc
  push_neg at hc
  have h1 := hN N le_rfl
  simp only [Set.mem_preimage, Set.mem_setOf_eq, map_pow] at h1
  exact absurd h1 (not_lt.2 (one_le_pow₀ hc))
end pow


section adele
variable {K : Type} [Field K] [NumberField K]

def sg (w : HeightOneSpectrum (𝓞 K)) (t : w.adicCompletion K) : FiniteAdeleRing (𝓞 K) K :=
  RestrictedProduct.single (fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletionIntegers K) w t

theorem singlePlaceAdele_apply (w v : HeightOneSpectrum (𝓞 K)) (t : w.adicCompletion K) :
    (sg w t) v = Pi.single (M := fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K) w t v := rfl

theorem singlePlaceAdele_apply_self (w : HeightOneSpectrum (𝓞 K)) (t : w.adicCompletion K) : (sg w t) w = t := by
  rw [singlePlaceAdele_apply, Pi.single_eq_same]

theorem singlePlaceAdele_apply_of_ne {w v : HeightOneSpectrum (𝓞 K)} (t : w.adicCompletion K) (h : v ≠ w) : (sg w t) v = 0 := by
  rw [singlePlaceAdele_apply, Pi.single_eq_of_ne h]

theorem mul_singlePlaceAdele (w : HeightOneSpectrum (𝓞 K)) (z : FiniteAdeleRing (𝓞 K) K) (t : w.adicCompletion K) :
    z * sg w t = sg w (z w * t) := by
  apply FiniteAdeleRing.ext; intro v
  by_cases h : v = w
  · subst h; show z v * (sg v t) v = _; rw [singlePlaceAdele_apply_self, singlePlaceAdele_apply_self]
  · show z v * (sg w t) v = _; rw [singlePlaceAdele_apply_of_ne _ h, singlePlaceAdele_apply_of_ne _ h, mul_zero]

theorem singlePlaceAdele_zero (w : HeightOneSpectrum (𝓞 K)) : sg w (0 : w.adicCompletion K) = 0 := by
  apply FiniteAdeleRing.ext; intro v
  by_cases h : v = w
  · subst h; rw [singlePlaceAdele_apply_self]; rfl
  · rw [singlePlaceAdele_apply_of_ne _ h]; rfl

theorem singlePlaceAdele_add (w : HeightOneSpectrum (𝓞 K)) (s t : w.adicCompletion K) : sg w (s + t) = sg w s + sg w t := by
  apply FiniteAdeleRing.ext; intro v
  by_cases h : v = w
  · subst h; show _ = (sg v s) v + (sg v t) v; rw [singlePlaceAdele_apply_self, singlePlaceAdele_apply_self, singlePlaceAdele_apply_self]
  · show _ = (sg w s) v + (sg w t) v; rw [singlePlaceAdele_apply_of_ne _ h, singlePlaceAdele_apply_of_ne _ h, singlePlaceAdele_apply_of_ne _ h, add_zero]

def singleFiniteAdeleAddHom (w : HeightOneSpectrum (𝓞 K)) : w.adicCompletion K →+ FiniteAdeleRing (𝓞 K) K where
  toFun := sg w
  map_zero' := singlePlaceAdele_zero w
  map_add' := singlePlaceAdele_add w

theorem continuous_singlePlaceAdele (w : HeightOneSpectrum (𝓞 K)) : Continuous (sg (K := K) w) := by
  have hO : IsOpen (w.adicCompletionIntegers K : Set (w.adicCompletion K)) := Valued.isOpen_valuationSubring _
  refine continuous_of_continuousAt_zero (singleFiniteAdeleAddHom w) ?_
  show Tendsto (sg w) (𝓝 0) (𝓝 (sg w 0))
  have h0 : (0 : w.adicCompletionIntegers K) ∈ Set.univ := trivial
  rw [← hO.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨0, zero_mem _⟩, Filter.tendsto_map'_iff]
  have hc : Continuous (fun t : (w.adicCompletionIntegers K : Set (w.adicCompletion K)) =>
      RestrictedProduct.structureMap (fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K)
        (fun v => (v.adicCompletionIntegers K : Set (v.adicCompletion K))) Filter.cofinite
        (Pi.single (M := fun v : HeightOneSpectrum (𝓞 K) => (v.adicCompletionIntegers K : Set (v.adicCompletion K))) w t)) :=
    RestrictedProduct.isEmbedding_structureMap.continuous.comp (by
      refine continuous_pi fun v => ?_
      by_cases h : v = w
      · subst h; simp only [Pi.single_eq_same]; exact continuous_id'
      · simpa [h] using continuous_const)
  have heq : (sg w ∘ Subtype.val) = fun t : (w.adicCompletionIntegers K : Set (w.adicCompletion K)) =>
      RestrictedProduct.structureMap (fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K)
        (fun v => (v.adicCompletionIntegers K : Set (v.adicCompletion K))) Filter.cofinite
        (Pi.single (M := fun v : HeightOneSpectrum (𝓞 K) => (v.adicCompletionIntegers K : Set (v.adicCompletion K))) w t) := by
    funext t
    apply FiniteAdeleRing.ext; intro v
    by_cases h : v = w
    · subst h; show (sg v t.1) v = _; rw [singlePlaceAdele_apply_self]; exact (congrArg Subtype.val (Pi.single_eq_same (M := fun u : HeightOneSpectrum (𝓞 K) => ((u.adicCompletionIntegers K : Set (u.adicCompletion K)) : Type)) v t)).symm
    · show (sg w t.1) v = _; rw [singlePlaceAdele_apply_of_ne _ h]; exact (congrArg Subtype.val (Pi.single_eq_of_ne (M := fun u : HeightOneSpectrum (𝓞 K) => ((u.adicCompletionIntegers K : Set (u.adicCompletion K)) : Type)) h t)).symm
  have := hc.tendsto ⟨0, zero_mem _⟩
  rw [← heq] at this
  have e0 := congrFun heq ⟨0, zero_mem _⟩
  change sg w 0 = _ at e0
  rw [e0]
  exact this

end adele

end ArtinGaloisProofs.GaloisAdelicLocalComponents
