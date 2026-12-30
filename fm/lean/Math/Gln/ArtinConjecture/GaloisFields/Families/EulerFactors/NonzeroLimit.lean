import Gln.ArtinConjecture.GaloisFields.Families.EulerFactors.MonomialSums
set_option autoImplicit false
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TwistedEulerPolynomialsAnalytic
set_option maxHeartbeats 800000

section hull
variable {K : Type} [NormedField K] (U : Ultrafilter ℕ)

def UltrafilterBoundedSequences : Subring (ℕ → K) where
  carrier := {a | ∃ C : ℝ, ∀ᶠ n in (U : Filter ℕ), ‖a n‖ ≤ C}
  mul_mem' := by
    rintro a b ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨|C| * |D|, (hC.and hD).mono fun n h => ?_⟩
    simp only [Pi.mul_apply, norm_mul]
    exact mul_le_mul (h.1.trans (le_abs_self _)) (h.2.trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _)
  one_mem' := ⟨1, Eventually.of_forall fun n => by simp⟩
  add_mem' := by
    rintro a b ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨C + D, (hC.and hD).mono fun n h => (norm_add_le _ _).trans (add_le_add h.1 h.2)⟩
  zero_mem' := ⟨0, Eventually.of_forall fun n => by simp⟩
  neg_mem' := by
    rintro a ⟨C, hC⟩
    exact ⟨C, hC.mono fun n h => by simpa using h⟩

def NullSequenceIdeal₃ : Ideal (UltrafilterBoundedSequences (K := K) U) where
  carrier := {a | Tendsto (a : ℕ → K) U (𝓝 0)}
  add_mem' := fun {a b} ha hb => by
    show Tendsto (fun n => (a : ℕ → K) n + (b : ℕ → K) n) U (𝓝 0)
    simpa using ha.add hb
  zero_mem' := tendsto_const_nhds
  smul_mem' := by
    rintro ⟨c, C, hC⟩ a ha
    show Tendsto (fun n => c n * (a : ℕ → K) n) U (𝓝 0)
    have ha' : Tendsto (fun n => ‖(a : ℕ → K) n‖) U (𝓝 0) := by
      have := (continuous_norm.tendsto (0 : K)).comp ha
      simpa [Function.comp_def] using this
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) (hC.mono fun n h => ?_)
      (by simpa using ha'.const_mul |C|)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (h.trans (le_abs_self _)) (norm_nonneg _)

lemma not_null {a : ℕ → K} (h : ¬ Tendsto a U (𝓝 0)) : ∃ ε > 0, ∀ᶠ n in (U : Filter ℕ), ε ≤ ‖a n‖ := by
  rw [Metric.tendsto_nhds] at h
  push Not at h
  obtain ⟨ε, hε, h⟩ := h
  refine ⟨ε, hε, ?_⟩
  exact h.mono fun n hn => by simpa [dist_zero_right] using hn

lemma isPrime_nulI : (NullSequenceIdeal₃ (K := K) U).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one]
    intro h
    have h' : Tendsto (fun _ : ℕ => (1 : K)) U (𝓝 0) := h
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h')
  · intro a b hab
    by_contra hc
    push Not at hc
    obtain ⟨ε, hε, ha⟩ := not_null U hc.1
    obtain ⟨δ, hδ, hb⟩ := not_null U hc.2
    have hab' : Tendsto (fun n => (a : ℕ → K) n * (b : ℕ → K) n) U (𝓝 0) := hab
    rw [Metric.tendsto_nhds] at hab'
    obtain ⟨n, h1, h2, h3⟩ := ((hab' (ε * δ) (mul_pos hε hδ)).and (ha.and hb)).exists
    rw [dist_zero_right, norm_mul] at h1
    nlinarith [norm_nonneg ((a : ℕ → K) n), norm_nonneg ((b : ℕ → K) n)]

instance : (NullSequenceIdeal₃ (K := K) U).IsPrime := isPrime_nulI U

abbrev Hull : Type := UltrafilterBoundedSequences (K := K) U ⧸ NullSequenceIdeal₃ (K := K) U

lemma mk_eq_zero {a : UltrafilterBoundedSequences (K := K) U} : Ideal.Quotient.mk (NullSequenceIdeal₃ U) a = 0 ↔ Tendsto (a : ℕ → K) U (𝓝 0) :=
  Ideal.Quotient.eq_zero_iff_mem

lemma natCast_ne [CharZero K] (k : ℕ) (hk : k ≠ 0) : (k : Hull (K := K) U) ≠ 0 := by
  rw [← map_natCast (Ideal.Quotient.mk (NullSequenceIdeal₃ (K := K) U)), Ne, mk_eq_zero]
  intro h
  have h' : Tendsto (fun _ : ℕ => (k : K)) U (𝓝 0) := by
    convert h using 1
  exact hk (by exact_mod_cast tendsto_nhds_unique tendsto_const_nhds h')

end hull

section nz
variable {K : Type} [NormedField K] [CharZero K] (U : Ultrafilter ℕ)

def DecreasingWithGapTwo {N : ℕ} (m : Fin N → ℤ) : Prop := ∀ i j : Fin N, i < j → m j + 2 ≤ m i

def mt {N : ℕ} (t : Fin N → ℕ) (j : Fin N) : ℕ := ∑ k ∈ univ.filter (fun k => j ≤ k), t k

lemma decreasingWithGapTwo_mt {N : ℕ} (t : Fin N → ℕ) (ht : ∀ k : Fin N, k.val + 1 < N → 2 ≤ t k) :
    DecreasingWithGapTwo (fun j => (mt t j : ℤ)) := by
  intro i j hij
  have hsub : univ.filter (fun k => j ≤ k) ⊆ univ.filter (fun k => i ≤ k) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact le_trans hij.le hk
  have hi : i ∈ univ.filter (fun k => i ≤ k) := by simp
  have hi' : i ∉ univ.filter (fun k => j ≤ k) := by simpa using hij
  have h1 : mt t j + t i ≤ mt t i := by
    unfold mt
    rw [add_comm, ← Finset.sum_insert hi']
    exact Finset.sum_le_sum_of_subset (Finset.insert_subset hi hsub)
  have h2 : 2 ≤ t i := ht i (by have := j.isLt; have : i.val < j.val := hij; omega)
  show (mt t j : ℤ) + 2 ≤ (mt t i : ℤ)
  omega

theorem nz_lim {N : ℕ} (W : Finset (Equiv.Perm (Fin N))) (hW : W.Nonempty)
    (α : ℕ → Fin N → K) (hαb : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in (U : Filter ℕ), ∀ j, C⁻¹ ≤ ‖α n j‖ ∧ ‖α n j‖ ≤ C)
    (L : (Fin N → ℤ) → K)
    (hL : ∀ m, DecreasingWithGapTwo m → Tendsto (fun n => MonomialOrbitSum W (α n) m) U (𝓝 (L m))) : ∃ m, DecreasingWithGapTwo m ∧ L m ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨Cb, hCb, hα⟩ := hαb
  let ah : Fin N → UltrafilterBoundedSequences (K := K) U := fun j => ⟨fun n => α n j, Cb, hα.mono fun n h => (h j).2⟩
  let ai : Fin N → UltrafilterBoundedSequences (K := K) U := fun j =>
    ⟨fun n => (α n j)⁻¹, Cb, hα.mono fun n h => by rw [norm_inv]; exact inv_le_of_inv_le₀ hCb (h j).1⟩
  let a : Fin N → Hull (K := K) U := fun j => Ideal.Quotient.mk _ (ah j)
  have ha : ∀ j, a j ≠ 0 := by
    intro j h
    have h1 : a j * Ideal.Quotient.mk _ (ai j) = 1 := by
      rw [← map_mul, ← map_one (Ideal.Quotient.mk (NullSequenceIdeal₃ (K := K) U)), Ideal.Quotient.eq]
      show Tendsto (fun n => α n j * (α n j)⁻¹ - 1) U (𝓝 0)
      refine tendsto_const_nhds.congr' (hα.mono fun n h => ?_)
      have : α n j ≠ 0 := by
        intro h0
        have := (h j).1
        rw [h0, norm_zero] at this
        exact absurd this (not_le.mpr (inv_pos.mpr hCb))
      simp [this]
    rw [h, zero_mul] at h1
    exact zero_ne_one h1
  let lam : Equiv.Perm (Fin N) → Fin N → Hull (K := K) U := fun s k =>
    ∏ j ∈ univ.filter (fun j => j ≤ k), a (s j)
  let ψ : Equiv.Perm (Fin N) → Multiplicative (Fin N → ℕ) →* Hull (K := K) U := fun s =>
    { toFun := fun t => ∏ k, lam s k ^ (Multiplicative.toAdd t k)
      map_one' := by simp
      map_mul' := by
        intro x y
        simp [pow_add, Finset.prod_mul_distrib] }
  have hS : ∀ t : Fin N → ℕ, (∀ k : Fin N, k.val + 1 < N → 2 ≤ t k) →
      ∑ s ∈ W, ψ s (Multiplicative.ofAdd t) = 0 := by
    intro t ht
    have h0 := hcon _ (decreasingWithGapTwo_mt t ht)
    let X : UltrafilterBoundedSequences (K := K) U := ∑ s ∈ W, ∏ j, ah (s j) ^ mt t j
    have hX : (X : ℕ → K) = fun n => MonomialOrbitSum W (α n) (fun j => (mt t j : ℤ)) := by
      funext n
      simp [X, MonomialOrbitSum, zpow_natCast, ah]
    have hXm : Ideal.Quotient.mk (NullSequenceIdeal₃ (K := K) U) X = 0 := by
      rw [mk_eq_zero, hX, ← h0]
      exact hL _ (decreasingWithGapTwo_mt t ht)
    rw [← hXm]
    simp only [X, map_sum, map_prod, map_pow]
    refine Finset.sum_congr rfl fun s _ => ?_
    show ∏ k, (∏ j ∈ univ.filter (fun j => j ≤ k), a (s j)) ^ (Multiplicative.toAdd (Multiplicative.ofAdd t) k) =
      ∏ j, a (s j) ^ mt t j
    symm
    simp only [toAdd_ofAdd]
    have e1 : ∀ j, a (s j) ^ mt t j = ∏ k ∈ univ.filter (fun k => j ≤ k), a (s j) ^ t k := fun j => by
      unfold mt
      rw [Finset.prod_pow_eq_pow_sum]
    rw [Finset.prod_congr rfl (fun j _ => e1 j)]
    rw [Finset.prod_comm' (t' := univ) (s' := fun k => univ.filter (fun j => j ≤ k)) (by intro j k; simp)]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Finset.prod_pow]
  obtain ⟨s0, hs0⟩ := hW
  let t0 : Fin N → ℕ := fun _ => 2
  have hF : ∀ gg : Multiplicative (Fin N → ℕ), ∑ s ∈ W, ψ s (Multiplicative.ofAdd t0) * ψ s gg = 0 := by
    intro gg
    have := hS (t0 + Multiplicative.toAdd gg) (fun k _ => by simp [t0])
    rw [ofAdd_add, ofAdd_toAdd] at this
    simpa [map_mul] using this
  have hli := linearIndependent_monoidHom (Multiplicative (Fin N → ℕ)) (Hull (K := K) U)
  let g : (Multiplicative (Fin N → ℕ) →* Hull (K := K) U) → Hull (K := K) U := fun χ =>
    ∑ s ∈ W with ψ s = χ, ψ s (Multiplicative.ofAdd t0)
  have hsum : ∑ χ ∈ W.image ψ, g χ • (χ : Multiplicative (Fin N → ℕ) → Hull (K := K) U) = 0 := by
    funext gg
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← hF gg]
    simp only [g, Finset.sum_mul]
    have : ∀ χ ∈ W.image ψ, ∑ s ∈ W with ψ s = χ, ψ s (Multiplicative.ofAdd t0) * χ gg =
        ∑ s ∈ W with ψ s = χ, ψ s (Multiplicative.ofAdd t0) * ψ s gg := by
      intro χ _
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [(Finset.mem_filter.mp hs).2]
    rw [Finset.sum_congr rfl this]
    exact Finset.sum_fiberwise_of_maps_to (fun s hs => Finset.mem_image_of_mem ψ hs) _
  have hg := linearIndependent_iff'.mp hli (W.image ψ) g hsum (ψ s0) (Finset.mem_image_of_mem ψ hs0)
  have hg2 : g (ψ s0) = ((W.filter (fun s => ψ s = ψ s0)).card : Hull (K := K) U) * ψ s0 (Multiplicative.ofAdd t0) := by
    simp only [g]
    rw [Finset.sum_congr rfl (fun s hs => by rw [(Finset.mem_filter.mp hs).2]), Finset.sum_const, nsmul_eq_mul]
  rw [hg2] at hg
  have hc : (W.filter (fun s => ψ s = ψ s0)).card ≠ 0 :=
    Finset.card_ne_zero.mpr ⟨s0, Finset.mem_filter.mpr ⟨hs0, rfl⟩⟩
  have hp : ψ s0 (Multiplicative.ofAdd t0) ≠ 0 := by
    show ∏ k, lam s0 k ^ (Multiplicative.toAdd (Multiplicative.ofAdd t0) k) ≠ 0
    refine Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ ?_
    exact Finset.prod_ne_zero_iff.mpr fun j _ => ha _
  exact mul_ne_zero (natCast_ne U _ hc) hp hg

end nz

end ArtinGaloisProofs.TwistedEulerPolynomialsAnalytic
