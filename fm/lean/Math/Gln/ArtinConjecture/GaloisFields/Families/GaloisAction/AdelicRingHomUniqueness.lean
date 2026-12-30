import Mathlib
set_option autoImplicit false
set_option linter.unusedSectionVars false
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Filter Topology
open scoped Classical RestrictedProduct
noncomputable section
namespace ArtinGaloisProofs.FactorPermutationIntertwines
variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

def singleRestrictedProduct (w : HeightOneSpectrum R) (y : w.adicCompletion K) :
    Πʳ v : HeightOneSpectrum R, [v.adicCompletion K, v.adicCompletionIntegers K]_[𝓟 {w}ᶜ] :=
  ⟨Pi.single (M := fun v : HeightOneSpectrum R => v.adicCompletion K) w y, by
    rw [eventually_principal]
    intro v hv
    have hv' : v ≠ w := hv
    show Pi.single (M := fun v : HeightOneSpectrum R => v.adicCompletion K) w y v ∈ v.adicCompletionIntegers K
    rw [Pi.single_eq_of_ne hv']
    exact (v.adicCompletionIntegers K).zero_mem⟩

lemma cof_le (w : HeightOneSpectrum R) : (cofinite : Filter (HeightOneSpectrum R)) ≤ 𝓟 {w}ᶜ :=
  le_principal_iff.mpr (Set.Finite.compl_mem_cofinite (Set.finite_singleton w))

def singleTerm₂ (w : HeightOneSpectrum R) (y : w.adicCompletion K) : FiniteAdeleRing R K :=
  RestrictedProduct.inclusion _ _ (cof_le w) (singleRestrictedProduct w y)

lemma adeleSingle_apply (w : HeightOneSpectrum R) (y : w.adicCompletion K) (v : HeightOneSpectrum R) :
    singleTerm₂ w y v = Pi.single (M := fun v : HeightOneSpectrum R => v.adicCompletion K) w y v := rfl

lemma continuous_adeleSingle (w : HeightOneSpectrum R) : Continuous (singleTerm₂ (K := K) w) := by
  have h1 : Continuous (singleRestrictedProduct (K := K) w) := by
    rw [RestrictedProduct.continuous_rng_of_principal]
    exact continuous_single (A := fun v : HeightOneSpectrum R => v.adicCompletion K) w
  exact (RestrictedProduct.continuous_inclusion (cof_le w)).comp h1

lemma finiteAdele_mul_apply (x y : FiniteAdeleRing R K) (v : HeightOneSpectrum R) : (x * y) v = x v * y v := rfl
lemma finiteAdele_add_apply₂ (x y : FiniteAdeleRing R K) (v : HeightOneSpectrum R) : (x + y) v = x v + y v := rfl
lemma finiteAdele_zero_apply (v : HeightOneSpectrum R) : (0 : FiniteAdeleRing R K) v = 0 := rfl
lemma finiteAdele_one_apply (v : HeightOneSpectrum R) : (1 : FiniteAdeleRing R K) v = 1 := rfl

lemma mul_adeleSingle_one (w : HeightOneSpectrum R) (x : FiniteAdeleRing R K) : x * singleTerm₂ w 1 = singleTerm₂ w (x w) := by
  apply FiniteAdeleRing.ext
  intro v
  rw [finiteAdele_mul_apply, adeleSingle_apply, adeleSingle_apply]
  by_cases h : v = w
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

lemma adeleSingle_mul₂ (w : HeightOneSpectrum R) (y z : w.adicCompletion K) : singleTerm₂ w (y * z) = singleTerm₂ w y * singleTerm₂ w z := by
  apply FiniteAdeleRing.ext
  intro v
  rw [finiteAdele_mul_apply, adeleSingle_apply, adeleSingle_apply, adeleSingle_apply]
  by_cases h : v = w
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

lemma adeleSingle_zero (w : HeightOneSpectrum R) : singleTerm₂ w (0 : w.adicCompletion K) = 0 := by
  apply FiniteAdeleRing.ext
  intro v
  rw [finiteAdele_zero_apply, adeleSingle_apply]
  simp

lemma adeleSingle_pow_succ (w : HeightOneSpectrum R) (y : w.adicCompletion K) (n : ℕ) : singleTerm₂ w (y ^ (n + 1)) = singleTerm₂ w y ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, adeleSingle_mul₂, ih, ← pow_succ]

lemma algebraMap_mul_adeleSingle_one (w : HeightOneSpectrum R) (k : K) :
    algebraMap K (FiniteAdeleRing R K) k * singleTerm₂ w 1 = singleTerm₂ w (algebraMap K (w.adicCompletion K) k) := by
  rw [mul_adeleSingle_one]; rfl

def emP (S : Finset (HeightOneSpectrum R)) :
    Πʳ v : HeightOneSpectrum R, [v.adicCompletion K, v.adicCompletionIntegers K]_[𝓟 Set.univ] :=
  ⟨fun v => if v ∈ S then 1 else 0, by
    rw [eventually_principal]
    intro v _
    show (if v ∈ S then 1 else 0 : v.adicCompletion K) ∈ v.adicCompletionIntegers K
    split_ifs
    · exact (v.adicCompletionIntegers K).one_mem
    · exact (v.adicCompletionIntegers K).zero_mem⟩

def em (S : Finset (HeightOneSpectrum R)) : FiniteAdeleRing R K :=
  RestrictedProduct.inclusion _ _ (le_principal_iff.mpr univ_mem) (emP S)

lemma em_apply (S : Finset (HeightOneSpectrum R)) (v : HeightOneSpectrum R) :
    em (K := K) S v = if v ∈ S then 1 else 0 := rfl

lemma tendsto_em : Tendsto (em (R := R) (K := K)) atTop (𝓝 1) := by
  have h1 : Tendsto (emP (R := R) (K := K)) atTop (𝓝 1) := by
    rw [RestrictedProduct.isEmbedding_coe_of_principal.isInducing.tendsto_nhds_iff, tendsto_pi_nhds]
    intro v
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop {v}] with S hS
    have hv : v ∈ S := hS (Finset.mem_singleton_self v)
    show (1 : v.adicCompletion K) = if v ∈ S then 1 else 0
    rw [if_pos hv]
  exact ((RestrictedProduct.continuous_inclusion (le_principal_iff.mpr univ_mem)).tendsto 1).comp h1

variable {L : Type*} [NormedField L] [IsUltrametricDist L]

lemma idem {z : L} (h : z * z = z) : z = 0 ∨ z = 1 := by
  by_cases hz : z = 0
  · exact Or.inl hz
  · exact Or.inr (mul_left_cancel₀ hz (by rw [h, mul_one]))

lemma em_idem (S : Finset (HeightOneSpectrum R)) : em (K := K) S * em S = em S := by
  apply FiniteAdeleRing.ext
  intro v
  rw [finiteAdele_mul_apply, em_apply]
  split_ifs <;> simp

lemma ex_place_of (F : FiniteAdeleRing R K →+* L) (S : Finset (HeightOneSpectrum R)) (hS : F (em S) = 1) :
    ∃ v, F (singleTerm₂ v 1) = 1 := by
  induction S using Finset.induction_on with
  | empty =>
    have h0 : em (R := R) (K := K) ∅ = 0 := by
      apply FiniteAdeleRing.ext; intro v; rw [em_apply, finiteAdele_zero_apply]; simp
    rw [h0, map_zero] at hS
    exact absurd hS zero_ne_one
  | insert a S ha ih =>
    have hi : em (K := K) (insert a S) = em S + singleTerm₂ a 1 := by
      apply FiniteAdeleRing.ext
      intro v
      rw [finiteAdele_add_apply₂, em_apply, em_apply, adeleSingle_apply]
      by_cases hv : v = a
      · subst hv; simp [ha]
      · simp [hv, Finset.mem_insert]
    rw [hi, map_add] at hS
    have hid : F (singleTerm₂ a 1) * F (singleTerm₂ a 1) = F (singleTerm₂ a 1) := by rw [← map_mul, ← adeleSingle_mul₂, mul_one]
    rcases idem hid with h | h
    · rw [h, add_zero] at hS; exact ih hS
    · exact ⟨a, h⟩

lemma ex_place (F : FiniteAdeleRing R K →+* L) (hF : Continuous F) : ∃ v, F (singleTerm₂ v 1) = 1 := by
  have ht : Tendsto (fun S => F (em (K := K) S)) atTop (𝓝 1) := by
    have := (hF.tendsto 1).comp (tendsto_em (R := R) (K := K))
    rwa [map_one] at this
  obtain ⟨S, hS⟩ := (ht.eventually_ne (one_ne_zero)).exists
  have hid : F (em S) * F (em S) = F (em S) := by rw [← map_mul, em_idem]
  rcases idem hid with h | h
  · exact absurd h hS
  · exact ex_place_of F S h

lemma small (F : FiniteAdeleRing R K →+* L) (hF : Continuous F) (v : HeightOneSpectrum R)
    (y : v.adicCompletion K) (hy : Valued.v y < 1) : ‖F (singleTerm₂ v y)‖ < 1 := by
  have h1 := Valued.tendsto_zero_pow_of_v_lt_one hy
  have h2 : Tendsto (fun n : ℕ => F (singleTerm₂ v (y ^ n))) atTop (𝓝 0) := by
    have := ((hF.comp (continuous_adeleSingle v)).tendsto 0).comp h1
    simpa [Function.comp_def, adeleSingle_zero] using this
  have h3 : Tendsto (fun n : ℕ => F (singleTerm₂ v y) ^ (n + 1)) atTop (𝓝 0) := by
    have := h2.comp (tendsto_add_atTop_nat 1)
    refine this.congr (fun n => ?_)
    simp only [Function.comp_apply]
    rw [adeleSingle_pow_succ, map_pow]
  by_contra hc
  rw [not_lt] at hc
  have h4 := h3.norm
  rw [norm_zero] at h4
  have h5 : ∀ n : ℕ, 1 ≤ ‖F (singleTerm₂ v y) ^ (n + 1)‖ := fun n => by rw [norm_pow]; exact one_le_pow₀ hc
  have := ge_of_tendsto' h4 h5
  linarith

lemma val_lt (v : HeightOneSpectrum R) (t : R) (ht : t ∈ v.asIdeal) :
    Valued.v (algebraMap K (v.adicCompletion K) (algebraMap R K t)) < 1 := by
  have := valuedAdicCompletion_eq_valuation' (v := v) (algebraMap R K t)
  rw [show (algebraMap K (v.adicCompletion K) (algebraMap R K t)) = ((algebraMap R K t : K) : v.adicCompletion K) from rfl, this]
  exact (valuation_lt_one_iff_mem (K := K) v t).mpr ht

lemma same_place (F G : FiniteAdeleRing R K →+* L) (hF : Continuous F) (hG : Continuous G)
    (hFG : ∀ k : K, F (algebraMap K _ k) = G (algebraMap K _ k)) (v w : HeightOneSpectrum R)
    (hv : F (singleTerm₂ v 1) = 1) (hw : G (singleTerm₂ w 1) = 1) : v = w := by
  by_contra hne
  have hne' : v.asIdeal ≠ w.asIdeal := fun h => hne (HeightOneSpectrum.ext h)
  have hcop : v.asIdeal ⊔ w.asIdeal = ⊤ := Ideal.IsMaximal.coprime_of_ne v.isMaximal w.isMaximal hne'
  have h1mem : (1 : R) ∈ v.asIdeal ⊔ w.asIdeal := by rw [hcop]; exact Submodule.mem_top
  obtain ⟨t, ht, s, hs, hts⟩ := Submodule.mem_sup.mp h1mem
  have key : ∀ (H : FiniteAdeleRing R K →+* L), Continuous H → ∀ u, H (singleTerm₂ u 1) = 1 → ∀ r ∈ u.asIdeal,
      ‖H (algebraMap K _ (algebraMap R K r))‖ < 1 := by
    intro H hH u hu r hr
    rw [← mul_one (H _), ← hu, ← map_mul, algebraMap_mul_adeleSingle_one]
    exact small H hH u _ (val_lt u r hr)
  have h1 := key F hF v hv t ht
  have h2 := key G hG w hw s hs
  rw [hFG] at h1
  have hsum : G (algebraMap K _ (algebraMap R K t)) + G (algebraMap K _ (algebraMap R K s)) = 1 := by
    rw [← map_add, ← map_add, ← map_add, hts, map_one, map_one, map_one]
  have h3 := IsUltrametricDist.norm_add_le_max (G (algebraMap K _ (algebraMap R K t))) (G (algebraMap K _ (algebraMap R K s)))
  rw [hsum, norm_one] at h3
  exact absurd h3 (not_le.mpr (max_lt h1 h2))

lemma eq_on_place (F G : FiniteAdeleRing R K →+* L) (hF : Continuous F) (hG : Continuous G)
    (hFG : ∀ k : K, F (algebraMap K _ k) = G (algebraMap K _ k)) (w : HeightOneSpectrum R)
    (hv : F (singleTerm₂ w 1) = 1) (hw : G (singleTerm₂ w 1) = 1) : F = G := by
  have hd : (fun y => F (singleTerm₂ w y)) = (fun y => G (singleTerm₂ w y)) := by
    refine (HeightOneSpectrum.denseRange_algebraMap (K := K) (v := w)).equalizer
      (hF.comp (continuous_adeleSingle w)) (hG.comp (continuous_adeleSingle w)) ?_
    funext k
    simp only [Function.comp_apply]
    rw [← algebraMap_mul_adeleSingle_one, map_mul, map_mul, hv, hw, mul_one, mul_one, hFG]
  ext x
  rw [← mul_one (F x), ← hv, ← map_mul, mul_adeleSingle_one, ← mul_one (G x), ← hw, ← map_mul, mul_adeleSingle_one]
  exact congrFun hd (x w)

theorem ringHom_eq (F G : FiniteAdeleRing R K →+* L) (hF : Continuous F) (hG : Continuous G)
    (hFG : ∀ k : K, F (algebraMap K _ k) = G (algebraMap K _ k)) : F = G := by
  obtain ⟨v, hv⟩ := ex_place F hF
  obtain ⟨w, hw⟩ := ex_place G hG
  obtain rfl := same_place F G hF hG hFG v w hv hw
  exact eq_on_place F G hF hG hFG v hv hw

end ArtinGaloisProofs.FactorPermutationIntertwines
