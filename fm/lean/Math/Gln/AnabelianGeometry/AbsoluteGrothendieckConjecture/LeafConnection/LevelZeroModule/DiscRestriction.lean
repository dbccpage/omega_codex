import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LevelZeroModule.Specialisation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.Stability

set_option autoImplicit false

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt Filter Topology 
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {m h : ℕ} {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ} {A' : Set (Fin h → ℤ_[p])}
  {io : ℂ_[p] →+* CC}

omit [IsUltrametricDist CC] [CharZero CC] in
theorem characterSumBound_mono {f : PS m CC} {K K' : ℝ} (hf : DLe β A' r f K) (hK : K ≤ K') : DLe β A' r f K' := by
  obtain ⟨T, g, hT, e, hg⟩ := hf
  exact ⟨T, g, hT, e, fun a ha => gaussLe_mono (hg a ha) hK⟩

theorem characterSumBound_add (hr : ∀ i, 0 ≤ r i) {f f' : PS m CC} {K : ℝ} (hK : 0 ≤ K) (hf : DLe β A' r f K)
    (hf' : DLe β A' r f' K) : DLe β A' r (f + f') K := by
  obtain ⟨T, g, hT, rfl, hg⟩ := hf
  obtain ⟨T', g', hT', rfl, hg'⟩ := hf'
  have := characterSumBound_sum (β := β) (A' := A') hr (T.disjSum T') (Sum.elim id id) (Sum.elim g g') hK ?_ ?_
  · rwa [Finset.sum_disjSum] at this
  · rintro (x | x) hx
    · exact hT x (Finset.inl_mem_disjSum.mp hx)
    · exact hT' x (Finset.inr_mem_disjSum.mp hx)
  · rintro (x | x) hx
    · exact hg x (Finset.inl_mem_disjSum.mp hx)
    · exact hg' x (Finset.inr_mem_disjSum.mp hx)

theorem dle_finset_sum (hr : ∀ i, 0 ≤ r i) {ι : Type} (s : Finset ι) (F : ι → PS m CC) {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ j ∈ s, DLe β A' r (F j) K) : DLe β A' r (∑ j ∈ s, F j) K :=
  Finset.sum_induction F (fun f => DLe β A' r f K) (fun _ _ => characterSumBound_add hr hK)
    ⟨∅, fun _ => 0, by simp, by simp, by simp⟩ hF

theorem characterSumBound_mul (hr : ∀ i, 0 ≤ r i) (hβ : ∀ i a b, β i (a + b) = β i a + β i b)
    (hadd : ∀ a ∈ A', ∀ b ∈ A', a + b ∈ A') {f f' : PS m CC} {K K' : ℝ} (hK : 0 ≤ K) (hK' : 0 ≤ K')
    (hf : DLe β A' r f K) (hf' : DLe β A' r f' K') : DLe β A' r (f * f') (K * K') := by
  obtain ⟨T, g, hT, rfl, hg⟩ := hf
  obtain ⟨T', g', hT', rfl, hg'⟩ := hf'
  have := characterSumBound_sum (β := β) (A' := A') hr (T ×ˢ T') (fun x => x.1 + x.2) (fun x => g x.1 * g' x.2)
    (mul_nonneg hK hK') (fun x hx => hadd _ (hT _ (Finset.mem_product.mp hx).1) _ (hT' _ (Finset.mem_product.mp hx).2))
    (fun x hx => gaussLe_mul hr (hg _ (Finset.mem_product.mp hx).1) (hg' _ (Finset.mem_product.mp hx).2))
  convert this using 1
  rw [Finset.sum_mul_sum, Finset.sum_product]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [character_add₂ hβ]; ring

theorem characterSumBound_of_polydiscBound (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (h0 : (0 : Fin h → ℤ_[p]) ∈ A') {g : PS m CC}
    {K : ℝ} (hg : HasGaussNormLe r g K) : DLe β A' r g K := by
  simpa [character_zero₂ hβ] using characterSumBound_character_mul (β := β) h0 hg

theorem characterSumBound_univ_mul (hr : ∀ i, 0 ≤ r i) (hβ : ∀ i a b, β i (a + b) = β i a + β i b) {f f' : PS m CC} {K K' : ℝ}
    (hK : 0 ≤ K) (hK' : 0 ≤ K') (hf : DLe β Set.univ r f K) (hf' : DLe β Set.univ r f' K') :
    DLe β Set.univ r (f * f') (K * K') := characterSumBound_mul hr hβ (fun _ _ _ _ => Set.mem_univ _) hK hK' hf hf'

theorem characterSumBound_univ_pow (hr : ∀ i, 0 ≤ r i) (hβ : ∀ i a b, β i (a + b) = β i a + β i b) {f : PS m CC} {K : ℝ}
    (hK : 0 ≤ K) (hf : DLe β Set.univ r f K) (n : ℕ) : DLe β Set.univ r (f ^ n) (K ^ n) := by
  induction n with
  | zero => simpa using characterSumBound_of_polydiscBound hβ (Set.mem_univ _) (gaussLe_one₂ r)
  | succ k ih => rw [pow_succ, pow_succ]; exact characterSumBound_univ_mul hr hβ (by positivity) hK ih hf

theorem characterSumBound_univ_variable (hr : ∀ i, 0 ≤ r i) (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (l : Fin h) :
    DLe β Set.univ r (basisExpSubOne β l) 1 := by
  have := characterSumBound_add hr zero_le_one (characterSumBound_character_mul (β := β) (Set.mem_univ (Pi.single l 1)) (gaussLe_one₂ r))
    (characterSumBound_of_polydiscBound hβ (Set.mem_univ _) (gaussLe_neg (gaussLe_one₂ r)))
  rwa [mul_one, ← sub_eq_add_neg] at this

theorem exists_characterSumBound_variable_pow_half (hL : extendsPadicNorm CC p) (hr : ∀ i, 0 ≤ r i) (hβ : ∀ i a b, β i (a + b) = β i a + β i b) :
    ∃ L : ℕ, 0 < L ∧ ∀ l, DLe β Set.univ r (basisExpSubOne β l ^ L) (1 / 2) := by
  have hp : p.Prime := Fact.out
  have hom : 0 < expConvergenceRadius p := padicExpRadius_pos
  obtain ⟨k, hk⟩ := exists_norm_prime_pow_nsmul_le hL hr (fun (l : Fin h) i => β i (Pi.single l 1))
    (c := 1 / 2 * expConvergenceRadius p) (by positivity)
  refine ⟨p ^ k, pow_pos hp.pos k, fun l => ?_⟩
  obtain ⟨N, hN⟩ : ∃ N, p ^ k = N + 1 := ⟨p ^ k - 1, by have := pow_pos hp.pos k; omega⟩
  have hsm := characterSumBound_of_polydiscBound hβ (Set.mem_univ _) (Le_ex_sub_one hL hr (by norm_num) (by norm_num) (hk l))
  rw [expSeries_nsmul, show (ex fun i => β i (Pi.single l 1)) = basisExpSubOne β l + 1 by simp [basisExpSubOne]] at hsm
  have key : basisExpSubOne β l ^ p ^ k = ((basisExpSubOne β l + 1) ^ p ^ k - 1) +
      ∑ j ∈ Finset.range N, MvPowerSeries.C (-(((p ^ k).choose (j + 1) : ℕ) : CC)) * basisExpSubOne β l ^ (j + 1) := by
    have e := add_pow (basisExpSubOne β l) 1 (p ^ k)
    rw [Finset.sum_range_succ, show Finset.range (p ^ k) = Finset.range (N + 1) by rw [hN],
      Finset.sum_range_succ'] at e
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one,
      map_natCast, map_neg, neg_mul, Finset.sum_neg_distrib] at e ⊢
    rw [e, Finset.sum_congr rfl fun j _ => mul_comm (((p ^ k).choose (j + 1) : ℕ) : PS m CC) _]; ring
  rw [key]
  refine characterSumBound_add hr (by norm_num) hsm (dle_finset_sum hr _ _ (by norm_num) fun j hj => ?_)
  have hj' := Finset.mem_range.mp hj
  refine characterSumBound_mono (characterSumBound_univ_mul hr hβ (norm_nonneg _) (by positivity) (characterSumBound_of_polydiscBound hβ (Set.mem_univ _) (gaussLe_C _))
    (characterSumBound_univ_pow hr hβ zero_le_one (characterSumBound_univ_variable hr hβ l) (j + 1))) ?_
  rw [one_pow, mul_one, norm_neg]
  exact W71.Fn.fn_norm_choose hL k (j + 1) (by omega) (by omega)

theorem exists_characterSumBound_monomial (hL : extendsPadicNorm CC p) (hr : ∀ i, 0 ≤ r i) (hβ : ∀ i a b, β i (a + b) = β i a + β i b) :
    ∃ K : ℕ, 0 < K ∧ ∀ d : Fin h →₀ ℕ,
      DLe β Set.univ r (d.prod fun l e => basisExpSubOne β l ^ e) ((1 / 2) ^ (d.degree / K)) := by
  classical
  obtain ⟨L, hL0, hLY⟩ := exists_characterSumBound_variable_pow_half hL hr hβ
  have h1 : ∀ l n, DLe β Set.univ r (basisExpSubOne β l ^ n) 1 := fun l n => by
    simpa using characterSumBound_univ_pow hr hβ zero_le_one (characterSumBound_univ_variable hr hβ l) n
  have hP : ∀ (s : Finset (Fin h)) (d : Fin h → ℕ), DLe β Set.univ r (∏ l ∈ s, basisExpSubOne β l ^ d l) 1 := fun s d =>
    Finset.prod_induction _ (fun f => DLe β Set.univ r f 1)
      (fun _ _ ha hb => by simpa using characterSumBound_univ_mul hr hβ zero_le_one zero_le_one ha hb)
      (characterSumBound_of_polydiscBound hβ (Set.mem_univ _) (gaussLe_one₂ r)) fun l _ => h1 l _
  refine ⟨h * L + 1, Nat.succ_pos _, fun d => ?_⟩
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  obtain ⟨n, hn⟩ : ∃ n, n = d.degree / (h * L + 1) := ⟨_, rfl⟩
  rw [← hn]
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · rw [h0, pow_zero]; exact hP _ _
  have h2 : n * (h * L + 1) ≤ d.degree := hn ▸ Nat.div_mul_le_self _ _
  obtain ⟨i, hi⟩ : ∃ i, n * L ≤ d i := by
    by_contra hc
    have h2 : d.degree ≤ h * (n * L) := by
      rw [Finsupp.degree_eq_sum]
      refine (Finset.sum_le_card_nsmul _ _ (n * L) fun i _ => (not_le.mp fun h3 => hc ⟨i, h3⟩).le).trans ?_
      simp
    nlinarith
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hi
  rw [← Finset.mul_prod_erase Finset.univ (fun j => basisExpSubOne β j ^ d j) (Finset.mem_univ i), he, pow_add,
    mul_comm n L, pow_mul, mul_assoc]
  simpa using characterSumBound_univ_mul hr hβ (by positivity) (by positivity) (characterSumBound_univ_pow hr hβ (by norm_num) (hLY i) n)
    (characterSumBound_univ_mul hr hβ zero_le_one zero_le_one (h1 i e) (hP (Finset.univ.erase i) d))

theorem m0_reps (S : ∃ Ξ, thickLeafComponentSetting io β r Ξ) : ∃ T : Finset (Fin h → ℤ_[p]), ∀ a, ∃ ξ ∈ T,
    ∀ i, r i * ‖β i (a - ξ)‖ < expConvergenceRadius p := by
  classical
  obtain ⟨Ξ, S⟩ := S
  choose π hπ _ using S.rep
  refine ⟨(Fintype.piFinset Ξ).image fun c => Function.invFun (fun a i => π i a) c, fun a =>
    ⟨_, Finset.mem_image_of_mem _ (Fintype.mem_piFinset.mpr fun i => (hπ i a).1), fun i => ?_⟩⟩
  have e : π i (Function.invFun (fun a i => π i a) fun i => π i a) = π i a :=
    congrFun (Function.invFun_eq (f := fun a i => π i a) ⟨a, rfl⟩) i
  set b := Function.invFun (fun a i => π i a) fun i => π i a
  have h1 := (hπ i a).2
  have h2 := (hπ i b).2
  rw [e] at h2
  have : β i (a - b) = β i (a - π i a) - β i (b - π i a) := by
    rw [← thickLeaf_beta_sub (Set_add S)]; congr 1; abel
  rw [this, sub_eq_add_neg (β i _)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_add_le_max _ _) (S.pos i).le) ?_
  rw [mul_max_of_nonneg _ _ (S.pos i).le, norm_neg]
  exact max_lt h1 h2

theorem m0_regroup (hL : extendsPadicNorm CC p) (hr : ∀ i, 0 ≤ r i) (hβ : ∀ i a b, β i (a + b) = β i a + β i b)
    {T : Finset (Fin h → ℤ_[p])} (hT : ∀ a, ∃ ξ ∈ T, ∀ i, r i * ‖β i (a - ξ)‖ < expConvergenceRadius p) {f : PS m CC} {K : ℝ}
    (hK : 0 ≤ K) (hf : DLe β Set.univ r f K) :
    ∃ g : (Fin h → ℤ_[p]) → PS m CC, f = ∑ a ∈ T, br β a * g a ∧ ∀ a, HasGaussNormLe r (g a) K := by
  classical
  obtain ⟨T', u, -, rfl, hu⟩ := hf
  choose π hπ hs using hT
  refine ⟨fun c => ∑ a ∈ T'.filter (fun a => π a = c), br β (a - π a) * u a, ?_, fun c =>
    gaussLe_sum hr _ _ hK fun a ha => by
      simpa [br] using gaussLe_mul hr (gaussLe_expSeries_one hL hr (hs a)) (hu a (Finset.mem_filter.mp ha).1)⟩
  rw [← Finset.sum_fiberwise_of_maps_to (s := T') (t := T) (g := π) (fun a _ => hπ a)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← (Finset.mem_filter.mp ha).2, ← mul_assoc, ← character_add₂ hβ, add_sub_cancel]

variable [CompleteSpace CC]

theorem leafRestriction_mem_characterSumFunctions (hio : ∀ x, ‖io x‖ = ‖x‖)
    (lin : ∀ i a, β i a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β i (Pi.single l 1)) (hr : ∀ i, 0 < r i) {f : padicComplexPowerSeries p h}
    (hf : f ∈ openDiscConvergentSubring p h) : onL io β f ∈ CharacterSumFunctions β Set.univ r := by
  have hL := W71.Fn.fn_padic io hio
  have hβ := beta_add_of_lin io lin
  have hr' : ∀ i, 0 ≤ r i := fun i => (hr i).le
  obtain ⟨T, hT⟩ := m0_reps (Set_exists hio lin hr)
  obtain ⟨K, hK, hM⟩ := exists_characterSumBound_monomial hL hr' hβ
  have hl := W71.Fn.fn_lim hK f hf
  obtain ⟨B, hB⟩ := hl.bddAbove_range_of_cofinite
  have hB' := fun d => hB ⟨d, rfl⟩
  choose u hu hub using fun d : Fin h →₀ ℕ => m0_regroup hL hr' hβ hT (by positivity)
    (characterSumBound_univ_mul hr' hβ (norm_nonneg _) (by positivity)
      (characterSumBound_of_polydiscBound hβ (Set.mem_univ _) (gaussLe_C (io (MvPowerSeries.coeff d f)))) (hM d))
  simp only [hio] at hub
  choose g hg hgs using fun a => exists_gaussLe_hasSum_coeff hr (fun d => u d a) _ (fun d => hub d a) hl
    (le_trans (by positivity) (hB' 0)) hB'
  refine ⟨B, T, g, fun _ _ => trivial, MvPowerSeries.ext fun I => (onL_hasSum io β f I).unique ?_, fun a _ => hg a⟩
  simp only [hu, map_sum]
  exact hasSum_sum fun a _ => hasSum_coeff_mul_left _ (hgs a) I

theorem leafRestriction_mem_genericCharacterSums (hio : ∀ x, ‖io x‖ = ‖x‖)
    (lin : ∀ i a, β i a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β i (Pi.single l 1)) {f : padicComplexPowerSeries p h}
    (hf : f ∈ openDiscConvergentSubring p h) : onL io β f ∈ DD β Set.univ := fun _ hG => leafRestriction_mem_characterSumFunctions hio lin (fun i => (hG i).1) hf

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule
