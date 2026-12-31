import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.Components
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.LeafRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.HolomorphicFunctions.RestrictionHolomorphic

set_option autoImplicit false

namespace AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}
  {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}
  [IsUltrametricDist CC] [CharZero CC] {io : ℂ_[p] →+* CC} {Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])}
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt

def basisExpSubOne (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (l : Fin h) : PS m CC := (ex fun i => β i (Pi.single l 1)) - 1

theorem HLe_one (S : thickLeafComponentSetting io β r Ξ) : HLe β r (1 : PS m CC) 1 :=
  HLe_of_Le (additiveForm_apply_zero (Set_add S)) (gaussLe_one₂ r)

theorem HLe_ex_one (a : Fin (m + 1) → Fin h → ℤ_[p]) : HLe β r (ex fun i => β i (a i)) 1 := by
  simpa using HLe_ex (β := β) a (gaussLe_one₂ r)

theorem HLe_pow (S : thickLeafComponentSetting io β r Ξ) {f : PS m CC} {K : ℝ} (hf : HLe β r f K) (n : ℕ) :
    HLe β r (f ^ n) (K ^ n) := by
  induction n with
  | zero => simpa using HLe_one S
  | succ n ih => rw [pow_succ, pow_succ]; exact HLe_mul (Set_nn S) (Set_add S) ih hf

theorem HLe_sum_le (hr : ∀ i, 0 ≤ r i) {ι : Type} (s : Finset ι) (F : ι → PS m CC) {K : ℝ}
    (hF : ∀ x ∈ s, HLe β r (F x) K) : HLe β r (∑ x ∈ s, F x) K :=
  Finset.sum_induction F (fun f => HLe β r f K) (fun _ _ h1 h2 => by simpa using HLe_add hr h1 h2)
    HLe_zero hF

theorem HLe_prod_one (S : thickLeafComponentSetting io β r Ξ) {ι : Type} (s : Finset ι) (F : ι → PS m CC)
    (hF : ∀ x ∈ s, HLe β r (F x) 1) : HLe β r (∏ x ∈ s, F x) 1 :=
  Finset.prod_induction F (fun f => HLe β r f 1)
    (fun _ _ h1 h2 => by simpa using HLe_mul (Set_nn S) (Set_add S) h1 h2) (HLe_one S) hF

theorem HLe_Y (S : thickLeafComponentSetting io β r Ξ) (l : Fin h) : HLe β r (basisExpSubOne β l) 1 := by
  simpa [basisExpSubOne] using HLe_sub (Set_nn S) (HLe_ex_one (β := β) fun _ => Pi.single l 1) (HLe_one S)

theorem exists_norm_prime_pow_nsmul_le (hL : extendsPadicNorm CC p) (hr : ∀ i, 0 ≤ r i) {ι : Type} [Fintype ι]
    (y : ι → Fin (m + 1) → CC) {c : ℝ} (hc : 0 < c) :
    ∃ k : ℕ, ∀ l i, r i * ‖(((p ^ k : ℕ) • y l) i)‖ ≤ c := by
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_prime_lt_one₃
  have : ∀ l i, ∀ᶠ k : ℕ in atTop, r i * ‖(((p ^ k : ℕ) • y l) i)‖ ≤ c := fun l i => by
    have h1 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hp1).mul_const ‖y l i‖).const_mul (r i)
    rw [zero_mul, mul_zero] at h1
    refine (h1.eventually_le_const hc).mono fun k hk => ?_
    rwa [Pi.smul_apply, nsmul_eq_mul, norm_mul, Nat.cast_pow, norm_pow, norm_prime_of_extendsPadicNorm hL]
  exact (eventually_all.mpr fun l => eventually_all.mpr fun i => this l i).exists

theorem HLe_Y_pow (S : thickLeafComponentSetting io β r Ξ) : ∃ L : ℕ, 0 < L ∧ ∀ l, HLe β r (basisExpSubOne β l ^ L) (1 / 2) := by
  have hp : p.Prime := Fact.out
  have hom : 0 < expConvergenceRadius p := padicExpRadius_pos
  have hr := Set_nn S
  obtain ⟨k, hk⟩ := exists_norm_prime_pow_nsmul_le (extendsPadicNorm_of_thickLeaf S) hr (fun (l : Fin h) i => β i (Pi.single l 1))
    (c := 1 / 2 * expConvergenceRadius p) (by positivity)
  refine ⟨p ^ k, pow_pos hp.pos k, fun l => ?_⟩
  obtain ⟨N, hN⟩ : ∃ N, p ^ k = N + 1 := ⟨p ^ k - 1, by have := pow_pos hp.pos k; omega⟩
  have hsm := HLe_of_Le (additiveForm_apply_zero (Set_add S))
    (Le_ex_sub_one (extendsPadicNorm_of_thickLeaf S) hr (by norm_num) (by norm_num) (hk l))
  rw [GaussPointLeaf.expSeries_nsmul, show (ex fun i => β i (Pi.single l 1)) = basisExpSubOne β l + 1 by simp [basisExpSubOne]] at hsm
  have key : basisExpSubOne β l ^ p ^ k = ((basisExpSubOne β l + 1) ^ p ^ k - 1) -
      ∑ j ∈ Finset.range N, MvPowerSeries.C ((((p ^ k).choose (j + 1) : ℕ) : CC)) * basisExpSubOne β l ^ (j + 1) := by
    have e := add_pow (basisExpSubOne β l) 1 (p ^ k)
    rw [Finset.sum_range_succ, show Finset.range (p ^ k) = Finset.range (N + 1) by rw [hN],
      Finset.sum_range_succ'] at e
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one,
      map_natCast] at e ⊢
    rw [e, Finset.sum_congr rfl fun j _ => mul_comm (((p ^ k).choose (j + 1) : ℕ) : PS m CC) _]; ring
  rw [key]
  have hsum := HLe_sum_le (β := β) hr (Finset.range N) (fun j =>
      MvPowerSeries.C ((((p ^ k).choose (j + 1) : ℕ) : CC)) * basisExpSubOne β l ^ (j + 1)) (K := 1 / 2) fun j hj => by
    have hj' := Finset.mem_range.mp hj
    refine HLe_mono (HLe_C_mul hr _ (HLe_pow S (HLe_Y S l) (j + 1))) ?_
    rw [one_pow, mul_one]
    exact W71.Fn.fn_norm_choose (extendsPadicNorm_of_thickLeaf S) k (j + 1) (by omega) (by omega)
  have := HLe_sub hr hsm hsum
  rwa [max_self] at this

theorem HLe_mon (S : thickLeafComponentSetting io β r Ξ) : ∃ K : ℕ, 0 < K ∧ ∀ d : Fin h →₀ ℕ,
    HLe β r (d.prod fun l e => basisExpSubOne β l ^ e) ((1 / 2) ^ (d.degree / K)) := by
  classical
  obtain ⟨L, hL, hLY⟩ := HLe_Y_pow S
  have h1 : ∀ l n, HLe β r (basisExpSubOne β l ^ n) 1 := fun l n => by simpa using HLe_pow S (HLe_Y S l) n
  refine ⟨h * L + 1, Nat.succ_pos _, fun d => ?_⟩
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  obtain ⟨n, hn⟩ : ∃ n, n = d.degree / (h * L + 1) := ⟨_, rfl⟩
  rw [← hn]
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · rw [h0, pow_zero]; exact HLe_prod_one S _ _ fun l _ => h1 l _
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
  simpa using HLe_mul (Set_nn S) (Set_add S) (HLe_pow S (hLY i) n) (HLe_mul (Set_nn S)
    (Set_add S) (h1 i e) (HLe_prod_one S (Finset.univ.erase i) _ fun l _ => h1 l (d l)))

omit [IsUltrametricDist CC] [CharZero CC] in
theorem onL_hasSum (io : ℂ_[p] →+* CC) (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (f : padicComplexPowerSeries p h)
    (I : Fin (m + 1) →₀ ℕ) : HasSum (fun d : Fin h →₀ ℕ => MvPowerSeries.coeff I
      (MvPowerSeries.C (io (MvPowerSeries.coeff d f)) * d.prod fun l e => basisExpSubOne β l ^ e))
      (MvPowerSeries.coeff I (onL io β f)) := by
  have hs : MvPowerSeries.HasSubst (basisExpSubOne β) := GaussPointLeaf.onL_hs β
  have e := MvPowerSeries.coeff_subst hs (MvPowerSeries.map io f) I
  have hf := MvPowerSeries.coeff_subst_finite hs (MvPowerSeries.map io f) I
  simp only [MvPowerSeries.coeff_map, smul_eq_mul] at e hf
  simp only [MvPowerSeries.coeff_C_mul]
  show HasSum _ (MvPowerSeries.coeff I (MvPowerSeries.subst (basisExpSubOne β) (MvPowerSeries.map io f)))
  rw [e, ← tsum_eq_finsum (L := SummationFilter.unconditional _) hf]
  exact (summable_of_hasFiniteSupport hf).hasSum
end
end AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
