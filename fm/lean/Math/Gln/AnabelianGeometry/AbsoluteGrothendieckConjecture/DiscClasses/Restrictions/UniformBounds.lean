import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.Restrictions.NearComponents

namespace AbsoluteGrothendieck.DiscClassDeformation.NearComponentRestrictions
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.OpenSubgroupModule AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}
  {β β1 : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}
  [IsUltrametricDist CC] [CharZero CC] {io : ℂ_[p] →+* CC} {Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])}

theorem on_Y_pow (S : thickLeafComponentSetting io β r Ξ) {k : ℕ} (l : Fin h)
    (hk : ∀ i, r i * ‖((p ^ k : ℕ) • fun i => β i (Pi.single l 1)) i‖ ≤ 1 / 2 * expConvergenceRadius p) :
    HLe β r (basisExpSubOne β l ^ p ^ k) (1 / 2) := by
  have hp : p.Prime := Fact.out
  have hr := Set_nn S
  obtain ⟨N, hN⟩ : ∃ N, p ^ k = N + 1 := ⟨p ^ k - 1, by have := pow_pos hp.pos k; omega⟩
  have hsm := HLe_of_Le (additiveForm_apply_zero (Set_add S))
    (Le_ex_sub_one (extendsPadicNorm_of_thickLeaf S) hr (by norm_num) (by norm_num) hk)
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

theorem on_mon (S : thickLeafComponentSetting io β r Ξ) {L : ℕ} (hLY : ∀ l, HLe β r (basisExpSubOne β l ^ L) (1 / 2)) (d : Fin h →₀ ℕ) :
    HLe β r (d.prod fun l e => basisExpSubOne β l ^ e) ((1 / 2) ^ (d.degree / (h * L + 1))) := by
  classical
  have h1 : ∀ l n, HLe β r (basisExpSubOne β l ^ n) 1 := fun l n => by simpa using HLe_pow S (HLe_Y S l) n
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

theorem on_le [CompleteSpace CC] (S : thickLeafComponentSetting io β r Ξ) {L : ℕ} (hLY : ∀ l, HLe β r (basisExpSubOne β l ^ L) (1 / 2))
    (f : padicComplexPowerSeries p h) (b : (Fin h →₀ ℕ) → ℝ) (hb : Tendsto b cofinite (𝓝 0)) {B : ℝ}
    (hf : ∀ d : Fin h →₀ ℕ, ‖MvPowerSeries.coeff d f‖ * ((1 : ℝ) / 2) ^ (d.degree / (h * L + 1)) ≤ b d)
    (hB : ∀ d : Fin h →₀ ℕ, ‖MvPowerSeries.coeff d f‖ * ((1 : ℝ) / 2) ^ (d.degree / (h * L + 1)) ≤ B) :
    HLe β r (onL io β f) B := by
  refine HLe_of_hasSum S _ _ (fun d => by positivity) (fun d => ?_)
    (squeeze_zero (fun d => by positivity) hf hb) (le_trans (by positivity) (hB 0)) hB (onL_hasSum io β f)
  have := HLe_C_mul (Set_nn S) (io (MvPowerSeries.coeff d f)) (on_mon S hLY d)
  rwa [S.hio] at this

def on_Pol (io : ℂ_[p] →+* CC) (m : ℕ) (f : padicComplexPowerSeries p h) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a : ι → Fin (m + 1) → Fin h → ℤ_[p]) (c : ι → CC),
    ∀ γ : Fin (m + 1) → (Fin h → ℤ_[p]) → CC, (∀ i a b, γ i (a + b) = γ i a + γ i b) →
      onL io γ f = ∑ x, br γ (a x) * MvPowerSeries.C (c x)

omit [IsUltrametricDist CC] in
theorem on_Pol_poly (io : ℂ_[p] →+* CC) (m : ℕ) (P : MvPolynomial (Fin h) ℂ_[p]) :
    on_Pol io m (P : padicComplexPowerSeries p h) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨Unit, inferInstance, fun _ => 0, fun _ => io c, fun γ hγ => ?_⟩
    rw [MvPolynomial.coe_C, GaussPointLeaf.onL_C, Fintype.sum_unique, br,
      show (fun i => γ i ((0 : Fin (m + 1) → Fin h → ℤ_[p]) i)) = 0 from funext (additiveForm_apply_zero hγ), expSeries_zero_eq_one,
      one_mul]
  | add P Q hP hQ =>
    obtain ⟨ι, _, a, c, e⟩ := hP
    obtain ⟨κ, _, a', c', e'⟩ := hQ
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim a a', Sum.elim c c', fun γ hγ => ?_⟩
    rw [MvPolynomial.coe_add, GaussPointLeaf.onL_add, e γ hγ, e' γ hγ, Fintype.sum_sum_type]
    rfl
  | mul_X P l hP =>
    obtain ⟨ι, _, a, c, e⟩ := hP
    refine ⟨ι ⊕ ι, inferInstance, Sum.elim (fun x => a x + fun _ => Pi.single l 1) a,
      Sum.elim c fun x => -c x, fun γ hγ => ?_⟩
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, GaussPointLeaf.onL_mul, GaussPointLeaf.onL_X, e γ hγ, Fintype.sum_sum_type,
      ← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    have e1 : br γ (a x + fun _ => Pi.single l 1) = br γ (a x) * ex fun i => γ i (Pi.single l 1) := by
      rw [br, br, expSeries_mul_expSeries]; congr 1; funext i; simp [hγ]
    simp only [Sum.elim_inl, Sum.elim_inr, e1, map_neg]
    ring
end
end AbsoluteGrothendieck.DiscClassDeformation.NearComponentRestrictions
