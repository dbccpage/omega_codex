import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.FirstLemmas.Part11

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open Filter IntermediateField ProPGrothendieck.CurveTowers Multiplicative
open ProPGrothendieck.CurveTowers.T.L (LocalGaloisTower CyclicTowerLevel₂ Km admissibility_aux levelSubgroup_succ_le inv_mul_mul_mem_levelSubgroup conj_generator_pow_apply action_smul_scalar d2_mem)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {F : Type} [Field F] {A : Type} [CommRing A] [Algebra A F] (D : Derivation A F F)
theorem f2_lp {a : F} (a0 : a ≠ 0) (n : ℕ) : D (a ^ n) / a ^ n = n * D a / a := by
  rcases n with _ | n
  · simp
  · rw [Derivation.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, pow_succ]
    field_simp
theorem f2_lm {a b : F} (a0 : a ≠ 0) (b0 : b ≠ 0) : D (a * b) / (a * b) = D a / a + D b / b := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring
end
theorem abs_pow_sub_pow_le_of_isNonarchimedean {F : Type} [Field F] {v : AbsoluteValue F ℝ} (hv : IsNonarchimedean v) {a b : F} {ε M : ℝ} (M0 : 0 ≤ M) (ha : v a ≤ M) (hb : v b ≤ M) (hd : v (a - b) ≤ ε * M) (n : ℕ) :
    v (a ^ (n + 1) - b ^ (n + 1)) ≤ ε * M ^ (n + 1) := by
  rw [← Commute.geom_sum₂_mul (Commute.all a b), map_mul]
  have s : v (∑ i ∈ Finset.range (n + 1), a ^ i * b ^ (n + 1 - 1 - i)) ≤ M ^ n := CurveTowers.F.st_sum hv _ _ (pow_nonneg M0 _) fun i hi => by
    have hi' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [map_mul, map_pow, map_pow, Nat.add_sub_cancel, ← Nat.add_sub_of_le hi', pow_add, Nat.add_sub_cancel_left]
    exact mul_le_mul (pow_le_pow_left₀ (v.nonneg _) ha _) (pow_le_pow_left₀ (v.nonneg _) hb _) (pow_nonneg (v.nonneg _) _) (pow_nonneg M0 _)
  calc v (∑ i ∈ Finset.range (n + 1), a ^ i * b ^ (n + 1 - 1 - i)) * v (a - b) ≤ M ^ n * (ε * M) := mul_le_mul s hd (v.nonneg _) (pow_nonneg M0 _)
    _ = ε * M ^ (n + 1) := by ring
theorem f2_ev {p : ℕ} (hp : 2 ≤ p) {P : ℕ → ℝ → Prop} (mono : ∀ k θ θ', P k θ → θ ≤ θ' → P k θ') {k1 : ℕ} {β : ℝ} (β0 : 0 < β)
    (dn : ∀ k ≥ k1, ∀ θ, 0 ≤ θ → θ ≤ 1 → P (k + 1) θ → P k (max (1 / 2 * θ) (θ ^ p))) (nt : ∀ k ≥ k1, ¬ P k β) {θ : ℝ} (θ0 : 0 ≤ θ) (θ1 : θ < 1) : ∀ᶠ k in atTop, ¬ P k θ := by
  have l0 : 0 ≤ max (1 / 2) θ := le_max_of_le_right θ0
  have l1 : max (1 / 2) θ < 1 := max_lt (by norm_num) θ1
  have key : ∀ j k, k1 ≤ k → P (k + j) θ → P k (max (1 / 2) θ ^ j * θ) := fun j => by
    induction j with
    | zero => intro k _ a; simpa using a
    | succ j ih =>
      intro k hk a
      have b := ih (k + 1) (hk.trans k.le_succ) (by rwa [add_assoc, add_comm 1 j])
      have t0 : 0 ≤ max (1 / 2) θ ^ j * θ := mul_nonneg (pow_nonneg l0 _) θ0
      have t1 : max (1 / 2) θ ^ j * θ ≤ θ := mul_le_of_le_one_left θ0 (pow_le_one₀ l0 l1.le)
      refine mono _ _ _ (dn k hk _ t0 (t1.trans θ1.le) b) (max_le ?_ ?_)
      · calc 1 / 2 * (max (1 / 2) θ ^ j * θ) ≤ max (1 / 2) θ * (max (1 / 2) θ ^ j * θ) := mul_le_mul_of_nonneg_right (le_max_left _ _) t0
          _ = max (1 / 2) θ ^ (j + 1) * θ := by ring
      · calc (max (1 / 2) θ ^ j * θ) ^ p ≤ (max (1 / 2) θ ^ j * θ) ^ 2 := pow_le_pow_of_le_one t0 (t1.trans θ1.le) hp
          _ = (max (1 / 2) θ ^ j * θ) * (max (1 / 2) θ ^ j * θ) := sq _
          _ ≤ max (1 / 2) θ * (max (1 / 2) θ ^ j * θ) := mul_le_mul_of_nonneg_right (t1.trans (le_max_right _ _)) t0
          _ = max (1 / 2) θ ^ (j + 1) * θ := by ring
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one β0 l1
  filter_upwards [eventually_ge_atTop (k1 + j)] with k hk a
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
  refine nt (k1 + i) (Nat.le_add_right _ _) (mono _ _ _ (key j (k1 + i) (Nat.le_add_right _ _) (by rwa [add_right_comm])) ?_)
  exact (mul_le_of_le_one_right (pow_nonneg l0 _) θ1.le).trans hj.le
variable {p : ℕ} [Fact p.Prime] {Y : T.L.Su p} {T : LocalGaloisTower (Qb p) Y.Q} {ζ : ℕ → Qb p} {τ : Y.Q →* Multiplicative ℤ_[p]} {T₀ : Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK}
variable (T v ζ) in
def hasRootPowNearOne {O : Subgroup Y.Q} (l : O →* Multiplicative ℤ_[p]) (θ : ℝ) : Prop := ∃ y, Km T ζ l 1 y ∧ v (y ^ p - 1) ≤ θ
theorem hasRootPowNearOne_mono {O : Subgroup Y.Q} {l : O →* Multiplicative ℤ_[p]} {θ θ' : ℝ} (h : hasRootPowNearOne T ζ v l θ) (le : θ ≤ θ') : hasRootPowNearOne T ζ v l θ' := let ⟨y, a, b⟩ := h; ⟨y, a, b.trans le⟩
variable (h : Lw T v D ζ)
include h
theorem prime_dvd_toAdd_of_hasRootPowNearOne {O : Subgroup Y.Q} {l : O →* Multiplicative ℤ_[p]} (P : hasRootPowNearOne T ζ v l (‖ζ 1 - 1‖ ^ p)) (d : O) : (p : ℤ_[p]) ∣ (l d).toAdd := by
  obtain ⟨y, hy, le⟩ := P
  have z1 : IsPrimitiveRoot (ζ 1) p := by simpa using (h.2.2.2.2 1).1
  have := f2_triv h.1 z1 (T.af d) (T.lin.1 _) (h.2.2.2.1 _) (hy.2 d) le
  simpa using (CurveTowers.F.g2_c1 (h.2.2.2.2 1).1 _).1 this
variable (t1 : τ T₀ = ofAdd 1) {e : ℕ → Y.Q → ℤ_[p]} (nc : CurveTowers.T.L.IsNormCompatibleFamily τ T₀ e)
include t1 nc
theorem f2_dn {k : ℕ} {l : CyclicTowerLevel₂ τ k →* Multiplicative ℤ_[p]} {l' : CyclicTowerLevel₂ τ (k + 1) →* Multiplicative ℤ_[p]} (a : ∀ d, (l d).toAdd = e k d) (a' : ∀ d, (l' d).toAdd = e (k + 1) d) {η : Qb p} {G y w : T.KK}
    {σ : T.KK ≃ₐ[fx (Qb p) T.af (CyclicTowerLevel₂ τ k)] T.KK} (hσ : ∀ a, σ a = T.af (T₀ ^ p ^ k) a) (sp : CurveTowers.F.IsRadicialStep v D (fx (Qb p) T.af (CyclicTowerLevel₂ τ k)) (ζ 1) η G y w σ)
    (ad : (fx (Qb p) T.af (CyclicTowerLevel₂ τ k))⟮y⟯.restrictScalars (Qb p) = fx (Qb p) T.af (CyclicTowerLevel₂ τ (k + 1))) {θ : ℝ} (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1) (P : hasRootPowNearOne T ζ v l' θ) : hasRootPowNearOne T ζ v l (max (v p / ‖η‖ ^ (p - 1) * θ) (θ ^ p)) := by
  obtain ⟨Y1, hy, le⟩ := P
  have z := h.2.2.2.2
  have hp := (Fact.out : p.Prime)
  refine ⟨_, f2_tr t1 z nc a a' hy, ?_⟩
  have st := (CurveTowers.F.st_of CurveTowers.F.s0_holds p T.KK v D _ Y.odd h.1.1 h.1.2 (ζ 1) η G y w σ _ _ sp rfl rfl).2.2.2
  have δ0 : 0 ≤ v p / ‖η‖ ^ (p - 1) := div_nonneg (v.nonneg _) (by positivity)
  have pw : ∀ (i : ℕ) (a : T.KK), (σ ^ i) a = T.af (T₀ ^ (i * p ^ k)) a := fun i => by
    induction i with
    | zero => intro a; simp
    | succ i ih => intro a; rw [pow_succ, AlgEquiv.mul_apply, ih, hσ, ← RingAut.mul_apply, ← map_mul, ← pow_add, add_mul, one_mul]
  have xL : Y1 ^ p - 1 ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ (k + 1)) := sub_mem (by simpa using kummer_generator_pow_mem_fixedField z hy) (one_mem _)
  have ex : ∀ i : Fin p, T.af (T₀ ^ (i.1 * p ^ k)) Y1 ^ p = 1 + T.af (T₀ ^ (i.1 * p ^ k)) (Y1 ^ p - 1) := fun i => by rw [map_sub, map_one, map_pow (T.af (T₀ ^ (i.1 * p ^ k))) Y1 p]; ring
  rw [← Finset.prod_pow, Finset.prod_range, Finset.prod_congr rfl fun i _ => ex i]
  refine f2_nrm h.1.1 (fun j j0 jp => CurveTowers.F.abv_natCast_eq_one_of_lt_prime h.1.1 hp (val_prime_pos_and_lt_one h.1).2 j0 jp) _ θ0 θ1 δ0 (fun i => by rw [h.2.2.1]; exact le) fun b b0 => ?_
  have es : ∑ i : Fin p, T.af (T₀ ^ (i.1 * p ^ k)) (Y1 ^ p - 1) ^ b = ∑ i ∈ Finset.range p, (σ ^ i) ((Y1 ^ p - 1) ^ b) := by
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ => by rw [pw]; exact (map_pow _ _ _).symm
  rw [es]
  refine ((st _ (ad ▸ pow_mem xL b)).2.2).trans (mul_le_mul_of_nonneg_left ?_ δ0)
  rw [map_pow]
  exact (pow_le_pow_left₀ (v.nonneg _) le b).trans (pow_le_of_le_one θ0 θ1 b0.ne')
omit h t1 in
theorem f2_up {k : ℕ} (r : ∃ d, τ d = 1 ∧ ¬ (p : ℤ_[p]) ∣ e k d) : ∃ d, τ d = 1 ∧ ¬ (p : ℤ_[p]) ∣ e (k + 1) d := by
  by_contra! o
  obtain ⟨d, d1, n⟩ := r
  refine n ?_
  rw [(nc k).2 d (admissibility_aux.2 (by simp [d1]))]
  exact Finset.dvd_sum fun i _ => by rw [conj_generator_pow_apply]; exact o _ (by simp [d1])
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
