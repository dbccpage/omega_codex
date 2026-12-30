import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicDescent.AlmostSurjectiveTrace
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent Finset
namespace ArtinGaloisProofs.CyclotomicDescentTrace
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

lemma dvd_σ {z : Fl p} (hz : IsZeta z) {g : Γ p} (hg : chi g = 1) {k : ℕ} {x : Fl p}
    (h : varpi z ^ k ∣ x) : varpi z ^ k ∣ σF g x := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨σF g q, by rw [map_mul, map_pow, varpi_fix hz g hg]⟩

lemma conv {z : Fl p} (hz : IsZeta z) (L : ℕ) : ∃ k : ℕ, ∀ x : Fl p, pb p ^ k ∣ x → varpi z ^ L ∣ x := by
  obtain ⟨k, hk⟩ := exists_k hz L
  refine ⟨p ^ k, fun x hx => ?_⟩
  rw [pb_pow_dvd_iff_nF_le] at hx
  rw [tilt_dvd_iff_nF_le, tiltNorm_pow₃]
  exact hx.trans hk

lemma open_sub {O : Set (Γ p)} (hO : O ∈ 𝓝 (1 : Γ p)) :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ (U : Set (Γ p)) ⊆ O := by
  obtain ⟨E, hE, hsub⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hO
  exact ⟨E.fixingSubgroup, E.fixingSubgroup_isOpen, hsub⟩

lemma exists_invariant_mod_pow_step {z : Fl p} (hz : IsZeta z) (G' : Subgroup (Γ p)) (M N : ℕ) (e : Fl p)
    (he : ∀ g ∈ Hof p G', varpi z ^ M ∣ σF g e - e) :
    ∃ f, (∀ g ∈ Hof p G', varpi z ^ N ∣ σF g f - f) ∧ varpi z ^ M ∣ f - varpi z * e := by
  classical
  obtain ⟨k, hk⟩ := conv hz (max M N)
  obtain ⟨U, hU, hUe⟩ := exists_isOpen_pFlat_pow_dvd_galois_sub e k
  obtain ⟨S, t, h1, h3, hinv, htr⟩ := core hz G' U hU (max M N)
  refine ⟨∑ s ∈ S, σF s (t * e), fun g hg => ?_, ?_⟩
  · have key := h3 (Fl p ⧸ Ideal.span {varpi z ^ N}) (fun s => Ideal.Quotient.mk _ (σF s (t * e)))
      (fun s hs u hu hUu => by
        rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, σF_mul, ← map_sub]
        apply dvd_σ hz (mem_chi hs)
        have e1 : varpi z ^ max M N ∣ σF u e - e := hk _ (hUe u hUu)
        have e2 := hinv u hu hUu
        have e3 : σF u (t * e) - t * e = (σF u t - t) * σF u e + t * (σF u e - e) := by rw [map_mul]; ring
        rw [e3]
        exact (pow_dvd_pow _ (le_max_right M N)).trans
          (dvd_add (dvd_mul_of_dvd_left e2 _) (dvd_mul_of_dvd_right e1 _))) g hg
    simp only [σF_mul] at key
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, map_sum, map_sum,
      map_sum]
    exact key
  · have e4 : ∑ s ∈ S, σF s (t * e) - varpi z * e =
        ∑ s ∈ S, σF s t * (σF s e - e) + e * (∑ s ∈ S, σF s t - varpi z) := by
      simp only [map_mul, mul_sub, sum_sub_distrib, ← sum_mul]; ring
    rw [e4]
    exact dvd_add (dvd_sum fun s hs => dvd_mul_of_dvd_right (he s (h1 s hs)) _)
      (dvd_mul_of_dvd_right ((pow_dvd_pow _ (le_max_left M N)).trans htr) _)

lemma dvd_zero_of_all {z : Fl p} (hz : IsZeta z) {x : Fl p} (h : ∀ k, varpi z ^ k ∣ x) : x = 0 := by
  have h0 : nF x ≤ 0 := ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (tiltNorm_nonneg₄ _) (norm_varpi_lt_one hz))
    fun k => by rw [← tiltNorm_pow₃]; exact (tilt_dvd_iff_nF_le _ _).1 (h k)
  exact (tiltNorm_eq_zero_iff _).1 (le_antisymm h0 (tiltNorm_nonneg₄ _))

lemma lim_exists {z : Fl p} (hz : IsZeta z) (f : ℕ → Fl p) (h : ∀ k, varpi z ^ k ∣ f (k + 1) - f k) :
    ∃ L, ∀ k, varpi z ^ k ∣ L - f k := by
  have chain : ∀ i j, i ≤ j → varpi z ^ i ∣ f j - f i := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j hij ih =>
      have e : f (j + 1) - f i = (f (j + 1) - f j) + (f j - f i) := by ring
      rw [e]; exact dvd_add ((pow_dvd_pow _ hij).trans (h j)) ih
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (norm_p_padicComplex_pos (p := p)) (norm_varpi_lt_one hz)
  have K1 : 1 ≤ K := by
    rcases K with _ | K
    · simp at hK; linarith [norm_p_lt (p := p)]
    · omega
  have hg : ∀ {m n : ℕ}, m ≤ n → f (m * K) ≡ f (n * K) [SMOD (Ideal.span {pb p} ^ m • ⊤ : Submodule (Fl p) (Fl p))] := by
    intro m n hmn
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton, pb_pow_dvd_iff_nF_le]
    have := chain (m * K) (n * K) (Nat.mul_le_mul_right K hmn)
    rw [tilt_dvd_iff_nF_le, tiltNorm_pow₃] at this
    rw [tiltNorm_sub_comm]
    refine this.trans ?_
    rw [mul_comm m K, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (tiltNorm_nonneg₄ _) _) hK.le m
  obtain ⟨L, hL⟩ := (tilt_isAdicComplete_span_pb (p := p)).toIsPrecomplete.prec (f := fun m => f (m * K)) hg
  refine ⟨L, fun k => ?_⟩
  obtain ⟨m0, hm0⟩ := exists_pow_lt_of_lt_one (pow_pos (norm_varpi_pos hz) k) (norm_p_lt (p := p))
  set m := max m0 k with hm
  have e1 : nF (L - f (m * K)) ≤ ‖(p : ℂ_[p])‖ ^ m := by
    have := hL m
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton, pb_pow_dvd_iff_nF_le] at this
    rwa [tiltNorm_sub_comm]
  have e2 : varpi z ^ k ∣ f (m * K) - f k := chain k (m * K) (by nlinarith [le_max_right m0 k])
  rw [tilt_dvd_iff_nF_le, tiltNorm_pow₃]
  have e3 : L - f k = (L - f (m * K)) + (f (m * K) - f k) := by ring
  rw [e3]
  refine (tiltNorm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact e1.trans ((pow_le_pow_of_le_one (norm_nonneg _) (norm_p_lt (p := p)).le (le_max_left _ _)).trans hm0.le)
  · rw [← tiltNorm_pow₃]; exact (tilt_dvd_iff_nF_le _ _).1 e2

lemma exact_inv {z : Fl p} (hz : IsZeta z) (G' : Subgroup (Γ p)) (c : ℕ) (a : Fl p)
    (ha : ∀ g ∈ Hof p G', varpi z ^ c ∣ σF g a - a) :
    ∃ b, (∀ g ∈ Hof p G', σF g b = b) ∧ varpi z ^ c ∣ b - varpi z * a := by
  classical
  have step : ∀ (M : ℕ) (e : Fl p), (∀ g ∈ Hof p G', varpi z ^ (M + 1) ∣ σF g e - e) →
      ∃ e', (∀ g ∈ Hof p G', varpi z ^ (M + 2) ∣ σF g e' - e') ∧ varpi z ^ M ∣ e' - e := by
    intro M e he
    obtain ⟨f, hf1, hf2⟩ := exists_invariant_mod_pow_step hz G' (M + 1) (M + 3) e he
    have hv : varpi z ∣ f := by
      have e5 : f = (f - varpi z * e) + varpi z * e := by ring
      rw [e5]; exact dvd_add ((dvd_pow_self _ (Nat.succ_ne_zero M)).trans hf2) (dvd_mul_right _ _)
    obtain ⟨e', rfl⟩ := hv
    refine ⟨e', fun g hg => ?_, ?_⟩
    · have := hf1 g hg
      rw [map_mul, varpi_fix hz g (mem_chi hg), ← mul_sub, show M + 3 = (M + 2) + 1 from rfl, pow_succ'] at this
      exact (mul_dvd_mul_iff_left (varpi_ne hz)).1 this
    · have := hf2
      rw [← mul_sub, pow_succ'] at this
      exact (mul_dvd_mul_iff_left (varpi_ne hz)).1 this
  choose! nx hnx using step
  obtain ⟨f0, hf0i, hf0c⟩ := exists_invariant_mod_pow_step hz G' c (c + 1) a ha
  let sq : ℕ → Fl p := fun k => Nat.rec f0 (fun k e => nx (c + k) e) k
  have sqS : ∀ k, sq (k + 1) = nx (c + k) (sq k) := fun k => rfl
  have inv : ∀ k, ∀ g ∈ Hof p G', varpi z ^ (c + k + 1) ∣ σF g (sq k) - sq k := by
    intro k
    induction k with
    | zero => exact hf0i
    | succ k ih =>
      rw [sqS]
      have := (hnx (c + k) (sq k) ih).1
      rwa [show c + (k + 1) + 1 = c + k + 2 by omega]
  have cls : ∀ k, varpi z ^ (c + k) ∣ sq (k + 1) - sq k := fun k => by
    rw [sqS]; exact (hnx (c + k) (sq k) (inv k)).2
  obtain ⟨L, hL⟩ := lim_exists hz sq (fun k => (pow_dvd_pow _ (Nat.le_add_left k c)).trans (cls k))
  refine ⟨L, fun g hg => ?_, ?_⟩
  · apply sub_eq_zero.1
    apply dvd_zero_of_all hz
    intro k
    have e6 : σF g L - L = σF g (L - sq k) - (L - sq k) + (σF g (sq k) - sq k) := by rw [map_sub]; ring
    rw [e6]
    exact dvd_add (dvd_sub (dvd_σ hz (mem_chi hg) (hL k)) (hL k))
      ((pow_dvd_pow _ (by omega)).trans (inv k g hg))
  · have ch : ∀ k, varpi z ^ c ∣ sq k - sq 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have e7 : sq (k + 1) - sq 0 = (sq (k + 1) - sq k) + (sq k - sq 0) := by ring
        rw [e7]; exact dvd_add ((pow_dvd_pow _ (Nat.le_add_right c k)).trans (cls k)) ih
    have e8 : L - varpi z * a = (L - sq c) + (sq c - sq 0) + (f0 - varpi z * a) := by
      have : sq 0 = f0 := rfl
      rw [this]; ring
    rw [e8]
    exact dvd_add (dvd_add (hL c) (ch c)) hf0c

end
end ArtinGaloisProofs.CyclotomicDescentTrace
