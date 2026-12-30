import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section22.Part15

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.M
open Filter ProPGrothendieck.CurveTowers.U.V ProPGrothendieck.CurveTowers.U.N
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (Qb p) Ω] {v : AbsoluteValue Ω ℝ}
theorem le_cc {c : Qb p} (h : c ^ p = c) : IsCompatibleSequence fun _ => c := ⟨0, one_pos, .of_forall fun _ => by simp [h]⟩
theorem le_ex (hv : ∀ c : Qb p, v (algebraMap _ Ω c) = ‖c‖) [IsAlgClosed Ω] (na : IsNonarchimedean v) (p2 : p ≠ 2) (L : LimitField₂ p v) : ∃ B : Subfield L.K, (∀ a k, IsCompatibleSequence a → L.Lc a k → k ∈ B) ∧ ∀ A : Set L.K, A ⊆ B →
    ∀ (θ : L.K) (N : ℕ), N ≠ 0 → ∀ k ∈ AuxiliarySubfieldHull p A, ∀ (c : ℕ → Qb p) c', L.Lc c c' → (∀ n, ‖c n‖ ^ p ^ n = ‖c'‖) → θ ^ N = k * c' ^ N → ‖θ‖ = 1 → ∃ a, L.Lc a θ ∧ ∀ᶠ n in L.F, ‖a n‖ = 1 := by
  have ex : ∀ {a k}, IsCompatibleSequence a → L.Lc a k → k ≠ 0 → ∀ᶠ n in atTop, ‖a n‖ ^ p ^ n = ‖k‖ := fun {a k} h l o => by
    obtain ⟨k', l', -, q, -⟩ := (constantsAndShiftsAreRoots_holds p Ω v p2 na hv L).2 a h
    obtain rfl := LimitField₂.HasLimitInField.uq l l'
    exact (q o).choose_spec.2
  let S := {k | ∃ a, IsCompatibleSequence a ∧ L.Lc a k}
  have s0 : 0 ∈ S := ⟨_, le_cc (zero_pow hp.1.ne_zero), by simpa using mapsIntoFinitePadicExtension_sub (L := L) lc_const_one lc_const_one⟩
  have s1 : 1 ∈ S := ⟨_, le_cc (one_pow p), lc_const_one⟩
  have dv : ∀ k ∈ S, ∀ l ∈ S, k / l ∈ S := by
    rintro k ⟨a, h, m⟩ l ⟨b, h', m'⟩
    rcases eq_or_ne k 0 with rfl | k0
    · rwa [zero_div]
    rcases eq_or_ne l 0 with rfl | l0
    · rwa [div_zero]
    exact ⟨_, powerConvergence_cm h h' (norm_pos_iff.2 l0) (ex h m k0) (ex h' m' l0), by simp only [div_eq_mul_inv]; exact mapsIntoFinitePadicExtension_mul m (lc_inv_of_ne_zero hv m' l0)⟩
  have mu : ∀ k ∈ S, ∀ l ∈ S, k * l ∈ S := fun k h l h' => by simpa using dv k h _ (dv 1 s1 l h')
  have ng : -1 ∈ S := ⟨_, le_cc (hp.1.odd_of_ne_two p2).neg_one_pow, by simpa using mapsIntoFinitePadicExtension_sub (mapsIntoFinitePadicExtension_sub (L := L) lc_const_one lc_const_one) lc_const_one⟩
  have a1 : ∀ k ∈ S, ‖k‖ ≤ 1 → k + 1 ∈ S := by
    rintro k ⟨a, h, m⟩ o
    rcases eq_or_ne k 0 with rfl | k0
    · rwa [zero_add]
    have e := ex h m k0
    obtain ⟨c, c1, h⟩ := h
    refine ⟨fun n => a n + 1, ⟨_, max_lt c1 (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.1.one_lt)), ?_⟩, by simpa using mapsIntoFinitePadicExtension_sub m (mapsIntoFinitePadicExtension_sub (mapsIntoFinitePadicExtension_sub (L := L) lc_const_one lc_const_one) lc_const_one)⟩
    filter_upwards [h, (tendsto_add_atTop_nat 1).eventually e] with n h e
    have := frobenius_padicAlgCl_norm_add_pow_prime_pow_sub_le ((pow_le_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ hp.1.ne_zero)).1 (e.trans_le o)) norm_one.le 1
    convert padicAlgCl_norm_add_le (h.trans (le_max_left _ _)) (this.trans (le_max_right _ _)) using 2
    rw [pow_one, one_pow]; ring
  have ad : ∀ k ∈ S, ∀ l ∈ S, ‖k‖ ≤ ‖l‖ → k + l ∈ S := fun k h l h' o => by
    rcases eq_or_ne l 0 with rfl | l0
    · rwa [add_zero]
    convert mu _ (a1 _ (dv k h l h') (by rwa [norm_div, div_le_one (norm_pos_iff.2 l0)])) l h' using 1
    field_simp
  let B : Subfield L.K :=
    { carrier := S, mul_mem' := fun a b => mu _ a _ b, one_mem' := s1, zero_mem' := s0, neg_mem' := fun a => by simpa using mu _ ng _ a, inv_mem' := fun _ a => by simpa using dv 1 s1 _ a
      add_mem' := fun {k l} a b => (le_total ‖k‖ ‖l‖).elim (ad k a l b) fun o => add_comm l k ▸ ad l b k a o }
  refine ⟨B, fun a k h m => ⟨a, h, m⟩, fun A hA θ N N0 k hk c c' lc nc e n1 => ?_⟩
  have t0 : k * c' ^ N ≠ 0 := e ▸ pow_ne_zero _ (norm_ne_zero_iff.1 (n1 ▸ one_ne_zero))
  have k0 := norm_pos_iff.2 (left_ne_zero_of_mul t0)
  have rt : ∀ (x : L.K) n, n ≠ 0 → x ^ n ∈ constantLimitSubfield hv L → x ∈ constantLimitSubfield hv L := fun x n o m => mem_constantLimitSubfield_of_isAlgebraic hv x (.of_pow (Nat.pos_of_ne_zero o) (isAlgebraic_algebraMap (⟨_, m⟩ : constantLimitSubfield hv L)))
  have kC : k ∈ constantLimitSubfield hv L := sInf_le (s := {E : Subfield L.K | A ⊆ E ∧ SubfieldClosureCondition p E}) ⟨fun x m => (hA m).imp fun _ => And.right, isClosed_constantLimitSubfield hv, fun x => rt x p hp.1.ne_zero⟩ hk
  obtain ⟨a, la⟩ := rt θ N N0 (e ▸ mul_mem kC ((constantLimitSubfield hv L).pow_mem ⟨c, lc⟩ N))
  obtain ⟨y, ⟨s, b, hb, lb⟩, dy⟩ := Metric.mem_closure_iff.1 (subset_closure_of_approx_inverse B.toSubring hA (fun y m o => ⟨y⁻¹, B.inv_mem m, by simp [o]⟩) hk) _ k0
  rw [dist_eq_norm] at dy
  have q0 := pow_ne_zero s hp.1.ne_zero
  have ny : ‖y‖ = ‖k‖ := by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := k) (y := -(k - y)) (by rw [norm_neg]; exact dy.ne')
    rwa [norm_neg, max_eq_left dy.le, neg_sub, add_sub_cancel] at this
  have nk : ‖k‖ * ‖c'‖ ^ N = 1 := by rw [← norm_pow, ← norm_mul, ← e, norm_pow, n1, one_pow]
  have lt : ‖(θ ^ N) ^ p ^ s - y ^ p ^ s * (c' ^ N) ^ p ^ s‖ < 1 := by
    rw [← mul_pow, ← sub_pow_char_pow, e, ← sub_mul, norm_pow, norm_mul, norm_pow]
    exact pow_lt_one₀ (by positivity) (nk ▸ mul_lt_mul_of_pos_right dy (norm_pow c' N ▸ norm_pos_iff.2 (right_ne_zero_of_mul t0))) q0
  refine ⟨a, la, ?_⟩
  filter_upwards [(tendsto_norm_pow_of_mapsIntoFinitePadicExtension hv (mapsIntoFinitePadicExtension_sub (lc_pow_of_lc (lc_pow_of_lc la N) (p ^ s)) (mapsIntoFinitePadicExtension_mul lb (lc_pow_of_lc (lc_pow_of_lc lc N) (p ^ s))))).eventually (gt_mem_nhds lt),
    L.le (ex hb lb (pow_ne_zero _ (norm_pos_iff.1 (ny ▸ k0))))] with n h g
  have n0 := pow_ne_zero n hp.1.ne_zero
  replace g : ‖b n‖ ^ p ^ n = ‖y ^ p ^ s‖ := g
  have u : ‖b n * (c n ^ N) ^ p ^ s‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) n0).1 (by
    rw [norm_mul, mul_pow, g, norm_pow, norm_pow, norm_pow, pow_right_comm, pow_right_comm _ N, nc, ← mul_pow, ny, nk, one_pow])
  replace h := (pow_lt_one_iff_of_nonneg (norm_nonneg _) n0).1 h
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (h.trans_eq u.symm).ne
  rwa [sub_add_cancel, u, max_eq_right h.le, norm_pow, norm_pow, pow_eq_one_iff_of_nonneg (by positivity) q0, pow_eq_one_iff_of_nonneg (norm_nonneg _) N0] at this
end ProPGrothendieck.CurveTowers.U.M
