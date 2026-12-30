import Gln.GaussianModel.AllRanks.GeneratingSeries.CosetProducts
import Gln.GaussianModel.AllRanks.GeneratingSeries.RapidDecay
import Gln.GaussianModel.AllRanks.GeneratingSeries.PoissonConverse.FourierSeries

noncomputable section

namespace Grand.Series

open 𝔸 Converse Finset Limit
open scoped SchwartzMap FourierTransform

variable {ι α B : Type} [Fintype ι] [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] {b N : ℕ} {w : (ι → ℝ) → ℝ} {R : ℝ}

def probe (s : Bool) (N : ℕ) (m : ι → ℤ) : (ι → 𝔸f) → ℂ := bif s then char N m else coset N m

theorem level_testFunction (n : N ≠ 0) (m : ι → ℤ) : ∀ s, Level (probe s N m) N
  | true => level_char n m
  | false => level_coset n m

def least (w : (ι → ℝ) → ℝ) (N : ℕ) (m : ι → ℤ) : ℝ := ⨅ c, w ((N : ℝ)⁻¹ • zr m + (N : ℝ) • zr c)

theorem Converse.Weight.one_le_least (h : Weight R w) (N m) : 1 ≤ least w N m := le_ciInf fun _ => h.one_le _

theorem Converse.Weight.least_le (h : Weight R w) (N m c) : least w N m ≤ w ((N : ℝ)⁻¹ • zr m + (N : ℝ) • zr c) :=
  ciInf_le ⟨1, Set.forall_mem_range.2 fun _ => h.one_le _⟩ c

theorem exists_atoms (hb : 2 ≤ b) {H R : α → ℝ} (r : Bounded H R) {w : α → Bool → (ι → ℝ) → ℝ} (wt : ∀ a s, Weight (R a) (w a s))
    (W : α → ℕ → Test ι ℂ →ₗ[ℂ] B) (same : ∀ a e f Ψ, Ψ.level ∣ b ^ (e + 1) → W a (e + f) Ψ = W a e Ψ) (Φ : 𝓢(Euc ι, ℂ))
    (small : Rapid (fun x : α × ℕ × Bool × (ι → ℤ) => big (H x.1) * b ^ (x.2.1 + 1)) (fun x => least (w x.1 x.2.2.1) (b ^ (x.2.1 + 1)) x.2.2.2)
      fun x => W x.1 x.2.1 (tens Φ (probe x.2.2.1 (b ^ (x.2.1 + 1)) x.2.2.2))) :
    ∃ F : α → 𝓢(Euc ι, B), (∀ a e h, Level h (b ^ (e + 1)) → HasSum (fun t => h (ratToFinite t) • F a (real (rat t))) (W a e (tens Φ h))) ∧
      Rapid (fun x : α × Euc ι => H x.1) (fun x => w x.1 false x.2) (fun x => F x.1 x.2) ∧
      Rapid (fun x : α × Euc ι => H x.1) (fun x => w x.1 true x.2) fun x => 𝓕 (F x.1) x.2 := by
  classical
  have b1 : (1 : ℝ) ≤ b := (Nat.one_lt_cast.2 hb).le
  have ne (e : ℕ) : b ^ e ≠ 0 := by positivity
  obtain ⟨C, small⟩ := (rapid_iff (fun _ => one_le_mul_of_one_le_of_one_le (one_le_big _) (one_le_pow₀ b1)) fun _ => (wt _ _).one_le_least _ _).1 small
  choose M small using small
  let V (a) (e : ℕ) (x : ι → ℝ) := W a e (tens Φ (coset (b ^ e) fun i => ⌊b ^ e * x i⌋))
  have val {a} {e : ℕ} {x} (m : ι → ℤ) (q : ∀ i, (b ^ e : ℝ) * x i = m i) : V a e x = W a e (tens Φ (coset (b ^ e) m)) := by simp [V, q]
  have val' (a) (e : ℕ) (m : ι → ℤ) : V a e ((b ^ e : ℝ)⁻¹ • zr m) = W a e (tens Φ (coset (b ^ e) m)) := val m fun i => by simp; field_simp
  have key (a) {e : ℕ} (l : max (R a) (big (H a)) ≤ b ^ e) (s m) :
      Small (fun K => ⌈M K⌉₊) (2 * C) (w a s) (b ^ e) ((b ^ e : ℝ)⁻¹ • zr m) (W a e (tens Φ (probe s (b ^ e) m))) := fun K ρ o far => by
    replace l := le_of_max_le_right l
    obtain _ | e := e
    · linarith [two_le_big (H a), pow_zero (b : ℝ)]
    rw [same a e 1 _ ((level_testFunction (ne _) m s).dvd Φ)]
    have := big_pos (H a)
    refine le_trans ?_ ((small K (a, e, s, m)).trans ?_) <;> dsimp only
    · gcongr; exact le_ciInf (by exact_mod_cast far)
    · grw [Nat.le_ceil (M K), l, ← sq, ← pow_mul]
  have pair (a) : Pair b (2 * C) (fun K => ⌈M K⌉₊) (max (R a) (big (H a))) (w a false) (w a true) (V a) := by
    refine ⟨⟨hb, (wt a _).mono (le_max_left _ _), ?_, ?_, ?_⟩, (wt a _).mono (le_max_left _ _), ?_⟩
    · rintro e _ c ⟨m, rfl⟩
      rw [val', val (fun i => m i + (b ^ e) ^ 2 * c i) fun i => by simp; field_simp, coset_congr (ne e) (m' := m) (by simp)]
    · rintro e _ f _ rfl ⟨m, rfl⟩
      rw [val', ← same a e f _ (((level_coset (ne e) m).dvd Φ).trans (pow_dvd_pow b e.le_succ)), tens_split Φ (ne e) (ne f), map_sum, ← pow_add]
      exact sum_congr rfl fun c _ => (val _ fun i => by simp [pow_add]; field_simp).symm
    · rintro e _ l ⟨m, rfl⟩
      exact val' a e m ▸ key a l false m
    · rintro e _ l ⟨m, rfl⟩
      convert key a l true m
      rw [probe, cond_true, (level_char (ne e) m).tens_eq]
      simp only [dual, map_sum, map_smul, char_frac, Nat.cast_pow, val', smul_sum, mul_smul]
  choose F eq eq' using fun a => (pair a).exists_schwartz
  have scale : Bounded (fun x : α × Euc ι => H x.1) fun x => max (R x.1) (big (H x.1)) := (r.max Bounded.self.big).comp Prod.fst
  refine ⟨F, fun a e h l => ?_, .trans ?_ scale .self, .trans ?_ scale .self⟩
  · have p := pair a
    have fl (m : ι → ℤ) : (fun i => ⌊(b ^ (e + 1) : ℝ) * ((b ^ (e + 1) : ℝ)⁻¹ • zr m) i⌋) = m := by
      ext i; rw [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (by positivity)]; simp
    have := hasSum_cells (ne (e + 1)) (P := limit (V a)) (v := V a (e + 1)) (fun x d => by push_cast at d ⊢; exact p.hasSum d)
      (H := fun x => h (ratToFinite (frac (b ^ (e + 1)) fun i => ⌊b ^ (e + 1) * x i⌋))) fun x c _ => l.frac_eq fun i => ⟨c i, by
        rw [sub_eq_iff_eq_add', ← Int.floor_add_intCast]; congr 1; simp; ring⟩
    simp only [Nat.cast_pow, fl, val', ← map_smul, ← map_sum, ← l.tens_eq, same a e 1 _ (l.dvd Φ)] at this
    refine ((frac_injective (ne (e + 1))).hasSum_iff fun t n => ?_).1 (this.congr_fun fun m => ?_)
    · rw [not_not.1 (mt l.support (mt ratToFinite_mem_iff_frac.1 n)), zero_smul]
    · rw [Function.comp, real_frac, eq, Nat.cast_pow, p.interp_eq ⟨m, rfl⟩]
  · refine (rapid_iff (fun x : α × Euc ι => (pair x.1).weight.scale) fun _ => (wt _ _).one_le _).2 ?_
    exact (interp_le ι B hb _ _).imp fun _ l K => (l K).imp fun _ l x => eq x.1 x.2 ▸ l (pair x.1) _
  · refine (rapid_iff (fun x : α × Euc ι => (pair x.1).weight.scale) fun _ => (wt _ _).one_le _).2 ?_
    obtain ⟨C', M', l⟩ := spectrum_le ι B hb (2 * C) fun K => ⌈M K⌉₊
    exact ⟨2 * C', fun K => ⟨M' K, fun x => by rw [eq', pow_mul]; exact (l (pair x.1) _ K).2⟩⟩

end Grand.Series
