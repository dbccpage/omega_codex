import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.OneVariable

open Filter Topology
open scoped Matrix
set_option linter.unusedSectionVars false

namespace ArtinSoluble.P.Phase.LT
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {T : Type} [NormedField T] [CharP T p] [PerfectRing T p] [IsUltrametricDist T]
  {f : ℕ} {κ : Type} [Field κ] [Fintype κ] [CharP κ p] {L : LT p T f κ} {d : Type} [Fintype d] [DecidableEq d]
  {R : Type} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R] {τ : Teich p T R}
  [DecidableEq κ]
open LevelWeights

abbrev _root_.ArtinSoluble.P.Phase.Letter (d κ : Type) [Field κ] : Type := d × ℕ × κˣ

variable (L) in
structure Moves (β : d → WittVector p κ) (h : ℕ) where
  g : Letter d κ → Matrix d d (WittVector p κ)
  b : Letter d κ → d → WittVector p κ
  m : Letter d κ → (d → L.X) → T
  hg : ∀ l j j', (p : WittVector p κ) ^ (h + l.2.1) ∣ (g l - 1) j j'
  hb : ∀ l j, (p : WittVector p κ) ^ (h + (h + l.2.1)) ∣
    b l j - if j = l.1 then WittVector.teichmuller p l.2.2.1 * p ^ (h + l.2.1) else 0
  isMul : ∀ l, L.IsMul (m l)
  hm : ∀ l, ∃ (y : d → WittVector p κ) (z : WittVector p κ), ∀ x, m l x = L.E ((p ^ (h + l.2.1) * β l.1) •
    (WittVector.teichmuller p l.2.2.1 • x l.1 + (∑ j, (p * y j) • x j + (p ^ h * z) • L.ξ)))

theorem rpow_comm' {x : ℝ} (h : 0 ≤ x) (a b : ℝ) : (x ^ a) ^ b = (x ^ b) ^ a := by
  rw [← Real.rpow_mul h, mul_comm, Real.rpow_mul h]

theorem norm_frobeniusIterate_le_rpow {x y : T} {a : ℝ} (l : ℤ) (h : ‖x‖ ≤ ‖y‖ ^ a) : ‖frobeniusZPow p l x‖ ≤ ‖frobeniusZPow p l y‖ ^ a := by
  rw [norm_frobeniusIterate, norm_frobeniusIterate, rpow_comm' (norm_nonneg _)]; gcongr

theorem ξ_le {a b : ℝ} (h : b ≤ a) : ‖L.ξ‖ ^ a ≤ ‖L.ξ‖ ^ b := Real.rpow_le_rpow_of_exponent_ge L.ξ_pos (L.norm_lt _).le h

theorem q_ge (L : LT p T f κ) (h7 : 7 ≤ p) : (7 : ℝ) ≤ p ^ f :=
  mod_cast h7.trans (Nat.le_self_pow (by have := L.two_le; omega) _)

theorem isUnit_iff (a : WittVector p κ) : IsUnit a ↔ WittVector.constantCoeff a ≠ 0 :=
  ⟨fun h => (h.map _).ne_zero, WittVector.isUnit_of_coeff_zero_ne_zero a⟩

theorem Adm.of_dvd {ρ : T} {g : Matrix d d (WittVector p κ)} {b : d → WittVector p κ} (h1 : ‖ρ‖ < 1)
    (h2 : ∀ i, ‖b i • L.ξ‖ < ‖ρ‖) (hg : ∀ i j, (p : WittVector p κ) ∣ (g - 1) i j) : L.Adm (fun _ => ρ) g b := by
  refine ⟨fun _ => h1, h2, fun i => ?_, fun i j h => .inr ⟨by simpa [h.symm] using hg i j,
    pow_lt_self_of_lt_one₀ ((norm_nonneg _).trans_lt (h2 i)) h1 (Nat.one_lt_pow (by have := L.two_le; omega) hp.1.one_lt)⟩⟩
  have := hg i i
  rw [p_dvd_iff, Matrix.sub_apply, map_sub, sub_eq_zero] at this
  rw [isUnit_iff, this]; simp

variable {β : d → WittVector p κ} {h : ℕ} (M : L.Moves β h) {ρ : T} (hρ : ‖ρ‖ = (‖L.ξ‖ ^ (0.4 : ℝ)) ^ p ^ (f * h))
include hρ

theorem ball_rad : ‖L.ξ‖ ^ p ^ (f * h) < ‖ρ‖ ∧ ‖ρ‖ < 1 := by
  have N := pow_ne_zero (f * h) hp.1.ne_zero
  rw [hρ]
  exact ⟨pow_lt_pow_left₀ (Real.self_lt_rpow_of_lt_one L.ξ_pos (L.norm_lt _) (by norm_num)) (norm_nonneg _) N,
    pow_lt_one₀ (by positivity) (Real.rpow_lt_one (norm_nonneg _) (L.norm_lt _) (by norm_num)) N⟩

theorem Moves.adm (h0 : h ≠ 0) (l) : L.Adm (fun _ => ρ) (M.g l) (M.b l) := by
  refine .of_dvd (ball_rad hρ).2 (fun j => (L.norm_dvd ?_ _).trans_lt (ball_rad hρ).1)
    fun i j => (dvd_pow_self _ (by omega)).trans (M.hg l i j)
  rw [dvd_iff_dvd_of_dvd_sub ((pow_dvd_pow _ (Nat.le_add_right _ _)).trans (M.hb l j))]
  split_ifs
  · exact (pow_dvd_pow _ (by omega)).mul_left _
  · simp

variable (h7 : 7 ≤ p) {x : d → L.X} (hx : x ∈ L.torus fun _ => ρ)
include h7 hx

theorem Moves.err {N : ℕ} (hN : N < h) (i j : d) (k : ℕ) (a : κˣ) :
    ‖L.c (L.aff (M.g (i, k, a)) (M.b (i, k, a)) x j) / L.c (x j) -
      L.c (x j + (if j = i then WittVector.teichmuller p a.1 * p ^ (h + k) else 0) • L.ξ) / L.c (x j)‖ ≤
        (‖L.ξ‖ ^ p ^ (f * h)) ^ p ^ (f * (k + N)) := by
  have ξ0 := L.ξ_pos
  have hx : ∀ i, ‖x i‖ = ‖ρ‖ := hx
  rw [← sub_div, norm_div, L.norm_sub, norm_c, hx, div_le_iff₀ (by rw [hρ]; positivity), aff, add_sub_add_comm, ← sub_smul,
    show ∑ j', M.g (i, k, a) j j' • x j' - x j = ∑ j', (M.g (i, k, a) - 1) j j' • x j' by simp [sub_smul, Matrix.one_apply]]
  refine le_trans (b := ‖ρ‖ ^ p ^ (f * (h + k))) (norm_add_le_of_le_ultrametric₄ (norm_sum_le_of_le_ultrametric (by positivity) fun j' _ => hx j' ▸ L.norm_dvd (M.hg (i, k, a) j j') _)
    ((L.norm_dvd (M.hb (i, k, a) j) _).trans ?_)) ?_
  · rw [mul_add, pow_add, pow_mul]; exact pow_le_pow_left₀ (by positivity) (ball_rad hρ).1.le _
  have q7 : 7 ≤ p ^ f := mod_cast L.q_ge h7
  have : 3 * p ^ (f * (k + N)) + 1 ≤ p ^ (f * (h + k)) :=
    le_trans (by rw [pow_add]; nlinarith [Nat.one_le_pow (f * (k + N)) p hp.1.pos])
      (Nat.pow_le_pow_right hp.1.pos (show f * (k + N) + f ≤ _ by nlinarith))
  refine (pow_le_pow_of_le_one (norm_nonneg _) (ball_rad hρ).2.le this).trans ?_
  rw [pow_succ, pow_mul]
  gcongr ?_ ^ _ * _
  rw [hρ, pow_right_comm, ← Real.rpow_mul_natCast ξ0.le]
  gcongr
  exact Real.rpow_le_self_of_le_one ξ0.le (L.norm_lt _).le (by norm_num)

theorem Moves.lin (h1 : 1 < h) (i : d) (k : ℕ) : Lin p f L.emb ((L.c L.ξ ^ p ^ (f * h)) ^ p ^ (f * k) / L.c (x i))
    fun a => L.c (L.aff (M.g (i, k, a)) (M.b (i, k, a)) x i) / L.c (x i) := by
  obtain ⟨r1, r2⟩ := ball_rad hρ
  have r0 : 0 < ‖ρ‖ := lt_of_le_of_lt (by positivity) r1
  have xi : ‖x i‖ = ‖ρ‖ := hx i
  have x0 : L.c (x i) ≠ 0 := norm_pos_iff.1 (by rwa [norm_c, xi])
  have r3 : (‖L.ξ‖ ^ p ^ (f * h)) ^ p ^ (f * k) < ‖ρ‖ :=
    (pow_le_of_le_one (by positivity) (by linarith) (pow_ne_zero _ hp.1.ne_zero)).trans_lt r1
  refine ⟨by simpa [xi, div_lt_one r0], fun a => ?_⟩
  simp only [norm_pow, norm_div, norm_c, xi]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (le_div_self (by positivity) r0 r2.le) _)
  rw [sub_sub]
  refine norm_sub_le_trans_ultrametric₂ ((M.err hρ h7 hx h1 i i k a).trans ?_) ?_
  · rw [mul_add, pow_add, pow_mul (_ ^ _)]
    exact pow_le_pow_of_le_one (by positivity) (by linarith) (Nat.pow_le_pow_right hp.1.pos (by omega))
  have e : L.c ((WittVector.teichmuller p a.1 * p ^ (h + k)) • L.ξ) = L.emb a * (L.c L.ξ ^ p ^ (f * h)) ^ p ^ (f * k) := by
    rw [mul_smul, L.c_teich, c_ppow, mul_add, pow_add, pow_mul]
  rw [if_pos rfl, ← mul_div_assoc, ← e, one_add_div x0, ← sub_div, ← sub_sub, norm_div, norm_c, xi, div_le_iff₀' r0]
  refine (L.honda _ _).trans ?_
  rw [xi, ← L.norm_c, e, mul_pow]
  simp only [norm_mul, norm_unit, one_mul, norm_pow, norm_c]
  gcongr
  exact pow_le_of_le_one r0.le r2.le (pow_ne_zero _ hp.1.ne_zero)

omit hx in
theorem Moves.known (h1 : 1 < h) (i : d) {n : ℕ} {u : (WittVector p κ)ˣ} (hβ : β i = p ^ n * u) {s : ℤ}
    (hs : s + (f * h : ℕ) = (2 * h + n : ℕ)) :
    ∃ c₁ : T, ‖frobeniusZPow p s (L.c L.ξ ^ p ^ (f * h))‖ ^ (1 / 6 : ℝ) ≤ ‖c₁‖ ∧ ‖c₁‖ ≤ 1 ∧ ∀ k, ∀ x ∈ L.torus fun _ => ρ,
      Known p f ‖frobeniusZPow p s (L.c L.ξ ^ p ^ (f * h))‖ ((frobeniusZPow p s).toRingHom.comp L.emb) (frobeniusZPow p s (L.c L.ξ ^ p ^ (f * h))) c₁ k
        (frobeniusZPow p s (L.c (x i))) (fun a => frobeniusZPow p s (L.c (L.aff (M.g (i, k, a)) (M.b (i, k, a)) x i) / L.c (x i)))
        fun a => M.m (i, k, a) x := by
  obtain ⟨c, c1, c2, c3⟩ := L.E_diff
  have ξ0 := L.ξ_pos
  have e (y : T) : frobeniusZPow p s (y ^ p ^ (f * h)) = frobeniusZPow p (2 * h + n : ℕ) y := by rw [← frobeniusIterate_natCast, frobenius_frobenius, hs]
  have u1 := norm_emb L.emb (u.isUnit.map WittVector.constantCoeff).ne_zero
  refine ⟨frobeniusZPow p (2 * h + n : ℕ) (c * L.emb (WittVector.constantCoeff u.1)), ?_, ?_, fun k x hx => ?_⟩
  · rw [e, norm_frobeniusIterate, norm_frobeniusIterate, rpow_comm' (norm_nonneg _), norm_mul, u1, mul_one, norm_c]; gcongr
  · exact (norm_frobenius_mono (y := 1) _ (by rw [norm_one]; exact nmul c2 u1.le)).trans (by rw [map_one, norm_one])
  choose v hv using fun j => L.div h (x j)
  have v1 (j) : ‖v j‖ = ‖L.ξ‖ ^ (0.4 : ℝ) := (pow_left_inj₀ (by positivity) (by positivity) (pow_ne_zero (f * h) hp.1.ne_zero)).1
    (by rw [← norm_ppow, ← hv, hx j, hρ])
  have v2 (j) : ‖v j‖ ^ p ^ f ≤ ‖L.ξ‖ ^ (0.6 : ℝ) := by
    rw [v1, ← Real.rpow_mul_natCast ξ0.le]; exact ξ_le (by push_cast; linarith [L.q_ge h7])
  have key (a : κˣ) : ∃ y : L.X, M.m (i, k, a) x = frobeniusZPow p (2 * h + n : ℕ) (frobeniusZPow p k (L.E y)) ∧ ‖y‖ ≤ ‖L.ξ‖ ^ (0.4 : ℝ) ∧
      ‖y - (u * WittVector.teichmuller p a.1) • v i‖ ≤ ‖L.ξ‖ ^ (0.6 : ℝ) := by
    obtain ⟨y, z, H⟩ := M.hm (i, k, a)
    have : ‖u.1 • (∑ j, (p * y j) • v j + z • L.ξ)‖ ≤ ‖L.ξ‖ ^ (0.6 : ℝ) := (L.norm_smul _ _).trans <|
      norm_add_le_of_le_ultrametric₄ (norm_sum_le_of_le_ultrametric (by positivity) fun j _ => (L.norm_dvd (k := 1) (by simp) _).trans (by simpa using v2 j))
        ((L.norm_smul _ _).trans (Real.self_le_rpow_of_le_one ξ0.le (L.norm_lt _).le (by norm_num)))
    refine ⟨(u * WittVector.teichmuller p a.1) • v i + u.1 • (∑ j, (p * y j) • v j + z • L.ξ), ?_,
      norm_add_le_of_le_ultrametric₄ (v1 i ▸ L.norm_smul _ _) (this.trans (ξ_le (by norm_num))), by rwa [add_sub_cancel_left]⟩
    rw [H, ← E_ppow, ← E_ppow]
    simp only [hv, hβ, smul_comm (_ * y _), ← Finset.smul_sum]
    congr 1; module
  choose y y1 y2 y3 using key
  refine ⟨by simpa only [map_div₀, map_pow] using (M.lin hρ h7 hx h1 i k).map_frobenius_zpow s, fun a => ?_, ?_⟩
  · rw [y1, e, ← map_one (frobeniusZPow p (2 * h + n : ℕ)), ← map_sub]
    refine norm_frobeniusIterate_le_rpow _ ?_
    rw [← map_one (frobeniusZPow p k), ← map_sub, norm_frobeniusIterate, norm_c, Real.rpow_mul ξ0.le, zpow_natCast]
    gcongr
    exact (L.E_le _).trans (max_le (ξ_le (by norm_num)) (y2 a))
  rintro rfl a
  have ea : (frobeniusZPow p s).toRingHom.comp L.emb a = frobeniusZPow p (2 * h + n : ℕ) (L.emb a) := by
    rw [← e, ← map_pow, pow_mul, ← L.card, FiniteField.pow_card_pow]; rfl
  rw [y1, hv, c_ppow, e, e, ea, ← map_one (frobeniusZPow p (2 * h + n : ℕ)), ← map_mul, ← map_mul, ← map_add, ← map_sub]
  refine norm_frobeniusIterate_le_rpow _ ?_
  rw [Nat.cast_zero, frobeniusIterate_zero, ← sub_sub, norm_c]
  refine norm_sub_le_trans_ultrametric₂ ((c3 _).trans (max_le (ξ_le (by norm_num)) ((pow_le_pow_left₀ (norm_nonneg _) (y2 a) 2).trans ?_))) ?_
  · rw [← Real.rpow_mul_natCast ξ0.le]; exact ξ_le (by norm_num)
  refine le_of_eq_of_le (congrArg _ ?_) (nmul c2 (norm_sub_le_trans_ultrametric₂ ((L.norm_sub _ _).trans_le (y3 a)) ((L.c_smul _ _).trans (v2 i))))
  rw [map_mul, map_mul]; simp only [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]; ring

end
end ArtinSoluble.P.Phase.LT
