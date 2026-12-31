import Gln.GaussianModel.AllRanks.Ample.Profiles
noncomputable section
namespace Grand.Ample
open Limit Tube Entry Inner
open scoped SchwartzMap
variable {n : ℕ} {ι : Type}

theorem Inner.dim_ne_zero (P : Type) [Places n P] : n ≠ 0 := (chain (Divisors.nonempty P).some).dim_ne_zero

namespace Basic
variable (P : Type) [Places n P] {R r : ι → ℝ} {N : ι → Window} {χ : ∀ i, AtomicBall n (N i) → ℝ}

variable {P} in
theorem converges_half (h : Basic R N χ) (i) (p : P) {φ : Test (Fin n) ℝ} (fit : (N i).Fits φ) : Converges (chain p) (N i) fun B => χ i B * B.mass φ :=
  ((controlled_mass (chain p).dim_ne_zero fun _ => φ).tameLE P h).1 i p

variable {P} in
theorem converges_hodge (h : Basic R N χ) (i) (p : P) (φ : 𝓢(Euc (Fin n), ℝ)) : Converges (chain p) (N i) fun B => χ i B * B.zeroMass φ :=
  ((ofBlur_zeroMass (chain p).dim_ne_zero fun _ => φ).tameLE P h).1 i p

variable {P} in
theorem converges (h : Basic R N χ) (i) (p : P) : Converges (chain p) (N i) (χ i) := by
  simpa using (ofBlur_one.tameLE P h).1 i p

theorem tameLE_half (h : Basic R N χ) (k : ℕ) : ∃ (l : ℕ) (M : ι → ℝ), Bounded R M ∧
    ∀ i (φ : Test (Fin n) ℝ), (N i).Fits φ → TameLE k (fun p : P => half (χ i) φ (chain p)) (M i * φ.seminorm l) := by
  obtain ⟨l, D, H⟩ := ((controlled_mass (dim_ne_zero P) Prod.snd).tameLE P (basic_comp h Prod.fst .self)).2 k
  exact ⟨l, _, Bounded.self.big.pow D, fun i φ _ => H (i, φ)⟩

theorem tameLE_hodge (h : Basic R N χ) (k : ℕ) : ∃ (l : ℕ) (M : ι → ℝ), Bounded R M ∧
    ∀ i (φ : 𝓢(Euc (Fin n), ℝ)), TameLE k (fun p : P => hodge (χ i) φ (chain p)) (M i * Schwartz.size l φ) := by
  obtain ⟨l, D, H⟩ := ((ofBlur_zeroMass (dim_ne_zero P) Prod.snd).tameLE P (basic_comp h Prod.fst .self)).2 k
  exact ⟨l, _, Bounded.self.big.pow D, fun i φ => H (i, φ)⟩

theorem bounded_total (h : Basic R N χ) : BoundedTame R fun i (p : P) => (chain p).total (N i) (χ i) :=
  boundedTame_iff.2 fun k => let ⟨_, D, H⟩ := (ofBlur_one.tameLE P h).2 k; ⟨_, Bounded.self.big.pow D, by simpa using H⟩

theorem bounded_half (h : Basic R N χ) {φ : ι → Test (Fin n) ℝ} (fit : ∀ i, (N i).Fits (φ i)) (hφ : ∀ l, Bounded R fun i => (φ i).seminorm l) :
    BoundedTame R fun i (p : P) => half (χ i) (φ i) (chain p) :=
  boundedTame_iff.2 fun k => let ⟨l, _, hM, H⟩ := h.tameLE_half P k; ⟨_, hM.mul (hφ l), fun i => H i _ (fit i)⟩

theorem bounded_hodge (h : Basic R N χ) {φ : ι → 𝓢(Euc (Fin n), ℝ)} (hφ : ∀ l, Bounded R fun i => Schwartz.size l (φ i)) :
    BoundedTame R fun i (p : P) => hodge (χ i) (φ i) (chain p) :=
  boundedTame_iff.2 fun k => let ⟨l, _, hM, H⟩ := h.tameLE_hodge P k; ⟨_, hM.mul (hφ l), fun i => H i _⟩

variable (N₀ : Window) {ψ : 𝓢(Euc (Fin n), ℝ)} {b : ι → ℝ}

theorem ample_half (h : Basic R N χ) (ψ0 : ∀ u, 0 ≤ ψ u) (ψ1 : 0 < ψ 0) (hr : Bounded R r) {φ : ι → Test (Fin n) ℝ} (fit : ∀ i, (N i).Fits (φ i))
    (hb : Bounded R b) (hφ : ∀ l, ∃ M, ∀ i, (φ i).seminorm l ≤ M * b i ^ (l + 1)) :
    IsAmple R N₀ ψ r χ (fun i (p : P) t => (chain p).before (N i).mod t (φ i)) fun i p => half (χ i) (φ i) (chain p) := by
  have c := controlled_mass (R := R) (N := N) (dim_ne_zero P) φ
  refine isAmple h N₀ ψ0 ψ1 hr (c.smoothCells fun l => let ⟨M, H⟩ := hφ l; ((Bounded.const M).mul (hb.pow _)).of_nonneg (c.nonneg l) H)
    ((hb.big.pow 5).mul Bounded.self.big) (fun k K => ?_) (.const 0) fun i p t m _ T H => ?_
  · obtain ⟨C, p, H⟩ := c.decay (k + K + 1)
    obtain ⟨M, l⟩ := hφ (4 * (k + K + 1))
    refine ⟨C * |M|, fun i a => (H k (by omega) i a _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_big _)) (one_le_big _))).mono ?_⟩
    have := big_pos (b i)
    have := big_pos (R i)
    grw [l, le_abs_self (M * _), abs_mul, abs_pow, abs_le_big (b i), big_pow_le (b i) (show 4 * (k + K + 1) + 1 ≤ 5 * (k + K + 1) by omega),
      big_pow_le (R i) (show K ≤ k + K + 1 by omega), mul_pow, pow_mul]
    apply le_of_eq; field_simp
  have e : massProfile (N i) (φ i) 0 0 0 0 = φ i 0 := by simp [massProfile, massOf]
  have := H.2.symm.trans ((hasTotal_Iic ((chain p).integrableOn_Iic _ m (φ i))).congr
    (congrFun (Set.indicator_congr fun u l => (chain p).mass_eq_ball (N i) ((chain p).isLowerSet_times _ l m) (fit i))) e.symm rfl).2
  simp [this, Chain.before]

theorem ample_hodge (h : Basic R N χ) (ψ0 : ∀ u, 0 ≤ ψ u) (ψ1 : 0 < ψ 0) (hr : Bounded R r) {φ : ι → 𝓢(Euc (Fin n), ℝ)}
    (hφ : ∀ l, Bounded R fun i => Schwartz.size l (φ i)) :
    IsAmple R N₀ ψ r χ (fun i (_ : P) t => φ i 0 * t) fun i p => hodge (χ i) (φ i) (chain p) := by
  have := (ofBlur_zeroMass (dim_ne_zero P) φ).isAmple (P := P) hφ h N₀ ψ0 ψ1 hr
  simp only [BallForms.gauss_zero, MeasureTheory.integral_dirac] at this; exact this

theorem ample_total (h : Basic R N χ) (ψ0 : ∀ u, 0 ≤ ψ u) (ψ1 : 0 < ψ 0) (hr : Bounded R r) :
    IsAmple R N₀ ψ r χ (fun _ (_ : P) t => t) fun i p => (chain p).total (N i) (χ i) := by
  simpa using ofBlur_one.isAmple (P := P) (fun _ => .const 1) h N₀ ψ0 ψ1 hr
end Basic
end Grand.Ample
