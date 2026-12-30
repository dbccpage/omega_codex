import Gln.AbelianVarieties.ThetaFunctions.ThetaSeries.TorsionValues

namespace ThetaAlgebraization

open Complex AnalyticThetaSeries AnalyticThetaSeries.K
namespace WGal

open ThetaTorsionValues Matrix
section
variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ} {F : V n → ℂ} {m : ℕ}

noncomputable def Q (m : ℕ) (β : V n) (F : V n → ℂ) : V n → ℂ :=
  ∑ c : ThetaIndex n m, ex (-2 * sym β (lat (up c))) • S (up c) F

theorem per (hm : Even m) (hl : ∀ l, tr 1 ((m : ℝ) • lat l) F = F) {β : V n}
    {u : (n → ℤ) × (n → ℤ)} (hu : (m : ℝ) • β = lat u) (c c' : (n → ℤ) × (n → ℤ)) :
    ex (-2 * sym β (lat (c + (m : ℤ) • c'))) • S (c + (m : ℤ) • c') F =
      ex (-2 * sym β (lat c)) • S c F := by
  rw [S_per hm hl]
  congr 1
  refine ex_congr (-(u.1 ⬝ᵥ c'.2 - u.2 ⬝ᵥ c'.1)) ?_
  rw [lat_add, lat_smul, sym_add_right, sym_smul_right, ← sym_smul_left, Int.cast_natCast, hu,
    sym_lat]
  push_cast
  ring

theorem Q_eq [NeZero m] (h : InSiegelHalfSpace₂ Ω) (hm : Even m) (hF : Hol Ω 1 F)
    (hl : ∀ l, tr 1 ((m : ℝ) • lat l) F = F) {β : V n} {u : (n → ℤ) × (n → ℤ)}
    (hu : (m : ℝ) • β = lat u) : ∃ c : ℂ, Q m β F = c • tr 1 β (ThetaSeriesValue Ω) := by
  have h₁ : Hol Ω 1 (Q m β F) := Finset.sum_induction _ _ (fun _ _ => Hol.add)
    (by simpa using hF.smul 0) fun c _ => ((hF.tr h _).smul _).smul _
  have h₂ : ∀ l, tr 1 (lat l) (Q m β F) =
      ex (l.1 ⬝ᵥ l.2 : ℤ) • ex (2 * sym β (lat l)) • Q m β F := by
    intro l
    rw [Q, tr_sum, ← sum_shift (fun c => ex (-2 * sym β (lat c)) • S c F) (per hm hl hu) l,
      Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [tr_smul, tr_S, smul_comm, smul_smul (ex (2 * _)), ← ex_add, lat_add, sym_add_right]
    congr 3
    push_cast
    ring
  obtain ⟨c, hc⟩ := h.unique (h₁.tr h (-β)) fun l => by
    have e := congrArg (tr 1 (-β)) (h₂ l)
    rw [tr_tr, tr_smul, tr_smul, ex_int, smul_comm, ← inv_smul_eq_iff₀ (ex_ne _)] at e
    rw [← e, tr_tr, add_comm, smul_smul, sym_swap (lat l), sym_neg_left]
    congr 1
    rw [eq_inv_mul_iff_mul_eq₀ (ex_ne _), ← ex_add]
    congr 1
    push_cast
    ring
  refine ⟨c, ?_⟩
  rw [← tr_smul, ← hc, tr_tr, sym_neg_left, sym_self, add_neg_cancel, tr_zero]
  simp [ex_zero]

omit [Fintype n] [DecidableEq n] in
theorem lat_inj : Function.Injective (lat (n := n)) := fun _ _ e =>
  Prod.ext (funext fun i => Int.cast_injective (congrFun (congrArg Prod.fst e) i))
    (funext fun i => Int.cast_injective (congrFun (congrArg Prod.snd e) i))

omit [Fintype n] [DecidableEq n] in
theorem up_inj {c c' : ThetaIndex n m} {l : (n → ℤ) × (n → ℤ)} (e : up c = up c' + (m : ℤ) • l) :
    c = c' := by
  have k : ∀ (x y : Fin m) (z : ℤ), ((x : ℕ) : ℤ) = (y : ℕ) + m * z → x = y := fun x y z e => by
    have := congrArg (· % (m : ℤ)) e
    simp only [Int.add_mul_emod_self_left, ← Int.natCast_mod, Nat.mod_eq_of_lt x.2,
      Nat.mod_eq_of_lt y.2, Nat.cast_inj] at this
    exact Fin.ext this
  exact Prod.ext (funext fun i => k _ _ _ (congrFun (congrArg Prod.fst e) i))
    (funext fun i => k _ _ _ (congrFun (congrArg Prod.snd e) i))

end

end WGal

variable {κ N : ℕ} {σ : RingAut ℂ} {τ : ℂ}
end ThetaAlgebraization
