import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cells

open Fintype
open scoped NNReal
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
variable {Ω R : Type} [Fintype Ω] [Fintype R] {N : ℕ} [NeZero N]

theorem log_card_pi [DecidableEq R] (m : R → ℕ) (h : ∀ ρ, 0 < m ρ) :
    Real.log (card (∀ ρ, Fin (m ρ))) = ∑ ρ, Real.log (m ρ) := by
  rw [card_pi, Nat.cast_prod, Real.log_prod fun ρ _ => by simpa using (h ρ).ne']
  simp
theorem log_card_hi [DecidableEq R] {M : R → ℕ} (h : ∀ ρ, M ρ ∣ N) :
    Real.log (card (∀ ρ, Fin (N / M ρ))) = ∑ ρ, Real.log (N / M ρ) := by
  have hM := fun ρ => Nat.pos_of_dvd_of_pos (h ρ) (NeZero.pos N)
  rw [log_card_pi _ fun ρ => Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) (h ρ)) (hM ρ)]
  exact Finset.sum_congr rfl fun ρ _ => by rw [Nat.cast_div (h ρ) (by exact_mod_cast (hM ρ).ne')]
omit [NeZero N] in
theorem prod_hi_lo {M : R → ℕ} (h : ∀ ρ, M ρ ∣ N) : (∏ ρ, N / M ρ) * ∏ ρ, M ρ = N ^ card R := by
  rw [← Finset.prod_mul_distrib]
  simp [Nat.div_mul_cancel (h _)]

theorem Unif.hi_lo {M : R → ℕ} (h : ∀ ρ, M ρ ∣ N) {Z : Ω → R → ZMod N} (hZ : Unif Z) :
    Unif fun ω => (fun ρ => hi (h ρ) (Z ω ρ), fun ρ => lo (h ρ) (Z ω ρ)) := by
  classical
  refine hZ.comp_inj (g := fun z => (fun ρ => hi (h ρ) (z ρ), fun ρ => lo (h ρ) (z ρ))) (fun z z' e => ?_) ?_
  · exact funext fun ρ => eq_of_hi_lo (congrArg (fun p => (p.1 ρ : ℕ)) e) (congrArg (fun p => (p.2 ρ : ℕ)) e)
  · simp [prod_hi_lo h]

theorem nrm_cell {A : Arith} (Ps : PartitionPartySystem A Ω) {M : R → ℕ} {Z : Ω → R → ZMod N} (hZ : Unif Z)
    (h : ∀ ρ, M ρ ∣ N) : nrm (Ps.F (Setoid.ker fun ω => cell M (Z ω))) ^ 2 = ∑ ρ, Real.log (N / M ρ) := by
  classical
  rw [← log_card_hi h, ← Ps.nrm_unif _ (hZ.hi_lo h).fst]
  congr 3
  exact ker_eq_ker fun x y => by simp only [funext_iff, Fin.ext_iff, hi_val, cell]

def upSz (N : ℕ) (μ : R → ℕ) {J : ℕ} : Option (Fin J) → R → ℕ
  | none, ρ => N / μ ρ
  | some _, ρ => μ ρ
def upL {μ : R → ℕ} (h : ∀ ρ, μ ρ ∣ N) {J : ℕ} (p : (R → ZMod N) × (Fin J → ∀ ρ, Fin (μ ρ))) :
    ∀ o : Option (Fin J), ∀ ρ, Fin (upSz N μ o ρ)
  | none, ρ => hi (h ρ) (p.1 ρ)
  | some j, ρ => lo (h ρ) (p.1 ρ + ((p.2 j ρ : ℕ) : ZMod N))

theorem unif_upL {μ : R → ℕ} (h : ∀ ρ, μ ρ ∣ N) {J : ℕ} {f : Ω → (R → ZMod N) × (Fin J → ∀ ρ, Fin (μ ρ))}
    (hf : Unif f) : Unif fun ω => upL h (f ω) := by
  classical
  refine Unif.fst (g := fun ω ρ => lo (h ρ) ((f ω).1 ρ))
    (hf.comp_inj (g := fun p => (upL h p, fun ρ => lo (h ρ) (p.1 ρ))) (fun p q e => ?_) ?_)
  · have e₁ : p.1 = q.1 := funext fun ρ =>
      eq_of_hi_lo (congrArg (fun x => (x.1 none ρ : ℕ)) e) (congrArg (fun x => (x.2 ρ : ℕ)) e)
    refine Prod.ext e₁ (funext fun j => funext fun ρ => Fin.ext ?_)
    have e₂ := (res_eq_iff (h ρ)).1 (congrArg (fun x => (x.1 (some j) ρ : ℕ)) e)
    rw [e₁, map_add, map_add, add_right_inj, map_natCast, map_natCast, ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt (Fin.is_lt _), Nat.mod_eq_of_lt (Fin.is_lt _)] at e₂
    exact e₂
  · simp only [card_prod, card_pi, Fintype.card_fin]
    simp only [Fintype.prod_option, upSz, Fintype.card_fin, ZMod.card, Finset.prod_const,
      Finset.card_univ, ← prod_hi_lo h]
    ring

theorem dist_shift {A : Arith} (Ps : PartitionPartySystem A Ω) {μ : R → ℕ} (h : ∀ ρ, μ ρ ∣ N) (Z : Ω → R → ZMod N)
    (ξ : Ω → ∀ ρ, Fin (μ ρ)) : dist (Ps.F (Setoid.ker fun ω ρ => Z ω ρ + ((ξ ω ρ : ℕ) : ZMod N)))
      (Ps.F (Setoid.ker fun ω => (cell μ (Z ω), fun ρ => res (μ ρ) (Z ω ρ + ((ξ ω ρ : ℕ) : ZMod N))))) ≤
      4 * √(card R) := by
  have hξ : ∀ ω ω' ρ, |((ξ ω ρ : ℕ) : ℤ) - (ξ ω' ρ : ℕ)| ≤ μ ρ := fun ω ω' ρ => by
    have := (ξ ω ρ).is_lt
    have := (ξ ω' ρ).is_lt
    rw [abs_le]; omega
  refine (Ps.det ((2 * 2 + 1) ^ card R * 1) _ _ ?_ ?_).trans ?_
  · refine Det.pair (heightLimitLattices_lemma1 Ω R N μ h _ Z 2 fun ω ω' e ρ => ⟨_, (hξ ω ω' ρ).trans (by omega), ?_⟩)
      (Det.of_le (ker_le_ker fun x y e => funext fun ρ => congrArg _ (congrFun e ρ)))
    have := congrFun e ρ
    push_cast
    linear_combination -this
  · refine (Det.pair (g := fun ω ρ => res (μ ρ) (Z ω ρ + ((ξ ω ρ : ℕ) : ZMod N)))
      (heightLimitLattices_lemma1 Ω R N μ h _ (fun ω ρ => Z ω ρ + ((ξ ω ρ : ℕ) : ZMod N)) 2 fun ω ω' e ρ => ?_)
      (Det.of_le (ker_le_ker fun x y e => congrArg Prod.snd e))).mono_right (ker_le_ker fun x y e => funext fun ρ =>
        eq_of_hi_lo (congrArg (fun p => p.1 ρ) e) (congrArg (fun p => p.2 ρ) e))
    obtain ⟨d, hd, e'⟩ := exists_of_div_eq (h ρ) (congrArg (fun p => p.1 ρ) e)
    refine ⟨d + (((ξ ω' ρ : ℕ) : ℤ) - (ξ ω ρ : ℕ)), (abs_add_le _ _).trans ?_, ?_⟩
    · have := hξ ω' ω ρ
      push_cast; linarith
    · rw [e']; push_cast; ring
  · have h5 : Real.log 5 ≤ 4 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have : √(Real.log ((((2 * 2 + 1) ^ card R * 1 : ℕ)) : ℝ)) ≤ 2 * √(card R) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      push_cast
      rw [mul_one, Real.log_pow]
      nlinarith [(Nat.cast_nonneg (card R) : (0 : ℝ) ≤ _)]
    linarith

theorem shiftedSumNormUpperBound_holds : ShiftedSumNormUpperBound := by
  classical
  intro A Ω R _ _ Ps N _ μ h J Z ξ hU x hx
  obtain ⟨Ψ, add, smul, dst, ind⟩ := Ps.flat (Γ := fun o : Option (Fin J) => ∀ ρ, Fin (upSz N μ o ρ))
    (fun o ω => upL h (Z ω, ξ ω) o) (unif_upL h hU)
  have zero : Ψ 0 = 0 := by simpa using smul 0 0
  let S : ℕ → Set (Option (Fin J)) := fun m => {o | ∀ j, o = some j → (j : ℕ) = m}
  have near : ∀ m < J, dist (x m) (Ψ ((S m).indicator 1)) ≤ 4 * √(card R) := fun m hm => by
    rw [ind, hx ⟨m, hm⟩]
    convert dist_shift Ps h Z (fun ω => ξ ω ⟨m, hm⟩) using 3
    refine ker_eq_ker fun a b => ⟨fun e => Prod.ext (funext fun ρ => ?_) (funext fun ρ => ?_), fun e => ?_⟩
    · exact congrArg (fun p => (p ⟨none, by simp [S]⟩ ρ : ℕ)) e
    · exact congrArg (fun p => (p ⟨some ⟨m, hm⟩, by simp [S]⟩ ρ : ℕ)) e
    · funext ⟨o, ho⟩ ρ
      cases o with
      | none => exact Fin.ext (congrArg (fun p => p.1 ρ) e)
      | some j =>
        obtain rfl : (j : ℕ) = m := ho j rfl
        exact Fin.ext (congrArg (fun p => p.2 ρ) e)
  have key : ∀ m ≤ J, dist (boxSum x m) (Ψ (∑ i ∈ Finset.range m, (S i).indicator 1)) ≤ m * (4 * √(card R)) := by
    intro m
    induction m with
    | zero => intro _; simp [boxSum, zero]
    | succ m ih =>
      intro hm
      rw [boxSum, Finset.sum_range_succ, add]
      have := dist_box (boxSum x m) (x m) (Ψ (∑ i ∈ Finset.range m, (S i).indicator 1)) (Ψ ((S m).indicator 1))
      push_cast
      linarith [ih (by omega), near m (by omega)]
  have s0 : (∑ i ∈ Finset.range J, (S i).indicator (1 : Option (Fin J) → ℝ≥0)) none = J := by
    simp [Finset.sum_apply, Set.indicator, S]
  have s1 : ∀ j, (∑ i ∈ Finset.range J, (S i).indicator (1 : Option (Fin J) → ℝ≥0)) (some j) = 1 := fun j => by
    simp [Finset.sum_apply, Set.indicator, S]
  have hn := dst (∑ i ∈ Finset.range J, (S i).indicator 1) 0
  have c0 : Real.log (card (∀ ρ, Fin (upSz N μ (none : Option (Fin J)) ρ))) = ∑ ρ, Real.log (N / μ ρ) :=
    log_card_hi h
  have c1 : ∀ j : Fin J, Real.log (card (∀ ρ, Fin (upSz N μ (some j) ρ))) = ∑ ρ, Real.log (μ ρ) := fun j =>
    log_card_pi μ fun ρ => Nat.pos_of_dvd_of_pos (h ρ) (NeZero.pos N)
  rw [Fintype.sum_option, zero] at hn
  simp only [s0, s1, c0, c1] at hn
  have hn' : dist (Ψ (∑ i ∈ Finset.range J, (S i).indicator 1)) 0 ≤
      √(J ^ 2 * ∑ ρ, Real.log (N / μ ρ) + J * ∑ ρ, Real.log (μ ρ)) := by
    refine Real.le_sqrt_of_sq_le (le_of_eq ?_)
    rw [hn]
    simp
    ring
  have := dist_triangle (boxSum x J) (Ψ (∑ i ∈ Finset.range J, (S i).indicator 1)) 0
  rw [nrm]
  linarith [key J le_rfl]

end HeightLimitLattices
