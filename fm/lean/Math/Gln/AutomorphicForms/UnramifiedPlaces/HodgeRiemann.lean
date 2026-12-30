import Gln.AutomorphicForms.UnramifiedPlaces.HodgeRiemannData

noncomputable section
namespace UnramifiedPlaces
open GaussianTensorProducts GaussianTensorProducts.WeilInequalityCycles Grand Grand.Limit Real Theory Finset Filter Number
open Hodge hiding Cycles

variable {I P ι : Type} {n : I → ℕ} [Fintype I] [DecidableEq I] [Setting I n P] [Nonempty I] {F : ∀ k, GL (Fin (n k)) 𝔸 → ℂ}
  {A : ∀ k, GaussianFoundations.Ideles.Place ℚ → Fin (n k) → ℂ} {ρ : ℝ} {q M : ℕ} {R : ι → ℝ} {φ : Bool → ι → ℝ → ℝ}

theorem sum_slot {V : Type} [AddCommMonoid V] [Module ℂ V] {N : ℕ} [NeZero N] (a₀ a₁ : ℂ) (z : Bool → Bool × Fin N → V) :
    ∑ σ, ∑ j : Bool × Fin N, (if j = (σ, 0) then bif σ then a₁ else a₀ else 0) • z σ j = a₁ • z true (true, 0) + a₀ • z false (false, 0) := by
  simp only [ite_smul, zero_smul, sum_ite_eq', mem_univ, ite_true, Fintype.sum_bool, cond]

theorem le_two_mul_of_exp_le {l Q : ℝ} (h : exp (log (big l) + 1) ≤ Q) : l ≤ 2 * Q := by
  have a : big l ≤ exp (log (big l) + 1) := (exp_log (big_pos l)).symm.trans_le (exp_le_exp.2 (by linarith))
  linarith [le_big l, big_pos l]

theorem norm_mul_two_mul_sq_le {a : ℂ} (h : ‖a‖ ≤ 1 / 2) (k : ℂ) : ‖a * (2 * k)‖ ^ 2 ≤ ‖k‖ ^ 2 := by
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [norm_mul, norm_mul, Complex.norm_ofNat]
  nlinarith [norm_nonneg k]

variable (P) in
theorem exists_signed (vec : ∀ k, IsVector M (A k) (F k)) (r : 0 < ρ) (r' : ρ ≤ 1 / 10) (small : 12 * ρ * (Fintype.card (Bool × Slot n) + 1) ≤ 1) (prime : q.Prime)
    (out : ¬q ∣ 6 * M) (rough : ∀ σ, Rough R (φ σ)) :
    ∃ (C : ι → ℝ) (C₀ : ℝ), ∀ t : Bool → ι → ℝ, (∀ σ, Bounded R fun i => exp |t σ i|) → (∀ i, t false i = 0) → (∀ i, C₀ ≤ t true i) →
      ∃ (𝒯 : Theory R P) (S B y : _), (∀ i, 𝒯.good i ⊆ placesOver {p | ¬p ∣ 6 * M}) ∧ Signed F ρ q C 𝒯 S t φ B y ∧
        Primes 𝒯 {p | ∀ _ : I, ¬p ∣ M} S ∧ ∀ i, q ∈ S i := by
  obtain ⟨c, f⟩ := exists_fixed P vec r r' prime fun h => out (h.mul_left 6)
  obtain ⟨m⟩ := f.nonempty_mild R fun j : Bool × Slot n => j.2 * log q
  have pr (j : Bool × Slot n) := ((rough j.1).shift fun _ => j.2 * log q).lifted (α := fun _ => j.2 * log q) n (.const _)
  obtain ⟨y, C, bC, hy, sign⟩ := (m.seed pr).sign
  obtain ⟨C₀, -, large⟩ := f.exists_large fun j : Bool × Slot n => j.2 * log q
  obtain ⟨κ, norm, turn⟩ := exists_turn P vec r f.eighth
  have sq (t) : ‖κ t‖ ^ 2 = exp (half n * t) := by rw [norm, ← exp_nat_mul]; congr 1; push_cast; ring
  refine ⟨C, C₀, fun t bt zero far => ?_⟩
  have far (i) := (far i).trans (le_abs_self _)
  have bs := bounded_site (n := n) (q := q) bt
  have bκ (σ) : Bounded R fun i => κ (t σ i) := .of_le (bounded_exp (x := fun i => half n / 2 * t σ i) (bt σ) (half n / 2) 0 fun _ => by
    grw [add_zero, ← le_abs_self]) fun _ => (norm _).le
  let Y (σ) (j : Slot n) (i) := (2 * κ (t σ i)) • (isMap_flow P (t σ i)).pull (y (σ, j) i)
  have bY (σ j) : Bdd R (Y σ j) := ((hy (σ, j)).1.bdd.flow (bt σ)).smul ((Bounded.const 2).mul (bκ σ))
  have bN (σ τ) : Bounded R fun i => ‖deg (star (Y σ 0 i) * Y τ 0 i)‖ := ((bY σ 0).star.mul (bY τ 0)).deg.norm
  have bK : Bounded R fun i => big (R i) * (1 + |C i| + ∑ σ, ∑ τ, ‖deg (star (Y σ 0 i) * Y τ 0 i)‖) := by
    simp only [Fintype.sum_bool]
    exact Bounded.self.big.mul (((Bounded.const 1).add bC.abs).add (((bN true true).add (bN true false)).add ((bN false true).add (bN false false))))
  obtain ⟨L, bL, ⟨𝒮, l⟩, lq, lK, range⟩ := (wide_bounded.and <| (large m pr bt (fun i => by simpa [zero] using far i) bs fun σ j => ⟨(σ, j.2), fun _ => add_comm ..⟩).and <|
    (wide_ge (.const (q : ℝ))).and <| (wide_ge bK).and <| eventually_all.2 fun a => wide_ge ((bs a).mul (.const (exp 1)))).exists
  have range (a i) : |site n q t i a| + 1 ≤ log (big (L i)) := (le_log_iff_exp_le (big_pos _)).2 (exp_add .. ▸ (range a i).trans (le_big _))
  have good (i) : 𝒮.good i = _ := congrFun l.good i
  have legs (i) : 𝒮.good i ⊆ placesOver {p | ¬p ∣ 6 * M} := good i ▸ places_le i
  have mem {i} {p : ℕ} (a : p.Prime) (b : p ≤ L i) (g) : p ∈ primes M q c (R i) (L i) := mem_primes.2 ⟨a, b.trans (le_big_sq _), g⟩
  have hq (i) := mem prime (lq i) ⟨out, .inl rfl⟩
  have S : Primes 𝒮 {p | ∀ _ : I, ¬p ∣ M} fun i => primes M q c (R i) (L i) := ⟨⟨_, bL.big.pow 2, fun _ _ h => (mem_primes.1 h).2.1⟩, fun _ _ h => (mem_primes.1 h).1,
    fun _ _ h _ d => (mem_primes.1 h).2.2.1 (d.mul_left 6), fun i a h p z => good i ▸ ⟨a, (mem_primes.1 h).2.2, (mem_primes.1 h).1, z⟩⟩
  obtain ⟨Q, bQ, hQ⟩ := exists_stumps (α := site n q t) (S := fun i => primes M q c (R i) (L i)) P r small l.roofed.bounded l.roofed.nonneg
    (fun i a => by linarith [range a i]) (bL.big.pow 2) fun _ _ h => (mem_primes.1 h).imp_right And.left
  have sit := (wide_bounded.and ((wide_ge bQ).and (wide_ge (.const (2 * C₀))))).mono fun ω h =>
    Exists.intro (p := fun st => (m.seed pr).Sits 𝒮 t st _ _ _ _ _) (fun i => ((hQ i).2 _ (h.2.1 i)).some) (sits l bt bL bQ h.1 range hq (hQ · |>.1) h.2.1 h.2.2 _)
  obtain ⟨_, _, s₀⟩ := sit.exists
  have tests (σ) (j : Bool × Slot n) : ∃ X, 𝒮.full.IsProduct F ρ (site n q t · (σ, j.2)) X ∧ ∀ {a : ι → ℝ → ℝ},
      IsProfile R (site n q t · (σ, j.2)) (fun i => lifted n (a i)) →
      𝒮.IsUpright ρ (site n q t · (σ, j.2)) (fun i => core F ρ (R i) (site n q t i (σ, j.2))) fun i => shaped ρ (site n q t i (σ, j.2)) (a i) (X i) := by
    obtain ⟨X, x, h⟩ := l.cycle σ j
    simp only [add_comm _ (t _ _)] at x h
    exact ⟨X, x, fun p => ⟨(h p).2, fun _ => by rw [shaped, ← mul_assoc, cut_mul_self], _, _, (h p).1, by simpa [shaped_eq] using Null.zero⟩⟩
  choose X hX up using tests
  have ro (σ) (j : Bool × Slot n) := (rough j.1).shift (site n q t · (σ, j.2))
  have u (σ j) := up σ j ((ro σ j).lifted n (bs _))
  have u' (σ j) := up σ j ((ro σ j).tilted n (bs _) (s₀.ready (σ, j.2)).bc)
  have full : m.theory.TheoryLe 𝒮.full := ⟨fun i => (good i).le, (hasVerticalGraphs_full l.roofed.sharp m.roofed.nonneg m.roofed.bounded).vertical,
    (Normed.actual (.of_convex m.hodge.convex m.hodge.size) _).good⟩
  have null (σ) (j : Bool × Slot n) := turn (α := fun _ => j.2 * log q) (fun _ => add_comm ..) (bt σ) (bs (σ, j.2)) (by simp [good]) legs (rough j.1)
    ((isProduct (m.cycles j).killed).le full) (hX σ j)
  have tilted (α a i) (X : Loc P) : lab (fun p => tilt (2 * Q i) α p) * shaped ρ α a X = _ := label_mul_shaped (fun s => -2 * (2 * Q i) * (1 + exp (-s))) α a X
  have car {a Y} (h : 𝒮.IsUpright ρ (site n q t · a) (fun i => core F ρ (R i) (site n q t i a)) Y) :
    Base.Carried 𝒮 (fun i => strip ρ (site n q t i a)) (fun i => near ρ (site n q t i a)) Y := ⟨h.carried.test, h.lives.mono (s₀.banded.near a)⟩
  choose x hx using fun σ (j : Bool × Slot n) => have h := s₀.ready (σ, j.2); (car (u' σ j)).exists_evals h.fit_strip_near_bridge h.normed_bridge (.of_le h.bridge_le)
  refine ⟨𝒮, _, fun σ j i p => actual ρ (j * log q) (badPrimes M q c (R i)) (flow (t σ i) p), Y, legs,
    ⟨fun σ j => ⟨_, hX σ (σ, j), s₀.move (σ := σ) (hy (σ, j)).1 (bκ σ) (u σ (σ, j)) (null σ (σ, j)) (.of_le fun _ _ => ?_) fun i p _ => ?_⟩,
    fun i => log (big (L i)), Q, fun i => 2 * Q i, fun σ j => x σ (σ, j), bQ, fun i => one_le_two.trans ((s₀.ready (true, 0)).two_le i), by bounded,
      fun a => (s₀.ready a).first, fun i => (lK i).trans (le_two_mul_of_exp_le (hQ i).1), fun σ j => ⟨_, hX σ (σ, j), hx σ (σ, j)⟩, ?_⟩, S, hq⟩
  · exact (abs_of_nonneg (div_nonneg (actual_nonneg _) zero_le_two)).trans_le (half_le_self (actual_nonneg _))
  · exact ⟨by simp [strip_flow, add_comm, mul_div_cancel₀], (abs_of_nonneg (strip_nonneg r p)).le⟩
  filter_upwards [sit] with ω ⟨st, s⟩
  choose e he using fun σ (j : Bool × Slot n) => have h := s.ready (σ, j.2)
    (car (u σ j)).exists_evals h.fit_strip_polarisationPart h.normed_stump (.of_le_mul ((h.bω.add bQ).add (.const 1)) h.stump_le)
  have (σ) (j : Bool × Slot n) : ∃ o, Evals R 𝒮.good (fun i => zs (primes M q c (R i) (L i))) _
      (fun i => own (primes M q c (R i) (L i)) (ω i) (strip ρ (site n q t i (σ, j.2)))) o :=
    have h := s.ready (σ, j.2)
    have b : Number.IsBand 𝒮 ρ _ _ := ⟨h.site.normed, h.site.nonneg, .of_eq fun i p m => (h.site.eq i p m).symm⟩
    have k := h.site.normed.min (S.normed.const_mul h.bω)
    ((car (u σ j)).exists_evals (h.site.fits_of_abs_le_mul_tau k (.const 1) fun i p _ _ _ e =>
      (b.abs_own_eq_self (S := fun i => primes M q c (R i) (L i)) h.one_le i p).trans_le ((min_le_left ..).trans_eq (e.trans (one_mul _).symm))) k
      (b.under_own_zs h.bω h.one_le)).imp fun _ y => y.congr (fun _ => rfl) (fun i p m => congrArg (min · _) (h.site.eq i p m)) fun _ => rfl
  choose o ho using this
  refine ⟨st, fun σ j => o σ (σ, j), fun σ j => e σ (σ, j), fun σ j => ⟨(s.ready _).normed_stump, ⟨_, hX σ (σ, j), ho σ (σ, j)⟩, _, hX σ (σ, j), he σ (σ, j)⟩,
    fun a₀ a₁ h₀ h₁ => ?_⟩
  let a (σ) (j : Bool × Slot n) (_ : ι) : ℂ := if j = (σ, 0) then bif σ then a₁ else a₀ else 0
  have le (σ j i) : ‖a σ j i‖ ≤ 1 / 2 := by
    simp only [a]; split_ifs
    · cases σ
      exacts [h₀, h₁]
    simp
  simp only [mul_comm (star _ : Cls P)]
  refine sign s (a := a) (κ := fun σ _ i => κ (t σ i)) (r := fun σ j i => e σ j i - o σ j i + x σ j i) (fun σ j => .of_le_const _ (le σ j)) (fun σ _ => bκ σ)
    (fun σ j i => ?_) (fun σ j => ⟨_, _, _, x σ j, u σ j, by simpa only [tilted] using u' σ j, null σ j, ho σ j, he σ j, by simpa only [tilted] using hx σ j, fun _ => rfl⟩) fun i => ?_
  · exact (norm_mul_two_mul_sq_le (le σ j i) _).trans_eq (sq _)
  refine Eq.trans ?_ (sum_slot a₀ a₁ _).symm
  simp only [Y]
  module

end UnramifiedPlaces
