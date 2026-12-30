import Gln.GaussianModel.Cohomology.Field.HardClosedExistence
import Gln.GaussianModel.Cohomology.Variety.Bertini
import Gln.GaussianModel.Cohomology.Weil.Main
import Gln.GaussianModel.Cohomology.Weil.RationalPoints
import Gln.GaussianModel.Cohomology.Weil.Spectrum

namespace GaussianCohomology.Weil

open RamanujanBound Variety GaussianFoundations.Laurent ClassSpace CorrespondenceSpace

variable {k R : Type} [Field k] [IsAlgClosed k] [OpField R] [Algebra k R] [IsHard (lin R)] [AlgClosed R] {E X : Variety k} [E.Projective] [E.IsSmooth]
  [X.Projective] [X.IsSmooth] {o : ClassSpace E R} {d q : ℕ} {Φ : Map X X} [Φ.Linear] {α : ℂ}

variable (o Φ) in
def Occurs (α : ℂ) : Prop := Eigen (appEven (graph (R := R) Φ)ᵀ) α ∨ Eigen (appOdd o (graph Φ)ᵀ) α

variable (O : IsOrigin o) (h : Φ.IsFrobenius q) (p : X.PureDim d)
include O h p

theorem exists_counts : ∃ s t, Counts s t ∧ (∀ α, α ∈ s + t ↔ Occurs o Φ α) ∧ (∀ α ∈ s, ∃ j < 2 * d + 1, Even j ∧ ‖α‖ ^ 2 = q ^ j) ∧
    (∀ α ∈ t, ∃ j < 2 * d + 1, Odd j ∧ ‖α‖ ^ 2 = q ^ j) ∧ ∀ r ≠ 0, powerSum s r - powerSum t r = (Φ.iter r).fixed.ncard := by
  obtain ⟨g, a⟩ := X.exists_ample
  have q1 : (1 : ℝ) < q := mod_cast h.one_lt
  have := O.finite_odd X
  have A := acts_even R X
  have B := acts_odd X o
  have even {α} := (A.dilates h (isNilpotent_push R h p) g).exists_weight (α := α) (hodge_even R p a) rfl (A.nilpotent p g)
  have odd {α} := (B.dilates h (isNilpotent_push R h p) g).exists_weight (α := α) (hodge_odd p a O) rfl (B.nilpotent p g)
  obtain ⟨I, J, hI, hJ, anti, c⟩ := O.exists_anticommute X
  obtain ⟨t, ht⟩ := exists_half hJ hI anti (c (graph Φ)ᵀ).2 (c _).1 fun e =>
    let ⟨j, _, _, e⟩ := odd e; (pow_pos (one_pos.trans q1) j).ne (by simpa using e)
  have mem : ∀ α, α ∈ t ↔ Eigen (appOdd o (graph Φ)ᵀ) α := fun α => by rw [← mem_spec, ht]; simp
  let s := spec (appEven (graph (R := R) Φ)ᵀ)
  have ws : ∀ α ∈ s, ∃ j < 2 * d + 1, Even j ∧ ‖α‖ ^ 2 = q ^ j := fun α m => (even (mem_spec.1 m)).imp fun j e => ⟨e.1, by grind, e.2.2⟩
  have wt : ∀ α ∈ t, ∃ j < 2 * d + 1, Odd j ∧ ‖α‖ ^ 2 = q ^ j := fun α m => (odd ((mem α).1 m)).imp fun j e => ⟨e.1, by grind, e.2.2⟩
  have count : ∀ r ≠ 0, powerSum s r - powerSum t r = (Φ.iter r).fixed.ncard := fun r pos => by
    have a := powerSum_spec (appEven (graph (R := R) Φ)ᵀ) r
    have b := powerSum_spec (appOdd o (graph Φ)ᵀ) r
    have c : _ = LinearMap.trace ℝ _ (appEven _) - _ := O.trace_formula (graph (Φ.iter r))ᵀ
    rw [trace_transpose, trace_frobenius _ R p (h.iter pos) (IsAlgClosed.splits _), ← A.graph_pow, ← B.graph_pow, ← Complex.ofReal_inj] at c
    rw [ht, powerSum_add] at b
    push_cast at c
    linear_combination a - b / 2 - c
  refine ⟨s, t, ⟨fun α m n => ?_, fun r => ?_⟩, fun α => Multiset.mem_add.trans (or_congr mem_spec (mem α)), ws, wt, count⟩
  · obtain ⟨i, -, e, a⟩ := ws α m
    obtain ⟨j, -, o, b⟩ := wt α n
    exact Nat.not_even_iff_odd.2 o ((pow_right_strictMono₀ q1).injective (a.symm.trans b) ▸ e)
  obtain rfl | pos := eq_or_ne r 0
  exacts [⟨s.card - t.card, by simp [powerSum]⟩, ⟨_, (count r pos).trans (Int.cast_natCast _).symm⟩]

theorem Occurs.hyperplane {Y : Variety k} [Y.Projective] [Y.IsSmooth] (i : Map Y X) (Ψ : Map Y Y) [i.Linear] [Ψ.Linear] (c : i.comp Ψ = Φ.comp i) {g : X.G}
    (a : X.Ample g) (dvd : push i 1 ∣ (logLine g : ClassSpace X R)) (m : Occurs o Φ α) :
    ‖α‖ ^ 2 = q ^ d ∨ ∃ (n : ℕ) (β : ℂ), Occurs o Ψ β ∧ α = (q ^ n : ℝ) * β := by
  have q1 : (1 : ℝ) < q := mod_cast h.one_lt
  have c : (graph (R := R) Ψ)ᵀ ⊚ (graph i)ᵀ = (graph i)ᵀ ⊚ (graph Φ)ᵀ := by simp only [← transpose_comp, graph_comp_graph, c]
  obtain ⟨u, e⟩ := dvd
  replace e := congrArg mult (e.trans (mul_comm ..))
  rw [mult_mul, mult_push] at e
  obtain m | m := m
  · refine (((acts_even R X).dilates h (isNilpotent_push R h p) g).exists_eigen (hodge_even R p a) q1 (Φ' := appEven (graph Ψ)ᵀ) (appEven (graph i)ᵀ)
      (fun x => ?_) (fun x z => ?_) m).imp_right fun ⟨n, β, m, e⟩ => ⟨n, β, .inl m, e⟩
    · simp only [appEven_apply, ← app_comp, c]
    · rw [appEven_apply] at z; simp only [e, appEven_apply, app_comp, z, map_zero]
  · refine (((acts_odd X o).dilates h (isNilpotent_push R h p) g).exists_eigen (hodge_odd p a O) q1 (Φ' := appOdd o (graph Ψ)ᵀ) (appOdd o (graph i)ᵀ)
      (fun x => ?_) (fun x z => ?_) m).imp_right fun ⟨n, β, m, e⟩ => ⟨n, β, .inr m, e⟩
    · simp only [← LinearMap.comp_apply, ← appOdd_comp, c]
    · simp only [e, appOdd_comp, LinearMap.comp_apply, z, map_zero]

theorem Occurs.norm_map (alg : ∀ c : k, ∃ n ≠ 0, c ^ q ^ n = c) (m : Occurs o Φ α) (τ : ℂ ≃+* ℂ) : ‖τ α‖ = ‖α‖ := by
  induction d using Nat.strong_induction_on generalizing X q α τ with | _ d ih =>
  obtain ⟨s, t, C, mem, ws, wt, -⟩ := exists_counts O h p
  suffices key : ∀ α, Occurs o Φ α → ‖α‖ ^ 2 = q ^ d ∨ ∀ τ : ℂ ≃+* ℂ, ‖τ α‖ = ‖α‖ by
    have := Multiset.mem_map_of_mem τ ((mem α).2 m)
    rw [Multiset.map_add, C.map_eq, C.symm.map_eq, mem] at this
    obtain a | a := key _ this
    · exact (key α m).elim (fun b => by simpa using a.trans b.symm) (· τ)
    · simpa using (a τ.symm).symm
  intro α m
  obtain _ | d := d
  · obtain m | m := Multiset.mem_add.1 ((mem α).2 m)
    exacts [.inl (by simpa using ws α m), by simpa using wt α m]
  obtain ⟨_, v⟩ := X.exists_veryAmple
  obtain ⟨f, rfl, tr⟩ := v.exists_transversal
  obtain ⟨n, pos, e⟩ := h.exists_iter alg f.mem
  have := tr.isSmooth
  have l := (h.iter pos).span_le (s := {f.val}) (by simpa)
  have m : Occurs o (Φ.iter n) (α ^ n) := by
    rw [Occurs, ← (acts_even R X).graph_pow, ← (acts_odd X o).graph_pow]
    refine m.imp ?_ ?_ <;> exact .imp fun _ => .imp_right (quad_pow · n)
  refine (m.hyperplane O (h.iter pos) p (X.cutMap _) ((Φ.iter n).restrictSelf _ l) rfl v.polarises.ample ?_).imp (fun e => ?_) fun ⟨j, β, m, e⟩ τ => ?_
  · rw [← pull_one (X.cutMap (.span {f.val})), push_pull_divisor (Map.cuts_cutMap _) tr.regularSeq]
    exact dvd_logLine _
  · refine (pow_left_inj₀ (by positivity) (by positivity) pos).1 ?_
    rwa [norm_pow, Nat.cast_pow, pow_right_comm, pow_right_comm _ n] at e
  have := ih d d.lt_succ_self ((h.iter pos).restrictSelf _ l) (tr.pureDim p) (fun c => (alg c).imp fun r e => ⟨e.1, by
    simpa only [pow_iterate, pow_right_comm q] using Function.iterate_fixed (f := (· ^ q ^ r)) e.2 n⟩) m τ
  rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) pos, ← norm_pow, ← norm_pow, ← map_pow, e]
  simp [this]

omit O h p in
theorem riemannHypothesis : RiemannHypothesis := by
  intro F _ _ d c S H
  have := Fintype.ofFinite F
  have := H.homog (AlgebraicClosure F)
  obtain ⟨_, p⟩ := H.smooth (AlgebraicClosure F) (Fintype.card_fin _)
  obtain ⟨R, _, _, _, _⟩ := exists_hard (AlgebraicClosure F)
  obtain ⟨E, _, _, o, O⟩ := exists_isOrigin (AlgebraicClosure F) R
  have h := isFrobenius_schemeFrob S
  have := h.linear
  obtain ⟨s, t, C, mem, ws, wt, count⟩ := exists_counts O h p
  obtain ⟨P, roots, sum⟩ := C.exists_polynomials (mod_cast h.one_lt) ws wt fun α m => ((mem α).1 m).norm_map O h p exists_pow_eq
  refine ⟨P, by rwa [Nat.card_eq_fintype_card], fun K _ _ _ => ?_⟩
  rw [← ncard_fixed, ← count _ Module.finrank_pos.ne', sum]; rfl

end GaussianCohomology.Weil
