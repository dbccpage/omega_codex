import Gln.GaussianModel.ArthurParameters.Degeneration.ReesDegeneration.Defs
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.GordanLemma

noncomputable section
namespace ArthurParameters.Cut
open RamanujanBound Variety Filter
variable {k : Type} [Field k] {X : Variety k} {y : X.Point} {g g' θ : X.G}

namespace Total

def stable (y : X.Point) : AddSubmonoid X.G where
  carrier := {g | Stable y g}
  zero_mem' := ⟨1, one_pos, by simp⟩
  add_mem' := fun {a b} ⟨m, p, h⟩ ⟨n, q, h'⟩ => ⟨m * n, by positivity, by convert add_mem (nsmul_mem h n) (nsmul_mem h' m) using 1; module⟩

theorem stable_of_mem (h : g ∈ y.cone) : g ∈ stable y := ⟨1, one_pos, by simpa⟩

theorem stable_of_nsmul {n : ℕ} (p : 0 < n) (h : n • g ∈ stable y) : g ∈ stable y :=
  let ⟨m, q, h⟩ := h; ⟨m * n, by positivity, by rwa [mul_smul]⟩

def inner (y : X.Point) (θ : X.G) : AddSubmonoid X.G where
  carrier := {g | ∃ N : ℕ, N • θ + g ∈ stable y}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun {a b} ⟨m, h⟩ ⟨n, h'⟩ => ⟨m + n, by convert add_mem h h' using 1; module⟩

theorem inner_of_stable (h : g ∈ stable y) : g ∈ inner y θ := ⟨0, by simpa⟩

theorem eventually_of_residues {P : ℕ → Prop} {q : ℕ} (p : 0 < q) (h : ∀ r, ∀ᶠ n in atTop, P (q * n + r)) : ∀ᶠ n in atTop, P n := by
  filter_upwards [(Nat.tendsto_div_const_atTop p.ne').eventually ((eventually_all_finset (.range q)).2 fun r _ => h r)] with n h
  simpa only [Nat.div_add_mod] using h (n % q) (Finset.mem_range.2 (Nat.mod_lt _ p))

theorem eventually_mem (s : θ ∈ stable y) (h : ∀ g, g ∈ inner y θ) (sub : ∀ g, ∃ b ∈ y.cone, g + b ∈ y.cone) (g : X.G) :
    ∀ᶠ n : ℕ in atTop, g + n • θ ∈ y.cone := by
  obtain ⟨q, p, s⟩ := s
  refine eventually_of_residues p fun r => ?_
  obtain ⟨b, hb, ha⟩ := sub (g + r • θ)
  obtain ⟨N, m, p', h⟩ := h (-b)
  obtain ⟨j, e⟩ := Nat.exists_eq_add_one.2 (Nat.mul_pos p p')
  filter_upwards [eventually_ge_atTop (m * N)] with n l
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le l
  convert add_mem (add_mem ha (nsmul_mem hb j)) (add_mem (nsmul_mem h q) (nsmul_mem s n)) using 1
  linear_combination (norm := module) congrArg (· • b) e

variable [Algebra.FiniteType k X.A]

theorem exists_slope (g g' : X.G) : ∃ A : ℕ, ∀ (y : X.Point) (N : ℕ), N • g + g' ∈ stable y →
    (A < N → g ∈ stable y) ∧ (g ∈ stable y → A • g + g' ∈ stable y) := by
  obtain ⟨n, s, top⟩ := X.exists_adjoin_eq_top
  let u : (Fin n → ℕ) × ℕ × ℕ →+ X.G := ⟨⟨fun p => ∑ i, p.1 i • (s i).deg, by simp⟩, by simp [add_smul, Finset.sum_add_distrib]⟩
  let v : (Fin n → ℕ) × ℕ × ℕ →+ X.G := ⟨⟨fun p => p.2.1 • g + p.2.2 • g', by simp⟩, fun _ _ => by dsimp; module⟩
  obtain ⟨F, e⟩ := AddSubmonoid.fg_eqLocusM u v
  obtain ⟨A, hA⟩ : ∃ A, ∀ p ∈ F, p.2.1 ≤ A := ⟨_, fun _ => F.le_sup (f := fun p => p.2.1)⟩
  refine ⟨A, fun y N ⟨m, pos, f, d, h⟩ => ?_⟩
  have key (p) (hp : p ∈ AddSubmonoid.closure (F : Set _)) : ∏ i, (s i).val ^ (p : (Fin n → ℕ) × ℕ × ℕ).1 i ∉ y.ideal →
      (p.2.1 ≤ A * p.2.2 ∨ g ∈ stable y) ∧ (p.2.2 = 0 ∨ (g ∈ stable y → A • g + g' ∈ stable y)) := by
    induction hp using AddSubmonoid.closure_induction with
    | zero => simp
    | add p q _ _ a b =>
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, pow_add, Finset.prod_mul_distrib, y.isPrime.mul_mem_iff_mem_or_mem, not_or, mul_add]
      exact fun h => ⟨(a h.1).1.elim (fun a => (b h.2).1.imp_left (add_le_add a)) .inr, (a h.1).2.elim (fun a => (b h.2).2.imp_left (by omega)) .inr⟩
    | mem p m =>
      intro h
      have c : p.2.1 • g + p.2.2 • g' ∈ stable y := Set.mem_of_eq_of_mem (show u p = v p from e.le (AddSubmonoid.subset_closure m)).symm
        (stable_of_mem ⟨_, SetLike.prod_pow_mem_graded (F := .univ) X.deg _ _ p.1 fun i _ => (s i).mem, h⟩)
      obtain z | pos := p.2.2.eq_zero_or_pos
      · exact ⟨p.2.1.eq_zero_or_pos.imp (by omega) (stable_of_nsmul · (by simpa [z] using c)), .inl z⟩
      have l := (hA p m).trans (Nat.le_mul_of_pos_right A pos)
      obtain ⟨j, e⟩ := Nat.exists_eq_add_of_le l
      refine ⟨.inl l, .inr fun h => stable_of_nsmul pos ?_⟩
      convert add_mem c (nsmul_mem h j) using 1
      linear_combination (norm := module) congrArg (· • g) e
  obtain ⟨α, p, q⟩ : ∃ α : Fin n → ℕ, ∑ i, α i • (s i).deg = m • (N • g + g') ∧ ∏ i, (s i).val ^ α i ∉ y.ideal := by
    by_contra! z
    exact h (X.deg_le_of_monomials top (V := y.ideal.restrictScalars k) z d)
  obtain ⟨a, b⟩ := key (α, N * m, m) (e.ge (p.trans (by simp only [v, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; module))) q
  exact ⟨fun l => a.resolve_left (Nat.mul_lt_mul_of_pos_right l pos).not_ge, b.resolve_left pos.ne'⟩

theorem exists_step (θ g : X.G) : ∃ A : ℕ, ∀ y : X.Point, (A • θ + g ∈ stable y ↔ θ ∈ stable y ∧ g ∈ inner y θ) ∧
    (A • θ + g ∈ stable y → inner y θ ≤ inner y (A • θ + g) ∧ -g ∈ inner y (A • θ + g)) := by
  obtain ⟨A, h⟩ := exists_slope θ g
  have a y (s) := (h y (A + 1) s).1 A.lt_succ_self
  refine ⟨A + 1, fun y => ⟨⟨fun s => ⟨a y s, _, s⟩, fun ⟨s, N, i⟩ => ?_⟩, fun s => ⟨fun γ ⟨N, i⟩ => ⟨N, ?_⟩, 1, by simpa using nsmul_mem (a y s) _⟩⟩⟩
  · convert add_mem s ((h y N i).2 s) using 1; module
  · convert add_mem i (nsmul_mem ((h y _ s).2 (a y s)) N) using 1; module

theorem exists_general [AddGroup.FG X.G] (θ : X.G) : ∃ θ' : X.G, ∀ y : X.Point, (θ' ∈ stable y → θ ∈ stable y ∧ ∀ g, g ∈ inner y θ') ∧
    (θ ∈ stable y → (∀ g, g ∈ inner y θ) → θ' ∈ stable y) := by
  have (F : Finset X.G) : ∃ θ' : X.G, ∀ y : X.Point, (θ' ∈ stable y → θ ∈ stable y ∧ inner y θ ≤ inner y θ' ∧ ∀ g ∈ F, g ∈ inner y θ') ∧
      (θ ∈ stable y → (∀ g, g ∈ inner y θ) → θ' ∈ stable y) := by
    induction F using Finset.induction with
    | empty => exact ⟨θ, by simp +contextual⟩
    | insert g F _ ih =>
      obtain ⟨θ', h⟩ := ih
      obtain ⟨A, e⟩ := exists_step θ' g
      refine ⟨A • θ' + g, fun y => ⟨fun s => ?_, fun s i => ?_⟩⟩
      · obtain ⟨p, q⟩ := (e y).1.1 s
        obtain ⟨a, b, c⟩ := (h y).1 p
        have l := ((e y).2 s).1
        exact ⟨a, b.trans l, (Finset.forall_mem_insert ..).2 ⟨l q, fun g m => l (c g m)⟩⟩
      · have p := (h y).2 s i
        exact (e y).1.2 ⟨p, ((h y).1 p).2.1 (i g)⟩
  obtain ⟨F, e⟩ := (AddGroup.fg_iff_addMonoid_fg.1 ‹AddGroup.FG X.G›).fg_top
  refine (this F).imp fun θ' h y => ⟨fun s => ⟨((h y).1 s).1, fun g => ?_⟩, (h y).2⟩
  exact AddSubmonoid.closure_le.2 ((h y).1 s).2.2 (e.ge trivial)

end Total
end ArthurParameters.Cut
