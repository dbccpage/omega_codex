import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.RoundBall.Koszul

namespace ArthurParameters.Spectator.Round

open Function Module Filter

noncomputable section

variable {k K : Type} [Field k] [CommRing K] [Algebra k K] {c : ℕ} {P : Plane k K c} {x z : K} {L M : P.Line}

theorem affine_of_step {f : ℤ → ℝ} {n : ℤ} (h : ∀ j ≥ n, f (j + 1 + 1) + f j = 2 * f (j + 1)) {j} (l : n ≤ j) : f j = f n + (j - n) * (f (n + 1) - f n) := by
  refine And.left (b := f (j + 1) - f j = f (n + 1) - f n) ?_
  induction j, l using Int.leInduction with
  | base => simp
  | succ j l ih => push_cast; constructor <;> linarith [h j l, ih.1, ih.2]

variable (k) in
def part (ε : K) : Submodule k K := (Ideal.span {ε}).restrictScalars k

theorem mul_mem_part {ε : K} (z : K) (h : x ∈ part k ε) : z * x ∈ part k ε := Ideal.mul_mem_left _ _ h

namespace Plane

open Line

variable (P) in
structure Part where
  ε : K
  idem : IsIdempotentElem ε
  pole : ℕ
  mem : ε ∈ P.S pole 0
  unit {x : K} : ε * x ≠ 0 → IsUnit (ε * x + (1 - ε))
  large (j : ℤ) : ∀ m ≥ (c : ℤ), ∀ x ∈ P.S j (m + 1), x ∈ Ideal.span {ε} → ∃ z ∈ P.S j m, z ∈ Ideal.span {ε} ∧ x - P.y • z ∈ P.S j m
  div {j : ℤ} {f} : f ∈ P.S j 0 → ε * f ≠ 0 → ∃ p : Polynomial k, p.Monic ∧ ∃ j, ∃ z ∈ P.S j 0, f * z = p.aeval P.w.1 * ε
  grows : Tendsto (fun j => finrank k ↥(P.S j 0 ⊓ part k ε)) atTop atTop
  product (j : ℤ) (m : ℕ) : finrank k ↥(P.S j m ⊓ part k ε) ∈ Set.Icc (finrank k ↥(P.S j 0 ⊓ part k ε) * (m + 1)) (finrank k ↥(P.S j 0 ⊓ part k ε) * ((m + 1) * (c + 1)))

namespace Part

variable (s : P.Part)

theorem mem_part : x ∈ part k s.ε ↔ s.ε * x = x :=
  Ideal.mem_span_singleton.trans ⟨fun ⟨_, e⟩ => by rw [e, ← mul_assoc, s.idem.eq], fun e => ⟨x, e.symm⟩⟩

theorem eq_zero (n : s.ε * z ≠ 0) (h : x ∈ part k s.ε) (e : z * x = 0) : x = 0 :=
  (s.unit n).mul_right_eq_zero.1 (by linear_combination s.ε * e - s.mem_part.1 h)

theorem pencil (w : Kˣ) : Pencil w fun _ _ => part k s.ε := ⟨id, fun h _ => mul_mem_part _ h, fun h => .of_forall fun _ => ⟨mul_mem_part _ h, h⟩⟩

def h (L : P.Line) : ℝ := finrank k ↥(L.Γ ⊓ part k s.ε)

theorem sec_eq (L : P.Line) : sec (fun α => L.E α ⊓ part k s.ε) = L.Γ ⊓ part k s.ε := (inf_inf_distrib_right ..).symm

theorem glues (v : (L - (s.pole : ℤ) • P.h₁).Van) : Glues fun α => L.E α ⊓ part k s.ε := fun x m => by
  obtain ⟨a, f, g⟩ := v x (by simpa [sub_eq_add_neg] using L.pencil.of (i := 0) (j := -s.pole) (α := .both) (by simpa using m.1))
  have H {α a} (h : a ∈ (L - (s.pole : ℤ) • P.h₁).E α) : s.ε * a ∈ L.E α ⊓ part k s.ε :=
    ⟨mul_E (Γ_le_E (S_le_Γ s.mem rfl)) h, Ideal.mem_span_singleton.2 ⟨_, rfl⟩⟩
  exact ⟨_, H f, by simpa only [mul_sub, s.mem_part.1 m.2] using H g⟩

theorem step₁ {j : ℤ} (v : (L + j • P.h₁ - (s.pole : ℤ) • P.h₁).Van) : s.h (L + (j + 1 + 1) • P.h₁) + s.h (L + j • P.h₁) = 2 * s.h (L + (j + 1) • P.h₁) := by
  have p := L.pencil.inf (s.pencil _)
  have := @Pencil.finrank_step _ _ _ _ _ _ _ p j (by rw [s.sec_eq]; infer_instance) fun _ => p.step (s.glues v)
  rw [s.sec_eq, s.sec_eq, s.sec_eq] at this
  unfold h
  exact_mod_cast this

theorem step₂ {m : ℤ} (g : (L + m • P.h₂ - (c : ℤ) • P.h₂).RelGen) (v : (L + m • P.h₂ - (s.pole : ℤ) • P.h₁).Van) :
    s.h (L + (m + 1 + 1) • P.h₂) + s.h (L + m • P.h₂) = 2 * s.h (L + (m + 1) • P.h₂) := by
  have p (α) := (L.pencil₂ α).inf (s.pencil _)
  have e (L : P.Line) : sec (fun β => L (.fin, β) ⊓ part k s.ε ⊓ (L (.inf, β) ⊓ part k s.ε)) = L.Γ ⊓ part k s.ε := by
    ext; simp only [sec, Γ, E, Submodule.mem_inf]; tauto
  have := @Pencil.finrank_step _ _ _ _ _ _ _ ((p .fin).inf (p .inf)) m (by rw [e]; infer_instance) fun x h => by
    rw [e] at h ⊢
    choose a f l using fun α => (p α).step (g.glues _ s.large α) (x := x) ⟨⟨mem_Γ.1 h.1 _, h.2⟩, mem_Γ.1 h.1 _, h.2⟩
    have both {L : P.Line} {α β x} (h : x ∈ L (α, β)) : x ∈ L (.both, β) := res h ⟨Side.le_both _, le_rfl⟩
    obtain ⟨t, u, w⟩ := s.glues v (a .fin - a .inf) ⟨⟨(L.pencil₂ _).of (sub_mem (both (f .fin).1.1) (both (f .inf).1.1)), by
      simpa [smul_sub] using (L.pencil₂ _).smul (j := m) (-1) (sub_mem (both (l .inf).2.1) (both (l .fin).2.1))⟩, sub_mem (f _).1.2 (f _).1.2⟩
    have H {α t} (h : t ∈ (L + m • P.h₂).E α ⊓ part k s.ε) (n : ℤ) (a : 0 ≤ n) (b : n ≤ 1) :=
      (p α).sec_smul (i := m) (j := m + 1) (x := t) n ⟨⟨h.1.1, h.2⟩, h.1.2, h.2⟩
    have a₁ := sub_mem (f .fin) (H u 0 le_rfl zero_le_one)
    have a₂ := add_mem (f .inf) (H w 0 le_rfl zero_le_one)
    have b₁ := add_mem (l .fin) (H u 1 zero_le_one le_rfl)
    have b₂ := sub_mem (l .inf) (H w 1 zero_le_one le_rfl)
    rw [zpow_zero, one_smul] at a₁ a₂
    rw [zpow_one] at b₁ b₂
    rw [show a .inf + _ = a .fin - t by abel] at a₂
    rw [show x - P.y • a .fin + _ = x - P.y • (a .fin - t) by simp only [smul_sub]; abel] at b₁
    rw [show x - P.y • a .inf - _ = x - P.y • (a .fin - t) by simp only [smul_sub]; abel] at b₂
    exact ⟨_, ⟨⟨⟨a₁.1.1, a₁.2.1⟩, a₂.1.1, a₂.2.1⟩, a₁.1.2⟩, ⟨⟨b₁.1.1, b₁.2.1⟩, b₂.1.1, b₂.2.1⟩, b₁.1.2⟩
  rw [e, e, e] at this
  unfold h
  exact_mod_cast this

def approx (n : ℤ) (L : P.Line) : ℝ := (n + 1) ^ 2 * s.h (L + n • P.h₁ + n • P.h₂) + n ^ 2 * s.h (L + (n + 1) • P.h₁ + (n + 1) • P.h₂)
  - n * (n + 1) * (s.h (L + (n + 1) • P.h₁ + n • P.h₂) + s.h (L + n • P.h₁ + (n + 1) • P.h₂))

def χ (L : P.Line) : ℝ := limUnder atTop (s.approx · L)

theorem approx_eq {n : ℤ} (g : (L + (n - c) • P.h₂).RelGen) (v : ∀ m ≥ n, (L + (n - s.pole) • P.h₁ + m • P.h₂).Van) {l} (le : n ≤ l) : s.approx l L = s.approx n L := by
  have a {j m} (l : n ≤ j) (l' : n ≤ m) := affine_of_step (f := fun j => s.h (L + m • P.h₂ + j • P.h₁)) (fun j _ => s.step₁ ((v m l').mono (j - n))) l
  have b {j m} (l : n ≤ j) (l' : n ≤ m) := affine_of_step (f := fun m => s.h (L + j • P.h₁ + m • P.h₂))
    (fun m l' => s.step₂ (g.mono j (m - n)) ((v m l').mono (j - n))) l'
  simp only [add_right_comm L (_ • P.h₂)] at a
  have le' : n ≤ l + 1 := by omega
  rw [approx, approx, b le le, b le' le', b le le', b le' le, a le le_rfl, a le' le_rfl, a le (Int.le_add_one le_rfl), a le' (Int.le_add_one le_rfl)]
  push_cast
  ring

theorem χ_eq_approx {n : ℤ} (g : (L + (n - c) • P.h₂).RelGen) (v : ∀ m ≥ n, (L + (n - s.pole) • P.h₁ + m • P.h₂).Van) : s.χ L = s.approx n L :=
  (tendsto_atTop_of_eventually_const fun _ => s.approx_eq g v).limUnder_eq

theorem h_le (n : s.ε * z ≠ 0) (m : z ∈ M.Γ) (L : P.Line) : s.h L ≤ s.h (L + M) := Nat.cast_le.2 <|
  LinearMap.finrank_le_finrank_of_injective (f := (LinearMap.mulLeft k z).restrict fun _ h => ⟨mul_Γ m h.1, mul_mem_part _ h.2⟩) <|
    (injective_iff_map_eq_zero _).2 fun x e => Subtype.ext (s.eq_zero n x.2.2 congr(($e).1))

structure Acyclic (L : P.Line) : Prop where
  gen : (L - (c : ℤ) • P.h₂).RelGen
  van : ∀ m ≥ (0 : ℤ), (L - (s.pole : ℤ) • P.h₁ + m • P.h₂).Van

variable {s} in
theorem Acyclic.eq (a : s.Acyclic L) (e : L = M := by lines) : s.χ M = s.h M := by
  simpa [approx, e] using s.χ_eq_approx (L := L) (n := 0) a.gen.cast fun m l => (a.van m l).cast

variable {s} in
theorem Acyclic.mono (a : s.Acyclic L) (j m : ℤ) (l : 0 ≤ j := by omega) (l' : 0 ≤ m := by omega) : s.Acyclic (L + j • P.h₁ + m • P.h₂) :=
  ⟨a.gen.mono j m, fun n _ => (a.van (m + n) (by omega)).mono j⟩

variable [Infinite k]

theorem eventually_χ (L : P.Line) : ∀ᶠ n in atTop, s.χ L = s.approx n L := by
  obtain ⟨n, v⟩ := L.exists_van
  obtain ⟨l, g⟩ := L.eventually_gen.exists
  exact eventually_atTop.2 ⟨max (n + s.pole) (l + c), fun j _ => s.χ_eq_approx (g.relGen.mono (-l) (j - l - c)) fun m _ => v _ (by omega) _ (by omega)⟩

theorem eventually_acyclic (g : (L - (c : ℤ) • P.h₂).RelGen) : ∀ᶠ j : ℤ in atTop, s.Acyclic (L + j • P.h₁) := by
  obtain ⟨n, v⟩ := (L - (s.pole : ℤ) • P.h₁).exists_van
  filter_upwards [eventually_ge_atTop n, (eventually_all_finset (.Icc 0 n)).2 fun m _ => (L - (s.pole : ℤ) • P.h₁ + m • P.h₂).eventually_van] with j l H
  exact ⟨g.mono j 0, fun m h => (le_total m n).elim (fun l => (H m (Finset.mem_Icc.2 ⟨h, l⟩)).cast) fun h => (v j l m h).cast⟩

theorem exists_acyclic (g : M.Gen) (L : P.Line) : ∀ᶠ j : ℤ in atTop, ∀ n : ℕ, s.Acyclic (L + j • P.h₁ + j • P.h₂ + (n : ℤ) • M) := by
  obtain ⟨l, v⟩ := (L - (s.pole : ℤ) • P.h₁).exists_van
  filter_upwards [eventually_ge_atTop l, (L - M - M - (c : ℤ) • P.h₂).eventually_gen] with j l H n
  refine ⟨Gen.relGen (H.add (g.smul (n + 2))), fun m _ => ?_⟩
  induction n with
  | zero => exact (v j l (j + m) (by omega)).cast
  | succ n ih => exact ih.add g ((H.add (g.smul n) rfl).relGen.mono (-s.pole) m)

end Part

end Plane

end

end ArthurParameters.Spectator.Round
