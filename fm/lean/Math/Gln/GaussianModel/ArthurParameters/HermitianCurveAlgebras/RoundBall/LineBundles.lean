import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.RoundBall.ProjectiveLineLattices

namespace ArthurParameters.Spectator.Round

open Function Module Filter

noncomputable section

variable {k K : Type} [Field k] [CommRing K] [Algebra k K]

variable (k K) in
structure Plane (c : ℕ) where
  S : ℤ → ℤ → Submodule k K
  (w y : Kˣ)
  mul {i j m n a b} : a ∈ S i m → b ∈ S j n → a * b ∈ S (i + j) (m + n)
  one {j m} : 0 ≤ j → 0 ≤ m → 1 ∈ S j m
  w_mem : w.1 ∈ S 1 0
  y_mem : y.1 ∈ S 0 1
  fg (j m) : (S j m).FG
  neg {j m} : m < 0 → S j m = ⊥
  sat_w {i j m x} : x ∈ S i m → w • x ∈ S (j + 1) m → x ∈ S j m
  sat_y {j m n x} : x ∈ S j n → y • x ∈ S j (m + 1) → x ∈ S j m
  large_w : ∀ᶠ j in atTop, ∀ m, ∀ x ∈ S (j + 1) m, ∃ z ∈ S j m, x - w • z ∈ S j m
  large_y (j) : ∀ m ≥ (c : ℤ), ∀ x ∈ S j (m + 1), ∃ z ∈ S j m, x - y • z ∈ S j m

abbrev Chart := Side × Side

@[simp] def Side.gen : Side → ℤ → ℤ | .inf, j => j | _, _ => 0

variable {c : ℕ} {P : Plane k K c} {i i' : Chart} {j j' m m' : ℤ} {x z : K} {α β : Side}

namespace Plane

variable (P)

theorem mul' {n l} (hx : x ∈ P.S j m) (hz : z ∈ P.S j' m') (a : j + j' ≤ n := by omega) (b : m + m' ≤ l := by omega) : x * z ∈ P.S n l := by
  simpa using P.mul (P.mul hx hz) (P.one (sub_nonneg.2 a) (sub_nonneg.2 b))

theorem mono (h : x ∈ P.S j m) (a : j ≤ j' := by omega) (b : m ≤ m' := by omega) : x ∈ P.S j' m' := mul_one x ▸ P.mul' h (P.one le_rfl le_rfl)

theorem pow (h : x ∈ P.S j m) : ∀ n : ℕ, x ^ n ∈ P.S (n * j) (n * m)
  | 0 => by simpa using P.one le_rfl le_rfl
  | n + 1 => by simpa [pow_succ, add_mul] using P.mul (pow h n) h

theorem smul (a b : ℤ) (h : x ∈ P.S j m) (l : 0 ≤ a ∧ 0 ≤ b ∧ j + a ≤ j' ∧ m + b ≤ m' := by omega) : P.w ^ a • P.y ^ b • x ∈ P.S j' m' := by
  lift a to ℕ using l.1
  lift b to ℕ using l.2.1
  simpa [Units.smul_def] using P.mul' (n := j') (l := m') (P.pow P.w_mem a) (P.mul (P.pow P.y_mem b) h)

def O (j m : ℤ) (i : Chart) : Submodule k K := .span k {x | ∃ a b j' m', ∃ s ∈ P.S j' m', i.1.Ok a j' j ∧ i.2.Ok b m' m ∧ P.w ^ a • P.y ^ b • s = x}

theorem mem_O {a b} (h : x ∈ P.S j' m') (o : i.1.Ok a j' j) (o' : i.2.Ok b m' m) : P.w ^ a • P.y ^ b • x ∈ P.O j m i :=
  Submodule.subset_span ⟨_, _, _, _, _, h, o, o', rfl⟩

theorem O_mul_le (l : i ≤ i') : P.O j m i * P.O j' m' i' ≤ P.O (j + j') (m + m') i' := by
  rw [O, O, Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨a, b, _, _, s, hs, o, p, rfl⟩, _, ⟨a', b', _, _, s', hs', o', p', rfl⟩, rfl⟩
  have {α β : Side} {a a' n n' j j'} (l : α ≤ β) (o : α.Ok a n j) (o' : β.Ok a' n' j') : β.Ok (a + a') (n + n') (j + j') := by
    obtain rfl | rfl := l <;> cases α <;> ok
  rw [SetLike.mem_coe]
  convert P.mem_O (P.mul hs hs') (this l.1 o o') (this l.2 p p') using 1
  simp only [zpow_add, Units.smul_def, Units.val_mul, smul_eq_mul]
  ring

theorem O_mul (l : i ≤ i') : P.O j m i * P.O j' m' i' = P.O (j + j') (m + m') i' := (P.O_mul_le l).antisymm fun x h => by
  have o (α : Side) (j) : α.Ok (α.gen j) 0 j ∧ α.Ok (-α.gen j) 0 (-j) := by cases α <;> simp
  have a := P.O_mul_le l (Submodule.mul_mem_mul (P.mem_O (P.one le_rfl le_rfl) (o i.1 j).2 (o i.2 m).2) h)
  rw [neg_add_cancel_left, neg_add_cancel_left] at a
  have e (u v : Kˣ) : u * v * (u⁻¹ * v⁻¹) = 1 := by rw [← mul_inv, mul_inv_cancel]
  simpa [smul_smul, -Side.gen, e] using Submodule.mul_mem_mul (P.mem_O (P.one le_rfl le_rfl) (o i.1 j).1 (o i.2 m).1) a

def R (i : Chart) : Submodule k K := P.O 0 0 i

theorem R_mul (l : i ≤ i') : P.R i * P.R i' = P.R i' := P.O_mul l

@[ext] structure Line where
  val : Chart → Submodule k K
  compat {i i' : Chart} : i ≤ i' → val i * P.R i' = val i'
  inv (i : Chart) : ∃ W, val i * W = P.R i

instance : CoeFun P.Line fun _ => Chart → Submodule k K := ⟨Line.val⟩

variable {P}

protected def Line.zero : P.Line := ⟨P.R, P.R_mul, fun _ => ⟨1, mul_one _⟩⟩

instance : Zero P.Line := ⟨.zero⟩

protected def Line.add (L M : P.Line) : P.Line :=
  ⟨fun i => L i * M i, fun l => by rw [← P.R_mul le_rfl, mul_mul_mul_comm, L.compat l, M.compat l], fun i =>
    let ⟨V, a⟩ := L.inv i; let ⟨W, b⟩ := M.inv i; ⟨V * W, by rw [mul_mul_mul_comm, a, b, P.R_mul le_rfl]⟩⟩

instance : Add P.Line := ⟨.add⟩

theorem Line.exists_neg (L : P.Line) : ∃ M, M + L = 0 := by
  choose W e using L.inv
  have (i : Chart) : W i * P.R i * L i = P.R i := by rw [mul_comm, ← mul_assoc, e, P.R_mul le_rfl]
  refine ⟨⟨fun i => W i * P.R i, fun {i i'} l => ?_, fun i => ⟨_, this i⟩⟩, Line.ext (funext this)⟩
  calc _ = W i * (L i * P.R i' * W i') := by rw [L.compat l, e, mul_assoc, P.R_mul l]
    _ = W i' * (L i * W i * P.R i') := by ring
    _ = _ := by rw [e, P.R_mul l]

instance : Neg P.Line := ⟨fun L => L.exists_neg.choose⟩

instance : AddCommGroup P.Line where
  __ := AddGroup.ofLeftAxioms (fun _ _ _ => Line.ext (funext fun _ => mul_assoc ..))
    (fun L => Line.ext (funext fun _ => (mul_comm ..).trans (L.compat le_rfl))) fun L : P.Line => L.exists_neg.choose_spec
  add_comm _ _ := Line.ext (funext fun _ => mul_comm ..)

namespace Line

variable {L M N : P.Line}

theorem add_on (L M : P.Line) : (L + M) i = L i * M i := rfl

theorem zero_on : (0 : P.Line) i = P.R i := rfl

scoped macro "lines" : tactic => `(tactic| first | with_reducible rfl | module)

theorem mul_mem (hx : x ∈ L i) (hz : z ∈ M i) (e : L + M = N := by lines) : x * z ∈ N i := e ▸ Submodule.mul_mem_mul hx hz

theorem cast (h : x ∈ L i) (e : L = M := by lines) : x ∈ M i := e ▸ h

theorem one_mem : 1 ∈ (0 : P.Line) i := by
  obtain ⟨α, β⟩ := i
  simpa [zero_on, R] using P.mem_O (a := 0) (b := 0) (j := 0) (m := 0) (i := (α, β)) (P.one le_rfl le_rfl) (by cases α <;> ok) (by cases β <;> ok)

theorem res (h : x ∈ L i) (l : i ≤ i') : x ∈ L i' := L.compat l ▸ mul_one x ▸ Submodule.mul_mem_mul h one_mem

def E (L : P.Line) (α : Side) : Submodule k K := sec fun β => L (α, β)

def Γ (L : P.Line) : Submodule k K := sec L.E

theorem mem_E : x ∈ L.E α ↔ ∀ β, x ∈ L (α, β) :=
  ⟨fun h β => by cases β; exacts [h.1, h.2, res h.1 ⟨le_rfl, Side.le_both _⟩], fun h => ⟨h _, h _⟩⟩

theorem mem_Γ : x ∈ L.Γ ↔ ∀ i, x ∈ L i :=
  ⟨fun h (α, β) => by cases α; exacts [mem_E.1 h.1 β, mem_E.1 h.2 β, res (mem_E.1 h.1 β) ⟨Side.le_both _, le_rfl⟩], fun h => ⟨⟨h _, h _⟩, h _, h _⟩⟩

theorem Γ_le_E : L.Γ ≤ L.E α := fun _ h => mem_E.2 fun _ => mem_Γ.1 h _

theorem mul_E (hx : x ∈ L.E α) (hz : z ∈ M.E α) (e : L + M = N := by lines) : x * z ∈ N.E α := ⟨mul_mem hx.1 hz.1 e, mul_mem hx.2 hz.2 e⟩

theorem mul_Γ (hx : x ∈ L.Γ) (hz : z ∈ M.Γ) (e : L + M = N := by lines) : x * z ∈ N.Γ := ⟨mul_E hx.1 hz.1 e, mul_E hx.2 hz.2 e⟩

theorem cast_Γ (h : x ∈ L.Γ) (e : L = M := by lines) : x ∈ M.Γ := e ▸ h

theorem one_Γ : 1 ∈ (0 : P.Line).Γ := mem_Γ.2 fun _ => one_mem

theorem pow_Γ (h : x ∈ L.Γ) : ∀ n : ℕ, x ^ n ∈ ((n : ℤ) • L).Γ
  | 0 => by simpa using one_Γ
  | n + 1 => pow_succ x n ▸ mul_Γ (pow_Γ h n) h

end Line

open Line

variable (P)

def twist : ℤ × ℤ →+ P.Line := .mk' (fun g => ⟨P.O g.1 g.2, fun l => (P.O_mul l).trans (by simp), fun i => ⟨P.O (-g.1) (-g.2) i, by simp [P.O_mul le_rfl, R]⟩⟩)
  fun _ _ => Line.ext (funext fun _ => (P.O_mul le_rfl).symm)

def h₁ : P.Line := P.twist (1, 0)

@[inherit_doc h₁] def h₂ : P.Line := P.twist (0, 1)

theorem twist_on (j m : ℤ) : (j • P.h₁ + m • P.h₂) i = P.O j m i := by
  rw [h₁, h₂, ← map_zsmul, ← map_zsmul, ← map_add, show j • (1, 0) + m • (0, 1) = (j, m) by simp]; rfl

attribute [irreducible] h₁ h₂

variable {P}

theorem w_on {n} (o : α.Ok n j j') : (P.w ^ n).1 ∈ ((j' - j) • P.h₁) (α, β) := by
  simpa [Units.smul_def] using (P.twist_on (j' - j) 0).ge (P.mem_O (a := n) (b := 0) (i := (α, β)) (P.one le_rfl le_rfl) (by cases α <;> ok) (by cases β <;> ok))

theorem y_on {n} (o : β.Ok n m m') : (P.y ^ n).1 ∈ ((m' - m) • P.h₂) (α, β) := by
  simpa [Units.smul_def] using (P.twist_on 0 (m' - m)).ge (P.mem_O (a := 0) (b := n) (i := (α, β)) (P.one le_rfl le_rfl) (by cases α <;> ok) (by cases β <;> ok))

theorem S_le_Γ {L : P.Line} (h : x ∈ P.S j m) (e : j • P.h₁ + m • P.h₂ = L := by lines) : x ∈ L.Γ := e ▸ mem_Γ.2 fun (α, β) => by
  simpa using (P.twist_on j m).ge (P.mem_O (a := 0) (b := 0) (i := (α, β)) h (by cases α <;> ok) (by cases β <;> ok))

theorem eventually_span {s : Set K} (h : x ∈ Submodule.span k s) (W : ℤ → Submodule k K) (H : ∀ x ∈ s, ∀ᶠ n in atTop, x ∈ W n) : ∀ᶠ n in atTop, x ∈ W n :=
  Submodule.span_induction H (.of_forall fun _ => zero_mem _) (fun _ _ _ _ a b => (a.and b).mono fun _ h => add_mem h.1 h.2)
    (fun c _ _ a => a.mono fun _ => Submodule.smul_mem _ c) h

theorem Line.eventually {L : P.Line} (l : i ≤ i') (h : x ∈ L i') (W : ℤ → Submodule k K)
    (H : ∀ a b j m, i'.1.Ok a j 0 → i'.2.Ok b m 0 → ∀ z ∈ (L + j • P.h₁ + m • P.h₂) i, ∀ᶠ n in atTop, P.w ^ a • P.y ^ b • z ∈ W n) : ∀ᶠ n in atTop, x ∈ W n := by
  rw [← L.compat l, ← (L i).span_eq, R, O, Submodule.span_mul_span] at h
  refine eventually_span h W ?_
  rintro _ ⟨z, hz, _, ⟨a, b, j, m, s, hs, o, o', rfl⟩, rfl⟩
  simpa only [mul_smul_comm] using H a b j m o o' _ (mul_mem hz (mem_Γ.1 (S_le_Γ hs rfl) i))

theorem Line.pencil₁ (L : P.Line) (β : Side) : Pencil P.w fun j α => (L + j • P.h₁) (α, β) where
  le h := res h ⟨Side.le_both _, le_rfl⟩
  smul' h o := mul_mem (w_on o) h
  ev h := by
    refine (Line.eventually (i := (.fin, β)) (i' := (.both, β)) ⟨Side.le_both _, le_rfl⟩ h (fun n => ((L + (0 : ℤ) • P.h₁) (.fin, β)).comap (.mulLeft k (P.w ^ n).1)) ?_).and
      (Line.eventually (i := (.inf, β)) (i' := (.both, β)) ⟨Side.le_both _, le_rfl⟩ h _ ?_) <;> intro a b j m _ o z hz
    · filter_upwards [eventually_ge_atTop (-a)] with n l
      exact (zpow_smul_smul P.w n a _).symm.subst (motive := (· ∈ (L + (0 : ℤ) • P.h₁) _)) (mul_mem (w_on (j := j) (j' := 0) (by ok)) (mul_mem (y_on o) hz rfl))
    · filter_upwards [eventually_ge_atTop (a + j)] with n l
      exact mul_mem (w_on (j := j) (j' := n) (by ok)) (mul_mem (y_on o) hz rfl)

theorem Line.pencil₂ (L : P.Line) (α : Side) : Pencil P.y fun m β => (L + m • P.h₂) (α, β) where
  le h := res h ⟨le_rfl, Side.le_both _⟩
  smul' h o := mul_mem (y_on o) h
  ev h := by
    refine (Line.eventually (i := (α, .fin)) (i' := (α, .both)) ⟨le_rfl, Side.le_both _⟩ h (fun n => ((L + (0 : ℤ) • P.h₂) (α, .fin)).comap (.mulLeft k (P.y ^ n).1)) ?_).and
      (Line.eventually (i := (α, .inf)) (i' := (α, .both)) ⟨le_rfl, Side.le_both _⟩ h _ ?_) <;> intro a b j m o _ z hz <;> rw [smul_comm]
    · filter_upwards [eventually_ge_atTop (-b)] with n l
      exact (zpow_smul_smul P.y n b _).symm.subst (motive := (· ∈ (L + (0 : ℤ) • P.h₂) _)) (mul_mem (y_on (m := m) (m' := 0) (by ok)) (mul_mem (w_on o) hz rfl))
    · filter_upwards [eventually_ge_atTop (b + m)] with n l
      exact mul_mem (y_on (m := m) (m' := n) (by ok)) (mul_mem (w_on o) hz rfl)

theorem Line.pencil (L : P.Line) : Pencil P.w fun j => (L + j • P.h₁).E := (L.pencil₁ .fin).inf (L.pencil₁ .inf)

theorem clear (h : x ∈ (j • P.h₁ + m • P.h₂) (α, β)) : ∀ᶠ n : ℤ in atTop, P.w ^ (if α = .fin then 0 else n) • P.y ^ (if β = .fin then 0 else n) • x ∈
    P.S (j + n + if α = .both then n else 0) (m + n + if β = .both then n else 0) := by
  rw [twist_on] at h
  refine eventually_span h (fun n => ((P.S _ _).comap (.mulLeft k (P.w ^ _).1)).comap (.mulLeft k (P.y ^ _).1)) ?_
  rintro _ ⟨a, b, j', m', s, hs, o, o', rfl⟩
  filter_upwards [eventually_ge_atTop (-a), eventually_ge_atTop (-b), eventually_ge_atTop (j' + a - j), eventually_ge_atTop (m' + b - m)] with n _ _ _ _
  change P.w ^ (_ : ℤ) • P.y ^ (_ : ℤ) • _ ∈ P.S _ _
  rw [smul_comm (P.y ^ _), zpow_smul_smul, zpow_smul_smul]
  refine P.smul _ _ hs ?_
  cases α <;> cases β <;> simp at o o' ⊢ <;> omega

end Plane

end

end ArthurParameters.Spectator.Round
