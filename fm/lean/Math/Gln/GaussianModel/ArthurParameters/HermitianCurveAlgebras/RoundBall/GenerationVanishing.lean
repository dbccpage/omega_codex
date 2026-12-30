import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.RoundBall.LineBundles

namespace ArthurParameters.Spectator.Round.Plane

open Function Module Filter Line

variable {k K : Type} [Field k] [CommRing K] [Algebra k K] {c : ℕ} {P : Plane k K c} {i : Chart} {j m : ℤ} {x z : K} {α β : Side} {L M N : P.Line}

theorem _root_.ArthurParameters.Spectator.Round.sat_pow {F : ℤ → Submodule k K} {w : Kˣ} (up : ∀ {i x}, x ∈ F i → w • x ∈ F (i + 1))
    (sat : ∀ {i j x}, x ∈ F i → w • x ∈ F (j + 1) → x ∈ F j) {n : ℤ} (l : 0 ≤ n) (h : x ∈ F m) (e : w ^ n • x ∈ F (j + n)) : x ∈ F j := by
  induction n, l using Int.leInduction generalizing j m x with
  | base => simpa using e
  | succ n _ ih => exact sat h (ih (up h) (by rwa [zpow_add_one, mul_smul, ← add_assoc, add_right_comm] at e))

theorem _root_.ArthurParameters.Spectator.Round.large_pow {F : ℤ → Submodule k K} {w : Kˣ} (up : ∀ {i x}, x ∈ F i → w • x ∈ F (i + 1)) (mono : Monotone F)
    (large : ∀ i ≥ j, ∀ x ∈ F (i + 1), ∃ z ∈ F i, x - w • z ∈ F i) : ∀ a b : ℕ, ∀ x ∈ F (j + a + b), ∃ z ∈ F (j + b), x - w ^ (a : ℤ) • z ∈ F (j + a)
  | 0, _, x, h => ⟨x, by simpa using h, by simp⟩
  | _, 0, x, h => ⟨0, zero_mem _, by simpa using h⟩
  | a + 1, b + 1, x, h => by
    obtain ⟨z, hz, e⟩ := large (j + a + b + 1) (by omega) x (mono (by omega) h)
    obtain ⟨u, hu, f⟩ := large_pow up mono large a (b + 1) z (mono (by omega) hz)
    obtain ⟨v, hv, g⟩ := large_pow up mono large (a + 1) b _ (mono (by omega) e)
    refine ⟨_, add_mem hu (mono (by omega) hv), ?_⟩
    convert add_mem (mono (by omega) (up f)) g using 1
    rw [Nat.cast_succ, add_comm _ 1, zpow_one_add]
    simp only [smul_add, smul_sub, mul_smul]
    abel

theorem w_up (h : x ∈ P.S j m) : P.w • x ∈ P.S (j + 1) m := P.mul' P.w_mem h
theorem y_up (h : x ∈ P.S j m) : P.y • x ∈ P.S j (m + 1) := P.mul' P.y_mem h

theorem clear_E (h : x ∈ (j • P.h₁ + m • P.h₂).E α) :
    ∀ᶠ n : ℤ in atTop, P.w ^ (if α = .fin then 0 else n) • x ∈ P.S (j + n + if α = .both then n else 0) m := by
  filter_upwards [clear h.1, clear h.2, eventually_ge_atTop 0] with n a b l
  simp only [reduceCtorEq, ↓reduceIte, add_zero, zpow_zero, one_smul] at a b
  exact sat_pow y_up P.sat_y l a (by rwa [smul_comm])

theorem Γ_le_S (h : x ∈ L.Γ) (e : L = j • P.h₁ + m • P.h₂ := by lines) : x ∈ P.S j m := by
  subst e
  obtain ⟨n, a, b, l⟩ := ((clear_E h.1).and ((clear_E h.2).and (eventually_ge_atTop 0))).exists
  exact sat_pow (F := (P.S · m)) w_up P.sat_w l (by simpa using a) (by simpa using b)

namespace Line

def Gen (L : P.Line) : Prop := ∀ i, 1 ∈ L.Γ * (-L) i

def RelGen (L : P.Line) : Prop := ∀ i, 1 ∈ L.E i.1 * (-L) i

def Rel (L : P.Line) : Prop := ∀ α, Glues fun β => L (α, β)

def Van (L : P.Line) : Prop := Glues L.E

theorem Gen.cast (h : L.Gen) (e : L = M := by lines) : M.Gen := e ▸ h
theorem RelGen.cast (h : L.RelGen) (e : L = M := by lines) : M.RelGen := e ▸ h
theorem Rel.cast (h : L.Rel) (e : L = M := by lines) : M.Rel := e ▸ h
theorem Van.cast (h : L.Van) (e : L = M := by lines) : M.Van := e ▸ h

theorem base_mul {A B C : Submodule k K} (hx : x ∈ A * (-L) i) (hz : z ∈ B * (-M) i) (le : ∀ a ∈ A, ∀ b ∈ B, a * b ∈ C) (e : L + M = N) : x * z ∈ C * (-N) i := by
  rw [← e, neg_add, add_on]
  exact ((mul_mul_mul_comm ..).trans_le (mul_le_mul' (Submodule.mul_le.2 le) le_rfl)) (Submodule.mul_mem_mul hx hz)

theorem Gen.add (a : L.Gen) (b : M.Gen) (e : L + M = N := by lines) : N.Gen := fun i => mul_one (1 : K) ▸ base_mul (a i) (b i) (fun _ a _ b => mul_Γ a b e) e

theorem RelGen.add (a : L.RelGen) (b : M.RelGen) (e : L + M = N := by lines) : N.RelGen := fun i =>
  mul_one (1 : K) ▸ base_mul (a i) (b i) (fun _ a _ b => mul_E a b e) e

theorem Gen.relGen (h : L.Gen) : L.RelGen := fun i => mul_le_mul' Γ_le_E le_rfl (h i)

theorem gen_zero : (0 : P.Line).Gen := fun _ => mul_one (1 : K) ▸ Submodule.mul_mem_mul one_Γ (cast one_mem)

theorem Gen.smul (h : L.Gen) (j : ℤ) (l : 0 ≤ j := by omega) : (j • L).Gen := by
  induction j, l using Int.leInduction with
  | base => exact gen_zero.cast
  | succ j _ ih => exact ih.add h

theorem RelGen.smul (h : L.RelGen) (j : ℤ) (l : 0 ≤ j := by omega) : (j • L).RelGen := by
  induction j, l using Int.leInduction with
  | base => exact gen_zero.relGen.cast
  | succ j _ ih => exact ih.add h

theorem one_mem_mul {A B : Submodule k K} (u : Kˣ) (n : ℤ) (a : (u ^ n).1 ∈ A) (b : (u ^ (-n)).1 ∈ B) : 1 ∈ A * B := by
  simpa using Submodule.mul_mem_mul a b

theorem gen₁ : P.h₁.Gen := fun (α, _) => one_mem_mul P.w (α.gen 1)
  (mem_Γ.2 fun (α', _) => cast (w_on (j := 0) (j' := 1) (by cases α <;> cases α' <;> simp))) (cast (w_on (j := 1) (j' := 0) (by cases α <;> simp)))

theorem gen₂ : P.h₂.Gen := fun (_, α) => one_mem_mul P.y (α.gen 1)
  (mem_Γ.2 fun (_, α') => cast (y_on (m := 0) (m' := 1) (by cases α <;> cases α' <;> simp))) (cast (y_on (m := 1) (m' := 0) (by cases α <;> simp)))

theorem relGen₁ (j : ℤ) : (j • P.h₁).RelGen := fun (α, _) => one_mem_mul P.w (α.gen j)
  (mem_E.2 fun _ => cast (w_on (j := 0) (j' := j) (by cases α <;> simp))) (cast (w_on (j := j) (j' := 0) (by cases α <;> simp)))

theorem gen_twist (j m : ℤ) (a : 0 ≤ j := by omega) (b : 0 ≤ m := by omega) : (j • P.h₁ + m • P.h₂).Gen := (gen₁.smul j).add (gen₂.smul m)

theorem eventually_gen (L : P.Line) : ∀ᶠ n : ℤ in atTop, (L + n • P.h₁ + n • P.h₂).Gen := eventually_all.2 fun (α, β) => by
  refine Submodule.mul_induction_on (cast one_mem : 1 ∈ (L + -L) (α, β)) (fun x hx z hz => ?_) fun _ _ a b => (a.and b).mono fun _ h => add_mem h.1 h.2
  obtain ⟨b, m, o, x, hy, rfl⟩ := (L.pencil₂ α).exists_sec (j := 0) (cast hx)
  obtain ⟨a, j, o', x, hw, rfl⟩ := (L + (0 + m : ℤ) • P.h₂).pencil.exists_sec (j := 0) (α := α) (x := x) ⟨cast hy.1, cast hy.2⟩
  filter_upwards [eventually_ge_atTop (j + m : ℤ)] with n l
  convert base_mul (Submodule.mul_mem_mul hw (mul_mem (y_on o) (mul_mem (w_on o') hz rfl) : _ ∈ (-(L + (0 + m : ℤ) • P.h₂ + (0 + j : ℤ) • P.h₁)) _))
    (gen_twist (n - j) (n - m) (P := P) (by omega) (by omega) _) (N := L + n • P.h₁ + n • P.h₂) (C := (L + n • P.h₁ + n • P.h₂).Γ)
    (fun _ a _ b => mul_Γ a b) (by lines) using 1
  simp only [Units.smul_def, smul_eq_mul]
  ring

theorem one_mem_of_le {A : Submodule k K} (h : L i ≤ A * (0 : P.Line) i) : 1 ∈ A * (-L) i := by
  rw [← zero_add (-L), add_on, ← mul_assoc]
  exact mul_le_mul' h le_rfl (cast one_mem : 1 ∈ (L + -L) i)

theorem mul_mem_base {A : Submodule k K} (hx : x ∈ (0 : P.Line) i) (h : z ∈ A * L i) : x * z ∈ A * L i := by
  rw [← zero_add L, add_on, mul_left_comm]
  exact Submodule.mul_mem_mul hx h

theorem Rel.relGen (h : L.Rel) (e : L + P.h₂ = M := by lines) : M.RelGen := .cast (L := L + (0 + 1 : ℤ) • P.h₂) (e := by simpa) fun (α, _) =>
  one_mem_of_le <| (L.pencil₂ α).generated (j := 0) (h.cast (by lines) α) (fun x m => mul_one x ▸ Submodule.mul_mem_mul m one_mem)
    fun _ _ o => mul_mem_base (Line.cast (y_on o))

theorem Van.gen (h : L.Van) (g : M.RelGen) (e : L + P.h₁ = M := by lines) : M.Gen := fun (α, β) => by
  obtain rfl : L + (0 + 1 : ℤ) • P.h₁ = M := by simpa
  have := L.pencil.generated (α := α) (j := 0) (h.cast (by lines)) (N := Γ _ * (0 : P.Line) (α, β)) (fun x m => mul_one x ▸ Submodule.mul_mem_mul m one_mem)
    fun _ _ o => mul_mem_base (Line.cast (w_on o))
  rw [← zero_add (-_), add_on, ← mul_assoc]
  exact mul_le_mul' this le_rfl (g (α, β))

theorem Van.mono (h : L.Van) (j : ℤ) (l : 0 ≤ j := by omega) (e : L + j • P.h₁ = M := by lines) : M.Van := e ▸ L.pencil.glues_mono (i := 0) (h.cast (by lines))

theorem RelGen.glues (h : (L - (c : ℤ) • P.h₂).RelGen) (I : Ideal K)
    (large : ∀ j, ∀ m ≥ (c : ℤ), ∀ x ∈ P.S j (m + 1), x ∈ I → ∃ z ∈ P.S j m, z ∈ I ∧ x - P.y • z ∈ P.S j m) (α) :
    Glues fun β => L (α, β) ⊓ I.restrictScalars k := by
  have base {x} (h : x ∈ ((0 : ℤ) • P.h₁ + (c : ℤ) • P.h₂) (α, .both)) (hI : x ∈ I) :
      ∃ a ∈ I, a ∈ ((c : ℤ) • P.h₂) (α, .fin) ∧ x - a ∈ ((c : ℤ) • P.h₂) (α, .inf) := by
    obtain ⟨n, h⟩ := (tendsto_natCast_atTop_atTop.eventually (clear h)).exists
    obtain ⟨a, j, o, h⟩ : ∃ a j, α.Ok (-a) j 0 ∧ P.w ^ a • P.y ^ (n : ℤ) • x ∈ P.S j (c + n + n) := ⟨_, _, by cases α <;> simp, h⟩
    obtain ⟨z, hz, e⟩ := large_pow (F := fun m => P.S j m ⊓ I.restrictScalars k) (w := P.y) (fun h => ⟨y_up h.1, I.mul_mem_left _ h.2⟩)
      (fun _ _ l _ h => ⟨P.mono h.1, h.2⟩) (fun m l x h => let ⟨z, a, b, e⟩ := large j m l x h.1 h.2; ⟨z, ⟨a, b⟩, e, I.sub_mem h.2 (I.mul_mem_left _ b)⟩)
      n n _ ⟨h, I.mul_mem_left _ (I.mul_mem_left _ hI)⟩
    refine ⟨P.w ^ (-a) • P.y ^ (0 : ℤ) • z, I.mul_mem_left _ (I.mul_mem_left _ hz.2), Line.cast ((P.twist_on 0 c).ge (P.mem_O hz.1 o (by ok))), ?_⟩
    simpa [smul_sub, smul_comm _ (P.w ^ a)] using (P.twist_on 0 c).ge (P.mem_O (i := (α, .inf)) (b := -n) e.1 o (by ok))
  intro x hx
  rw [← one_mul x]
  refine Submodule.mul_induction_on (h (α, .both)) (fun s hs z hz => ?_) fun _ _ ⟨a, ha, e⟩ ⟨b, hb, f⟩ => ⟨_, add_mem ha hb, by
    rw [add_mul, add_sub_add_comm]; exact add_mem e f⟩
  obtain ⟨a, m, f, g⟩ := base (mul_mem hz hx.1) (I.mul_mem_left _ hx.2)
  exact ⟨s * a, ⟨mul_mem hs.1 f, I.mul_mem_left _ m⟩, by rw [mul_assoc, ← mul_sub]; exact mul_mem hs.2 g, I.sub_mem (I.mul_mem_left _ hx.2) (I.mul_mem_left _ m)⟩

theorem RelGen.rel (h : L.RelGen) (e : L + (c : ℤ) • P.h₂ = M := by lines) : M.Rel := fun α => by
  simpa using (h.cast (eq_sub_of_add_eq e)).glues ⊤ (by simpa using P.large_y) α

theorem RelGen.mono (h : L.RelGen) (j m : ℤ) (l : 0 ≤ m := by omega) (e : L + (j • P.h₁ + m • P.h₂) = M := by lines) : M.RelGen :=
  h.add ((relGen₁ j).add (gen₂.smul m).relGen rfl) e

instance (j m : ℤ) : Module.Finite k (P.S j m) := Module.Finite.iff_fg.2 (P.fg j m)

instance (L : P.Line) : Module.Finite k L.Γ := by
  classical
  obtain ⟨n, h⟩ := (-L).eventually_gen.exists
  obtain ⟨T, H⟩ : ∃ T : Finset (-L + n • P.h₁ + n • P.h₂).Γ, ∀ x : K, (∀ s ∈ T, s * x = 0) → 1 * x = 0 :=
    Submodule.mul_induction_on (h (.fin, .fin)) (fun s hs z _ => ⟨{⟨s, hs⟩}, by simp +contextual [mul_right_comm s z]⟩)
      fun _ _ ⟨S, a⟩ ⟨T, b⟩ => ⟨S ∪ T, fun x h => by rw [add_mul, a x fun s m => h s (by simp [m]), b x fun s m => h s (by simp [m]), add_zero]⟩
  refine .of_injective (LinearMap.pi fun s : T => (LinearMap.mulLeft k s.1.1).restrict (p := L.Γ) (q := P.S n n) fun _ m => Γ_le_S (mul_Γ s.1.2 m rfl)) ?_
  exact (injective_iff_map_eq_zero _).2 fun x e => Subtype.ext ((one_mul _).symm.trans (H x fun s m => congr(($e ⟨s, m⟩).1)))

theorem Van.eventually (h : M.Van) (le : ∀ α, L.E α ≤ M.E α) : ∀ᶠ j : ℤ in atTop, (L + j • P.h₁).Van := by
  let B := Algebra.adjoin k {P.w.1}
  have : IsNoetherianRing B := isNoetherianRing_of_fg (Subalgebra.fg_def.2 ⟨_, Set.finite_singleton _, rfl⟩)
  have stable {A : Submodule k K} (h : ∀ x ∈ A, P.w ^ (1 : ℤ) • x ∈ A) {s : Set K} (le : s ⊆ A) {x} (m : x ∈ Submodule.span B s) : x ∈ A := by
    refine Submodule.span_induction (fun _ h => le h) (zero_mem _) (fun _ _ _ _ => add_mem) (fun b x _ => ?_) m
    refine Algebra.adjoin_induction (p := fun b _ => ∀ x ∈ A, b * x ∈ A) (by simpa [Units.smul_def] using h) (fun c x m => Algebra.smul_def c x ▸ A.smul_mem c m) ?_ ?_ b.2 x <;>
      simp +contextual [add_mul, add_mem, mul_assoc]
  obtain ⟨T, hT⟩ := Module.Finite.iff_fg.1 (inferInstance : Module.Finite k (M + (0 + 1 : ℤ) • P.h₁).Γ)
  have := M.pencil.generated (α := .fin) (j := 0) (h.cast (by lines)) (N := (Submodule.span B (T : Set K)).restrictScalars k)
    (hT.ge.trans (Submodule.span_le_restrictScalars ..)) fun n x o m => by
      lift n to ℕ using o
      simpa [Units.smul_def, Subalgebra.smul_def] using Submodule.smul_mem (.span B (T : Set K)) ⟨P.w.1 ^ n, pow_mem (Algebra.self_mem_adjoin_singleton k P.w.1) n⟩ m
  obtain ⟨U, sub, hU⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := B) (L.E .fin : Set K)).1 <|
    (Submodule.fg_span T.finite_toSet).of_le (Submodule.span_le.2 fun x m => this (M.pencil.of (i := 0) (by simpa using le _ m)))
  have fin {x} (m : x ∈ U) : x ∈ (L + (0 : ℤ) • P.h₁).E .fin := by simpa using sub m
  filter_upwards [(eventually_all_finset U).2 fun x m => L.pencil.ev (L.pencil.le (fin m))] with j H x m
  obtain ⟨n, m, -⟩ := (L.pencil.ev (L.pencil.of m)).exists
  have := stable (A := ⨅ n : ℤ, ((L + j • P.h₁).E .fin ⊔ (L + j • P.h₁).E .inf).comap (.mulLeft k (P.w ^ n).1))
    (fun x m => (Submodule.mem_iInf _).2 fun n => by simpa [zpow_add, mul_assoc, Units.smul_def] using (Submodule.mem_iInf _).1 m (n + 1))
    (fun x m => (Submodule.mem_iInf _).2 fun n => (le_total 0 n).elim (fun _ => Submodule.mem_sup_left (L.pencil.smul n (fin m)))
      fun _ => Submodule.mem_sup_right (L.pencil.smul n (H x m).2)) (hU.le (Submodule.subset_span (by simpa using m)))
  obtain ⟨a, f, b, g, e⟩ := Submodule.mem_sup.1 ((Submodule.mem_iInf _).1 this (-n))
  exact ⟨a, f, by rwa [show x = a + b by simp [e, Units.smul_def], add_sub_cancel_left]⟩

end Line

end ArthurParameters.Spectator.Round.Plane
