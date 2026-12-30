import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.RoundBall.ComponentIntersection

namespace ArthurParameters.Spectator.Round.Plane

open Function Module Filter Line

variable {k K : Type} [Field k] [CommRing K] [Algebra k K] {c a b a' b' κ κ' q : ℕ} {P : Plane k K c} {x z : K} {L M L' M' v : P.Line} {F F' : K →+* K} {j m : ℤ} {i : Chart}

variable (P) in
structure Splits (F : K →+* K) (a b κ κ' : ℕ) : Prop extends P.RaisesCoordinatesToPowers F a b where
  out : ∃ τ : K →+ K, τ 1 = 1 ∧ (∀ z x, τ (F z * x) = z * τ x) ∧ ∀ j m : ℤ, ∀ x ∈ P.S (a * j) (b * m), τ x ∈ P.S (j + κ) (m + κ')

def Sim (F : K →+* K) (L M : P.Line) : Prop := ∃ u : Kˣ, (∀ i, ∀ x ∈ L i, u * F x ∈ M i) ∧ ∀ i, ∀ x ∈ (-L) i, u⁻¹.1 * F x ∈ (-M) i

theorem exists_fraction (p : 0 < a ∧ 0 < b) (h : x ∈ ((a * j) • P.h₁ + (b * m) • P.h₂) i) :
    ∃ e f j' m' : ℤ, i.1.Ok e j' j ∧ i.2.Ok f m' m ∧ ∃ s ∈ P.S (a * j') (b * m'), P.w ^ (a * e) • P.y ^ (b * f) • s = x := by
  obtain ⟨α, β⟩ := i
  obtain ⟨n, h⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually (clear h))
  replace h := h (a * b * n) (Nat.le_mul_of_pos_left _ (Nat.mul_pos p.1 p.2))
  refine ⟨-if α = .fin then 0 else b * n, -if β = .fin then 0 else a * n, j + b * n + if α = .both then b * n else 0, m + a * n + if β = .both then a * n else 0,
    by cases α <;> simp, by cases β <;> simp, _, P.mono h (by split_ifs <;> push_cast <;> linarith) (by split_ifs <;> push_cast <;> linarith), ?_⟩
  rw [smul_comm (P.y ^ (_ : ℤ)), zpow_smul_smul, zpow_smul_smul]
  split_ifs <;> push_cast <;> ring_nf <;> simp

theorem RaisesCoordinatesToPowers.res (h : P.RaisesCoordinatesToPowers F a b) (hx : x ∈ (j • P.h₁ + m • P.h₂) i) : F x ∈ ((a * j) • P.h₁ + (b * m) • P.h₂) i := by
  obtain ⟨e, f, j', m', o, o', s, hs, rfl⟩ := exists_fraction (P := P) (x := x) (i := i) (j := j) (m := m) ⟨one_pos, one_pos⟩ (Line.cast hx)
  have H {α : Side} {e j' j} (a : ℕ) (o : α.Ok e j' j) : α.Ok (a * e) (a * j') (a * j) := by cases α <;> simp only [Side.Ok] at * <;> nlinarith
  simp only [Nat.cast_one, one_mul] at hs ⊢
  rw [h.smul, twist_on]
  exact P.mem_O (h.mem hs) (H a o) (H b o')

theorem RaisesCoordinatesToPowers.comp (h : P.RaisesCoordinatesToPowers F a b) (h' : P.RaisesCoordinatesToPowers F' a' b') : P.RaisesCoordinatesToPowers (F * F') (a * a') (b * b') :=
  ⟨by simp [h.pos, h'.pos], by simp [h.w, h'.w, pow_mul], by simp [h.y, h'.y, pow_mul], fun m => by simpa [mul_assoc] using h.mem (h'.mem m)⟩

theorem Splits.pow (h : P.Splits F a b κ κ') (l : 2 * κ ≤ a * κ) (l' : 2 * κ' ≤ b * κ') : ∀ e : ℕ, P.Splits (F ^ e) (a ^ e) (b ^ e) (2 * κ) (2 * κ')
  | 0 => ⟨.id, .id K, rfl, fun _ _ => rfl, fun j m x h => P.mono h (by simp) (by simp)⟩
  | e + 1 => by
    obtain ⟨d, σ, one, mul, mem⟩ := h.pow l l' e
    obtain ⟨τ, one', mul', mem'⟩ := h.out
    refine ⟨d.comp h.1, τ.comp σ, by simp [one, one'], fun z x => (congrArg τ (mul (F z) x)).trans (mul' ..), fun j m x H => ?_⟩
    zify at l l'
    exact P.mono (mem' (j + κ) (m + κ') _ (P.mono (mem (a * j) (b * m) x (by simpa [pow_succ, mul_assoc] using H)) (by push_cast; linarith) (by push_cast; linarith)))

namespace Sim

theorem cast (h : Sim F L M) (e : L = L' := by lines) (f : M = M' := by lines) : Sim F L' M' := e ▸ f ▸ h

theorem neg : Sim F L M → Sim F (-L) (-M) := fun ⟨u, a, b⟩ => ⟨u⁻¹, b, by simpa using a⟩

theorem add : Sim F L M → Sim F L' M' → Sim F (L + L') (M + M') := fun ⟨u, a, b⟩ ⟨v, c, d⟩ => by
  have H {L M L' M' : P.Line} {u v : K} (a : ∀ i, ∀ x ∈ L i, u * F x ∈ M i) (b : ∀ i, ∀ x ∈ L' i, v * F x ∈ M' i) (i x) (h : x ∈ (L + L') i) : u * v * F x ∈ (M + M') i :=
    Submodule.mul_induction_on h (fun x m z n => by rw [map_mul, mul_mul_mul_comm]; exact mul_mem (a i x m) (b i z n)) (by simp +contextual [mul_add, add_mem])
  exact ⟨u * v, H a c, by rw [neg_add, neg_add, mul_inv]; exact H b d⟩

theorem comp : Sim F M M' → Sim F' L M → Sim (F * F') L M' := fun ⟨u, a, b⟩ ⟨v, c, d⟩ =>
  ⟨u * v.map F, fun i x m => by simpa [mul_assoc] using a i _ (c i x m), fun i x m => by simpa [mul_assoc, mul_left_comm] using b i _ (d i x m)⟩

theorem twist (h : P.RaisesCoordinatesToPowers F a b) (j m : ℤ) : Sim F (j • P.h₁ + m • P.h₂) ((a * j) • P.h₁ + (b * m) • P.h₂) :=
  ⟨1, fun i x H => mul_mem one_mem (h.res H), fun i x H => mul_mem one_mem (h.res (j := -j) (m := -m) (Line.cast H))⟩

theorem smul (h : Sim F L M) (n : ℤ) : Sim F (n • L) (n • M) := by
  induction n with
  | zero => exact (h.add h.neg).cast
  | succ n ih => exact (ih.add h).cast
  | pred n ih => exact (ih.add h.neg).cast

theorem pow (h : Sim F L (j • L)) : ∀ e : ℕ, Sim (F ^ e) L (j ^ e • L)
  | 0 => ⟨1, by simp⟩
  | e + 1 => (((h.pow e).smul j).comp h).cast

theorem base {u : Kˣ} {A B : Submodule k K} (a : ∀ x ∈ A, u * F x ∈ B) (b : ∀ x ∈ L i, u⁻¹.1 * F x ∈ M i) (h : 1 ∈ A * L i) : 1 ∈ B * M i :=
  map_one F ▸ Submodule.mul_induction_on (C := (F · ∈ B * M i)) h
    (fun x m z n => by simpa [mul_mul_mul_comm _ (F x)] using Submodule.mul_mem_mul (a x m) (b z n)) (by simp +contextual [add_mem])

theorem gen : Sim F L M → L.Gen → M.Gen := fun ⟨_, a, b⟩ g i => base (fun x m => mem_Γ.2 fun i => a i x (mem_Γ.1 m i)) (b i) (g i)

theorem retract (s : P.Splits F a b κ κ') (h : Sim F L M) :
    ∃ τ : K →+ K, (∀ x, ∃ z, τ z = x ∧ ∀ i, x ∈ L i → z ∈ M i) ∧ ∀ i, ∀ z ∈ M i, τ z ∈ (L + (κ : ℤ) • P.h₁ + (κ' : ℤ) • P.h₂) i := by
  obtain ⟨u, f, g⟩ := h
  obtain ⟨τ, one, mul, mem⟩ := s.out
  have H {i x} (h : x ∈ ((a * 0 : ℤ) • P.h₁ + (b * 0 : ℤ) • P.h₂) i) : τ x ∈ ((κ : ℤ) • P.h₁ + (κ' : ℤ) • P.h₂) i := by
    obtain ⟨e, f, j, m, o, o', x, hx, rfl⟩ := exists_fraction s.pos h
    have H {α : Side} {e j} (κ : ℤ) (o : α.Ok e j 0) : α.Ok e (j + κ) κ := by cases α <;> simp only [Side.Ok] at o ⊢ <;> omega
    have := mul (P.w ^ e • P.y ^ f • 1) x
    simp only [s.smul, smul_mul_assoc, map_one, one_mul] at this
    rw [this, twist_on]
    exact P.mem_O (mem _ _ _ hx) (H _ o) (H _ o')
  refine ⟨τ.comp (.mulLeft u⁻¹.1), fun x => ⟨u * F x, by simpa [one] using mul x 1, (f · x)⟩, fun i z m => ?_⟩
  rw [← one_mul (τ.comp _ z)]
  refine Submodule.mul_induction_on (Line.cast one_mem : 1 ∈ (L + -L) i) (fun x a y b => ?_) fun _ _ a b => by rw [add_mul]; exact add_mem a b
  rw [mul_assoc, AddMonoidHom.comp_apply, ← mul, AddMonoidHom.coe_mulLeft, ← mul_assoc, mul_comm (F y)]
  exact mul_mem a (H (mul_mem (g i y b) m))

theorem van (s : P.Splits F a b κ 0) (h : Sim F L M) (v : M.Van) (e : L + (κ : ℤ) • P.h₁ = L' := by lines) : L'.Van := e ▸ fun x m => by
  obtain ⟨τ, up, down⟩ := h.retract s
  obtain ⟨z, rfl, H⟩ := up x
  replace m := L.pencil.of (j := 0) m
  obtain ⟨t, f, g⟩ := v z ⟨H _ (Line.cast m.1), H _ (Line.cast m.2)⟩
  exact ⟨τ t, ⟨Line.cast (down _ _ f.1), Line.cast (down _ _ f.2)⟩, map_sub τ z t ▸ ⟨Line.cast (down _ _ g.1), Line.cast (down _ _ g.2)⟩⟩

theorem rel (s : P.Splits F a b 0 κ) (h : Sim F L M) (v : M.Rel) : (L + (κ : ℤ) • P.h₂).Rel := fun α x m => by
  obtain ⟨τ, up, down⟩ := h.retract s
  obtain ⟨z, rfl, H⟩ := up x
  obtain ⟨t, f, g⟩ := v α z (H _ (Line.cast ((L.pencil₂ α).of (j := 0) m)))
  exact ⟨τ t, Line.cast (down _ _ f), map_sub τ z t ▸ Line.cast (down _ _ g)⟩

end Sim

variable (P) in
structure Frobenii (q b : ℕ) where
  (F₁ F₂ : K →+* K)
  two_le : 2 ≤ q
  split₁ : P.Splits F₁ (q ^ 2) 1 b 0
  split₂ : P.Splits F₂ 1 (q ^ 2) 0 b

namespace Frobenii

variable (Φ : P.Frobenii q b)

def eigen : AddSubgroup P.Line where
  carrier := {v | Sim Φ.F₁ v ((-q : ℤ) • v) ∧ Sim Φ.F₂ v ((-q : ℤ) • v)}
  zero_mem' := ⟨(Sim.twist Φ.split₁.1 0 0).cast, (Sim.twist Φ.split₂.1 0 0).cast⟩
  add_mem' a b := ⟨(a.1.add b.1).cast, (a.2.add b.2).cast⟩
  neg_mem' a := ⟨a.1.neg.cast, a.2.neg.cast⟩

structure Scale (e n : ℕ) : Prop where
  split₁ : P.Splits (Φ.F₁ ^ e) (n ^ 2) 1 (2 * b) 0
  split₂ : P.Splits (Φ.F₂ ^ e) 1 (n ^ 2) 0 (2 * b)
  eq : n = q ^ e
  sim {v : P.Line} : v ∈ Φ.eigen → Sim (Φ.F₁ ^ e) v ((n : ℤ) • v) ∧ Sim (Φ.F₂ ^ e) v ((n : ℤ) • v)

theorem exists_scale {p : ℕ → Prop} (h : ∀ᶠ n in atTop, p n) : ∃ e n, Φ.Scale e n ∧ p n := by
  obtain ⟨e, h⟩ := eventually_atTop.1 h
  have l : 2 * b ≤ q ^ 2 * b := Nat.mul_le_mul_right _ (by nlinarith [Φ.two_le])
  refine ⟨2 * e, _, ⟨?_, ?_, rfl, fun m => ?_⟩, h _ (le_trans (by omega) (Nat.lt_pow_self Φ.two_le).le)⟩
  · simpa only [one_pow, pow_right_comm q 2] using Φ.split₁.pow l le_rfl (2 * e)
  · simpa only [one_pow, pow_right_comm q 2] using Φ.split₂.pow le_rfl l (2 * e)
  · simpa only [(even_two_mul e).neg_pow, Nat.cast_pow] using And.intro (m.1.pow (2 * e)) (m.2.pow (2 * e))

variable {Φ}

theorem relGen (h : v ∈ Φ.eigen) : (v + (2 * b + 2 : ℤ) • P.h₂).RelGen := by
  obtain ⟨l, g⟩ := v.eventually_gen.exists
  obtain ⟨e, n, s, le⟩ := Φ.exists_scale (eventually_gt_atTop (l.toNat + c))
  exact (((s.sim h).2.add (.twist s.split₂.1 0 1)).rel s.split₂
    ((g.smul n).relGen.mono (-n * l) (n ^ 2 - n * l - c) (by zify at le; nlinarith [l.self_le_toNat, Int.natCast_nonneg l.toNat]) rfl).rel).relGen

include Φ in
theorem van_twist (m : ℤ) : ((2 * b + 1 : ℤ) • P.h₁ + m • P.h₂).Van := by
  obtain ⟨e, n, s, v⟩ := Φ.exists_scale ((tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop two_ne_zero)).eventually P.eventually_van)
  exact (Sim.twist s.split₁.1 1 m).van s.split₁ ((v m).cast (by simp))

variable [Infinite k]

theorem van (h : v ∈ Φ.eigen) (g : (v + j • P.h₁ + m • P.h₂).Gen) {j' m' : ℤ} (l : j + 2 * b + 1 ≤ j') (l' : 3 * m + 2 * b + 2 + c ≤ m') :
    (v + j' • P.h₁ + m' • P.h₂).Van :=
  ((Φ.van_twist (m' - m)).add g ((relGen (zsmul_mem h (-2))).mono (2 * b + 1 - 2 * j) (m' - 3 * m - 2 * b - 2 - c)) rfl).mono (j' - j - 2 * b - 1)

theorem Scale.transfer {e n} (s : Φ.Scale e n) (h : v ∈ Φ.eigen) (big : (2 * b + 1 : ℤ) ≤ n ^ 2) (g : (v + (j * n ^ 2) • P.h₁ + m • P.h₂).Gen) {m' : ℤ}
    (l : 3 * (n ^ 2 * m) + 2 * b + 2 + c ≤ m') : (v + (j + 1 + 2 * b) • P.h₁ + m' • P.h₂).Van :=
  ((s.sim h).1.add (.twist s.split₁.1 (j + 1) m')).van s.split₁ <| Van.cast <|
    van (j := j * n ^ 2) (j' := j * n ^ 2 + n ^ 2) (zsmul_mem h n) (((s.sim h).2.add (.twist s.split₂.1 (j * n ^ 2) m)).gen g.cast).cast (by omega) l

theorem dot_left (h : v ∈ Φ.eigen) (s : P.Part) (g : L.Gen) (z : s.dot L P.h₁ = 0) : s.dot L v = 0 := by
  have H {v} (h : v ∈ Φ.eigen) : 0 ≤ s.dot L v := not_lt.1 fun neg => by
    obtain ⟨l, f⟩ := v.eventually_gen.exists
    obtain ⟨e, n, t, H⟩ := Φ.exists_scale ((tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg neg).eventually_lt_atBot (-(l * s.dot L P.h₂)))
    have := s.dot_gen g (((t.sim h).1.add (.twist t.split₁.1 l l)).gen f.cast)
    simp [z] at this
    linarith
  exact le_antisymm (by simpa using H (neg_mem h)) (H h)

theorem dot_right (h : v ∈ Φ.eigen) (s : P.Part) : s.dot P.h₂ v = 0 := by
  have H {v} (h : v ∈ Φ.eigen) : 0 ≤ s.dot P.h₂ v := not_lt.1 fun neg => by
    obtain ⟨l, f⟩ := v.eventually_gen.exists
    obtain ⟨e, n, t, H⟩ := Φ.exists_scale ((tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg neg).eventually_lt_atBot (-(l * s.dot P.h₂ P.h₁)))
    have := s.dot_gen gen₂ (((t.sim h).2.add (.twist t.split₂.1 l l)).gen f.cast)
    simp at this
    linarith
  exact le_antisymm (by simpa using H (neg_mem h)) (H h)

end Frobenii

end ArthurParameters.Spectator.Round.Plane
