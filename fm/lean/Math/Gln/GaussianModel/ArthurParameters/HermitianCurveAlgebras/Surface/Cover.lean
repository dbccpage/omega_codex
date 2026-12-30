import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.Surface.FormalFunctionsOnLines

namespace ArthurParameters.Spectator.Surface

open PowerSeries Lines
open scoped Polynomial

noncomputable section

variable {k : Type} [Field k] {L : Lines k} {M Q i j m : ℕ}

namespace Lines

theorem eq_zero_of_null {x : L.LineSeriesProduct} (h : ∀ M > j, x ∈ L.null M) : x = 0 :=
  Prod.ext (PowerSeries.ext fun m => X_pow_dvd_iff.1 (h (j + m + 1) (by omega)).1 m (by nlinarith))
    (funext fun z => PowerSeries.ext fun m => X_pow_dvd_iff.1 ((h (j + m + 1) (by omega)).2 z) m (by omega))

theorem pow_null {x : L.LineSeriesProduct} (h : x ∈ L.null M) (n : ℕ) : x ^ n ∈ L.null (n * M) :=
  ⟨by rw [mul_left_comm, pow_mul']; exact pow_dvd_pow_of_dvd h.1 n, fun z => by rw [pow_mul']; exact pow_dvd_pow_of_dvd (h.2 z) n⟩

theorem a_mul (z : L.Z) (f : Ser k) : L.a.2 z * f = C (.C z.1 * L.poly) * f + X * (C L.poly * f) := by
  simp [a, b, t, PowerSeries.algebraMap_apply]; ring

theorem tail_low {f : Ser k} (h : f ∈ L.low j) : X * (C L.poly * f) ∈ L.low j :=
  L.mul_low L.X_low (L.mul_low L.b_low h le_rfl) (by have := L.pos; omega)

theorem natDegree_le {z : L.Z} {f : Ser k} (hf : f ∈ L.low (j + 1 : ℕ)) (h : (coeff m (L.a.2 z * f)).natDegree ≤ L.Λ.card * (j + 1 + L.κ * m)) :
    (coeff m f).natDegree ≤ L.Λ.card * (j + L.κ * m) := by
  by_cases n : coeff m f = 0
  · simp [n]
  have := Polynomial.natDegree_sub_le_of_le h (L.mem_low.1 (tail_low hf) m)
  rw [← map_sub, a_mul, add_sub_cancel_right, coeff_C_mul, max_self, mul_assoc, Polynomial.natDegree_C_mul (ne_of_mem_of_not_mem z.2 L.zero),
    Polynomial.natDegree_mul L.poly_ne n, L.natDegree] at this
  linarith

end Lines

variable (L) in
structure Cover where
  G : Type
  [fintype : Fintype G]
  [dec : DecidableEq G]
  σ : L.Z → L.Λ → Equiv.Perm G

attribute [instance] Cover.fintype Cover.dec

namespace Cover

variable (Y : Cover L)

def near (M : ℕ) : Subalgebra k (Y.G → L.LineSeriesProduct) where
  carrier := {f | (∀ g, f g ∈ L.glued M) ∧ ∀ g z c, X ^ M ∣ (f (Y.σ z c g)).2 z - shift c.1 ((f g).2 z)}
  algebraMap_mem' c := ⟨fun _ => algebraMap_mem _ c, by simp⟩
  add_mem' a b := ⟨fun g => add_mem (a.1 g) (b.1 g), fun g z c => by simpa [add_sub_add_comm] using (a.2 g z c).add (b.2 g z c)⟩
  mul_mem' a b := ⟨fun g => mul_mem (a.1 g) (b.1 g), fun g z c => by simpa using dvd_mul_sub_mul (a.2 g z c) (b.2 g z c)⟩

def functions : Subalgebra k (Y.G → L.LineSeriesProduct) where
  carrier := {f | (∀ M, f ∈ Y.near M) ∧ ∃ j, ∀ g, f g ∈ L.light j}
  algebraMap_mem' c := ⟨fun _ => algebraMap_mem _ c, 0, fun _ _ => L.const_low c⟩
  add_mem' := fun ⟨a, i, c⟩ ⟨b, j, d⟩ => ⟨fun M => add_mem (a M) (b M), i + j, fun g => add_mem (light_mono (c g) (by omega)) (light_mono (d g) (by omega))⟩
  mul_mem' := fun ⟨a, i, c⟩ ⟨b, j, d⟩ => ⟨fun M => mul_mem (a M) (b M), i + j, fun g => mul_light (c g) (d g)⟩

def O : Type := Y.functions

instance : CommRing Y.O := inferInstanceAs (CommRing Y.functions)
instance : Algebra k Y.O := inferInstanceAs (Algebra k Y.functions)

def ev (g : Y.G) : Y.O →ₐ[k] L.LineSeriesProduct := (Pi.evalAlgHom k _ g).comp Y.functions.val

def F (j : ℕ) : Submodule k Y.O where
  carrier := {f | ∀ g, Y.ev g f ∈ L.light j}
  zero_mem' _ := zero_mem _
  add_mem' a b g := add_mem (a g) (b g)
  smul_mem' c _ a g := Submodule.smul_mem _ c (a g)

def const (x : L.LineSeriesProduct) (h : x ∈ L.R j) : Y.O := ⟨fun _ => x, fun M => ⟨fun _ => ((of_R h).2 M).1, fun _ => ((of_R h).2 M).2⟩, j, fun _ => (of_R h).1⟩

def a : Y.O := Y.const L.a (pow_one L.a ▸ pow_R L.a 1)
def b : Y.O := Y.const L.b (pow_one L.b ▸ pow_R L.b 1)
def w : Y.O := Y.const L.w (pow_one L.w ▸ pow_R L.w 1)

variable {Y} {f f' : Y.O} {φ : Y.G → L.LineSeriesProduct} {g : Y.G}

@[simp] theorem ev_const {x} (h : x ∈ L.R j) : Y.ev g (Y.const x h) = x := rfl
@[simp] theorem ev_a : Y.ev g Y.a = L.a := rfl
@[simp] theorem ev_b : Y.ev g Y.b = L.b := rfl
@[simp] theorem ev_w : Y.ev g Y.w = L.w := rfl

theorem ext (h : ∀ g, Y.ev g f = Y.ev g f') : f = f' := Subtype.ext (funext h)
theorem ev_near (f : Y.O) (M : ℕ) : (Y.ev · f) ∈ Y.near M := f.2.1 M
theorem exists_F (f : Y.O) : ∃ j, f ∈ Y.F j := f.2.2
theorem F_mono (h : f ∈ Y.F i) (l : i ≤ j) : f ∈ Y.F j := fun g => light_mono (h g) l
theorem one_F : 1 ∈ Y.F j := fun _ => one_light
theorem mul_F (h : f ∈ Y.F i) (h' : f' ∈ Y.F j) : f * f' ∈ Y.F (i + j) := fun g => mul_light (h g) (h' g)
theorem pow_F (h : f ∈ Y.F j) (n : ℕ) : f ^ n ∈ Y.F (n * j) := fun g => pow_light (h g) n
theorem const_F {x} (h : x ∈ L.R j) : Y.const x h ∈ Y.F j := fun _ => (of_R h).1

theorem const_induction {S : ℕ → Submodule k Y.O} (one : 1 ∈ S 0)
    (step : ∀ j, ∀ f ∈ S j, f ∈ S (j + 1) ∧ f * Y.a ∈ S (j + 1) ∧ f * Y.b ∈ S (j + 1) ∧ f * Y.w ∈ S (j + 1)) {x} (h : x ∈ L.R j) : Y.const x h ∈ S j := by
  suffices ∃ f ∈ S j, ∀ g, Y.ev g f = x from let ⟨f, m, e⟩ := this; ext (f' := Y.const x h) e ▸ m
  unfold R at h
  induction h using Submodule.pow_induction_on_right' with
  | algebraMap c => exact ⟨c • 1, Submodule.smul_mem _ c one, fun _ => (Algebra.algebraMap_eq_smul_one c).symm⟩
  | add _ _ _ _ _ a b =>
    obtain ⟨f, m, e⟩ := a
    obtain ⟨f', m', e'⟩ := b
    exact ⟨_, add_mem m m', fun g => by rw [map_add, e, e']⟩
  | mul_mem j _ _ a _ h =>
    obtain ⟨f, m, e⟩ := a
    obtain ⟨o, a, b, w⟩ := step j f m
    induction h using Submodule.span_induction with
    | mem _ h =>
      rcases h with rfl | rfl | rfl | rfl
      exacts [⟨_, o, by simp [e]⟩, ⟨_, a, by simp [e]⟩, ⟨_, b, by simp [e]⟩, ⟨_, w, by simp [e]⟩]
    | zero => exact ⟨0, by simp⟩
    | smul c _ _ a =>
      obtain ⟨f, m, e⟩ := a
      exact ⟨_, Submodule.smul_mem _ c m, by simp [e]⟩
    | add _ _ _ _ a b =>
      obtain ⟨f, m, e⟩ := a
      obtain ⟨f', m', e'⟩ := b
      exact ⟨_, add_mem m m', fun g => by rw [map_add, e, e', mul_add]⟩

theorem w_eq : Y.w = ∏ c ∈ L.Z, (Y.a - algebraMap k _ c * Y.b) := ext fun g => by
  simp [Lines.w, Lines.a, vanish, ← L.card, Finset.pow_card_mul_prod, mul_sub, mul_comm _ L.b]

theorem of_a_mul (h : Y.a * f ∈ Y.F (j + 1)) : f ∈ Y.F j := by
  obtain ⟨n, hn⟩ := exists_F f
  replace hn := F_mono hn (n.le_add_left j)
  induction n with
  | zero => exact hn
  | succ n ih => exact ih fun g z => L.mem_low.2 fun m => natDegree_le (z := z) (hn g z) (L.mem_low.1 (F_mono h (by omega) g z) m)

theorem of_a_pow_mul (h : Y.a ^ Q * f ∈ Y.F (j + Q)) : f ∈ Y.F j := by
  induction Q with
  | zero => simpa using h
  | succ Q ih => exact ih (of_a_mul (by rwa [← mul_assoc, ← pow_succ']))

theorem trace_fixed (h : φ ∈ Y.near M) : ∑ g, φ g ∈ L.fixed M := ⟨sum_mem fun g _ => h.1 g, fun z c => by
  have := Finset.dvd_sum (s := .univ) fun g _ => h.2 g z c
  rw [Finset.sum_sub_distrib, Equiv.sum_comp (Y.σ z c) fun g => (φ g).2 z] at this
  simpa [Prod.snd_sum] using this⟩

theorem pow_near (h : φ ∈ Y.near M) (p e : ℕ) [ExpChar k p] : φ ^ p ^ e ∈ Y.near (p ^ e * M) := by
  have : ExpChar k⟦X⟧⟦X⟧ p := expChar_of_injective_algebraMap (algebraMap k _).injective p
  have : ExpChar (Ser k) p := expChar_of_injective_algebraMap (algebraMap k _).injective p
  refine ⟨fun g => ⟨wt_mono (pow_wt (h.1 g).1 _) (by simp), fun z => ?_⟩, fun g z c => ?_⟩
  · simpa [sub_pow_expChar_pow, mul_left_comm] using pow_mem_box ((h.1 g).2 z) p e
  · simpa [sub_pow_expChar_pow, pow_mul'] using pow_dvd_pow_of_dvd (h.2 g z c) (p ^ e)

variable (Y) in
structure Dual where
  ι : Type
  [fintype : Fintype ι]
  c : ℕ
  u : ι → Y.O
  v : ι → Y.O
  mem (i : ι) : u i ∈ Y.F c ∧ v i ∈ Y.F c
  sum (g h : Y.G) : ∑ i, Y.ev g (u i) * Y.ev h (v i) = if g = h then 1 else 0

attribute [instance] Dual.fintype

namespace Dual

variable (D : Y.Dual)

def coord (φ : Y.G → L.LineSeriesProduct) (i : D.ι) : L.LineSeriesProduct := ∑ g, φ g * Y.ev g (D.u i)

theorem expand (φ : Y.G → L.LineSeriesProduct) (g) : φ g = ∑ i, D.coord φ i * Y.ev g (D.v i) := by
  simp only [coord, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, D.sum]

theorem coord_fixed (h : φ ∈ Y.near M) (i) : D.coord φ i ∈ L.fixed M := trace_fixed (mul_mem h (ev_near _ M))

theorem coord_light (h : ∀ g, φ g ∈ L.light j) (i) : D.coord φ i ∈ L.light (j + D.c) := sum_mem fun g _ => mul_light (h g) ((D.mem i).1 g)

theorem approx (h : φ ∈ Y.near M) (hw : ∀ g, φ g ∈ L.light j) (l : j + D.c < M) (hQ : ∀ g, ∀ i ≤ (L.κ + 1) * (j + D.c), .X ^ Q ∣ coeff i (φ g).1) :
    ∃ p : D.ι → L.R (j + D.c), ∀ M > j + D.c, φ ∈ Y.near M → ∀ g, φ g - Y.ev g (Y.a ^ Q * ∑ i, Y.const _ (p i).2 * D.v i) ∈ L.null M := by
  choose p hp d p' hp' e using fun i => exists_poly (Q := Q) (D.coord_fixed h i) (D.coord_light hw i) l fun n hn => by
    simp only [coord, Prod.fst_sum, map_sum, Prod.fst_mul, coeff_mul]
    exact Finset.dvd_sum fun g _ => Finset.dvd_sum fun x hx => (hQ g _ (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx; omega)).mul_right _
  refine ⟨fun i => ⟨_, hp' i⟩, fun M l h g => ?_⟩
  rw [D.expand φ g]
  simp only [Finset.mul_sum, map_sum, map_mul, map_pow, ev_a, ev_const, ← mul_assoc, ← e, ← Finset.sum_sub_distrib, ← sub_mul]
  exact sum_mem fun i _ => Ideal.mul_mem_right _ _ <|
    rigid (sub_mem (D.coord_fixed h i) ((of_R (hp i)).2 M)) (sub_mem (D.coord_light hw i) (of_R (hp i)).1) (d i) l

theorem exists_eq (h : f ∈ Y.F j) (hQ : ∀ g, ∀ i ≤ (L.κ + 1) * (j + D.c), .X ^ Q ∣ coeff i (Y.ev g f).1) :
    ∃ p : D.ι → L.R (j + D.c), f = Y.a ^ Q * ∑ i, Y.const _ (p i).2 * D.v i :=
  (D.approx (ev_near f _) h (Nat.lt_succ_self _) hQ).imp fun _ H => ext fun g => sub_eq_zero.1 (eq_zero_of_null fun M l => H M l (ev_near f M) g)

theorem eq_zero (h : f ∈ Y.F j) (l : j + D.c < M) (z : ∀ g, Y.ev g f ∈ L.null M) : f = 0 := ext fun g =>
  (D.expand (Y.ev · f) g).trans <| Finset.sum_eq_zero fun i _ => mul_eq_zero_of_left (eq_zero_of_null fun _ => rigid (D.coord_fixed (ev_near f _) i)
    (D.coord_light h i) <| (pow_dvd_pow _ (by nlinarith)).trans ((L.null M).sum_mem fun g _ => Ideal.mul_mem_right _ _ (z g)).1) _

theorem weak_lefschetz_approximation (h : φ ∈ Y.near M) (hw : ∀ g, φ g ∈ L.light j) (l : j + D.c < M) : ∃ f ∈ Y.F (j + D.c + D.c), ∀ g, φ g - Y.ev g f ∈ L.null M := by
  obtain ⟨p, H⟩ := D.approx (Q := 0) h hw l (by simp)
  rw [pow_zero, one_mul] at H
  exact ⟨_, sum_mem fun i _ => mul_F (const_F _) (D.mem i).2, H M l h⟩

theorem lefschetz_property (p : ℕ) [hp : Fact p.Prime] [CharP k p] (h : φ ∈ Y.near M) (hw : ∀ g, φ g ∈ L.light j) (l : j + 3 * D.c < M) :
    ∃ f ∈ Y.F j, ∀ g, φ g - Y.ev g f ∈ L.null M := by
  have : ExpChar L.LineSeriesProduct p := expChar_of_injective_algebraMap (algebraMap k _).injective p
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (L.Λ.card * (D.c + D.c)) hp.1.one_lt
  have P : 1 ≤ p ^ e := by omega
  obtain ⟨f, hf, H⟩ := D.weak_lefschetz_approximation h hw (by omega)
  obtain ⟨f', hf', H'⟩ := D.weak_lefschetz_approximation (pow_near h p e) (fun g => pow_light (hw g) _) (by nlinarith)
  obtain rfl := sub_eq_zero.1 <| D.eq_zero (M := p ^ e * M) (sub_mem (pow_F hf (p ^ e)) (F_mono hf' (by nlinarith))) (by nlinarith) fun g => by
    simpa [sub_pow_expChar_pow] using sub_mem (H' g) (pow_null (H g) (p ^ e))
  exact ⟨f, fun g z => wt_of_pow (p := p) (e := e) (hf' g z) (by zify at he; push_cast; linarith), H⟩

def frobenius (p : ℕ) [ExpChar k p] : Y.Dual where
  ι := D.ι
  c := p * D.c
  u i := D.u i ^ p
  v i := D.v i ^ p
  mem i := (D.mem i).imp (pow_F · p) (pow_F · p)
  sum g h := by
    have : ExpChar L.LineSeriesProduct p := expChar_of_injective_algebraMap (algebraMap k _).injective p
    simp [← mul_pow, ← sum_pow_char, D.sum, expChar_ne_zero k p]

end Dual

end Cover

end

end ArthurParameters.Spectator.Surface
