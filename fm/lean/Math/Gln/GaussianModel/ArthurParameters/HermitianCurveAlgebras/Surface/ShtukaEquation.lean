import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.Surface.PowerSeriesWeights

namespace ArthurParameters.Spectator.Surface

open PowerSeries Function
open scoped Polynomial

noncomputable section

variable {k R R' : Type} [Field k] [CommRing R] [CommRing R']

variable (k) in
structure Power where
  (p e q : ℕ)
  [prime : Fact p.Prime]
  [char : CharP k p]
  eq : q = p ^ e
  large : 2 * p < q

attribute [instance] Power.prime

namespace Power

variable (P : Power k) [Algebra k R] (x y : R)

theorem one_lt : 1 < P.q := by have := P.large; have := P.prime.1.pos; omega

@[simp] theorem ne_zero : P.q ≠ 0 := P.one_lt.ne_bot

def frob : R →+* R := .mk' (powMonoidHom P.q) fun x y => by
  nontriviality R
  have := P.char
  have := charP_of_injective_algebraMap' k (A := R) P.p
  simp [P.eq, add_pow_char_pow]

theorem frob_apply : P.frob x = x ^ P.q := rfl
theorem add_pow : (x + y) ^ P.q = x ^ P.q + y ^ P.q := P.frob.map_add x y
theorem sub_pow : (x - y) ^ P.q = x ^ P.q - y ^ P.q := P.frob.map_sub x y

end Power

theorem exists_separate {ι : Type} [Finite ι] (f : R →+* R') (δ : ι → R) (h : ∀ n, ∃ x ∈ Ideal.span (.range δ) ^ 2, f x = f (δ n)) :
    ∃ e, e - 1 ∈ Ideal.span (.range δ) ∧ ∀ n, f e * f (δ n) = 0 := by
  let _ := f.toAlgebra
  let I := Ideal.span (.range δ)
  refine (Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I (Submodule.map (Algebra.linearMap R R') I)
    ((Submodule.fg_span (Set.finite_range δ)).map _) ?_).imp fun e H => ⟨H.1, fun n => H.2 _ ⟨_, Ideal.subset_span ⟨n, rfl⟩, rfl⟩⟩
  rw [← Submodule.map_smul'', Submodule.map_le_iff_le_comap, smul_eq_mul, ← sq]
  exact Ideal.span_le.2 (Set.range_subset_iff.2 h)

structure Level (P : Power k) where
  ι : Type
  [finite : Finite ι]
  s : Equiv.Perm ι
  π : ι → ι
  c : ι → ℤ
  π_s (i) : π (s i) = s (π i)
  c_s (i) : c (s i) = c i
  o : ι
  s_o : s o = o
  c_o : c o = 0
  period : ℕ

attribute [instance] Level.finite

namespace Level

variable {P : Power k} (S : Level P) {x t : R} {W W' : Bool × S.ι → R}

def T (x t : R) (W : Bool × S.ι → R) (n : Bool × S.ι) : R :=
  W (!n.1, S.s n.2) ^ P.q - S.c n.2 * (x * t ^ n.1.toNat * (t * W (true, S.π n.2) ^ P.q - W (false, S.π n.2) ^ P.q))

def turn (W : Bool × S.ι → R) (n : Bool × S.ι) : R := W (n.1, S.s^[S.period] n.2)

def Prim (W : Bool × S.ι → R) : Prop := W (false, S.o) = 1 ∧ S.turn W ≠ W

variable {S}

theorem map {F : Type} [FunLike F R R'] [RingHomClass F R R'] (f : F) (h : S.T x t W = W) : S.T (f x) (f t) (f ∘ W) = f ∘ W := by
  ext n
  simpa [T] using congr(f ($h n))

theorem T_pair {ι : Type} {x t : R × (ι → R')} {V : ι → Bool × S.ι → R'} (h : S.T x.1 t.1 W = W) (h' : ∀ i, S.T (x.2 i) (t.2 i) (V i) = V i) :
    S.T x t (fun n => (W n, (V · n))) = fun n => (W n, (V · n)) := funext fun n => Prod.ext (congrFun h n) (funext fun i => congrFun (h' i) n)

theorem T_zero (t : R) : S.T 0 t = S.T 0 0 := by ext; simp [T]

theorem T_mem {I : Ideal R} (h : ∀ n, W n ∈ I) (n) : S.T x t W n ∈ I ^ 2 :=
  have h (n) := Ideal.pow_le_pow_right P.one_lt (Ideal.pow_mem_pow (h n) P.q)
  sub_mem (h _) (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (sub_mem (Ideal.mul_mem_left _ _ (h _)) (h _))))

theorem finite_const : {g : Bool × S.ι → k | S.T 0 0 g = g}.Finite := by
  let s : Equiv.Perm (Bool × S.ι) := Equiv.boolNot.prodCongr S.s
  refine (Set.Finite.pi' fun _ => Polynomial.finite_setOfPred_isRoot (FiniteField.X_pow_card_pow_sub_X_ne_zero k (orderOf_pos s).ne' P.one_lt)).subset fun g h n => ?_
  have (m : ℕ) : g ((s ^ m) n) ^ P.q ^ m = g n := by
    induction m with
    | zero => simp
    | succ m ih => rw [← ih, ← congrFun h ((s ^ m) n), pow_succ', pow_succ', pow_mul]; simp [T]; rfl
  simpa [sub_eq_zero] using this (orderOf s)

variable [Algebra k R]

theorem T_sub : S.T x t (W - W') = S.T x t W - S.T x t W' := by ext; simp [T, P.sub_pow]; ring

theorem separate (h : S.T x t W = W) (h' : S.T x t W' = W') : ∃ e, e - 1 ∈ Ideal.span (.range (W - W')) ∧ ∀ n, e * (W n - W' n) = 0 := by
  have m (n) : (W - W') n ∈ Ideal.span (.range (W - W')) := Ideal.subset_span ⟨n, rfl⟩
  refine (Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul _ _ (Submodule.fg_span (Set.finite_range (W - W'))) ?_).imp
    fun e H => ⟨H.1, fun n => H.2 _ (m n)⟩
  refine Ideal.span_le.2 (Set.range_subset_iff.2 fun n => ?_)
  simpa [T_sub, h, h', sq] using T_mem (x := x) (t := t) m n

theorem map_eq_one {f : R →+* R'} (h : f ∘ W = f ∘ W') {e : R} (he : e - 1 ∈ Ideal.span (.range (W - W'))) : f e = 1 := by
  simpa [sub_eq_zero] using (Ideal.span_le (I := RingHom.ker f)).2 (Set.range_subset_iff.2 fun n => by simpa [sub_eq_zero] using congrFun h n) he

theorem unique [IsDomain R] [Nontrivial R'] (f : R →+* R') (h : S.T x t W = W) (h' : S.T x t W' = W') (e : f ∘ W = f ∘ W') : W = W' := by
  obtain ⟨r, a, b⟩ := separate h h'
  exact funext fun n => sub_eq_zero.1 ((mul_eq_zero.1 (b n)).resolve_left fun z => by simpa [z] using map_eq_one e a)

theorem prim_map [IsDomain R] [Nontrivial R'] (f : R →+* R') (h : S.T x t W = W) : S.Prim (f ∘ W) ↔ S.Prim W := by
  refine and_congr ⟨fun e => ?_, by simp +contextual⟩ (not_congr ⟨unique f (funext fun n => ?_) h, congrArg (f ∘ ·)⟩)
  · have a := congrFun h (false, S.o)
    have b := congrFun h (true, S.o)
    simp [T, S.s_o, S.c_o] at a b e
    obtain ⟨m, hm⟩ : ∃ m, P.q * P.q = m + 2 := Nat.exists_eq_add_of_le' (by nlinarith [P.one_lt])
    have : (W (false, S.o) - 1) ^ (P.q * P.q) = W (false, S.o) - 1 := by simp [pow_mul, P.sub_pow, a, b]
    rw [hm, pow_succ, mul_left_eq_self₀] at this
    exact sub_eq_zero.1 (this.resolve_left fun z => by simpa [e] using congr(f $z))
  · have c := congrFun (iterate_invariant (g := S.c) (funext S.c_s) S.period) n.2
    refine .trans ?_ (congrFun h (n.1, _))
    simp only [T, turn, Commute.iterate_right S.π_s S.period n.2, Commute.iterate_self S.s S.period n.2, ← c, comp_apply]

def line (g : Bool × S.ι → R) (z U : R) (n : Bool × S.ι) : R :=
  g n + S.c n.2 * z ^ n.1.toNat * (z * g (true, S.π n.2) ^ P.q - g (false, S.π n.2) ^ P.q) * ((z ^ P.q) ^ 2 * U ^ P.q - U)

theorem T_line (h : S.T 0 0 W = W) {z : R} (hz : z ^ P.q * z = 1) (U : R) : S.T (U - (U ^ P.q) ^ P.q) z (line W z U) = line W z U := by
  have g (e i) : P.frob (W (e, S.s i)) = W (!e, i) := by simpa [T, P.frob_apply] using congrFun h (!e, i)
  rw [← P.frob_apply] at hz
  have z2 : P.frob (P.frob z) = z := left_inv_eq_right_inv (by simpa using congr(P.frob $hz)) hz
  have d (i) : z * line W z U (true, i) ^ P.q - line W z U (false, i) ^ P.q = z * W (true, i) ^ P.q - W (false, i) ^ P.q := by
    simp only [line, ← P.frob_apply, map_add, map_mul, Bool.toNat_true, Bool.toNat_false, pow_one, pow_zero, map_one]
    clear g h
    grind
  ext ⟨e, i⟩
  rw [T, d]
  cases e <;> simp [line, ← P.frob_apply, S.π_s, S.c_s, g, z2] <;> clear d g h <;> grind

theorem hensel {x t : Ser k} {W : Bool × S.ι → Ser k} {K j} (d : ∀ n, X ∣ S.T x t W n - W n) (w : ∀ n, S.T x t W n - W n ∈ wt K j)
    (h : ∀ V, (∀ n, V n ∈ wt K j) → ∀ n, S.T x t V n ∈ wt K j) :
    ∃ V, S.T x t V = V ∧ ∀ n, constantCoeff (V n) = constantCoeff (W n) ∧ V n - W n ∈ wt K j := by
  let A (m : ℕ) := (S.T x t)^[m] W
  have succ (m) : A (m + 1) = S.T x t (A m) := iterate_succ_apply' ..
  have step {m : ℕ} {V V' : Bool × S.ι → Ser k} (h : ∀ n, X ^ (m + 1) ∣ (V - V') n) (n) : X ^ (m + 2) ∣ (S.T x t V - S.T x t V') n := by
    have := T_mem (x := x) (t := t) (fun n => Ideal.mem_span_singleton.2 (h n)) n
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← pow_mul, T_sub] at this
    exact (pow_dvd_pow _ (by omega)).trans this
  have close (m) : (∀ n, X ^ (m + 1) ∣ (A (m + 1) - A m) n) ∧ ∀ n, (A (m + 1) - A m) n ∈ wt K j := by
    induction m with
    | zero => exact ⟨by simpa [A] using d, w⟩
    | succ m ih => exact ⟨by simpa only [← succ] using step ih.1, by simpa only [T_sub, ← succ] using h _ ih.2⟩
  let V (n) : Ser k := PowerSeries.mk fun m => coeff m (A m n)
  have lim (m n) : X ^ (m + 1) ∣ (V - A m) n := X_pow_dvd_iff.2 fun i l => by
    rw [Pi.sub_apply, map_sub, sub_eq_zero, coeff_mk]
    refine Nat.le_induction rfl (fun m l ih => ?_) m (Nat.le_of_lt_succ l)
    exact ih.trans (sub_eq_zero.1 ((map_sub ..).symm.trans (X_pow_dvd_iff.1 ((close m).1 n) i (by omega)))).symm
  refine ⟨V, funext fun n => PowerSeries.ext fun m => ?_, fun n => ⟨by simp [V, A], fun m i l => ?_⟩⟩
  · simpa [succ, sub_eq_zero] using X_pow_dvd_iff.1 ((step (lim m) n).sub (lim (m + 1) n)) m (by omega)
  · have : A m n - A 0 n ∈ wt K j := Finset.sum_range_sub (A · n) m ▸ sum_mem fun i _ => (close i).2 n
    simpa [V, A] using this m i l

end Level

end

end ArthurParameters.Spectator.Surface
