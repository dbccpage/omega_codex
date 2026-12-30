import Gln.GaussianModel.FiniteCovers.Algebraicity.FunctionWithPoles.Roots.Chains
import Gln.GaussianModel.FiniteCovers.Algebraicity.FunctionWithPoles.Roots.SiegelLemmaPolynomials

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Roots
open Filter Index Polynomial

variable {I : Index} {d : I.N} {B : I.Z} {F : I → ℤ[X]}

def Fits (d : I.N) (B : I.Z) (F : I → ℤ[X]) : Prop := ∀ᶠ i in I.𝒰, Bounded (d.out i) (B.out i) (F i)

def coeffs (F : I → ℤ[X]) (k : I.N) : I.Z := .mk fun i => (F i).coeff (k.out i)

theorem Fits.out (h : Fits d B F) (k) : ∀ᶠ i in I.𝒰, (coeffs F k).out i = (F i).coeff (k.out i) :=
  Z.out_mk <| B.short.mono <| h.mono fun _ h => (h.coeff _).trans (le_abs_self _)

theorem Fits.size (h : Fits d B F) (k) : (coeffs F k).size ≤ B.size := Z.size_le_size <| by
  filter_upwards [h, h.out k] with i h e using e ▸ (h.coeff _).trans (le_abs_self _)

theorem internal_coeffs {S : Type*} [Plots I S] {F : S → I → ℤ[X]} {k : S → I.N} (h : ∀ x, Fits d B (F x)) (hF : Indexed F)
    (hk : Internal k) : Internal fun x => coeffs (F x) (k x) :=
  (hF.map₂ hk.indexedN fun _ F k => F.coeff k).internalZ fun x => (h x).out _

theorem Fits.internal (h : Fits d B F) : Internal (coeffs F) := internal_coeffs (fun _ => h) (indexed_const _) internal_id

theorem Fits.value (h : Fits d B F) (x y : I.Z) :
    ∀ᶠ i in I.𝒰, (value d (coeffs F) x y).out i = homog (d.out i) (F i) (x.out i) (y.out i) := by
  have := Z.out_sum (d + 1) (f := fun k => coeffs F k * y.npow k * x.npow (d - k))
    (r := fun i k => (F i).coeff k * y.out i ^ k * x.out i ^ (d.out i - k)) fun k _ => by
      filter_upwards [Z.out_mul (coeffs F k * y.npow k) (x.npow (d - k)), Z.out_mul (coeffs F k) (y.npow k), h.out k,
        y.out_npow k, x.out_npow (d - k), N.out_of_is (N.val_sub' d k ▸ N.is_sub d k)] with i a b c e f g
      rw [a, b, c, e, f, g]
  filter_upwards [this, d.out_succ] with i a b
  rw [Roots.value, a, b, homog]

theorem exists_vanishing (n : I.N) {N x y : I.N → I.Z} {b W : I.K} (hN : Internal N) (hx : Internal x) (hy : Internal y)
    (h : ∀ j < n, N j ≠ 0 ∧ (N j).size ≤ b) (pos : 0 ≤ W) (lt : n.val * b < (d.val + 1) * W) :
    ∃ F B, Fits d B F ∧ B.size ≤ W ∧ (∀ᶠ i in I.𝒰, F i ≠ 0) ∧ ∀ j < n, N j ∣ value d (coeffs F) (x j) (y j) := by
  obtain ⟨B, -, rfl⟩ := Z.exists_size pos
  have less : (Z.prod n N).size < (B.npow (d + 1)).size := by
    rw [Z.size_prod n fun j k => (h j k).1]
    exact (n.sum_le fun j k => (h j k).2).trans_lt (by simpa)
  have abs := Z.out_mk B.short.abs
  obtain ⟨F, k⟩ := I.eventually_exists.1 <| show ∀ᶠ i in I.𝒰, ∃ F, F ≠ 0 ∧ Bounded (d.out i) |B.out i| F ∧
      ∀ j < n.out i, Z.list n N i j ∣ homog (d.out i) F (Z.list n x i j) (Z.list n y i j) by
    filter_upwards [Z.out_prod n (Z.out_list n hN), Z.ne_zero_iff.1 (Z.prod_ne_zero n fun j k => (h j k).1),
      Ultrafilter.eventually_not.2 (mt Z.size_le_size less.not_ge), B.out_npow (d + 1), d.out_succ] with i a b c e f
    exact siegel _ _ _ _ (a ▸ b) (by rwa [a, e, f, not_le, abs_pow] at c)
  have fits : Fits d (.mk fun i => |B.out i|) F := by filter_upwards [k, abs] with i k e using e ▸ k.2.1
  refine ⟨F, _, fits, Z.size_le_size (abs.mono fun i e => by simp [e]), k.mono fun _ k => k.1, fun j lt => Z.dvd_iff_out.2 ?_⟩
  filter_upwards [k, fits.value (x j) (y j), Z.out_list n hN j lt, Z.out_list n hx j lt, Z.out_list n hy j lt,
    Index.N.lt_iff_out.1 lt] with i k a b c e lt
  rw [a, b, c, e]; exact k.2.2 _ lt

def RootsAt (d : I.N) (n : ℕ) (Q : I.P → Prop) : Prop := ∃ F B, Fits d B F ∧
  (∀ᶠ i in I.𝒰, Irreducible (F i) ∧ 0 < (F i).natDegree) ∧
  ∀ p, Q p → ∀ᶠ i in I.𝒰, n ≤ Nat.card {z : ZMod (p.out i) // aeval z (F i) = 0}

theorem Fits.exists_factors (h : Fits d B F) (ne : ∀ᶠ i in I.𝒰, F i ≠ 0) (pos : 0 < d) (G : Type) [Finite G] :
    ∃ (f : I.N → I.N → I.Z) (D : I.Z), (Internal fun x : I.N × I.N => f x.1 x.2) ∧ (∀ j k, (f j k).size ≤ B.size) ∧ D ≠ 0 ∧
      (∀ {p : I.P} {N x} (y), ¬p.val ∣ D → p.IsPow N → x ≠ 0 →
        ∃ j < d + 1, (Roots.value d (coeffs F) x y).gcd N ∣ Roots.value d (f j) x y) ∧
      ∀ j, RootsAt d (Nat.card G) fun p => ¬p.val ∣ D ∧ ∃ (N x : I.Z) (y : G → I.Z), p.IsPow N ∧ x ≠ 0 ∧ ∀ γ,
        ¬(Roots.value d (f j) x (y γ)).gcd N ∣ x.npow d ∧
        ∀ γ', γ ≠ γ' → ¬(Roots.value d (f j) x (y γ)).gcd N ∣ (x * (y γ - y γ')).npow d := by
  obtain ⟨H, k⟩ := I.eventually_exists.1 <| (h.and (ne.and (N.out_pos pos))).mono fun i k => k.1.exists_factors k.2.1 k.2.2
  obtain ⟨D, k⟩ := I.eventually_exists.1 k
  have out (c : ℤ) : ∀ᶠ i in I.𝒰, ((c : I.Z).npow d * B).out i = c ^ d.out i * B.out i := by
    filter_upwards [Z.out_mul ((c : I.Z).npow d) B, Z.out_npow c d, Z.out_intCast I c] with i a b c
    rw [a, b, c]
  have fits (j : I.N) : Fits d (((4 : ℤ) : I.Z).npow d * B) fun i => H i (j.out i) := by
    filter_upwards [k, out 4] with i k e using e ▸ k.2.2.1 _
  have hD : ∀ᶠ i in I.𝒰, (Z.mk D).out i = D i := Z.out_mk <| by
    set C := ((32 : ℤ) : I.Z).npow d * B
    refine (B * (C.npow ((4 : ℕ) * d)).npow d).short.mono ?_
    filter_upwards [k, Z.out_mul B ((C.npow ((4 : ℕ) * d)).npow d), Z.out_npow (C.npow ((4 : ℕ) * d)) d,
      C.out_npow ((4 : ℕ) * d), out 32, N.out_mul (4 : ℕ) d, N.out_natCast I 4] with i k a b c e f g
    rw [a, b, c, e, f, g]; exact k.2.1.trans (le_abs_self _)
  have nd {p : I.P} (h : ¬p.val ∣ Z.mk D) : ∀ᶠ i in I.𝒰, ¬↑(p.out i) ∣ D i := by
    filter_upwards [Ultrafilter.eventually_not.2 (p.dvd_iff_out.not.1 h), hD] with i a b using b ▸ a
  refine ⟨fun j => coeffs fun i => H i (j.out i), .mk D,
    internal_coeffs (fun x => fits x.1) (internal_id.fst.indexedN.map H) internal_id.snd,
    fun j k => ((fits j).size k).trans ((Z.size_mul_le ..).trans (by rw [Z.size_npow, Z.size_intCast]; simp)),
    Z.ne_zero_iff.2 (by filter_upwards [k, hD] with i k e using e ▸ k.1), fun {p N x} y hp pow hx => ?_, fun j => ?_⟩
  · obtain ⟨j, l⟩ := I.eventually_exists.1 <| show ∀ᶠ i in I.𝒰, ∃ j ≤ d.out i,
        ↑((homog (d.out i) (F i) (x.out i) (y.out i)).gcd (N.out i)) ∣ homog (d.out i) (H i j) (x.out i) (y.out i) by
      filter_upwards [k, p.out_prime, nd hp, Z.ne_zero_iff.1 hx, pow] with i k a b c ⟨n, e⟩
      exact e ▸ k.2.2.2.2 _ a b _ c _ n
    have tame : I.Tame fun i => j i := d.is_out.tame.of_le (l.mono fun i l => by simpa using l.1)
    refine ⟨.mk j tame, Index.N.lt_add_one_iff.2 (Index.N.le_iff_out.2 ?_), Z.dvd_iff_out.2 ?_⟩
    · filter_upwards [l, Index.N.out_mk tame] with i l e using e ▸ l.1
    · filter_upwards [l, Z.out_gcd (Roots.value d (coeffs F) x y) N, h.value x y, (fits (.mk j tame)).value x y,
        Index.N.out_mk tame] with i l a b c e
      rw [a, b, c, e]; exact l.2
  obtain ⟨E, l⟩ := I.eventually_exists.1 <| k.mono fun i k => k.2.2.2.1 (j.out i)
  refine ⟨E, ((4 : ℤ) : I.Z).npow d * B, by filter_upwards [l, out 4] with i ⟨_, l⟩ e using e ▸ l.2.2.2.1,
    l.mono fun _ ⟨_, l⟩ => ⟨l.2.1, l.2.2.1⟩, fun p ⟨hp, N, x, y, pow, hx, far⟩ => ?_⟩
  have key {y v} (k : ¬(Roots.value d (coeffs fun i => H i (j.out i)) x y).gcd N ∣ Z.npow v d) :
      ∀ᶠ i in I.𝒰, ¬↑((homog (d.out i) (H i (j.out i)) (x.out i) (y.out i)).gcd (N.out i)) ∣ v.out i ^ d.out i := by
    filter_upwards [Ultrafilter.eventually_not.2 (Z.dvd_iff_out.not.1 k),
      Z.out_gcd (Roots.value d (coeffs fun i => H i (j.out i)) x y) N, (fits j).value x y, v.out_npow d] with i k a b c
    rwa [a, b, c] at k
  filter_upwards [l, fits j, p.out_prime, nd hp, Z.ne_zero_iff.1 hx, pow, eventually_all.2 fun γ => key (far γ).1,
    eventually_all.2 fun γ => eventually_all.2 fun γ' => eventually_all.2 fun k => key ((far γ).2 γ' k),
    eventually_all.2 fun γ => eventually_all.2 fun γ' => (Z.out_mul x (y γ - y γ')).and (Z.out_sub (y γ) (y γ'))]
    with i ⟨e, eq, _, pos, _, simple⟩ bound prime nd hx ⟨n, pow⟩ near far out
  have := Fact.mk prime
  simp only [eq, pow, out] at bound near far
  exact (simple _ prime nd).card_le bound.degree pos (fun γ => (y γ).out i) n hx near far

theorem RootsAt.real {n} {Q : I.P → Prop} {Split : ℕ → Prop} {P ε : I.K} {κ : ℝ} (h : RootsAt d n Q) (one : 1 ≤ κ)
    (large : (P / I.logU).Large) (le : d.val ≤ P) (lt : ε < I.real κ⁻¹)
    (most : (PrimeSet.window P).family.Most ε fun p => p.Has Split → Q p) : ∃ (P : ℝ) (F : ℤ[X]),
    κ ≤ P ∧ Irreducible F ∧ 0 < F.natDegree ∧ F.natDegree ≤ P ∧ (∀ k, |(F.coeff k : ℝ)| ≤ Real.exp (Real.exp (P / κ))) ∧
      open Classical in κ * {p ∈ window P | Split p ∧ Nat.card {z : ZMod p // F.aeval z = 0} < n}.card ≤ (window P).card := by
  classical
  obtain ⟨F, B, fits, irr, roots⟩ := h
  have log := I.large_logU
  have big : P.Large := log.mono (by simpa using (le_div_iff₀ log.pos).1 large.one_le)
  have pos : 0 < κ := by linarith
  have few := (PrimeSet.window P).card_le_of_most (R := fun i p => Split p ∧ Nat.card {z : ZMod p // (F i).aeval z = 0} < n)
    (most.mono fun p _ k => by simpa using Ultrafilter.eventually_imp.2 fun s => roots p (k s)) lt
  have far : I.real (2 * κ) * I.logU < P := (lt_div_iff₀ log.pos).1 ((real_lt.2 (lt_add_one _)).trans_le (large.real_le _))
  obtain ⟨i, few, fits, irr, set, le, e, h₁, h₂, h₃, h₄⟩ := (few.and <| fits.and <| irr.and <| (PrimeSet.window_set big).and <|
    (K.le_iff_out.1 le).and <| d.out_val.and <| ((P.is_out.large_iff.1 big).eventually_ge_atTop κ).and <|
    (Z.abs_lt_of_size_lt (B.size + 1).is_out (lt_add_one _)).and <| ((B.size + 1).is_out.tame 1 one_pos).and <|
    ((I.is_const (2 * κ)).mul I.isTameRepresentative_logU).eventually_lt P.is_out far).exists
  refine ⟨P.out i, F i, h₁, irr.1, irr.2, le_trans (mod_cast fits.degree) (e ▸ le), fun k => ?_, ?_⟩
  · have := I.U_pos i
    refine le_trans (mod_cast (fits.coeff k).trans (le_abs_self _)) (h₂.le.trans (Real.exp_le_exp.2 ?_))
    calc _ ≤ I.U i * I.U i := by gcongr; simpa using (le_abs_self _).trans h₃
      _ ≤ _ := by rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul this.ne' this.ne', le_div_iff₀ pos]; linarith
  · rwa [set, le_inv_mul_iff₀ pos] at few

end FiniteCoverTheory.DivisibilityMarkings.Roots
