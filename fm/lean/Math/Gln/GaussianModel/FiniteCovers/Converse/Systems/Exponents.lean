import Gln.GaussianModel.FiniteCovers.Converse.Systems.Coordinates
import Gln.GaussianModel.FiniteCovers.InfinitePlace.GaussianPrimes.FunctionalEquation
import Gln.GaussianModel.FiniteCovers.InfinitePlace.GaussianPrimes.EllipticRepresentation

noncomputable section
namespace FiniteCoverTheory.Converse.Sides
open GaussianFoundations GaussianFoundations.SlidingFunctions Systems Packets Filter Complex
open QuaternionForms (WeilReal frobTrace)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (S : Stage L Z) (ι : WeilReal →ₜ* Z) {w w' : ℕ} {φ : Z → ℂ} {p q : ℂ × ℂ}
  {X Y : Multiset (ℂ × ℂ)}

structure HasExponents (w : ℕ) (φ : Z → ℂ) (X : Multiset (ℂ × ℂ)) : Prop where
  shape : ∀ p ∈ X, (p.1 + p.2).re = w ∧ ∃ n : ℤ, p.1 = p.2 + n
  eq (s) : scale w (ι (toWeil (expUnit s))) * φ (ι (toWeil (expUnit s))) = (X.map (exponentialCharacter₃ · s)).sum

def Occurs (w : ℕ) (p : ℂ × ℂ) : Prop := ∃ u φ X, IsPair S w u φ ∧ HasExponents ι w φ X ∧ p ∈ X

variable {S ι}

theorem HasExponents.add {ψ} (h : HasExponents ι w φ X) (k : HasExponents ι w ψ Y) : HasExponents ι w (φ + ψ) (X + Y) :=
  ⟨fun p m => (Multiset.mem_add.1 m).elim (h.1 p) (k.1 p), by simp [mul_add, h.2, k.2]⟩

theorem Occurs.add : Occurs S ι w p → Occurs S ι w' q → Occurs S ι (w + w') (p + q) := fun ⟨_, _, X, h, e, m⟩ ⟨_, _, Y, k, e', n⟩ => by
  refine ⟨_, _, X.bind fun p => Y.map (p + ·), h.mul k, ⟨?_, fun s => ?_⟩, Multiset.mem_bind.2 ⟨p, m, Multiset.mem_map_of_mem _ n⟩⟩
  · simp only [Multiset.mem_bind, Multiset.mem_map]
    rintro _ ⟨p, m, q, n, rfl⟩
    obtain ⟨⟨a, i, b⟩, a', j, b'⟩ := And.intro (e.1 p m) (e'.1 q n)
    exact ⟨by simp [← a, ← a']; ring, i + j, by simp [b, b']; ring⟩
  · have this (p q) : exponentialCharacter₃ (p + q) s = exponentialCharacter₃ p s * exponentialCharacter₃ q s := by simp [exponentialCharacter₃, ← exp_add, add_mul, add_add_add_comm]
    rw [scale_add, Pi.mul_apply, mul_mul_mul_comm, e.2, e'.2]
    simp [Multiset.map_bind, this, Multiset.sum_map_mul_left, Multiset.sum_map_mul_right]

theorem exists_all (P : Finset (ℂ × ℂ)) (h : ∀ p ∈ P, Occurs S ι w p) : ∃ u φ X, IsPair S w u φ ∧ HasExponents ι w φ X ∧ ∀ p ∈ P, p ∈ X := by
  induction P using Finset.cons_induction with
  | empty => exact ⟨0, 0, 0, .zero, ⟨by simp, by simp⟩, by simp⟩
  | cons p P _ ih =>
    rw [Finset.forall_mem_cons] at h
    obtain ⟨⟨_, _, _, a, b, c⟩, _, _, _, a', b', c'⟩ := h.imp_right ih
    exact ⟨_, _, _, a.add a', b.add b', by grind⟩

theorem norm_toWeil (u : ℂˣ) : ‖(toWeil u).1.1‖ = ‖u.1‖ := by
  change ‖(u.1 : Quaternion ℝ)‖ = _
  simp [norm_eq_sqrt_real_inner (u.1 : Quaternion ℝ), Quaternion.inner_self, Quaternion.normSq_def', norm_def u.1, normSq_apply, sq,
    -inner_self_eq_norm_sq_to_K]

theorem exp_div_norm (s : ℂ) : exp s / ‖exp s‖ = exp ((s - star s) / 2) := by
  rw [norm_exp, ofReal_exp, ← exp_sub, re_eq_add_conj, star_def]; congr 1; ring

theorem two_re_pow (s : ℂ) (n : ℕ) : 2 * ((exp s / ‖exp s‖) ^ n).re = exp (n * (s - star s) / 2) + exp (n * (star s - s) / 2) := by
  rw [exp_div_norm, ← exp_nat_mul, re_eq_add_conj, ← exp_conj]; simp [map_ofNat, mul_div_assoc]; ring

theorem mem_motives {u} (h : IsSystem emb ⊤ u) : u ∈ FrobeniusIntegralMatrices.motives emb := by
  obtain ⟨V, rfl⟩ := h.exists_rational
  rw [← (V.isChar emb).sum_pieces]
  refine multiset_sum_mem _ fun u m => ?_
  obtain ⟨U, rfl⟩ := Links.mem_pieces.1 m
  exact Submodule.subset_span ⟨V, U, fun σ => (char_coe _ σ).symm⟩

theorem exists_tate {W : WeierstrassCurve ℤ} (n : W.Δ ≠ 0) :
    ∃ u, IsSystem emb ⊤ u ∧ ∀ᶠ p : Nat.Primes in cofinite, ∀ σ, Motives.IsFrobMod p σ → u σ = frobTrace W p := by
  obtain ⟨V, t⟩ := Motives.exists_isTate 2 W n
  let f (g) := (V.ρ g).trace
  have c : Continuous f := V.ρ.2.matrix_trace
  have good : ∀ᶠ p : ℕ in atTop, p.Prime → IsGood 2 f p ∧ |frobTrace W p| < p - 1 ∧ ∀ g, Motives.IsFrobenius p g → f g = frobTrace W p := by
    filter_upwards [eventually_ne_atTop 2, V.pure, LemniscatePointCount.hasse n] with p ne k e q
    exact ⟨⟨q, ne, (inertia_le_kernel c).2 fun g i _ => by simp [f, (k q).unramified i]⟩, (e q).2, fun g i => by
      simp [f, Matrix.trace_eq_neg_charpoly_coeff, (k q).charpoly i, t.χ, (e q).1]⟩
  refine ⟨_, isSystem_iff.2 ⟨f, ⟨isOpen_univ, isChar_of (V.ρ ·.1) (by simp) (by simp) (by simp) fun _ => rfl, c, good.mono fun p k q => (k q).1, 1,
    usual_of_eventually (good.mono fun p k q g i => ⟨_, (k q).2.2 g i, by linarith [(k q).2.1]⟩)⟩, rfl⟩, ?_⟩
  filter_upwards [Nat.Primes.coe_nat_injective.tendsto_cofinite (Nat.cofinite_eq_atTop ▸ good)] with p k σ ⟨τ, frob, m⟩
  rw [along_apply, eq_of_mem_kernel ((k p.2).1.le m), (k p.2).2.2 τ frob, map_intCast]

variable (inf : IsInfinite S.E.toCover ι)
include inf

theorem scale_infinity (s) : scale w (ι (toWeil (expUnit s))) = exp (w * (s + star s) / 2) := by
  simp [scale_apply, size, inf.pos_toWeil, norm_exp, add_conj]

theorem hasExponents_tate (n : ℕ) : HasExponents ι (2 * n) 1 {((n : ℂ), (n : ℂ))} :=
  ⟨by simp [two_mul], fun s => by simp [scale_infinity inf, exponentialCharacter₃]; ring_nf⟩

theorem exists_exponents (h : φ ∈ colours Z) (w) : ∃ X, HasExponents ι w φ X := by
  obtain ⟨d, π, -, rfl⟩ := exists_unitary h
  obtain ⟨μ, k, -⟩ := inf.choose_spec.2.out π
  suffices ∀ χ μ, HasShifts χ μ → ∃ X : Multiset (ℂ × ℂ), (∀ p ∈ X, (p.1 + p.2).re = w ∧ ∃ n : ℤ, p.1 = p.2 + n) ∧
      ∀ s, exp (w * (s + star s) / 2) * χ (toWeil (expUnit s)) = (X.map (exponentialCharacter₃ · s)).sum from
    (this _ _ k).imp fun X h => ⟨h.1, by simpa only [scale_infinity inf] using h.2⟩
  have pos (s) : WeilReal.pos (toWeil (expUnit s)) = s + star s := by simp [WeilReal.pos, norm_toWeil, norm_exp, add_conj]
  have phase (s) : WeilReal.phase (toWeil (expUnit s)) = exp s / ‖exp s‖ := congr($(re_add_im _) / ofReal $(norm_toWeil (expUnit s)))
  intro χ μ k
  induction k with
  | one β => exact ⟨{(w / 2 + β * I, w / 2 + β * I)}, by simp, fun s => by simp [pos, exponentialCharacter₃, ← exp_add]; ring_nf⟩
  | sign β => exact ⟨{(w / 2 + β * I, w / 2 + β * I)}, by simp, fun s => by simp [pos, phase, exponentialCharacter₃, ← exp_add]; ring_nf⟩
  | @induced β n =>
    refine ⟨{((w + n) / 2 + β * I, (w - n) / 2 + β * I), ((w - n) / 2 + β * I, (w + n) / 2 + β * I)}, ?_, fun s => ?_⟩
    · simp only [Multiset.insert_eq_cons, Multiset.forall_mem_cons, Multiset.mem_singleton, forall_eq]
      exact ⟨⟨by simp; ring, n, by push_cast; ring⟩, by simp; ring, -n, by push_cast; ring⟩
    · simp only [pos, phase, two_re_pow, mul_add (exp _), ← exp_add]; simp [exponentialCharacter₃]; ring_nf
  | zero => exact ⟨0, by simp⟩
  | add _ _ a b =>
    obtain ⟨⟨X, a, e⟩, Y, b, e'⟩ := And.intro a b
    exact ⟨X + Y, fun p m => (Multiset.mem_add.1 m).elim (a p) (b p), fun s => by rw [Pi.add_apply, mul_add (exp _), e, e']; simp⟩

theorem occurs_gauss : Occurs S ι 1 (1, 0) ∧ Occurs S ι 1 (0, 1) := by
  have := S.ground.large
  obtain ⟨π, real, places⟩ := S.exists_elliptic LemniscatePointCount.curve_ne
  have colour := trace_mem_colours π (by simp [real])
  have det := Consequences.forall_of_places S.T π (C := {x | x.1.det = 1}) (isClosed_eq (by fun_prop) continuous_const)
    (places.mono fun _ h => h.mono fun _ => And.left)
  have trace : ∀ᶠ p in cofinite, ∀ z, S.T.InClass p z → (π z).1.trace = frobTrace LemniscatePointCount.curve p / √p := by
    filter_upwards [places, unramified S.T (periodic_of_mem colour)] with p h le z c
    obtain ⟨v, h, c'⟩ := (h.and (ae_inClass S.T p)).exists
    obtain ⟨g, m⟩ := exists_conj c' c
    exact (eq_of_mem_kernel (le m)).trans ((colour.choose_spec.1.map_conj ..).trans h.2)
  have this (p) : ∃ z, S.T.InClass p z ∧ ((∃ z, S.T.InClass p z ∧ LanglandsGroupTheory.IsFrobenius S.E.toCover p z) → LanglandsGroupTheory.IsFrobenius S.E.toCover p z) := by
    have : S.T.InClass p (S.T.cls p) := ⟨1, by simp⟩
    grind
  choose Fr cls frob using this
  have value := LemniscatePointCount.trace_infinity (Λ := ⟨.univ, by simp, Fr, fun p => pos_of_inClass (cls p), ι.comp toWeil, inf.pos_toWeil⟩)
    ⟨ι, inf.completes (S.eventually_inClass.mono frob), rfl⟩ det (trace.mono fun p h => h _ (cls p))
  have own : HasExponents ι 1 (fun z => (π z).1.trace) {(1, 0), (0, 1)} := by
    refine ⟨by simpa using ⟨⟨1, by simp⟩, -1, by simp⟩, fun s => ?_⟩
    rw [scale_infinity inf, show (π (ι (toWeil _))).1.trace = _ from value _, coe_expUnit, ← pow_one (exp s / _), two_re_pow]
    simp [exponentialCharacter₃, mul_add (exp _), ← exp_add, -exp_conj]; ring_nf
  obtain ⟨v, system, tate⟩ := exists_tate LemniscatePointCount.curve_ne
  obtain ⟨u, ψ, rest, pair⟩ := exists_pair S (w := 1) (isChar_of_mem colour) (periodic_of_mem colour) (mem_motives system) <| eventually_frobs.2 <| by
    filter_upwards [trace, tate] with p trace tate z c
    rw [trace z c, tate _ (isFrobMod_of_inClass c), scale_apply, size, pos_of_inClass c, Real.exp_half]
    simp [Real.exp_log (Nat.cast_pos.2 p.2.pos), mul_div_cancel₀, p.2.ne_zero]
  obtain ⟨X, e⟩ := exists_exponents inf rest 1
  constructor <;> exact ⟨_, _, _, pair, own.add e, by simp⟩

theorem occurs_nat (i j : ℕ) : Occurs S ι (i + j) (i, j) := by
  induction j with
  | succ j ih => simpa using! ih.add (occurs_gauss inf).2
  | zero =>
    induction i with
    | zero => exact ⟨_, _, _, .tate S 0, hasExponents_tate inf 0, by simp⟩
    | succ i ih => simpa using ih.add (occurs_gauss inf).1

end FiniteCoverTheory.Converse.Sides
