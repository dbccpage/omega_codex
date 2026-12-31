import Gln.GaussianModel.Arakelov.Digits.FormMatrices
import Mathlib.RingTheory.MvPowerSeries.Trunc
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Smooth.AdicCompletion

noncomputable section
namespace Arakelov.Digit
open Finset Filter MvPowerSeries TensorProduct
variable {k R R' L I : Type} [CommRing k] [CommRing R] [CommRing R'] [CommRing L] {d t : ℕ} {u : I → ℕ}

abbrev Series (d : ℕ) (R : Type) := MvPowerSeries (Fin d) R

variable (d t) in
abbrev Mono := {α : Fin d →₀ ℕ // α.degree < t}

instance : Fintype (Mono d t) := (Finsupp.finite_of_degree_lt t).fintype

theorem card_mono_le : Fintype.card (Mono d t) ≤ t ^ d := by
  simpa using Fintype.card_le_of_injective (fun (α : Mono d t) j => (⟨_, (α.1.le_degree j).trans_lt α.2⟩ : Fin t)) fun _ _ e => by ext j; exact congr(($e j).1)

theorem cardHasFewDigits_monomials_of_short {t : I → ℕ} (s : Short u t) : CardHasFewDigits u (Mono d <| t ·) := ⟨(s.hasFewDigits_of_short.pow d).mono fun _ => card_mono_le⟩

def high (t : ℕ) : Ideal (Series d R) where
  carrier := {f | t ≤ f.order}
  zero_mem' := by simp
  add_mem' a b := (le_min a b).trans min_order_le_add
  smul_mem' _ _ h := (le_add_left h).trans le_order_mul

variable {f g : Series d R}

theorem mem_high : f ∈ high t ↔ ∀ α, α.degree < t → coeff α f = 0 := ⟨fun h _ l => coeff_of_lt_order ((Nat.cast_lt.2 l).trans_le h), nat_le_order⟩

theorem mem_high_one : f ∈ high 1 ↔ constantCoeff f = 0 := by simp [mem_high, Finsupp.degree_eq_zero_iff]

@[simp] theorem high_zero : (high 0 : Ideal (Series d R)) = ⊤ := by ext; simp [mem_high]

theorem high_anti {s} (l : s ≤ t) (h : f ∈ high t) : f ∈ high s := le_trans (α := ℕ∞) (Nat.cast_le.2 l) h

theorem mul_mem_high {s} (h : f ∈ high s) (k : g ∈ high t) : f * g ∈ high (s + t) := (add_le_add h k).trans le_order_mul

theorem high_pow : (high 1 : Ideal (Series d R)) ^ t ≤ high t := by
  induction t with | zero => simp | succ t ih => exact Ideal.mul_le.2 fun _ a _ b => mul_mem_high (ih a) b

theorem eq_of_high (h : ∀ t, f - g ∈ high t) : f = g := ext fun α => by simpa [sub_eq_zero] using mem_high.1 (h _) α (Nat.lt_succ_self _)

theorem sub_trunc (f : Series d R) (t) : f - f.truncTotal t ∈ high t := mem_high.2 fun α l => by simp [coeff_truncTotal _ l]

theorem eval_mem {p : MvPolynomial (Fin d) R} (h : (p : Series d R) ∈ high t) (q : R →+* L) {ζ} {N : Ideal L} (m : ∀ j, ζ j ∈ N) : p.eval₂Hom q ζ ∈ N ^ t := by
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
  refine sum_mem fun α z => Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (le_of_not_gt (mt (mem_high.1 h α) (by simpa using z))) ?_)
  rw [Finsupp.degree_eq_sum, ← prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun j _ => Ideal.pow_mem_pow (m j) _

theorem exists_eval (q : R →+* L) {ζ : Fin d → L} {N : Ideal L} (m : ∀ j, ζ j ∈ N) (nil : N ^ t = ⊥) :
    ∃ ev : Series d R →+* L, ∀ (f : Series d R) (p : MvPolynomial (Fin d) R), f - p ∈ high t → ev f = p.eval₂Hom q ζ := by
  let φ := (Ideal.Quotient.mk (high t : Ideal (Series d R))).comp MvPolynomial.coeToMvPowerSeries.ringHom
  have onto : Function.Surjective φ := Ideal.Quotient.mk_surjective.forall.2 fun f => ⟨_, (Ideal.Quotient.eq.2 (sub_trunc f t)).symm⟩
  exact ⟨(φ.liftOfSurjective onto ⟨MvPolynomial.eval₂Hom q ζ, fun _ h => nil.le (eval_mem (Ideal.Quotient.eq_zero_iff_mem.1 h) q m)⟩).comp (Ideal.Quotient.mk _),
    fun f p h => by rw [RingHom.comp_apply, Ideal.Quotient.eq.2 h]; exact φ.liftOfSurjective_comp_apply ..⟩

theorem high_nil : (high 1).map (Ideal.Quotient.mk (high t : Ideal (Series d R))) ^ t = ⊥ := by rw [← Ideal.map_pow]; exact Ideal.map_mk_eq_bot_of_le high_pow

theorem exists_swap (θ : R →+* Series d R) : ∃ σ : Series d R →+* Series d R, ∀ t (f : Series d R) (p : MvPolynomial (Fin d) R), f - p ∈ high t → σ f - p.eval₂Hom θ (-X ·) ∈ high t := by
  let σ (f : Series d R) : Series d R := fun α => coeff α ((f.truncTotal (α.degree + 1)).eval₂Hom θ (-X ·))
  have key {t} {f : Series d R} {p : MvPolynomial (Fin d) R} (h : f - p ∈ high t) : σ f - p.eval₂Hom θ (-X ·) ∈ high t := mem_high.2 fun α l => by
    have := eval_mem (p := f.truncTotal (α.degree + 1) - p) (N := high 1) (ζ := (-X ·)) (t := α.degree + 1) (by
      rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sub]; simpa using sub_mem (high_anti l h) (sub_trunc f _)) θ (by simp [mem_high_one])
    simpa only [map_sub] using! mem_high.1 (high_pow this) α (by simp)
  have lim {f g : Series d R} (h : ∀ t, ∃ p : MvPolynomial (Fin d) R, f - p ∈ high t ∧ g - p.eval₂Hom θ (-X ·) ∈ high t) : σ f = g :=
    eq_of_high fun t => have ⟨_, a, b⟩ := h t; by simpa using sub_mem (key a) b
  refine ⟨.mk' ⟨⟨σ, lim fun _ => ⟨1, by simp⟩⟩, fun f g => lim fun t => ⟨f.truncTotal t * g.truncTotal t, ?_⟩⟩ fun f g => lim fun t => ⟨f.truncTotal t + g.truncTotal t, ?_⟩, @key⟩
  · rw [map_mul, MvPolynomial.coe_mul]
    exact ⟨Ideal.mul_sub_mul_mem _ (sub_trunc ..) (sub_trunc ..), Ideal.mul_sub_mul_mem _ (key (sub_trunc ..)) (key (sub_trunc ..))⟩
  · rw [map_add, MvPolynomial.coe_add, add_sub_add_comm, add_sub_add_comm]
    exact ⟨add_mem (sub_trunc ..) (sub_trunc ..), add_mem (key (sub_trunc ..)) (key (sub_trunc ..))⟩

def Admits (u : I → ℕ) (f : I → Series d R) : Prop :=
  ∀ ⦃J : Type⦄ (e : J → I) (α : J → Fin d →₀ ℕ), Short (u <| e ·) (α · |>.degree) → Digits (u <| e ·) fun j => coeff (α j) (f (e j))

namespace Admits
variable {f g : I → Series d R} {r : I → R}
theorem congr (h : Admits u f) (e : ∀ i, f i = g i) : Admits u g := funext e ▸ h
theorem comp {J : Type} (h : Admits u f) (e : J → I) : Admits (u <| e ·) (f <| e ·) := fun _ _ => h _
theorem unit {u'} (h : Admits u f) (l : Short u' u) (k : Short u u') : Admits u' f := fun _ e α s => (h e α ((k.comp e).trans s)).unit (l.comp e)
theorem add (h : Admits u f) (k : Admits u g) : Admits u fun i => f i + g i := fun _ e α s => (h e α s).add (k e α s)
theorem sub (h : Admits u f) (k : Admits u g) : Admits u fun i => f i - g i := fun _ e α s => (h e α s).sub (k e α s)
theorem map (h : Admits u f) (φ : R →+* R') : Admits u fun i => (f i).map φ := fun _ e α s => (h e α s).map φ

theorem monomial (h : Digits u r) (α : I → Fin d →₀ ℕ) : Admits u fun i => monomial (α i) (r i) :=
  fun _ e _ _ => ((h.comp e).ite (.const 0)).congr fun _ => (coeff_monomial ..).symm

theorem C (h : Digits u r) : Admits (d := d) u fun i => C (r i) := monomial h 0

theorem sum {V : I → Type} [∀ i, Fintype (V i)] [s : CardHasFewDigits u V] {f : ∀ i, V i → Series d R} (h : Admits (I := Σ i, V i) (u ·.1) fun p => f p.1 p.2) :
    Admits u fun i => ∑ v, f i v := fun J e α l =>
  (Digits.univ_sum (f := fun j v => coeff (α j) (f (e j) v)) (h (fun p : Σ j, V (e j) => ⟨_, p.2⟩) _ (l.comp Sigma.fst)) (s.1.comp e)).congr (by simp)

theorem mul (h : Admits u f) (k : Admits u g) : Admits u fun i => f i * g i := fun J e α s => by
  simp only [coeff_mul]
  have le {j} (p : antidiagonal (α j)) : p.1.1.degree + p.1.2.degree = (α j).degree := by rw [← map_add, mem_antidiagonal.1 p.2]
  refine .sum ((h _ _ ((s.comp Sigma.fst).mono fun p => by linarith [le p.2, Nat.zero_le p.2.1.2.degree])).mul
    (k _ _ ((s.comp Sigma.fst).mono fun p => by linarith [le p.2, Nat.zero_le p.2.1.1.degree]))) ((cardHasFewDigits_monomials_of_short (d := d) (s.add (.const 1))).1.mono fun j => ?_)
  rw [← Fintype.card_coe]
  exact Fintype.card_le_of_injective (fun p => ⟨p.1.1, by have := le p; omega⟩) fun p q e => 
    have e : p.1.1 = q.1.1 := congrArg Subtype.val e
    Subtype.ext (Prod.ext e (add_left_cancel ((e ▸ mem_antidiagonal.1 p.2).trans (mem_antidiagonal.1 q.2).symm)))
end Admits

theorem digits_coeff {B : Set (Series d R)} (fin : B.Finite) (split : ∀ b ∈ B, ∃ w : Fin d → Algebra.adjoin R B, b = ∑ j, X j * (w j).1)
    {θ : L →+* Series d R} (mem : ∀ r, θ r ∈ Algebra.adjoin R B) {r : I → L} (h : Digits u r) : Admits u fun i => θ (r i) := by
  obtain ⟨S, n, fin', few, h⟩ := h.cost
  choose! w split using split
  have big {f} (m : f ∈ Algebra.adjoin R B) : ∀ᶠ T : Finset R in atTop, ∀ᶠ c in atTop, HasGeneratedWeightLeCost (B ∪ C '' T) f c := by
    refine .mono (p := fun T : Finset R => f ∈ Subring.closure (B ∪ C '' T)) ?_ fun _ h => eventually_atTop.2 ((HasGeneratedWeightLeCost.of_mem_closure h).imp fun _ h _ => h.le)
    induction m using Algebra.adjoin_induction with
    | mem _ m => exact .of_forall fun _ => Subring.subset_closure (.inl m)
    | algebraMap r => exact (eventually_finset_mem_atTop r).mono fun _ m => Subring.subset_closure (.inr ⟨r, m, rfl⟩)
    | add _ _ _ _ a b => exact (a.and b).mono fun _ h => add_mem h.1 h.2
    | mul _ _ _ _ a b => exact (a.and b).mono fun _ h => mul_mem h.1 h.2
  obtain ⟨T, p, q⟩ := ((fin.eventually_all.2 fun b _ => eventually_all.2 fun j => big (w b j).2).and (fin'.eventually_all.2 fun r _ => big (mem r))).exists
  obtain ⟨c, p, q⟩ := ((fin.eventually_all.2 fun b m => eventually_all.2 (p b m)).and (fin'.eventually_all.2 q)).exists
  have step {f n} (h : HasGeneratedWeightLeCost (B ∪ C '' T) f n) : ∃ (r : R) (g : Fin d → Series d R) (a b : ℕ), a + b ≤ n ∧ HasGeneratedWeightLeCost T r a ∧ (∀ j, HasGeneratedWeightLeCost (B ∪ C '' T) (g j) (c * b)) ∧
      f = C r + ∑ j, X j * g j := by
    induction h with
    | zero => exact ⟨0, 0, 0, 0, le_rfl, .zero, fun _ => .zero, by simp⟩
    | one => exact ⟨1, 0, 1, 0, le_rfl, .one, fun _ => .zero, by simp⟩
    | mem m =>
      obtain m | ⟨r, m, rfl⟩ := m
      exacts [⟨0, _, 0, 1, by simp, .zero, by simpa using p _ m, by simpa using split _ m⟩, ⟨r, 0, 2, 0, le_rfl, .mem m, fun _ => .zero, by simp⟩]
    | neg _ p => obtain ⟨r, g, a, b, l, x, y, rfl⟩ := p; exact ⟨-r, -g, a, b, l, x.neg, (y · |>.neg), by simp [add_comm]⟩
    | le _ k p => obtain ⟨r, g, a, b, l, x⟩ := p; exact ⟨r, g, a, b, l.trans k, x⟩
    | add _ _ p q =>
      obtain ⟨r, g, a, b, l, x, y, rfl⟩ := p; obtain ⟨r', g', a', b', l', x', y', rfl⟩ := q
      exact ⟨_, g + g', _, b + b', by omega, x.add x', fun j => mul_add c b b' ▸ (y j).add (y' j), by simp [mul_add, sum_add_distrib]; ring⟩
    | @mul _ f' _ n' _ h p q =>
      obtain ⟨r, g, a, b, l, x, y, rfl⟩ := p; obtain ⟨r', g', a', b', l', x', y', e⟩ := q
      refine ⟨_, fun j => C r * g' j + g j * f', a * a', a * b' + b * n', by nlinarith, x.mul x',
        fun j => (((x.image C fun _ m => .inr ⟨_, m, rfl⟩).mul (y' j)).add ((y j).mul h)).le (by nlinarith), ?_⟩
      simp only [mul_add, sum_add_distrib, mul_left_comm (X _) (C r), ← mul_sum, ← mul_assoc (X _), ← sum_mul, map_mul]
      linear_combination C r * e
  have key (t) : ∀ (α : Fin d →₀ ℕ) f n, α.degree = t → HasGeneratedWeightLeCost (B ∪ C '' T) f n → HasGeneratedWeightLeCost T (coeff α f) ((d * c) ^ t * n) := by
    induction t with
    | zero =>
      intro α f n e h
      obtain ⟨r, g, a, b, l, x, y, rfl⟩ := step h
      simpa [(Finsupp.degree_eq_zero_iff _).1 e] using x.le (by omega)
    | succ t ih =>
      intro α f n e h
      obtain ⟨r, g, a, b, l, x, y, rfl⟩ := step h
      rw [map_add, coeff_C, ite_eq_right (by rintro rfl; simp at e), zero_add, map_sum]
      refine (HasGeneratedWeightLeCost.sum (n := fun _ => (d * c) ^ t * (c * n)) fun j _ => ?_).le (by simp; ring_nf; rfl)
      rw [X, coeff_monomial_mul, one_mul]; split
      next k => exact ih _ _ _ (by rw [← tsub_add_cancel_of_le k] at e; simpa using e) ((y j).le (by gcongr; omega))
      exact HasGeneratedWeightLeCost.zero.le (by simp)
  exact fun J e α s => .cost_digits_of_hasFewDigits T.finite_toSet ((s.pow _).mul ((few.comp e).pow _)) fun j =>
    key _ _ _ _ rfl ((h (e j)).map θ fun r m => (q r m).le (c.le_succ.trans Nat.lt_two_pow_self.le))

variable (R d) in
structure Shift where
  θ : R →+* Series d R
  const (r) : constantCoeff (θ r) = r
  digits {I : Type} {u : I → ℕ} {r} : Digits u r → Admits u fun i => θ (r i)
  back (r) : (exists_swap θ).choose (θ r) = C r

namespace Shift

def swap (θ : R →+* Series d R) := (exists_swap θ).choose

variable {θ : R →+* Series d R}

theorem swap_sub {p : MvPolynomial (Fin d) R} (h : f - p ∈ high t) : swap θ f - p.eval₂Hom θ (-X ·) ∈ high t := (exists_swap θ).choose_spec _ _ _ h
theorem swap_coe (p : MvPolynomial (Fin d) R) : swap θ p = p.eval₂Hom θ (-X ·) := eq_of_high fun _ => swap_sub (by simp)
@[simp] theorem swap_C (r) : swap θ (C r) = θ r := by simpa using swap_coe (θ := θ) (.C r)
@[simp] theorem swap_X (j) : swap θ (X j) = -X j := by simpa using swap_coe (θ := θ) (.X j)
theorem swap_high (h : f ∈ high t) : swap θ f ∈ high t := by simpa using swap_sub (θ := θ) (p := 0) (by simpa)

theorem hom_ext {φ ψ : Series d R →+* Series d R'} (c : ∀ r, φ (C r) = ψ (C r)) (x : ∀ j, φ (X j) = ψ (X j))
    (h : ∀ t, ∀ f ∈ high t, φ f ∈ high t ∧ ψ f ∈ high t) (f) : φ f = ψ f := eq_of_high fun t => by
  have e (p : MvPolynomial (Fin d) R) : φ p = ψ p := by induction p using MvPolynomial.induction_on <;> simp [*]
  simpa [e] using sub_mem (h t _ (sub_trunc f t)).1 (h t _ (sub_trunc f t)).2

variable (T : Shift R d)

abbrev σ := swap T.θ

@[simp] theorem σ_θ (r) : T.σ (T.θ r) = C r := T.back r

@[simp] theorem σ_σ (f) : T.σ (T.σ f) = f := hom_ext (φ := T.σ.comp T.σ) (ψ := .id _) (by simp) (by simp) (fun _ _ h => ⟨swap_high (swap_high h), h⟩) f

theorem sub_sum (f : Series d R) (t) : f - ∑ α : Mono d t, monomial α.1 (coeff α.1 f) ∈ high t := mem_high.2 fun α l => by
  rw [map_sub, map_sum, sum_eq_single ⟨α, l⟩] <;> simp +contextual [coeff_monomial, eq_comm]

theorem σ_digits {f : I → Series d R} (h : Admits u f) : Admits u fun i => T.σ (f i) := fun J e α s => by
  have s' := s.add (.const 1)
  have := cardHasFewDigits_monomials_of_short (d := d) s'
  have l := (s'.comp Sigma.fst).mono fun p : Σ j, Mono d ((α j).degree + 1) => p.2.2.le
  have term (β : Fin d →₀ ℕ) (r) : T.σ (monomial β r) = T.θ r * monomial β ((-1) ^ β.degree) := by
    simp [monomial_eq', Finsupp.prod, neg_pow (X _), prod_mul_distrib, prod_pow_eq_pow_sum, Finsupp.degree_apply]
  refine (Admits.sum (u := (u <| e ·)) (f := fun j (β : Mono d ((α j).degree + 1)) => T.σ (monomial β.1 (coeff β.1 (f (e j)))))
    (((T.digits (h _ _ l)).mul (.monomial (.power _ l) _)).congr fun _ => (term ..).symm) id α s).congr fun j => ?_
  exact .symm (by simpa [sub_eq_zero] using mem_high.1 (swap_high (θ := T.θ) (sub_sum (f (e j)) _)) (α j) (Nat.lt_succ_self _))

theorem exists_tensor [Algebra k R] [Algebra k R'] (lin : ∀ c, T.θ (algebraMap k R c) = algebraMap k _ c) : ∃ T' : Shift (R ⊗[k] R') d,
    ∀ a b, T'.θ (a ⊗ₜ b) = (T.θ a).map (algebraMap R (R ⊗[k] R')) * C (1 ⊗ₜ[k] b) := by
  let θ := (Algebra.TensorProduct.productMap ((mapAlgHom (IsScalarTower.toAlgHom k R (R ⊗[k] R'))).comp ⟨T.θ, lin⟩)
    ((IsScalarTower.toAlgHom k _ _).comp (Algebra.TensorProduct.includeRight (A := R) (B := R')))).toRingHom
  have e (a b) : θ (a ⊗ₜ b) = (T.θ a).map (algebraMap R (R ⊗[k] R')) * C (1 ⊗ₜ[k] b) := rfl
  have up {t} {f : Series d R} (h : f ∈ high t) : f.map (algebraMap R (R ⊗[k] R')) ∈ high t := le_trans h (le_order_map _)
  have comm := hom_ext (φ := (swap θ).comp (map (algebraMap R _))) (ψ := (MvPowerSeries.map (algebraMap R _)).comp T.σ) (by simp [e, ← Algebra.TensorProduct.one_def]) (by simp)
    fun _ _ h => ⟨swap_high (up h), up (swap_high h)⟩
  refine ⟨⟨θ, fun r => ?_, fun h => ?_, fun r => show swap θ _ = _ from ?_⟩, e⟩
  · induction r <;> simp [*, T.const]
  · obtain ⟨V, a, b, few, p, q, k⟩ := h.tensor
    have := CardHasFewDigits.mk few
    simp only [k, map_sum, e]
    exact .sum (((T.digits (digits₁_iff.1 p)).map _).mul (.C ((digits₁_iff.1 q).map Algebra.TensorProduct.includeRight)))
  · simp only [RingHom.comp_apply] at comm
    induction r with
    | add _ _ a b => simp [a, b]
    | tmul a b => rw [e, map_mul, comm]; simp [e, ← map_mul C]

end Shift

variable (k R d) [Algebra k R] in
structure Taylor extends Shift R d where
  z : Fin d → R
  linear (c) : θ (algebraMap k R c) = algebraMap k _ c
  θ_z (j) : θ (z j) = C (z j) + X j
  formula {L : Type} [CommRing L] [Algebra k L] {t : ℕ} (p q : R →ₐ[k] L) {N : Ideal L} : N ^ t = ⊥ → (∀ r, p r - q r ∈ N) →
    ∃ ev : Series d R →+* L, (∀ f ∈ high t, ev f = 0) ∧ ∀ r, ev (θ r) = p r ∧ ev (C r) = q r

section
variable [Algebra k R] {z : Fin d → R} {θ : R →ₐ[k] Series d R} (const' : ∀ r, constantCoeff (θ r) = r) (θz : ∀ j, θ (z j) = C (z j) + X j)
  (unique : ∀ {L : Type} [CommRing L] [Algebra k L] {t : ℕ} (p q : R →ₐ[k] L) {N : Ideal L}, N ^ t = ⊥ → (∀ r, p r - q r ∈ N) → (∀ j, p (z j) = q (z j)) → ∀ r, p r = q r)
include const' θz unique

theorem digits_taylor [Algebra.FiniteType k R] {r : I → R} (h : Digits u r) : Admits u fun i => θ.toRingHom (r i) := by
  let J : Ideal (R ⊗[k] R) := .span (.range fun j => z j ⊗ₜ 1 - 1 ⊗ₜ z j)
  let D := KaehlerDifferential.ideal k R
  have diag (r : R) : r ⊗ₜ 1 - 1 ⊗ₜ r ∈ D := by simp [D]
  obtain ⟨s, one, kill⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (I := D) (N := J) (KaehlerDifferential.ideal_fg k R) le_rfl <|
    (KaehlerDifferential.span_range_eq_ideal k R).ge.trans <| Ideal.span_le.2 <| Set.range_subset_iff.2 fun r => Ideal.Quotient.eq.1 <| .symm <|
      unique ((Ideal.Quotient.mkₐ k (J ⊔ D • D)).comp Algebra.TensorProduct.includeLeft) ((Ideal.Quotient.mkₐ k _).comp Algebra.TensorProduct.includeRight)
        ((Ideal.map_pow ..).symm.trans (Ideal.map_mk_eq_bot_of_le ((sq D).trans_le le_sup_right))) (fun r => Ideal.mem_map_of_mem _ (diag r))
        (fun j => Ideal.Quotient.eq.2 (Ideal.mem_sup_left (Ideal.subset_span ⟨j, rfl⟩))) r
  let Φ := Algebra.TensorProduct.productMap θ (IsScalarTower.toAlgHom k R _)
  have Φe (a b) : Φ (a ⊗ₜ b) = θ a * C b := rfl
  obtain ⟨v, inv⟩ := (isUnit_iff_constantCoeff (φ := Φ s)).2 (by
    have e (s) : constantCoeff (Φ s) = Algebra.TensorProduct.lmul' k s := by induction s <;> simp [*]
    rw [e, sub_eq_zero.1 ((map_sub ..).symm.trans one), map_one]; simp) |>.exists_left_inv
  obtain ⟨G, top⟩ := Algebra.FiniteType.out (R := k) (A := R)
  let B : Set (Series d R) := insert (v - 1) ((fun r => θ r - C r) '' G)
  have mem (r) : θ r ∈ Algebra.adjoin R B := Algebra.adjoin_le (S := ((Algebra.adjoin R B).restrictScalars k).comap θ)
    (fun r m => by simpa using add_mem (Algebra.subset_adjoin (R := R) (s := B) (.inr ⟨r, m, rfl⟩)) (show C r ∈ _ from Subalgebra.algebraMap_mem _ r)) (top.ge trivial)
  have all (s) : v * Φ s ∈ Algebra.adjoin R B := mul_mem (by simpa using add_mem (Algebra.subset_adjoin (R := R) (s := B) (.inl rfl)) (one_mem _)) <| by
    induction s with | tmul a b => exact mul_mem (mem a) (Subalgebra.algebraMap_mem _ b) | add _ _ a b => simpa using add_mem a b
  have split {y} (m : y ∈ D) : ∃ w : Fin d → Algebra.adjoin R B, Φ y = ∑ j, X j * (w j).1 := by
    obtain ⟨c, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 (kill (Submodule.smul_mem_pointwise_smul y s D m))
    refine ⟨fun j => ⟨_, all (c j)⟩, ?_⟩
    rw [← one_mul (Φ y), ← inv, mul_assoc, ← map_mul, ← smul_eq_mul s, ← e, map_sum, mul_sum]
    exact sum_congr rfl fun j _ => by simp [Φe, θz]; ring
  refine digits_coeff (B := B) (Set.toFinite _) ?_ mem h
  rintro _ (rfl | ⟨r, -, rfl⟩)
  · obtain ⟨w, e⟩ := split one
    refine ⟨fun j => w j * ⟨_, all (-1)⟩, ?_⟩
    simp only [MulMemClass.coe_mul, ← mul_assoc (X _), ← sum_mul, ← e, map_sub, map_neg, map_one]
    linear_combination inv
  · simpa [Φe] using split (diag r)

theorem back_taylor (r) : Shift.swap θ.toRingHom (θ r) = C r := eq_of_high fun t => by
  have near {L : Type} [CommRing L] [Algebra k L] (p q : R →ₐ[k] L) (N : Ideal L) (m : ∀ r, p r - q r ∈ N) (e : ∀ j, p (z j) = q (z j)) : p r - q r ∈ N ^ t :=
    Ideal.Quotient.eq.1 (unique ((Ideal.Quotient.mkₐ k (N ^ t)).comp p) ((Ideal.Quotient.mkₐ k _).comp q)
      ((Ideal.map_pow ..).symm.trans (Ideal.map_quotient_self _)) (fun r => Ideal.mem_map_of_mem _ (m r)) (by simp [e]) r)
  obtain ⟨σ, e⟩ : ∃ σ : R →ₐ[k] Series d R, ∀ r, σ r = Shift.swap θ.toRingHom (θ r) :=
    ⟨⟨(Shift.swap θ.toRingHom).comp θ, by simp [MvPowerSeries.algebraMap_apply]⟩, fun _ => rfl⟩
  rw [← e]
  refine high_pow (near σ (IsScalarTower.toAlgHom k R _) (high 1) (fun r => ?_) (by simp [e, θz, MvPowerSeries.algebraMap_apply]))
  have const : θ r - C r ∈ high 1 := by simp [mem_high_one, const']
  simpa [e, MvPowerSeries.algebraMap_apply] using add_mem (Shift.swap_high (θ := θ.toRingHom) const) const
end

theorem nonempty_taylor [Algebra k R] [Algebra.FiniteType k R] {z : Fin d → R} (h : (MvPolynomial.aeval (R := k) z).toRingHom.Etale) : Nonempty (Taylor k R d) := by
  classical
  let P := MvPolynomial (Fin d) k
  let := (MvPolynomial.aeval (R := k) z).toRingHom.toAlgebra
  have : Algebra.Etale P R := h
  have : IsScalarTower k P R := .of_algHom (MvPolynomial.aeval z)
  have unique {L : Type} [CommRing L] [Algebra k L] {t : ℕ} (p q : R →ₐ[k] L) {N : Ideal L} (nil : N ^ t = ⊥) (m : ∀ r, p r - q r ∈ N) (e : ∀ j, p (z j) = q (z j)) (r) :
      p r = q r := by
    let := (q.comp (MvPolynomial.aeval z)).toRingHom.toAlgebra
    exact congr($(Algebra.FormallyUnramified.ext (R := P) N ⟨t, nil⟩ (g₂ := ⟨q, fun _ => rfl⟩)
      (g₁ := ⟨p, AlgHom.congr_fun (φ₁ := p.comp (MvPolynomial.aeval z)) (φ₂ := q.comp (MvPolynomial.aeval z)) (by ext; simp [e])⟩) fun r => Ideal.Quotient.eq.2 (m r)) r)
  obtain ⟨θ, const, θz⟩ : ∃ θ : R →ₐ[k] Series d R, (∀ r, θ r - C r ∈ high 1) ∧ ∀ j, θ (z j) = C (z j) + X j := by
    have lift {L : Type} [CommRing L] [Algebra k L] (N : Ideal L) [IsAdicComplete N L] (q : R →ₐ[k] L) (y : Fin d → N) :
        ∃ θ : R →ₐ[k] L, (∀ r, θ r - q r ∈ N) ∧ ∀ j, θ (z j) = q (z j) + y j := by
      let φ := MvPolynomial.aeval (R := k) fun j => q (z j) + y j
      let := φ.toRingHom.toAlgebra
      have : IsScalarTower k P L := .of_algHom φ
      obtain ⟨θ, e⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (R := P) (I := N) ⟨(Ideal.Quotient.mk N).comp q.toRingHom,
        AlgHom.congr_fun (φ₁ := (Ideal.Quotient.mkₐ k N).comp (q.comp (MvPolynomial.aeval z))) (φ₂ := (Ideal.Quotient.mkₐ k N).comp φ)
          (by ext j; simp [φ, Ideal.Quotient.eq_zero_iff_mem])⟩
      exact ⟨θ.restrictScalars k, fun r => Ideal.Quotient.eq.1 congr($e r), fun j => (congrArg θ (MvPolynomial.aeval_X (R := k) z j)).symm.trans ((θ.commutes (.X j)).trans (MvPolynomial.aeval_X ..))⟩
    obtain ⟨θ, p, q⟩ := lift (.span (.range X)) (IsScalarTower.toAlgHom k R (Series d R)) fun j => ⟨X j, Ideal.subset_span ⟨j, rfl⟩⟩
    exact ⟨θ, fun r => Ideal.span_le.2 (Set.range_subset_iff.2 (by simp [mem_high_one])) (p r), q⟩
  have const' (r) : constantCoeff (θ r) = r := by simpa [mem_high_one, sub_eq_zero] using const r
  refine ⟨⟨⟨θ, const', digits_taylor const' θz unique, back_taylor const' θz unique⟩, z, θ.commutes, θz, fun {L _ _ t} p q N nil m => ?_⟩⟩
  · obtain ⟨ev, e⟩ := exists_eval q.toRingHom (fun j => m (z j)) nil
    have c (r) : ev (C r) = q r := by simpa using e (C r) (.C r)
    have low {f} (h : f ∈ high 1) : ev f ∈ N := by
      rw [e f _ (high_anti t.le_succ (sub_trunc ..)), ← pow_one N]
      exact eval_mem (by simpa using sub_mem h (high_anti t.succ_pos (sub_trunc f _))) _ fun _ => m _
    refine ⟨ev, fun f h => by simpa [h] using e f 0, fun r => ⟨unique ⟨ev.comp θ, by simp [MvPowerSeries.algebraMap_apply, c]⟩ p nil
      (fun r => by simpa [c] using sub_mem (low (const r)) (m r)) (fun j => by simp [θz, c, e (X j) (.X j)]) r, c r⟩⟩

end Arakelov.Digit
