import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Chart.Newton
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Contraction
import Gln.GaussianModel.ArthurParameters.BottSamelson.Birkhoff
import Gln.GaussianModel.Ramanujan.Tube.WittVectors.SquareZero

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier
open Matrix Cartan Word Chevalley Ground
open scoped MatrixGroups LaurentSeries PowerSeries
variable {ι n R T : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground}
  [CommRing R] [Algebra 𝔊.k R] [IsReduced R] [CommRing T] [Algebra 𝔊.k T] {w : List C.Node} {𝔖 : Setup G 𝔊 w}
open RamanujanBound Filter

namespace Lifting

theorem witt_mul {I : Ideal R} {x y : 𝔊.W R} (m : x ∈ Witt.ideal _ I) (p : x.res = 0) (q : y.res = 0) :
    ∃ z ∈ RingHom.ker Witt.res ⊓ Witt.ideal _ I, Witt.ϖ _ * z = x * y := by
  have s : Witt.Step (𝔊.ι R) ((Witt.frob (𝔊.ι R) 1).comp (𝔊.ι R)) 0 := fun _ => rfl
  let z : 𝔊.W R := ⟨fun i => i.casesOn 0 (s.δ x * s.δ y).coeff⟩
  refine ⟨z, ⟨rfl, Witt.mem_ideal.2 fun i => ?_⟩, Witt.map_injective s ((injective_iff_map_eq_zero _).2 fun _ h => IsNilpotent.eq_zero ⟨_, h⟩) ?_⟩
  · cases i; exacts [zero_mem I, Witt.mem_ideal.1 (Ideal.mul_mem_right _ _ (s.δ_mem m)) _]
  · change s.φ _ = s.φ _
    rw [map_mul, map_mul, Witt.map_ϖ, ← s.ϖ_mul_δ p, ← s.ϖ_mul_δ q, ← s.ϖ_mul_δ (x := z) rfl, show s.δ z = s.δ x * s.δ y by ext; simp [z]]; ring

def errors (a : R →ₐ[𝔊.k] T) : Ideal (𝔊.Δ R) := RingHom.ker Δ.trunc ⊓ RingHom.ker (Δ.map a)

theorem errors_sq (a : R →ₐ[𝔊.k] T) : errors a * errors a ≤ .span {𝔊.t R ^ 𝔊.r} * errors a := Ideal.mul_le.2 fun x p y q => by
  rw [← Δ.sum_repr x, ← Δ.sum_repr y, Finset.sum_mul_sum]
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  obtain ⟨z, ⟨r : _ = 0, m⟩, e⟩ := witt_mul (I := RingHom.ker a) (x := (𝔊.basis R).repr x i) (y := (𝔊.basis R).repr y j)
    (Witt.mem_ideal.2 fun l => by simpa using! congr(($(p.2.out)).digit (i, l))) (x.trunc_eq_zero.1 p.1 i) (y.trunc_eq_zero.1 q.1 j)
  refine Ideal.mem_of_dvd _ ?_ (Ideal.mul_mem_mul (Ideal.mem_span_singleton.2 associated_t.dvd) (s := algebraMap _ _ z) ⟨by simp [r], ?_⟩)
  · rw [mul_mul_mul_comm, ← map_mul, e, map_mul]; exact dvd_mul_right ..
  · simp [show wittMapAlgHom a z = 0 from Witt.ext (funext (Witt.mem_ideal.1 m))]

theorem witt_series (a : ℕ → 𝔊.W R) : ∃ y : ℕ → 𝔊.W R, ∀ i, y i = a i + Witt.ϖ _ * y (i + 1) := by
  choose y h using fun i => Witt.exists_limit (x := fun N => ∑ j ∈ .range N, Witt.ϖ _ ^ j * a (i + j)) fun N =>
    Witt.mem_tail_of_dvd (by simp [Finset.sum_range_succ])
  refine ⟨y, fun i => Witt.eq_of_tail fun N => ?_⟩
  convert sub_mem (Ideal.mul_mem_left _ (Witt.ϖ _) (h (i + 1) N)) (Witt.tail_anti N.le_succ (h i (N + 1))) using 1
  simp only [Finset.sum_range_succ', mul_sub, Finset.mul_sum]; ring_nf

theorem complete {x : ℕ → 𝔊.Δ R} (h : ∀ i, 𝔊.t R ^ i ∣ x (i + 1) - x i) : ∃ y, ∀ i, 𝔊.t R ^ i ∣ y - x i := by
  have far {i j} (l : i ≤ j) : 𝔊.t R ^ i ∣ x j - x i := by
    induction l with
    | refl => simp
    | step l ih => simpa using ((pow_dvd_pow _ l).trans (h _)).add ih
  choose a e using fun i => ((associated_t.pow_pow (n := i)).symm.dvd.trans (pow_mul ..).symm.dvd).trans (far (Nat.mul_le_mul_left 𝔊.r i.le_succ))
  choose y f using fun l => witt_series fun i => (𝔊.basis R).repr (a i) l
  let Y (i) := ∑ l, algebraMap _ _ (y l i) * 𝔊.t R ^ l.1
  have this (i) : x 0 + Y 0 = x (𝔊.r * i) + algebraMap _ _ (Witt.ϖ (𝔊.ι R)) ^ i * Y i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have : Y i = a i + algebraMap _ _ (Witt.ϖ (𝔊.ι R)) * Y (i + 1) := by
        simp only [Y, f _ i, map_add, add_mul, Finset.sum_add_distrib, Δ.sum_repr, Finset.mul_sum, map_mul, mul_assoc]
      rw [ih, this]; linear_combination -e i
  refine ⟨x 0 + Y 0, fun i => ?_⟩
  rw [this i, add_sub_right_comm]
  exact (far (Nat.le_mul_of_pos_left _ (NeZero.pos _))).add ((pow_dvd_pow_of_dvd ((dvd_pow_self _ (NeZero.ne _)).trans associated_t.dvd) _).mul_right _)

theorem eq_zero {x : 𝔊.Δ T} (h : ∀ i, 𝔊.t T ^ i ∣ x) : x = 0 := by_contra fun ne => (x.finiteMultiplicity ne).elim fun _ no => no (h _)

theorem separated {x : 𝔊.L R} (h : ∀ i : ℕ, x ∈ (𝔊.disc R).pow i) : x = 0 := by
  obtain ⟨x, rfl⟩ : ∃ d : 𝔊.Δ R, algebraMap _ _ d = x := by simpa using (Disc.mem_pow _).1 (h 0)
  rw [eq_zero fun i => (Disc.map_mem_iff _ i).1 (h i), map_zero]

theorem exists_limit {a : R →ₐ[𝔊.k] T} (x : ℕ → 𝔊.L R) (h : ∀ i : ℕ, x (i + 1) - x i ∈ (𝔊.disc R).times (errors a) i) :
    ∃ y, y - x 0 ∈ (𝔊.disc R).times (errors a) 0 ∧ ∀ i : ℕ, y - x i ∈ (𝔊.disc R).pow i := by
  choose d m e using fun i => Disc.mem_times.1 (h i)
  obtain ⟨y, h⟩ := complete (x := fun N => ∑ i ∈ .range N, 𝔊.t R ^ i * d i) (by simp [Finset.sum_range_succ])
  simp only [errors, Ideal.mem_inf, RingHom.mem_ker] at m
  refine ⟨x 0 + algebraMap _ _ y, Disc.mem_times.2 ⟨y, ⟨?_, eq_zero fun i => by simpa [m] using map_dvd (Δ.map a) (h i)⟩, by simp⟩, fun i => ?_⟩
  · have := map_dvd Δ.trunc (h 𝔊.r)
    rw [map_pow, Δ.trunc_t, ← map_pow, Ideal.Quotient.mk_singleton_self] at this
    simpa [m] using this
  · convert ((𝔊.disc R).map_mem_iff i).2 (h i)
    simp at e
    simp [e, Finset.sum_range_sub x, -Finset.sum_sub_distrib]; ring

variable (𝔊) in
def start (x : R⸨X⸩) : 𝔊.L R := ∑ j ∈ .range 𝔊.r, ((𝔊.disc R).τ ^ (-j : ℤ)).1 * algebraMap _ _ (Δ.teich 𝔊 (x.coeff (-j)))

theorem double_zpow (j : ℤ) (y : both R 𝔊) : ((double R 𝔊).τ ^ j).1 * algebraMap _ _ y =
    (((𝔊.disc R).τ ^ j).1 * algebraMap _ _ y.1.1, ((loop R).τ ^ j).1 * algebraMap _ _ y.1.2) :=
  Prod.ext (congrArg (· * _) (hom_fst.maps.zpow _)) (congrArg (· * _) (hom_snd.maps.zpow _))

theorem inl_mem {x : 𝔊.L R} {j} : (x, 0) ∈ (double R 𝔊).pow j ↔ x ∈ (𝔊.disc R).times (RingHom.ker Δ.trunc) j := by
  simp only [Disc.mem_pow, Disc.mem_times, double_zpow, Prod.mk.injEq, Units.mul_right_eq_zero, map_eq_zero_iff _ (loop R).injective]
  exact ⟨fun ⟨y, e, z⟩ => ⟨_, y.2.trans (congrArg (Ideal.Quotient.mk _) z), e⟩, fun ⟨y, m, e⟩ => ⟨⟨(y, 0), m⟩, e, rfl⟩⟩

variable {x : R⸨X⸩} {c : ℕ} (b : x ∈ (loop R).pow (-c))
include b

theorem start_mem (l : c < 𝔊.r) (z : ∀ j > 0, x.coeff j = 0) : (start 𝔊 x, x) ∈ (double R 𝔊).pow (-c) := by
  let y (j : ℕ) : both R 𝔊 := ⟨(Δ.teich 𝔊 (x.coeff (-j)), .C (x.coeff (-j))), Δ.trunc_teich _⟩
  refine Set.mem_of_eq_of_mem ?_ (((double R 𝔊).pow (-c)).sum_mem (t := .range 𝔊.r)
    (f := fun j : ℕ => ((double R 𝔊).τ ^ (-j : ℤ)).1 * algebraMap _ _ (y j)) fun j _ => ?_)
  · simp only [double_zpow, ← prod_mk_sum]
    refine congrArg (Prod.mk _) (HahnSeries.ext (funext fun i => ?_))
    simp only [HahnSeries.coeff_sum, Loop.coeff_τ_mul]
    obtain h | h := lt_or_ge 0 i
    · exact (z i h).trans (Finset.sum_eq_zero fun j _ => by simp [y, HahnSeries.coeff_single]; omega).symm
    obtain ⟨i, rfl⟩ := Int.exists_eq_neg_ofNat h
    rw [Finset.sum_eq_single i (fun j _ _ => by simp [y, HahnSeries.coeff_single]; omega) fun h => by
      simp at h; simp [y, Loop.mem_pow.1 b (-i) (by omega)]]
    simp [y]
  obtain h | h := le_or_gt j c
  · exact Disc.mul_mem _ ((double R 𝔊).zpow_mem (-j)) ((double R 𝔊).map_mem (y j))
  · rw [show y j = 0 from Subtype.ext (by simp [y, Loop.mem_pow.1 b (-j) (by omega)]), map_zero, mul_zero]; exact zero_mem _

theorem start_sub {y : R⸨X⸩} (b' : y ∈ (loop R).pow (-c)) {a : R →ₐ[𝔊.k] T} (e : Loop.map a x = Loop.map (a : R →+* T) y) :
    start 𝔊 x - start 𝔊 y ∈ (𝔊.disc R).times (RingHom.ker (Δ.map a)) (-c) := by
  simp only [start, ← Finset.sum_sub_distrib, ← mul_sub, ← map_sub]
  refine sum_mem fun j _ => ?_
  obtain h | h := le_or_gt j c
  · exact Disc.times_anti (j := -j) ⟨_, by simpa [sub_eq_zero] using congr(Δ.teich 𝔊 (($e).coeff (-j))), rfl⟩
  · simp [Loop.mem_pow.1 b (-j) (by omega), Loop.mem_pow.1 b' (-j) (by omega)]

omit b in
theorem start_one : (1 : Matrix n n R⸨X⸩).map (start 𝔊) = 1 := Matrix.map_one _ (by simp [start]) <| by
  rw [start, Finset.sum_eq_single 0 (by simp +contextual) (by simp [NeZero.ne 𝔊.r])]; simp

end Lifting
open Lifting

variable (G) in
def IsLift (p : GL n R⸨X⸩) (β : GL n (𝔊.L R)) : Prop := ∀ a b (i : ℕ), β a b - G.newton^[i + 1] (p.1.map (start 𝔊)) a b ∈ (𝔊.disc R).pow i

variable {p : GL n R⸨X⸩} {β β' : GL n (𝔊.L R)}

theorem IsLift.unique (h : IsLift G p β) (h' : IsLift G p β') : β = β' := by
  ext a b; exact sub_eq_zero.1 (separated fun i => by simpa using sub_mem (h a b i) (h' a b i))

theorem IsLift.map [IsReduced T] (h : IsLift G p β) (f : R →ₐ[𝔊.k] T) : IsLift G (.map (Loop.map f) p) (𝔊.map f β) := fun a b i => by
  rw [show (GeneralLinearGroup.map (Loop.map f) p).1.map (start 𝔊) = (p.1.map (start 𝔊)).map (L.map f) by
    ext; simp only [map_apply, start, map_sum, map_mul, (maps f).zpow]; simp, ← (G.map_newton (L.map f)).iterate_right]
  simpa using! (maps f).mem_pow (h a b i)

variable (G) in
structure Lifting.Small (φ : R →ₐ[𝔊.k] T) (c : ℕ) (p : GL n R⸨X⸩) : Prop where
  lt : c < 𝔊.r
  minus : p ∈ G.NegativeUnipotentIwahori R
  bounded : (loop R).Bounded c p
  one : GeneralLinearGroup.map (Loop.map (φ : R →+* T)) p = 1

namespace Lifting.Small
variable {φ : R →ₐ[𝔊.k] T} {c : ℕ} (h : Small G φ c p) (x y : n)
include h

theorem mem : of (fun x y => (p.1.map (start 𝔊) x y, p x y)) x y ∈ (double R 𝔊).pow (-c) := start_mem (h.bounded x y) h.lt fun j l => by
  simpa [one_apply, apply_ite (HahnSeries.coeff · j), l.ne'] using h.minus.2 x y j (by split <;> omega)

theorem low : p.1.map (start 𝔊) x y ∈ (𝔊.disc R).pow (-c) := (hom_fst.maps.mem_pow (h.mem x y) :)

theorem cong : (p.1.map (start 𝔊) - 1) x y ∈ (𝔊.disc R).times (RingHom.ker (Δ.map φ)) (-c) := by
  rw [← start_one]
  exact start_sub (h.bounded x y) (((within_of_mem (one_mem (G.I (loop R)))).mono c.zero_le).1 x y) (by simpa [one_apply] using congr($(h.one) x y))

end Lifting.Small

theorem Lifting.ev_pair {A B : Type} [CommRing A] [CommRing B] (X : Matrix n n A) (Y : Matrix n n B) (P) : ev (of fun a b => (X a b, Y a b)) P = (ev X P, ev Y P) :=
  Prod.ext (map_ev (.fst A B) _ P) (map_ev (.snd A B) _ P)

theorem Lifting.first (c : ℕ) {P} (m : P ∈ G.ideal) : ∀ᶠ j : ℕ in atTop, ∀ {𝔊 : Ground} {R T : Type} [CommRing R] [Algebra 𝔊.k R] [IsReduced R] [CommRing T]
    [Algebra 𝔊.k T] {φ : R →ₐ[𝔊.k] T} {p}, Small G φ c p → ev (p.1.map (start 𝔊)) P ∈ (𝔊.disc R).times (errors φ) (-j) := by
  have vertex : P ∈ Ideal.span (.range fun x : n × n => (generic n - 1) x.1 x.2) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← ev_generic (Ideal.Quotient.mk _)]
    convert G.mem_scheme.1 (one_mem _) P m
    ext a b
    exact (Ideal.Quotient.eq.2 (Ideal.subset_span (Set.mem_range_self (f := fun x : n × n => (generic n - 1) x.1 x.2) (a, b)))).trans
      congr($(Matrix.map_one (Ideal.Quotient.mk _) (RingHom.map_zero _) (RingHom.map_one _)) a b)
  obtain ⟨j, pole, span⟩ := ((Newton.bounded c P).and (Newton.of_span c vertex)).exists
  filter_upwards [eventually_ge_atTop (c + j)] with e l 𝔊 R T _ _ _ _ _ φ p h
  have := pole (D := double R 𝔊) h.mem
  rw [ev_pair, G.mem_scheme.1 h.minus.1 P m, inl_mem] at this
  exact Disc.times_inf (Disc.times_anti this)
    (Disc.times_anti (span (j := -c) h.low (Set.forall_mem_range.2 fun x => by simpa [generic, one_apply] using h.cong x.1 x.2)))

variable (G) in
theorem Lifting.solve (c : ℕ) : ∃ f : ℕ, ∀ {𝔊 : Ground} {R T : Type} [CommRing R] [Algebra 𝔊.k R] [IsReduced R] [CommRing T] [Algebra 𝔊.k T]
    {φ : R →ₐ[𝔊.k] T} {p}, Small G φ c p → f ≤ 𝔊.r → ∃ Y : Matrix n n (𝔊.L R), G.ideal ≤ RingHom.ker (ev Y) ∧
      (∀ a b, Y a b - p.1.map (start 𝔊) a b ∈ (𝔊.disc R).times (errors φ) (-(c + f : ℕ))) ∧
        ∀ a b (i : ℕ), Y a b - G.newton^[i + 1] (p.1.map (start 𝔊)) a b ∈ (𝔊.disc R).pow i := by
  obtain ⟨s, span : Ideal.span _ = _⟩ := IsNoetherian.noetherian G.ideal
  obtain ⟨j, first⟩ := (s.eventually_all.2 fun P m => first c (span.le (Ideal.subset_span m))).exists
  obtain ⟨f, steps⟩ := Newton.steps span c j
  refine ⟨f, fun {𝔊 R T _ _ _ _ _ φ p} m l => ?_⟩
  have low := m.low
  obtain ⟨near, h⟩ := steps (D := 𝔊.disc R) (errors_sq φ) l low fun P h => first P h m
  generalize p.1.map (start 𝔊) = X at low near h
  choose Y small lim using fun a b => exists_limit (fun i => G.newton^[i + 1] X a b) fun i => (h i).2 a b
  replace small (a b) : Y a b - X a b ∈ (𝔊.disc R).times (errors φ) (-(c + f : ℕ)) := by
    rw [← sub_add_sub_cancel _ (G.newton X a b)]; exact add_mem (Disc.times_anti (small a b)) (Disc.times_anti (near a b))
  refine ⟨Y, span.ge.trans (Ideal.span_le.2 fun P mP => separated fun i => ?_), small, lim⟩
  obtain ⟨d, cont⟩ := Newton.continuous (c := c + f) (Y := Y) (fun a b => by
    rw [← sub_add_cancel (Y a b) (X a b)]; exact add_mem (Disc.times_le (small a b)) (Disc.pow_anti _ (by omega) (low a b))) lim P
  rw [← sub_add_cancel (ev Y P) (ev (G.newton^[i + d + 1] X) P)]
  exact add_mem (Disc.pow_anti _ (by omega) (cont (i + d))) (Disc.pow_anti _ (by omega) ((h (i + d)).1 P mP))

variable (G) in
theorem Lifting.close (c : ℕ) : ∃ e, ∀ {𝔊 : Ground} {R : Type} [CommRing R] [Algebra 𝔊.k R] [IsReduced R] {Y : Matrix n n (𝔊.L R)} {p : GL n R⸨X⸩},
    G.ideal ≤ RingHom.ker (ev Y) → p ∈ G.scheme _ → (∀ a b, (Y a b, p a b) ∈ (double R 𝔊).pow (-c)) → ∃ β, β.1 = Y ∧ Close G 𝔊 e β p := by
  obtain ⟨g, adj⟩ := (eventually_all.2 fun a => eventually_all.2 fun b => Newton.bounded c ((generic n).adjugate a b)).exists
  refine ⟨c + g, fun {𝔊 R _ _ _ Y p} z m bound => ?_⟩
  obtain ⟨γ, scheme, eq⟩ := G.exists_of_ev (X := of fun a b => (Y a b, p a b)) fun P h => by
    rw [RingHom.mem_ker, ev_pair, G.mem_scheme.1 m P h, RingHom.mem_ker.1 (z h)]; rfl
  replace bound : (double R 𝔊).Bounded c γ := by simpa [Disc.Bounded, eq]
  refine ⟨.map (.fst ..) γ, by ext; simp [eq], γ, scheme, ⟨fun a b => Disc.pow_anti _ (by omega) (bound a b),
    fun a b => Disc.pow_anti _ (k := -g) (by omega) ?_⟩, rfl, by ext a b : 2; simp [eq]⟩
  rw [inv_eq_adjugate (G.det_eq_one scheme), ← map_generic γ.1]
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_adjugate, RingHom.mapMatrix_apply, map_apply]; exact adj a b bound

theorem Lifting.cong {φ : R →ₐ[𝔊.k] T} {e : ℕ} (this : ∀ a b, β a b - (1 : Matrix n n _) a b ∈ (𝔊.disc R).times (RingHom.ker (Δ.map φ)) (-e)) : Cong φ e β 1 := by
  choose A z q using fun a b => Disc.mem_times.1 (this a b)
  refine ⟨of A + 𝔊.t R ^ e • 1, 𝔊.t R ^ e • 1, ?_, ?_, ?_⟩ <;> ext a b
  · have := q a b
    rw [_root_.zpow_neg, Units.inv_mul_eq_iff_eq_mul] at this
    simp [this, one_apply, mul_sub, apply_ite (algebraMap (𝔊.Δ R) (𝔊.L R))]
  · by_cases h : a = b <;> simp [h]
  · simp [RingHom.mem_ker.1 (z a b)]

variable (G) in
theorem exists_isLift (c : ℕ) : ∃ N, ∀ {𝔊 : Ground} {R T : Type} [CommRing R] [Algebra 𝔊.k R] [IsReduced R] [CommRing T] [Algebra 𝔊.k T]
    (a : R →ₐ[𝔊.k] T) {e p}, N ≤ e → e ≤ 𝔊.r → p ∈ G.NegativeUnipotentIwahori R → (loop R).Bounded c p → GeneralLinearGroup.map (Loop.map (a : R →+* T)) p = 1 →
      ∃ β, IsLift G p β ∧ Close G 𝔊 e β p ∧ Cong a e β 1 := by
  obtain ⟨f, solve⟩ := solve G c
  obtain ⟨g, close⟩ := close G (c + f)
  refine ⟨c + f + g + 1, fun {𝔊 R T} _ _ _ _ _ φ e p l l' m b one => ?_⟩
  have h : Small G φ c p := ⟨by omega, m, b, one⟩
  obtain ⟨Y, z, small, lim⟩ := solve h (by omega)
  obtain ⟨β, rfl, close⟩ := close z m.1 fun a b => by
    simpa using add_mem (inl_mem.2 ((small a b).imp fun _ => And.imp_left And.left)) (Disc.pow_anti _ (by omega) (h.mem a b))
  refine ⟨β, lim, close.mono (by omega), cong fun a b => ?_⟩
  rw [← sub_add_sub_cancel _ (p.1.map (start 𝔊) a b)]
  exact add_mem (Disc.times_anti (j := -(c + f : ℕ)) ((small a b).imp fun _ => And.imp_left And.right)) (Disc.times_anti (h.cong a b))

end ArthurParameters.Carrier
