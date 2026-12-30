import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.KunnethDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Kunneth.CousinProblem
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.ResidueField
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BerkovichPoints
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S]
  {f : R →ₐ[ℂ_[p]] S} {Z : Set (Pt p R)} {Z' : Set (Pt p S)} {x : Pt p R} {r ρ ρ' ε : ℝ}
namespace PerfectoidKunneth
open Polynomial
variable {t : AddChar (PInvertedNaturals p) S}

theorem exists_norm {a b : ℝ} (a0 : 0 ≤ a) (l : a < b) : ∃ c : ℂ_[p], a < ‖c‖ ∧ ‖c‖ < b := by
  obtain ⟨d, d1, d2⟩ := exists_between l
  obtain ⟨w, w1⟩ := NormedField.exists_one_lt_norm ℂ_[p]
  have d0 := a0.trans_lt d1
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖w‖ ((one_lt_div d0).2 d2)
  obtain ⟨m, m1, m2⟩ := exists_mem_Ico_zpow (pow_pos d0 n) w1
  obtain ⟨c, e⟩ := IsAlgClosed.exists_pow_nat_eq (w ^ (m + 1)) (n := n) (Nat.pos_of_ne_zero fun z => by simpa [z] using w1.trans hn)
  refine ⟨c, d1.trans (lt_of_pow_lt_pow_left₀ n (norm_nonneg _) ?_), lt_of_pow_lt_pow_left₀ n (a0.trans l.le) ?_⟩ <;> rw [← norm_pow, e, norm_zpow]
  · exact m2
  · grw [zpow_add_one₀ (one_pos.trans w1).ne', m1]; rwa [div_pow, lt_div_iff₀' (by positivity)] at hn

@[local simp] theorem coe_nat (n : ℕ) : (n : PInvertedNaturals p).1 = n := rfl

theorem char_rpow {M : Type} [CommMonoid M] (t : AddChar (PInvertedNaturals p) M) (v : M →* ℝ) (h : ∀ a, 0 ≤ v a) (a : PInvertedNaturals p) : v (t a) = v (t 1) ^ (a.1 : ℝ) := by
  obtain ⟨n, m, e⟩ := a.2
  refine (pow_left_inj₀ (h _) (Real.rpow_nonneg (h _) _) (NeZero.ne (p ^ n))).1 ?_
  rw [← Real.rpow_mul_natCast (h _), show (a.1 : ℝ) * (p ^ n : ℕ) = m from mod_cast congrArg (Rat.cast (K := ℝ)) e, Real.rpow_natCast]
  simp only [← map_pow, ← t.map_nsmul_eq_pow]
  exact congrArg _ (congrArg t (Subtype.ext (by simp [← e, mul_comm])))

variable (t) in
theorem val_char (y : Pt p S) (a : PInvertedNaturals p) : y (t a) = y (t 1) ^ (a.1 : ℝ) := char_rpow t (y : S →* ℝ) y.nonneg a

theorem nonneg_of_mem_exponents {a : ℚ} : a ∈ PInvertedNaturals p → 0 ≤ a := fun ⟨n, m, e⟩ =>
  nonneg_of_mul_nonneg_left (m.cast_nonneg.trans e.ge) (by have := NeZero.ne p; positivity)
theorem ex_coe (a : PInvertedNaturals p) : ex p a = a := dif_pos a.2
theorem coe_ex {a : ℚ} (h : a ∈ PInvertedNaturals p) : (ex p a).1 = a := congrArg Subtype.val (ex_coe ⟨a, h⟩)
theorem exps_cases {a} (h : a ∈ exps p ρ) : (0 ≤ a ∧ a ∈ PInvertedNaturals p) ∨ ¬ 0 ≤ a ∧ 0 < ρ ∧ -a ∈ PInvertedNaturals p := by
  rcases h with h | h
  · exact .inl ⟨nonneg_of_mem_exponents h, h⟩
  · exact (em _).imp (fun l => ⟨l, le_antisymm l (neg_nonneg.1 (nonneg_of_mem_exponents h.2)) ▸ zero_mem _⟩) (⟨·, h⟩)

variable (p) in
def rt (n : ℕ) : PInvertedNaturals p := ⟨((p : ℚ) ^ n)⁻¹, n, 1, by simp [NeZero.ne p]⟩
theorem addChar_root_pow {M : Type} [CommMonoid M] (t : AddChar (PInvertedNaturals p) M) (n) : t (rt p n) ^ p ^ n = t 1 := by
  rw [← t.map_nsmul_eq_pow]; exact congrArg t (Subtype.ext (by simp [rt, NeZero.ne p]))

theorem exists_char {Ω : Type} [Field Ω] [IsAlgClosed Ω] (n : ℕ) (z : Ω) : ∃ τ : AddChar (PInvertedNaturals p) Ω, τ (rt p n) = z := by
  rcases GroupWithZero.eq_zero_or_unit z with rfl | ⟨z, rfl⟩
  · exact ⟨⟨fun a => if a.1 = 0 then 1 else 0, by simp, fun a b => by
      simp only [Subsemiring.coe_add, add_eq_zero_iff_of_nonneg (nonneg_of_mem_exponents a.2) (nonneg_of_mem_exponents b.2), ite_zero_mul_ite_zero, mul_one]⟩, if_neg (by simp [rt, NeZero.ne p])⟩
  let _ : DivisibleBy (Additive Ωˣ) ℕ := divisibleByOfSMulRightSurj _ _ fun {m} m0 a => by
    obtain ⟨b, e⟩ := IsAlgClosed.exists_pow_nat_eq a.toMul.1 (Nat.pos_of_ne_zero m0)
    exact ⟨.ofMul (.mk0 b (ne_zero_pow m0 (e ▸ Units.ne_zero _))), Additive.toMul.injective (Units.ext e)⟩
  let _ := AddGroup.divisibleByIntOfDivisibleByNat (Additive Ωˣ)
  obtain ⟨g, e⟩ := (Module.Baer.of_divisible (Additive Ωˣ)).extension_property_addMonoidHom (Int.castAddHom ℚ) Int.cast_injective (zmultiplesHom _ (.ofMul z))
  have : g 1 = .ofMul z := by simpa using DFunLike.congr_fun e 1
  exact ⟨⟨fun a => (g (a.1 * p ^ n)).toMul.1, by simp, by simp [add_mul]⟩, by simp [rt, NeZero.ne p, this]⟩

variable (t) in
def pw (y : Pt p S) (a : ℚ) : y.H := if 0 ≤ a then y.ev (t (ex p a)) else (y.ev (t (ex p (-a))))⁻¹

theorem norm_ratPow (y : Pt p S) {a} (h : a ∈ exps p ρ) : ‖pw t y a‖ = y (t 1) ^ (a : ℝ) := by
  rcases exps_cases h with ⟨l, m⟩ | ⟨l, -, m⟩ <;> simp [pw, l, val_char t y (ex p _), coe_ex m, Real.rpow_neg]

theorem ratPow_int_mul_root (y : Pt p S) (n) (i : ℤ) : pw t y (i * (rt p n).1) = y.ev (t (rt p n)) ^ i := by
  have e (m : ℕ) : t (ex p (m * (rt p n).1)) = t (rt p n) ^ m := by rw [← t.map_nsmul_eq_pow, ← ex_coe (m • _)]; simp
  have : 0 < (rt p n).1 := by have := NeZero.ne p; unfold rt; positivity
  rcases i with m | m
  · simp [pw, this, e]
  · rw [pw, Int.cast_negSucc, neg_mul, neg_neg, e, if_neg (not_le.2 (neg_neg_of_pos (by positivity)))]; simp

variable (Z r) in
def IsSec (s : ∀ x : Pt p R, x.H) : Prop := ∀ x ∈ Z, ∃ a b, x b ≠ 0 ∧ ∀ᶠ y in 𝓝 x, ‖y.ev a / y.ev b - s y‖ < r

variable (f Z' x) in
structure Fib where
  pt : Pt p S
  mem : pt ∈ Z'
  eq : pt.comap f = x

instance : TopologicalSpace (Fib f Z' x) := .induced Fib.pt inferInstance
instance (y : Fib f Z' x) : NormedAlgebra x.H y.pt.H := Pt.algebraH (y.pt.ev.comp f) (by rw [← Pt.comap_of, Pt.of_ev, y.eq])
@[fun_prop] theorem Fib.cont : Continuous fun y : Fib f Z' x => y.pt := continuous_induced_dom
theorem Fib.alg (y : Fib f Z' x) (a) : algebraMap x.H y.pt.H (x.ev a) = y.pt.ev (f a) := Pt.liftH_ev ..
theorem Fib.compact {V} (h : V ⊆ above f Z' {x}) (c : IsCompact V) : IsCompact {y : Fib f Z' x | y.pt ∈ V} :=
  IsInducing.isCompact_preimage' (f := Fib.pt) ⟨rfl⟩ c fun y m => ⟨⟨y, (h m).1, (h m).2⟩, rfl⟩

variable (t) in
abbrev co (n : ℕ) (y : Fib f Z' x) : y.pt.H := y.pt.ev (t (rt p n))
theorem norm_co (n) (y : Fib f Z' x) : ‖co t n y‖ ^ p ^ n = y.pt (t 1) := by rw [Pt.norm_ev, ← map_pow, addChar_root_pow]

variable (t) in
def Lev (g : ∀ y : Fib f Z' x, y.pt.H) : Prop := ∀ᶠ m in atTop, ∃ Q : x.H[X], ∀ y, aeval (co t m y) Q = g y

namespace Lev
variable {g g' : ∀ y : Fib f Z' x, y.pt.H}
theorem add (a : Lev t g) (b : Lev t g') : Lev t fun y => g y + g' y := (a.and b).mono fun _ ⟨⟨P, a⟩, Q, b⟩ => ⟨P + Q, by simp [a, b]⟩
theorem mul (a : Lev t g) (b : Lev t g') : Lev t fun y => g y * g' y := (a.and b).mono fun _ ⟨⟨P, a⟩, Q, b⟩ => ⟨P * Q, by simp [a, b]⟩
theorem const (c : x.H) : Lev t fun _ : Fib f Z' x => algebraMap _ _ c := .of_forall fun _ => ⟨.C c, by simp⟩
theorem char (a) : Lev t fun y : Fib f Z' x => y.pt.ev (t a) := by
  obtain ⟨n, m, e⟩ := a.2
  refine eventually_atTop.2 ⟨n, fun j l => ?_⟩
  obtain ⟨j, rfl⟩ := exists_add_of_le l
  refine ⟨X ^ (m * p ^ j), fun y => ?_⟩
  rw [aeval_X_pow, ← map_pow, ← t.map_nsmul_eq_pow]
  exact congrArg _ (congrArg t (Subtype.ext (by have := NeZero.ne p; simp [rt, ← e, pow_add]; field_simp)))
end Lev

variable (h : IsPerfDisc f t Z' Z)
include h

theorem approx (n) (P : x.H[X]) (e0 : 0 < ε) : ∃ a b, ∀ y : Fib f Z' x, y.pt.ev b ≠ 0 ∧ ‖y.pt.ev a / y.pt.ev b - aeval (co t n y) P‖ < ε := by
  induction P using Polynomial.induction_on' with
  | add P Q u v =>
    obtain ⟨⟨a, b, u⟩, c, d, v⟩ := And.intro u v
    exact ⟨a * d + b * c, b * d, fun y => ⟨by simp [u, v], by simpa [sub_add_sub_comm, div_add_div _ _ (u y).1 (v y).1] using ult (u y).2 (v y).2⟩⟩
  | monomial i c =>
    obtain ⟨a, b, b0, l⟩ := x.exists_frac_near c e0
    refine ⟨f a * t (rt p n) ^ i, f b, fun y => ⟨by simpa [← y.alg, x.ev_eq_zero], ?_⟩⟩
    rw [map_mul, map_pow, mul_div_right_comm, aeval_monomial, ← sub_mul, ← y.alg, ← y.alg, ← map_div₀, ← map_sub, norm_mul, norm_algebraMap', norm_sub_rev, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ((pow_le_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne _)).1
      ((norm_co n y).trans_le (h.lt _ y.mem).le)))).trans_lt l

theorem cont_aeval (n) (P : x.H[X]) : Continuous fun y : Fib f Z' x => ‖aeval (co t n y) P‖ := continuous_of_uniform_approx_of_continuous fun U m => by
  obtain ⟨ε, e0, H⟩ := Metric.mem_uniformity_dist.1 m
  obtain ⟨a, b, k⟩ := approx h n P e0
  refine ⟨fun y => ‖y.pt.ev a / y.pt.ev b‖, ?_, fun y => H (by rw [dist_comm]; exact (dist_norm_norm_le _ _).trans_lt (k y).2)⟩
  simpa using ((Pt.continuous_val a).comp Fib.cont).div₀ ((Pt.continuous_val b).comp Fib.cont) fun y => mt y.pt.ev_eq_zero.2 (k y).1

theorem Lev.cont {g : ∀ y : Fib f Z' x, y.pt.H} (a : Lev t g) : Continuous fun y => ‖g y‖ := by
  obtain ⟨n, P, e⟩ := a.exists; simpa only [e] using cont_aeval h n P

theorem lev_dense (y z : Fib f Z' x) (a) (e0 : 0 < ε) : ∃ b, Lev t (fun y : Fib f Z' x => y.pt.ev b) ∧ y.pt (a - b) < ε ∧ z.pt (a - b) < ε := by
  have c (a) : Lev t fun y : Fib f Z' x => y.pt.ev (f a) := by simp only [← Fib.alg]; exact .const _
  exact h.dense {
    carrier := {b | Lev t fun y : Fib f Z' x => y.pt.ev b}
    mul_mem' := fun a b => by simpa using Lev.mul a b
    add_mem' := fun a b => by simpa using Lev.add a b
    algebraMap_mem' := fun a => f.commutes a ▸ c _ } c Lev.char _ y.mem _ z.mem a ε e0

variable (x) in
theorem tower : Tower x.H fun n (y : Fib f Z' x) => co t n y := by
  refine ⟨fun a b a0 l => ?_, cont_aeval h, fun n P => ?_, fun y z e => ?_⟩
  · obtain ⟨c, k⟩ := exists_norm (p := p) a0 l
    exact ⟨algebraMap ℂ_[p] _ c, by simpa using k⟩
  · change Lev t _
    induction P using Polynomial.induction_on' with
    | add P Q u v => simpa using u.add v
    | monomial i c => simp only [aeval_monomial, co, ← map_pow, ← t.map_nsmul_eq_pow]; exact (Lev.const c).mul (.char _)
  suffices H : y.pt = z.pt by cases y; cases z; congr
  refine Pt.ext fun a => eq_of_forall_dist_le fun ε e0 => ?_
  obtain ⟨b, l, u, v⟩ := lev_dense h y z a (half_pos e0)
  obtain ⟨n, P, k⟩ := l.exists
  have : z.pt b = y.pt b := by simpa [k] using e n P
  have A := abs_le.1 (abs_sub_map_le_sub y.pt a b)
  have B := abs_le.1 (abs_sub_map_le_sub z.pt a b)
  exact abs_le.2 ⟨by linarith, by linarith⟩

variable {V V' : Set (Pt p S)} {s : ∀ y : Pt p S, y.H}

theorem IsSec.good (k : IsSec V r s) (r0 : 0 < r) (l : V ⊆ above f Z' {x}) (c : IsCompact V) :
    ∃ (n : ℕ) (A Q : x.H[X]), ∀ y : Fib f Z' x, y.pt ∈ V → Good (co t n) (fun y => s y.pt) r A Q y := by
  refine (tower x h).glue r0 (Fib.compact l c) fun y m => ?_
  obtain ⟨a, b, b0, k⟩ := k _ m
  obtain ⟨ε, e0, H⟩ := Metric.eventually_nhds_iff.1 (ContinuousAt.eventually_lt (x₀ := (y.pt.ev a, y.pt.ev b))
    (f := fun z => ‖z.1 * y.pt.ev b - z.2 * y.pt.ev a‖) (g := fun z => r * ‖z.2 * y.pt.ev b‖) (by fun_prop) (by fun_prop) (by simp [mul_comm, r0, b0]))
  obtain ⟨a', la, na, -⟩ := lev_dense h y y a e0
  obtain ⟨b', lb, nb, -⟩ := lev_dense h y y b e0
  obtain ⟨n, ⟨A, eA⟩, Q, eQ⟩ := (la.and lb).exists
  replace H := @H (y.pt.ev a', y.pt.ev b') (by simp [dist_eq_norm', ← map_sub, na, nb])
  simp only [← map_mul y.pt.ev, ← map_sub, Pt.norm_ev] at H
  refine ⟨n, A, Q, (Fib.cont.continuousAt.eventually (k.and ((Pt.continuous_val _).continuousAt.eventually_lt
    ((Pt.continuous_val _).const_mul r).continuousAt H))).mono fun z ⟨u, v⟩ => ?_⟩
  simp only [← z.pt.norm_ev, map_mul z.pt.ev, map_sub] at v
  have w := pos_of_mul_pos_right ((norm_nonneg _).trans_lt v) r0.le
  have w' := mul_ne_zero_iff.1 (norm_pos_iff.1 w)
  rw [← div_lt_iff₀ w, ← norm_div, ← div_sub_div _ _ w'.1 w'.2] at v
  simpa [Good, fr, eA, eQ, w'] using ult v u

theorem IsSec.split (k : IsSec (V ∩ V') r s) (r0 : 0 < r) (l : V ⊆ above f Z' {x}) (l' : V' ⊆ above f Z' {x}) (c : IsCompact V) (c' : IsCompact V') :
    ∃ a b a' b', (∀ y ∈ V, y b ≠ 0) ∧ (∀ y ∈ V', y b' ≠ 0) ∧ ∀ y ∈ V ∩ V', ‖y.ev a / y.ev b + y.ev a' / y.ev b' - s y‖ < r := by
  obtain ⟨_, _, _, g⟩ := k.good h r0 (Set.inter_subset_left.trans l) (c.inter c')
  obtain ⟨n, A, Q, A', Q', u, u', H⟩ := (tower x h).split (Fib.compact l c) (Fib.compact l' c') g
  have back {W : Set (Fib f Z' x)} (c : IsCompact W) (A) {Q : x.H[X]} (u : ∀ y ∈ W, aeval (co t n y) Q ≠ 0) :
      ∃ a b, ∀ y ∈ W, y.pt b ≠ 0 ∧ ‖y.pt.ev a / y.pt.ev b - fr (co t n) A Q y‖ < r := by
    obtain ⟨δ, d0, H⟩ := perturb (A := A) (s := fr (co t n) A Q) (cont_aeval h n) r0 c fun y m => ⟨u y m, by simpa⟩
    obtain ⟨a, b, v⟩ := approx h n A d0
    obtain ⟨c, d, w⟩ := approx h n Q d0
    refine ⟨a * d, b * c, fun y m => (H y m _ _ (v y).2 (w y).2).imp (fun e => ?_) (by simp [div_div_div_eq])⟩
    rw [Ne, ← Pt.ev_eq_zero, map_mul]; exact mul_ne_zero (v y).1 (div_ne_zero_iff.1 e).1
  obtain ⟨a, b, v⟩ := back (Fib.compact l c) A u
  obtain ⟨a', b', v'⟩ := back (Fib.compact l' c') A' u'
  refine ⟨a, b, a', b', fun y m => (v ⟨y, (l m).1, (l m).2⟩ m).1, fun y m => (v' ⟨y, (l' m).1, (l' m).2⟩ m).1, fun y m => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ z : Fib f Z' x, z.pt = y := ⟨⟨y, (l m.1).1, (l m.1).2⟩, rfl⟩
  exact (congrArg norm (by abel)).trans_lt (ult (ult (v y m.1).2 (v' y m.2).2) (H y m))

theorem exists_points (m : x ∈ Z) : ∃ (Ω : Geo p) (_ : NormedAlgebra x.H Ω), ∀ n (z : Ω), ‖z‖ ^ p ^ n < 1 →
    ∃ y : Fib f Z' x, y.pt (t 1) = ‖z‖ ^ p ^ n ∧ ∀ P : x.H[X], aeval z P = 0 → aeval (co t n y) P = 0 := by
  obtain ⟨y, m, e⟩ := h.image.ge m
  obtain ⟨Ω, ψ, rfl, full⟩ := h.full y m
  rw [Pt.comap_of] at e
  let A := Pt.algebraH (ψ.comp f) e
  refine ⟨Ω, A, fun n z l => ?_⟩
  obtain ⟨τ, rfl⟩ := exists_char (p := p) n z
  rw [← norm_pow, addChar_root_pow] at l ⊢
  obtain ⟨φ, m', a, b⟩ := full τ l
  obtain ⟨y, ey⟩ : ∃ y : Fib f Z' x, .of φ = y.pt := ⟨⟨_, m', by rwa [Pt.comap_of, a]⟩, rfl⟩
  obtain ⟨i, i1, i2⟩ := Pt.exists_liftH φ ey
  have : i.comp (Pt.mapH f y.pt y.eq) = Pt.liftH (ψ.comp f) e :=
    Pt.H_ext (by simp [i1, Pt.mapH]) (by simp) fun c => by simpa [i2, Pt.mapH] using DFunLike.congr_fun a c
  let j : y.pt.H →ₐ[x.H] Ω := ⟨i, DFunLike.congr_fun this⟩
  refine ⟨y, by rw [← ey, Pt.of_apply, b], fun P k => (map_eq_zero j).1 ?_⟩
  rwa [← aeval_algHom_apply, show j (co t n y) = _ from (i2 _).trans (b _)]

theorem proper_ann (ρ) (l : ρ' ∈ Set.Ioo 0 1) : IsProper f (ann t Z' ρ ρ') Z := ⟨fun y m => h.image.le ⟨y, m.1, rfl⟩, fun V a c =>
  (congrArg IsCompact (by ext; simp [above, ann]; tauto)).mp ((h.compact V a c ρ' l).inter_right (isClosed_le (continuous_const (y := ρ)) (Pt.continuous_val (t 1))))⟩

theorem IsSec.laurent (k : IsSec (above f (ann t Z' ρ ρ') {x}) r s) (r0 : 0 < r) (m : x ∈ Z) (l0 : 0 ≤ ρ) (l : ρ' ∈ Set.Ioo 0 1) :
    ∃ c : ℚ →₀ x.H, (∀ a ∈ c.support, a ∈ exps p ρ) ∧ ∀ y : Fib f Z' x, y.pt (t 1) ∈ Set.Icc ρ ρ' →
      ‖s y.pt - c.sum fun a c => pw t y.pt a * algebraMap _ _ c‖ < r := by
  have c := (proper_ann h ρ l).compact {x} (by simpa) isCompact_singleton
  have sub : above f (ann t Z' ρ ρ') {x} ⊆ above f Z' {x} := fun _ m => ⟨m.1.1, m.2⟩
  obtain ⟨n, A, Q, g⟩ := k.good h r0 sub c
  have mem (y : Fib f Z' x) : y.pt ∈ above f (ann t Z' ρ ρ') {x} ↔ y.pt (t 1) ∈ Set.Icc ρ ρ' := ⟨(·.1.2), fun m => ⟨⟨y.mem, m⟩, y.eq⟩⟩
  replace c := Fib.compact sub c
  simp only [mem] at c g
  by_cases Q0 : Q = 0
  · exact ⟨0, by simp, fun y m => by simpa [Q0] using (g y m).1⟩
  have N := NeZero.ne (p ^ n)
  obtain ⟨σ, s0, e⟩ : ∃ σ : ℝ, 0 ≤ σ ∧ σ ^ p ^ n = ρ := ⟨_, by positivity, Real.rpow_inv_natCast_pow l0 N⟩
  obtain ⟨σ', s1, e'⟩ : ∃ σ : ℝ, 0 < σ ∧ σ ^ p ^ n = ρ' := ⟨_, Real.rpow_pos_of_pos l.1 _, Real.rpow_inv_natCast_pow l.1.le N⟩
  have I {a : ℝ} (a0 : 0 ≤ a) : a ^ p ^ n ∈ Set.Icc ρ ρ' ↔ σ ≤ a ∧ a ≤ σ' := by
    rw [← e, ← e']; exact and_congr (pow_le_pow_iff_left₀ s0 a0 N) (pow_le_pow_iff_left₀ a0 s1.le N)
  have J (y : Fib f Z' x) (m : y.pt (t 1) ∈ Set.Icc ρ ρ') := (I (norm_nonneg (aeval (co t n y) (X : x.H[X])))).1 (by rwa [aeval_X, norm_co])
  obtain ⟨Ω, _, pts⟩ := exists_points h m
  obtain ⟨A₁, Q₁, A₂, Q₂, i, o, d, rfl, rfl⟩ := split_at (fun y : Fib f Z' x => co t n y) X_ne_zero Ω (r := σ) s1 A Q0 (fun z e a b => by
    rw [← norm_eq_spectral (integral_aeval Q0 e X), aeval_X] at a b
    have := (I (norm_nonneg z)).2 ⟨a, b⟩
    obtain ⟨y, u, v⟩ := pts n z (this.2.trans_lt l.2)
    exact (g y (u ▸ this)).1 (v Q e)) fun z i => by rw [← norm_eq_spectral i, ← norm_eq_spectral i.inv, norm_inv]
  replace i := i (by simp)
  obtain ⟨g₂, l₂, H₂⟩ := o.approx (cont_aeval h n) c r0 (by simp) (-A₂) fun y m => (J y m).2
  obtain ⟨g₁, l₁, H₁⟩ : ∃ g, IsLaurentPolynomialIn (fun y : Fib f Z' x => co t n y) (X : x.H[X]) {i | 0 ≤ i ∨ 0 < ρ} g ∧
      ∀ y : Fib f Z' x, y.pt (t 1) ∈ Set.Icc ρ ρ' → ‖fr (co t n) A₁ Q₁ y - g y‖ < r := by
    rcases le_or_gt σ 0 with z | z
    · have : A₁ = 0 := by simpa [degree_eq_zero_of_isUnit (i.2 z), Nat.WithBot.lt_zero_iff] using d
      exact ⟨0, ⟨0, by simp⟩, by simp [this, r0]⟩
    · exact (i.1.approx (cont_aeval h n) c r0 X_ne_zero z d fun y m => (J y m).1).imp fun g k =>
        ⟨k.1.mono fun _ _ => .inr (e ▸ pow_pos z _), fun y m => (k.2 y m).2⟩
  obtain ⟨L, L1, L2, L3⟩ := l₁.sub (l₂.mono fun _ => Or.inl)
  refine ⟨(L.mapRange (coeff · 0) (coeff_zero 0)).mapDomain fun i : ℤ => i * (rt p n).1, fun a k => ?_, fun y m => ?_⟩
  · obtain ⟨i, ki, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support k)
    have P (i : ℤ) (l : 0 ≤ i) : i * (rt p n).1 ∈ PInvertedNaturals p := by lift i to ℕ using l; exact mul_mem (natCast_mem _ i) (rt p n).2
    exact (le_or_gt 0 i).imp (P i) fun l => ⟨(not_not.1 (mt (L2 i) (Finsupp.mem_support_iff.1 (Finsupp.support_mapRange ki)))).resolve_left l.not_ge,
      by simpa using P (-i) (by omega)⟩
  rw [Finsupp.sum_mapDomain_index (by simp) (by simp [mul_add]), Finsupp.sum_mapRange_index (by simp),
    ← (L3 y).trans (Finsupp.sum_congr fun i _ => ?_)]
  · have n := (g y m).1
    rw [map_mul, mul_ne_zero_iff] at n
    refine (congrArg norm ?_).trans_lt (usub (usub (H₁ y m) (H₂ y m).2) (g y m).2)
    simp only [fr, map_add, map_mul, map_neg, ← div_add_div _ _ n.1 n.2, Pi.sub_apply]; ring
  · rw [ratPow_int_mul_root, aeval_X, mul_comm, ← aeval_C (co t n y), ← eq_C_of_degree_le_zero (Nat.WithBot.lt_one_iff_le_zero.1 ((L1 i).trans_eq degree_X))]

theorem cauchy (m : x ∈ Z) (l : ρ ∈ Set.Ioo 0 1) (I : Finset ℚ) (hI : ∀ a ∈ I, a ∈ exps p ρ') (c : ℚ → x.H) {a} (ma : a ∈ I) :
    ∃ y : Fib f Z' x, y.pt (t 1) = ρ ∧ ‖c a‖ * ρ ^ (a : ℝ) ≤ ‖∑ a ∈ I, pw t y.pt a * algebraMap _ _ (c a)‖ := by
  obtain ⟨A, Q, lA, lQ, e⟩ := Finset.sum_induction (s := I) (fun a (y : Fib f Z' x) => pw t y.pt a * algebraMap _ _ (c a))
    (fun g => ∃ A Q, Lev t A ∧ Lev t Q ∧ ∀ y : Fib f Z' x, ρ ≤ y.pt (t 1) → Q y ≠ 0 ∧ g y = A y / Q y)
    (fun _ _ ⟨_, _, a, b, e⟩ ⟨_, _, a', b', e'⟩ => ⟨_, _, (a.mul b').add (b.mul a'), b.mul b', fun y l => by simp [e y l, e' y l, div_add_div]⟩)
    ⟨_, _, .const 0, .const 1, by simp⟩ fun a _ => by
      by_cases k : 0 ≤ a
      · exact ⟨_, _, (Lev.char (ex p a)).mul (.const (c a)), .const 1, by simp [pw, k]⟩
      · exact ⟨_, _, .const (c a), .char (ex p (-a)), fun y e => ⟨norm_pos_iff.1 (by
          rw [Pt.norm_ev, val_char]; exact Real.rpow_pos_of_pos (l.1.trans_le e) _), by simp [pw, k, div_eq_inv_mul]⟩⟩
  simp only [Finset.sum_apply] at e
  obtain ⟨σ, s0, s1⟩ := exists_between l.2
  have ct : Continuous fun y : Fib f Z' x => y.pt (t 1) := (Pt.continuous_val _).comp Fib.cont
  have E (y : Fib f Z' x) (k : ρ ≤ y.pt (t 1)) : ‖c a‖ * y.pt (t 1) ^ (a : ℝ) ≤ ‖∑ a ∈ I, pw t y.pt a * algebraMap _ _ (c a)‖ ↔
      ‖c a‖ * max ρ (y.pt (t 1)) ^ (a : ℝ) * ‖Q y‖ ≤ ‖A y‖ := by rw [(e y k).2, norm_div, le_div_iff₀ (norm_pos_iff.2 (e y k).1), max_eq_right k]
  have C := ((Fib.compact (f := f) (Z' := Z') (x := x) (fun _ m => ⟨m.1.1, m.2⟩) ((proper_ann h ρ ⟨l.1.trans s0, s1⟩).compact {x} (by simpa) isCompact_singleton)).inter_right
    (isClosed_le ((((continuous_const.max ct).rpow_const (p := a) fun _ => .inl (lt_max_of_lt_left l.1).ne').const_mul ‖c a‖).fun_mul (lQ.cont h)) (lA.cont h))).image ct
  obtain ⟨y, ⟨-, u⟩, v⟩ := C.isClosed.closure_subset (a := ρ) (Metric.mem_closure_iff.2 fun ε e0 => by
    obtain ⟨u, v, u1, u2, u3, G⟩ := exists_gap (generic I Rat.cast_injective (‖c ·‖)) (lt_min s0 (lt_add_of_pos_right ρ e0))
    obtain ⟨z, z1, z2⟩ := (tower x h).dense u v (l.1.trans u1).le u2
    obtain ⟨Ω, _, pts⟩ := exists_points h m
    obtain ⟨z3, z4⟩ := lt_min_iff.1 (z2.trans u3)
    obtain ⟨y, k, -⟩ := pts 0 (algebraMap _ _ z) (by simpa using z3.trans s1)
    rw [pow_zero, pow_one, norm_algebraMap'] at k
    rw [← k] at z1 z2 z3 z4
    have z0 := u1.trans z1
    exact ⟨_, ⟨y, ⟨⟨⟨y.mem, z0.le, z3.le⟩, y.eq⟩, (E y z0.le).1 (by
      simpa [norm_ratPow _ (hI a ma), mul_comm] using G _ z1.le z2.le (l.1.trans z0) _ (fun a => pw t y.pt a * algebraMap _ _ (c a))
        (fun a m => by simp [norm_ratPow _ (hI a m), mul_comm]) a ma)⟩, rfl⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩)
  exact ⟨y, v, by simpa only [show y.pt (t 1) = ρ from v] using (E y v.ge).2 u⟩

end ArtinSoluble.L.BerkovichSpaces.PerfectoidKunneth
