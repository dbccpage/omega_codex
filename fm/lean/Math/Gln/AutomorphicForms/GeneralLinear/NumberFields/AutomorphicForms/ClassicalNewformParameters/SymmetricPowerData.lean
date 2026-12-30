import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.ChebyshevPolynomial
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.CharacterDataExistence
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.CompactGroupLaw

open Complex Filter MeasureTheory Matrix
open QuaternionForms QuaternionForms.Ram QuaternionForms.Local QuaternionForms.Local.Fields
open Polynomial.Chebyshev (S)
open Automorphic (IsChar)
open scoped MatrixGroups

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms
open GeneralLinearForms.Local GeneralLinearForms.EpsilonFactors₂ X
namespace Cheb
variable {p : Nat.Primes} {F G : LG p → ℂ} {β : Multiset ℂ}

theorem sp_eq {z : ℂ} {n : ℕ} (h : ‖z‖ = ((p : ℕ) : ℝ) ^ (-(n : ℝ) / 2)) (j c) : sp (p : ℕ) j c z = (z / ‖z‖) ^ j * spinChar n c := by
  have p1 : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
  rw [sp]; congr 3
  rw [h, Real.logb_rpow (by linarith) p1.ne', show -2 * (-(n : ℝ) / 2) = n by ring, Nat.floor_natCast]

theorem map_sp_eq_map_pow_of_norm_eq_one (h : ∀ z ∈ β, ‖z‖ = 1) (j c) : β.map (sp (p : ℕ) j c) = β.map (· ^ j) :=
  Multiset.map_congr rfl fun z m => by rw [sp_eq (n := 0) (by simp [h z m]), h z m]; simp [spinChar_zero]

theorem semi_unit (h : ∀ z ∈ β, ‖z‖ = 1) : Semi F β ↔ ∀ g (n : ℕ), WeilGroup.deg g.1 = n → F g = (β.map (· ^ n)).sum := by
  simp only [Semi, map_sp_eq_map_pow_of_norm_eq_one h]
  exact and_iff_right fun z m => ⟨0, by simp [h z m]⟩

theorem trace_mul (A C : unitaryGroup (Fin 2) ℂ) : (A * (A * C)).1.trace + A.1.det * C.1.trace = A.1.trace * (A * C).1.trace := by
  simp [trace_fin_two, det_fin_two, mul_apply, Fin.sum_univ_two]; ring

theorem good (c : IsChar 2 F) {x y : ℂ} (h : Means F {x, y}) (e : x * y = 1) {m : ℕ} (k : ∀ g, G g = (S ℂ m).eval (F g)) : Semi G (sym m {x, y}) := by
  have a := (Mean.small h.1 x (by simp)).2
  have b := (Mean.small h.1 y (by simp)).2
  have n : ‖x‖ * ‖y‖ = 1 := by rw [← norm_mul, e, norm_one]
  have hx : ‖x‖ = 1 := by nlinarith [norm_nonneg x]
  have hy : ‖y‖ = 1 := by simpa [hx] using n
  have u : ∀ z ∈ ({x, y} : Multiset ℂ), ‖z‖ = 1 := by simp [hx, hy]
  have s := (semi_unit u).1 ((s_semi p 2 F _ c).1.2 ⟨h, by rw [map_sp_eq_map_pow_of_norm_eq_one u]; norm_num⟩)
  rw [Symm.pair_range]
  refine (semi_unit fun z m => ?_).2 fun g n d => ?_
  · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 m
    simp [hx, hy]
  · rw [k, s g n d, Multiset.map_map, show Multiset.sum _ = x ^ n + y ^ n by simp, pair (by rw [← mul_pow, e, one_pow])]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_pow, ← pow_mul, mul_comm n]

theorem bad (c : IsChar 2 F) {x : ℂ} (h : Means F {x}) (e : ∀ g k, F (g * (g * k)) + F k = F g * F (g * k)) {m : ℕ} (k : ∀ g, G g = (S ℂ m).eval (F g)) :
    (p : ℕ) * x ^ 2 = 1 ∧ (∀ c, G (1, c) = spinChar m c) ∧ Semi G {x ^ m} := by
  have cF := c.continuous
  have cI := Fields.isCompact_inertia (p := p)
  obtain ⟨n, hn⟩ := h.1 x (by simp)
  have z := Mass.zero c h 1
  have v : (({x} : Multiset ℂ).map (sp (p : ℕ) 0 1)).sum = n + 1 := by simp [sp_eq hn, spinChar_at_one]
  have two (σ) (i : σ ∈ WeilGroup.inertia p) : F (σ, 1) = 2 := by
    have l := fun {σ} (i : σ ∈ WeilGroup.inertia p) => (integral_prob_mul_left cI i fun τ => F (τ, 1)).trans (z.trans v)
    have : ∫ τ, F (σ * σ * τ, 1) + F (τ, 1) ∂prob (WeilGroup.inertia p) = ∫ τ, F (σ, 1) * F (σ * τ, 1) ∂prob (WeilGroup.inertia p) := by
      congr; ext τ; simpa [mul_assoc] using e (σ, 1) (τ, 1)
    rw [integral_add (integrable_prob cI (by fun_prop)) (integrable_prob cI (by fun_prop)), integral_const_mul, l i, l (mul_mem i i), z, v] at this
    exact mul_right_cancel₀ n.cast_add_one_ne_zero (by linear_combination -this)
  rw [integral_congr_ae ((ae_prob cI).mono two), integral_const] at z
  have s := (s_semi p 2 F _ c).1.2 ⟨h, by rw [← z]; simp⟩
  obtain rfl : n = 1 := by
    rw [v] at z
    have : (n : ℂ) = 1 := by simp at z; linear_combination -z
    exact_mod_cast this
  have f (g : LG p) (n : ℕ) (d : WeilGroup.deg g.1 = n) : F g = (x / ‖x‖) ^ n * spinChar 1 g.2 := by simpa [sp_eq hn] using s.2 g n d
  have u : (x / ‖x‖) ^ 2 = 1 := by
    obtain ⟨θ, hθ⟩ := deg_surjective (p := p) 1
    have := e (θ, 1) 1
    rw [mul_one, f ((θ, 1) * (θ, 1)) 2 (by simp [deg_mul, hθ]), f (θ, 1) 1 hθ, c.map_one] at this
    simp only [Prod.snd_mul, mul_one, spinChar_at_one] at this
    push_cast at this
    linear_combination -this / 2
  have p0 : (0 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.pos
  have hm : ‖x ^ m‖ = ((p : ℕ) : ℝ) ^ (-(m : ℝ) / 2) := by rw [norm_pow, hn, ← Real.rpow_mul_natCast p0.le]; congr 1; push_cast; ring
  have g (g : LG p) (n : ℕ) (d : WeilGroup.deg g.1 = n) : G g = ((x / ‖x‖) ^ n) ^ m * spinChar m g.2 := by rw [k, f g n d, spin (by rw [pow_right_comm, u, one_pow])]
  refine ⟨?_, fun c => by simpa using g (1, c) 0 rfl, by simpa [HasHalfIntegralWeights] using ⟨m, by simpa using hm⟩, fun a n d => ?_⟩
  · have : ((p : ℕ) : ℝ) * ‖x‖ ^ 2 = 1 := by rw [hn, ← Real.rpow_mul_natCast p0.le]; norm_num [Real.rpow_neg_one, p0.ne']
    rw [div_pow, div_eq_one_iff_eq (by simpa using (Mean.small h.1 x (by simp)).1)] at u
    rw [u]; exact_mod_cast this
  · rw [g a n d, Multiset.map_singleton, Multiset.sum_singleton, sp_eq hm, pow_right_comm, div_pow]; simp

variable {B : Base} {d : ℕ} {φ : B.Z → ℂ}
theorem loc (h : IsChar d φ) (p) : IsChar d (φ ∘ B.j p) := h.comp (B.j p).toMonoidHom (B.j p).continuous

theorem data (hd : B.St_data) (c : IsChar d φ) (s : B.Still φ) {β : ℕ → Multiset ℂ} {μ} {a : ℕ → ℝ} (h : FiniteCoverTheory.HasShifts (φ ∘ B.ι) μ)
    (k : ∀ p : Nat.Primes, Semi (φ ∘ B.j p) (β p) ∧ a p = d - (β p).card) : ∃ ε, B.Data φ β μ a ε := by
  obtain ⟨β', μ', a', ε, D⟩ := B.exists_data c
  have h1 (p : Nat.Primes) : β' p = β p := means_unique (loc c p) ((s_semi p d _ _ (loc c p)).1.1 (k p).1).1 (D.2.2.2 p).1
  have h2 (p : Nat.Primes) : a' p = a p := by rw [(D.2.2.2 p).2, artin, (s_semi p d _ _ (loc c p)).2 (k p).1, (loc c p).map_one, h1, (k p).2]; simp
  obtain rfl := ((hd _ _ _ _ _ _ c D).2 s).1 μ h
  exact ⟨ε, by simpa only [Base.Data, h1, h2] using D⟩

theorem triv (hd : B.St_data) (c : IsChar 1 φ) (h : ∀ᶠ p in cofinite, φ (B.θ p) = 1) : (∀ w, φ (B.ι w) = 1) ∧ ∀ p g, φ (B.j p g) = 1 := by
  have o : FiniteCoverTheory.HasShifts ((1 : B.Z → ℂ) ∘ B.ι) {0} := by convert FiniteCoverTheory.HasShifts.one 0 using 2 <;> simp
  obtain ⟨ε, D⟩ := data hd Automorphic.isChar_one (fun _ => rfl) (β := fun _ => {1}) (a := 0) o fun p => ⟨(semi_unit (by simp)).2 (by simp), by simp⟩
  obtain ⟨β, μ, a, ε', D'⟩ := B.exists_data c
  obtain ⟨h1, rfl, -⟩ := (EpsilonFactors₂.s_eqn s_cancel).uniq D'.2.1 D.2.1 (((hd _ _ _ _ _ _ c D').1.and h).mono fun p ⟨x, y⟩ => by
    obtain ⟨z, e⟩ := Multiset.card_eq_one.1 (show (β p).card = 1 by simpa [LanglandsGroupStatements.FunctorialLifts₂.ps, c.map_one, eq_comm] using x 0)
    have := x 1
    simp_all [LanglandsGroupStatements.FunctorialLifts₂.ps])
  refine ⟨congrFun (D'.2.2.1.unique o), fun p g => ?_⟩
  have s := (semi_unit (by simp)).1 ((s_semi p 1 _ {1} (loc c p)).1.2 ⟨(show β p = {1} from congrFun h1 p) ▸ (D'.2.2.2 p).1, by rw [map_sp_eq_map_pow_of_norm_eq_one (by simp)]; simp⟩)
  obtain ⟨n, e | e⟩ := (WeilGroup.deg g.1).eq_nat_or_neg
  · simpa using s g n e
  · simpa [c.map_inv] using congrArg star (s g⁻¹ n (by simp [deg_inv, e]))

theorem weight {N f} (h : IsForm (.hol 0) (1 : DirichletCharacter ℂ N) f) : f = 0 := funext fun z => by
  have := h.2 (-1) (by simp) z
  simp [MulChar.one_apply] at this
  exact self_eq_neg.1 this

end Cheb
open Cheb

theorem s_sym (B : Base) (hd : B.St_data) (hm : B.St_match) : B.St_sym := fun κ N f b e ξ ρ m φ sq h ev c st k => by
  have D := hm.2 κ N 1 f b e ξ ρ h ev
  have t : IsChar 2 fun z => (ρ z).1.trace := ⟨(Submonoid.subtype _).comp ρ.toMonoidHom, continuous_subtype_val.comp ρ.continuous, fun z => (ρ z).2, fun _ => rfl⟩
  have out (p : Nat.Primes) (n : ¬(p : ℕ) ∣ N) : ∃ x y, x * y = 1 ∧ roots (1 : DirichletCharacter ℂ N) b p = {x, y} := by
    have o : (1 : DirichletCharacter ℂ N) (p : ℕ) = 1 := MulChar.one_apply ((ZMod.isUnit_prime_iff_not_dvd p.2).2 n)
    obtain ⟨x, y, -, a, r⟩ := Symm.roots_good 1 b (o ▸ one_ne_zero)
    exact ⟨x, y, a.trans o, r⟩
  have fin : ∀ᶠ p : Nat.Primes in cofinite, ¬(p : ℕ) ∣ N :=
    (Subtype.val_injective.tendsto_cofinite.eventually N.divisors.eventually_cofinite_notMem).mono fun p n d => n (Nat.mem_divisors.2 ⟨d, h.pos.ne'⟩)
  obtain ⟨di, dp⟩ := triv hd (Link.ST.CompactGroupLaw.isChar_det ρ) ((fin.and ev).mono fun p ⟨n, r⟩ => by
    obtain ⟨x, y, a, e⟩ := out p n
    rw [det_eq_prod_roots_charpoly, r, e]; simpa using a)
  have inn (p : Nat.Primes) (d : (p : ℕ) ∣ N) : N.factorization p = 1 ∧ roots (1 : DirichletCharacter ℂ N) b p = {b p} := by
    have o := Nat.factorization_eq_one_of_squarefree sq p.2 d
    have r := Symm.roots_bad (1 : DirichletCharacter ℂ N) b (MulChar.map_nonunit _ fun u => (ZMod.isUnit_prime_iff_not_dvd p.2).1 u d)
    refine ⟨o, r.trans (if_neg fun z => ?_)⟩
    have a := (D.2.2.2 p).2
    have := swan_nonneg (loc t p)
    rw [artin, (loc t p).map_one, r, if_pos z] at a
    simp [o] at a
    linarith
  have bd (p : Nat.Primes) (d : (p : ℕ) ∣ N) := bad (G := φ ∘ B.j p) (loc t p) ((inn p d).2 ▸ (D.2.2.2 p).1)
    (fun g x => by simpa only [Function.comp, map_mul, dp p g, one_mul] using trace_mul (ρ (B.j p g)) (ρ (B.j p x))) fun g => k _ (dp p g)
  refine ⟨fun p d => ⟨(bd p d).1, (bd p d).2.1⟩, data hd c st ?_ fun p => ?_⟩
  · convert shifts (by rintro rfl; exact h.ne (weight h.form)) D.2.2.1 m using 2 with w
    exact k _ (di w)
  by_cases d : (p : ℕ) ∣ N
  · simp only [inn p d, Symm.single]
    exact ⟨(bd p d).2.2, by simp⟩
  · obtain ⟨x, y, a, r⟩ := out p d
    simp only [r]
    exact ⟨good (loc t p) (r ▸ (D.2.2.2 p).1) a fun g => k _ (dp p g), by rw [Symm.pair_range]; simp [Nat.factorization_eq_zero_of_not_dvd d]⟩

end GeneralLinearForms.ClassicalNewforms
