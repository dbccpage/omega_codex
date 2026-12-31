import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystemDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.Val
open ArtinSoluble Function
open Gal (frob)
variable {k : Type} [Field k]

section
open PowerSeries
def Sums (P : k⟦X⟧) (s : ℕ → k) : Prop := constantCoeff P = 1 ∧ X * CompatibilityTheory.PowerSeries.derivative k P = P * (.C (s 0) - .mk s)

theorem Sums.prod {J : Type} {P : J → Polynomial k} {s : J → ℕ → k} (t : Finset J) (h : ∀ j ∈ t, Sums (P j) (s j)) :
    Sums (∏ j ∈ t, P j : Polynomial k) fun n => ∑ j ∈ t, s j n := by
  induction t using Finset.induction_on with
  | empty => exact ⟨by simp, by ext; simp⟩
  | insert j t n ih =>
    rw [Finset.forall_mem_insert] at h
    obtain ⟨a, b⟩ := ih h.2
    have add (s t : ℕ → k) : PowerSeries.mk (fun n => s n + t n) = .mk s + .mk t := by ext; simp
    simp only [Sums, Finset.prod_insert n, Finset.sum_insert n, Polynomial.coe_mul, map_mul, a, h.1.1, mul_one, true_and, Derivation.leibniz, add, map_add, smul_eq_mul]
    linear_combination (P j : k⟦X⟧) * b + ((∏ j ∈ t, P j : Polynomial k) : k⟦X⟧) * h.1.2

theorem Sums.unique [CharZero k] {P Q : k⟦X⟧} {s} (a : Sums P s) (b : Sums Q s) : P = Q := by
  have u := Q.mul_inv_cancel (by simp [b.1])
  have : P * Q⁻¹ = 1 := PowerSeries.derivative.ext (mul_left_cancel₀ X_ne_zero (by
    simp only [Derivation.leibniz, CompatibilityTheory.PowerSeries.derivative_inv', Derivation.map_one_eq_zero, smul_eq_mul]
    linear_combination Q⁻¹ * a.2 - P * Q⁻¹ ^ 2 * b.2 - P * Q⁻¹ * (.C (s 0) - .mk s : k⟦X⟧) * u)) (by simp [a.1, b.1])
  linear_combination Q * this - P * u

theorem sums_one (c : k) {f : ℕ} (pos : f ≠ 0) : Sums (1 - .C c * .X ^ f : Polynomial k) fun n => f * if f ∣ n then c ^ (n / f) else 0 := by
  refine ⟨by simp [pos], ?_⟩
  have : (1 - .C c * X ^ f) * PowerSeries.mk (fun n => f * if f ∣ n then c ^ (n / f) else 0) = .C (f : k) := by
    ext n
    simp only [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_C]
    obtain lt | le := lt_or_ge n f
    · simp [lt.not_ge, Nat.div_eq_of_lt lt, Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt lt]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' le
      simp [pos, Nat.add_div_right _ (Nat.pos_of_ne_zero pos), pow_succ', mul_left_comm]
  simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_C]
  rw [mul_sub, this]
  obtain ⟨f, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero pos
  simp; ring
end

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {K F : Fld E} {S : K.Lev} {w : K.Prime} {v : F.Prime} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem isFrob (v : F.Prime) : v.place.IsFrob F.G (frob v) :=
  Classical.epsilon_spec (p := fun g : F.G => v.place.IsFrob F.G g) ((Place.exists_isFrob F.K v.place).elim fun g h => ⟨⟨g, h.mem⟩, h⟩)

theorem finiteIndex (F : Fld E) : F.G.FiniteIndex := have := F.G.quotient_finite_of_isOpen F.K.isOpen; Subgroup.finiteIndex_of_finite_quotient
scoped instance cosets : Fintype (K.G ⧸ F.G.subgroupOf K.G) := have := finiteIndex F; .ofFinite _

variable (K) in
def deg (v : F.Prime) : ℕ := F.G.relIndex (v.place.D ⊓ K.G)

theorem deg_ne : deg K v ≠ 0 := have := finiteIndex F; Subgroup.FiniteIndex.index_ne_zero

def pr (w : K.Prime) (q : K.G ⧸ F.G.subgroupOf K.G) : F.Prime := F.prime (q.out.1⁻¹ • w.place)

theorem prime_mk_eq_prime_inv_smul (y : K.G) : pr w y = F.prime (y.1⁻¹ • w.place) := by
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul (F.G.subgroupOf K.G) y
  exact F.prime_eq_iff.2 ⟨_, h⁻¹.2, by simp [e, mul_smul]⟩

variable (F) in
def fib (w : K.Prime) : Finset F.Prime := Finset.univ.image (pr w)

variable (le : F ≤ K)
include le

theorem mem_over : v ∈ fib F w ↔ ∃ y : K.G, y.1⁻¹ • w.place = v.place := by
  simp only [fib, Finset.mem_image, Finset.mem_univ, true_and, QuotientGroup.exists_mk, prime_mk_eq_prime_inv_smul]
  refine ⟨?_, .imp fun y e => by simp [e]⟩
  rintro ⟨y, rfl⟩
  exact ⟨y * ⟨_, le (F.mover_mem (y.1⁻¹ • w.place))⟩⁻¹, by simp [mul_smul, F.mover_smul]⟩

def poly (c : (S.above le).LevelClassGroup →* k) (w : K.Prime) : Polynomial k := ∏ v ∈ fib F w, (1 - .C (c ((S.above le).toCl (frob v))) * .X ^ deg K v)

variable (unr : UnramOutside K.G F.G S.set)
include unr

theorem exists_frob (hw : w ∉ S.primes) {y : K.G} (e : y.1⁻¹ • w.place = v.place) : ∃ φ : K.G, v.place ∉ S.set ∧ v.place.IsFrob K.G φ ∧ frob w = y * φ * y⁻¹ ∧
    ∃ h τ : F.G, Fld.res le h = φ ^ deg K v ∧ τ.1 ∈ v.place.I ∧ frob v = h * τ := by
  have n : v.place ∉ S.set := e ▸ fun m => hw (S.mem_primes.2 ((S.smul_mem_iff y⁻¹.2).1 m))
  have f : v.place.IsFrob K.G (y⁻¹ * frob w * y).1 := by simpa [e] using (isFrob w).smul y⁻¹.2
  have g := f.pow (K := K.K) (L := F.K) le (unr _ n)
  exact ⟨_, n, f, by group, ⟨_, g.mem⟩, ⟨_, g.mem⟩⁻¹ * frob v, rfl, (g.isFrob_iff.1 (isFrob v)).1, (mul_inv_cancel_left ..).symm⟩

theorem ind_frob (hw : w ∉ S.primes) (c : (S.above le).LevelClassGroup →* k) (n : ℕ) : ind K (fun g => c ((S.above le).toCl g)) (frob w ^ n) =
    ∑ v ∈ fib F w, deg K v * if deg K v ∣ n then c ((S.above le).toCl (frob v)) ^ (n / deg K v) else 0 := by
  let t (g : K.G) : k := if h : g.1 ∈ F.G then c ((S.above le).toCl ⟨_, h⟩) else 0
  have tc (g h : K.G) (m : h.1 ∈ F.G) : t (h⁻¹ * g * h) = t g :=
    dite_congr (propext ((mul_mem_cancel_right m).trans (mul_mem_cancel_left (inv_mem m))))
      (fun a => show c ((S.above le).toCl (⟨_, m⟩⁻¹ * ⟨_, a⟩ * ⟨_, m⟩)) = _ by rw [map_mul (S.above le).toCl, map_mul (S.above le).toCl, map_inv, inv_mul_cancel_comm]) fun _ => rfl
  change ∑ᶠ q : K.G ⧸ F.G.subgroupOf K.G, t (q.out⁻¹ * frob w ^ n * q.out) = _
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_fiberwise_of_maps_to (t := fib F w) fun _ => Finset.mem_image_of_mem (pr w)]
  refine Finset.sum_congr rfl fun v m => ?_
  obtain ⟨y, e⟩ := (mem_over le).1 m
  obtain ⟨φ, nv, f, ef, h, τ, eh, hτ, ev⟩ := exists_frob le unr hw e
  have mem (n : ℕ) : (φ ^ n).1 ∈ F.G ↔ deg K v ∣ n := f.pow_mem_iff (K := K.K) (L := F.K) le (unr _ nv) n
  have orb (q) : pr w q = v ↔ q ∈ MulAction.orbit (Subgroup.zpowers (frob w)) (y : K.G ⧸ F.G.subgroupOf K.G) := by
    constructor
    · obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
      rw [prime_mk_eq_prime_inv_smul, ← F.prime_place v, F.prime_eq_iff]
      rintro ⟨g, m, eg⟩
      obtain ⟨j, u, a, b⟩ := Place.Aux.approxK (K := K.K) f (x := y.1⁻¹ * z.1 * g) ⟨show _ • v.place = _ by simp [mul_smul, eg, e], mul_mem (y⁻¹ * z).2 (le m)⟩ F.K
      refine ⟨⟨_, Subgroup.npow_mem_zpowers _ j⟩, QuotientGroup.eq.2 (show ((frob w ^ j * y)⁻¹ * z).1 ∈ F.G from ?_)⟩
      rw [ef, conj_pow]
      convert mul_mem (mul_mem (unr _ nv a) (inv_mem b)) (inv_mem m) using 1; simp [mul_assoc]
    · rintro ⟨⟨_, j, rfl⟩, rfl⟩
      have : (frob w ^ j).1⁻¹ • w.place = w.place := inv_mem (zpow_mem (isFrob w).mem_D j)
      refine (prime_mk_eq_prime_inv_smul (frob w ^ j * y)).trans ?_
      rw [Subgroup.coe_mul, mul_inv_rev, mul_smul, this, e, F.prime_place]
  rw [← nsmul_eq_mul]
  refine (Finset.sum_eq_card_nsmul fun q m => ?_).trans (congrArg (· • _) ?_)
  · obtain ⟨⟨_, j, rfl⟩, (rfl : QuotientGroup.mk (frob w ^ j * y) = q)⟩ := (orb q).1 (Finset.mem_filter.1 m).2
    obtain ⟨g, eg⟩ := QuotientGroup.mk_out_eq_mul (F.G.subgroupOf K.G) (frob w ^ j * y)
    refine (congrArg t (by rw [eg, ef, conj_pow, conj_zpow]; group)).trans ((tc (φ ^ n) g g.2).trans ?_)
    split_ifs with d; swap; exact dif_neg (mt (mem n).1 d)
    obtain ⟨r, rfl⟩ := d
    rw [pow_mul, ← eh, ← map_pow, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero deg_ne), ev, map_mul,
      show (S.above le).toCl τ = 1 from toCl_inertia nv hτ, mul_one, ← map_pow, ← map_pow]
    exact dif_pos (h ^ r).2
  · rw [← Fintype.card_subtype, Fintype.card_congr (.subtypeEquivRight orb)]
    refine (MulAction.minimalPeriod_eq_card _ _).symm.trans (Nat.dvd_right_iff_eq.1 fun n => ?_)
    rw [← MulAction.pow_smul_eq_iff_minimalPeriod_dvd, ← mem, eq_comm, MulAction.Quotient.smul_mk, QuotientGroup.eq, ef, conj_pow]
    simp [Subgroup.mem_subgroupOf]

theorem sums_poly (hw : w ∉ S.primes) (c : (S.above le).LevelClassGroup →* k) : Sums (poly le c w) fun n => ind K (fun g => c ((S.above le).toCl g)) (frob w ^ n) := by
  simp only [ind_frob le unr hw]; exact .prod _ fun _ _ => sums_one _ deg_ne

abbrev Good (S : K.Lev) : Type := {v : K.Prime // v.place.IsFixed ∧ v ∉ S.primes}

def IsEulerProductValue (e : ℂ →+* k) (ρ : MatRep K.G ι k) (c : (S.above le).LevelClassGroup →* k) (L : ℂ) : Prop :=
  ∃ P : Good (S.above le) → ℂ, HasProd P L ∧ ∀ v, e (P v) = (1 - c ((S.above le).toCl (frob v.1)) • ρ (Fld.res le (frob v.1))).det

variable {e : ℂ →+* k} {ρ : MatRep K.G ι k} (hρ : ∀ g ∈ inertiaOff K.G S.set, ρ g = 1)
include hρ

theorem regroup {c : (S.above le).LevelClassGroup →* k} {L} (h : IsEulerProductValue le e ρ c L) :
    ∃ Q : Good S → ℂ, HasProd Q L ∧ ∀ w, e (Q w) = (Polynomial.aeval (ρ (frob w.1)) (poly le c w.1)).det := by
  obtain ⟨P, h, eP⟩ := h
  have good {w v} (m : v ∈ fib F w) : v.place.IsFixed ∧ v ∉ (S.above le).primes ↔ w.place.IsFixed ∧ w ∉ S.primes := by
    obtain ⟨y, e⟩ := (mem_over le).1 m
    simp only [Fld.Lev.mem_primes, ← e, Place.IsFixed, Place.char_smul]
    exact and_congr_right' (S.smul_mem_iff y⁻¹.2).not
  have mem {w v} : v ∈ fib F w ↔ w = K.prime v.place := by
    simpa [mem_over le, inv_smul_eq_iff, eq_comm (a := w.place)] using (K.prime_eq_iff (v := w.place) (w := v.place)).symm
  let f : (Σ w : Good S, fib F w.1) ≃ Good (S.above le) := ⟨fun a => ⟨a.2, (good a.2.2).2 a.1.2⟩,
    fun v => ⟨⟨_, (good (mem.2 rfl)).1 v.2⟩, v, mem.2 rfl⟩, fun a => Sigma.subtype_ext (Subtype.ext (mem.1 a.2.2).symm) rfl, fun _ => rfl⟩
  refine ⟨_, (f.hasProd_iff.2 h).sigma fun _ => hasProd_fintype _, fun w => ?_⟩
  rw [poly, ← Finset.prod_coe_sort (fib F w.1), map_prod]
  refine (Finset.prod_congr rfl fun v _ => (eP _).trans ?_).trans (map_prod (Matrix.detMonoidHom.comp (Polynomial.aeval (R := k) (ρ (frob w.1))).toMonoidHom) _ _).symm
  obtain ⟨y, e⟩ := (mem_over le).1 v.2
  obtain ⟨φ, nv, -, ef, h, τ, eh, hτ, ev⟩ := exists_frob le unr w.2.2 e
  rw [show (f ⟨w, v⟩).1 = v.1 from rfl]
  generalize c _ = a
  rw [ev, map_mul, map_mul, hρ (Fld.res le τ) ⟨_, nv, hτ⟩, mul_one, eh]
  change _ = (Polynomial.aeval (ρ (frob w.1)) _).det
  rw [map_sub, map_one, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, ← Algebra.smul_def, ← map_pow, ef, conj_pow, map_mul, ← smul_mul_assoc,
    Matrix.det_one_sub_mul_comm, mul_smul_comm, ← map_mul, inv_mul_cancel_left]

omit le unr in
theorem prod_eq [CharZero k] {J : Type} [Fintype J] {F : J → Fld E} (le : ∀ j, F j ≤ K) (unr : ∀ j, UnramOutside K.G (F j).G S.set)
    {c : Bool → ∀ j, (S.above (le j)).LevelClassGroup →* k} {s : K.G → k} (eq : ∀ b g, ∑ j, ind K (fun g => c b j ((S.above (le j)).toCl g)) g = s g)
    {L : Bool → J → ℂ} (h : ∀ b j, IsEulerProductValue (le j) e ρ (c b j) (L b j)) : ∏ j, L true j = ∏ j, L false j := by
  choose Q hQ eQ using fun b j => regroup (le j) (unr j) hρ (h b j)
  refine (hasProd_prod fun j _ => hQ true j).unique ((hasProd_prod fun j _ => hQ false j).congr_fun fun w => e.injective ?_)
  have a (b) := Sums.prod .univ fun j _ => sums_poly (le j) (unr j) w.2.2 (c b j)
  simp only [eq] at a
  have := congrArg (Matrix.detMonoidHom.comp (Polynomial.aeval (R := k) (ρ (frob w.1))).toMonoidHom) (Polynomial.coe_injective k ((a true).unique (a false)))
  simp only [map_prod, eQ] at this ⊢; exact this

end ArtinAllFields.EF.MC.Val
