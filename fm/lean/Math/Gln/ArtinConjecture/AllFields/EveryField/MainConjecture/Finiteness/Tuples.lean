import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.CoreDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Integers
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.TupleFiniteness
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter RankInduction₂
open Gal (frob wildLev Wild GPt IsLocPt)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
variable (p : ℕ) [Fact p.Prime] (R : Type) {I O : Type} [CommRing R] [IsCNL R] [CommRing O] [IsCNL O] [Ints p O]

structure Tuples [Algebra (Witt p) R] : Type 1 where
  J : Type
  [fin : Fintype J]
  O : J → Type
  [ring : ∀ a, CommRing (O a)]
  [scal : ∀ a, IsScal p (O a)]
  [ints : ∀ a, Ints p (O a)]
  [alg : ∀ a, Algebra (Witt p) (O a)]
  [fits : ∀ a, Fits p (O a)]
  m : ∀ a, R →+* O a
  [loc : ∀ a, IsLocalHom (m a)]
  witt : ∀ a, (m a).comp (algebraMap (Witt p) R) = algebraMap _ _
  inj : ∀ r, (∀ a, m a r = 0) → r = 0
  isOpen : ∀ e : ℕ, ∃ l : ℕ, ∀ y : ∀ a, O a, (∀ a, y a ∈ maximalIdeal _ ^ l) → ∃ r ∈ maximalIdeal R ^ e, ∀ a, m a r = y a

attribute [instance] Tuples.fin Tuples.ring Tuples.scal Tuples.ints Tuples.alg Tuples.fits Tuples.loc

namespace TupleRing
variable {p R}
open L.Blk (Unr)

theorem periodic (u : Unr p) : ∃ q : ℕ, (p : Unr p) ∣ u * (1 - u ^ (q + 1)) := by
  by_cases hu : IsUnit (p : Unr p); · exact ⟨0, hu.dvd⟩
  have := CharP.quotient (Unr p) p hu
  obtain ⟨n, pos, e⟩ : ∃ n > 0, Function.IsPeriodicPt (frobenius _ p) n (Ideal.Quotient.mk (.span {(p : Unr p)}) u) := by
    obtain ⟨u, m⟩ := u
    change u ∈ Algebra.adjoin ℤ_[p] (L.Blk.digits p) at m
    induction m using Algebra.adjoin_induction with
    | mem x h => exact h.imp fun n e => ⟨e.1, (iterate_frobenius ..).trans (by rw [← map_pow]; exact congrArg _ (Subtype.ext e.2))⟩
    | algebraMap z =>
      let f : ℤ_[p] →+* Unr p ⧸ Ideal.span {(p : Unr p)} := (Ideal.Quotient.mk _).comp (algebraMap ℤ_[p] (Algebra.adjoin ℤ_[p] (L.Blk.digits p)))
      obtain ⟨y, e⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec 1 z)
      exact ⟨1, one_pos, show frobenius _ p (f z) = f z by rw [sub_eq_iff_eq_add.1 e]; simp⟩
    | add x y _ _ a b =>
      obtain ⟨n, h, a⟩ := a; obtain ⟨m, k, b⟩ := b
      exact ⟨n * m, mul_pos h k, (iterate_map_add ..).trans (congrArg₂ (· + ·) (a.mul_const m).eq (b.const_mul n).eq)⟩
    | mul x y _ _ a b =>
      obtain ⟨n, h, a⟩ := a; obtain ⟨m, k, b⟩ := b
      exact ⟨n * m, mul_pos h k, (iterate_map_mul ..).trans (congrArg₂ (· * ·) (a.mul_const m).eq (b.const_mul n).eq)⟩
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_lt (Nat.one_lt_pow pos.ne' (Fact.out : p.Prime).one_lt)
  have e := e.eq.symm
  rw [iterate_frobenius, ← map_pow, Ideal.Quotient.eq, Ideal.mem_span_singleton, hq] at e
  exact ⟨q, e.trans (dvd_of_eq (by ring))⟩

variable [Ints p (Witt p)] [Fits p (Witt p)]

theorem dense (k : ℕ) (w : Witt p) : ∃ (u : Unr p) (y : Witt p), w = Ints.unr u + p ^ k * y := by
  induction k with
  | zero => exact ⟨0, w, by simp⟩
  | succ k ih =>
    obtain ⟨u, y, e⟩ := ih
    obtain ⟨d, -, m⟩ := Ints.exists_digit p y
    obtain ⟨z, h⟩ := Ideal.mem_span_singleton.1 (EF.Op.WittRing.max_eq.le m)
    exact ⟨u + p ^ k * d, z, by rw [map_add, map_mul, map_pow, map_natCast]; linear_combination e + p ^ k * h⟩

theorem exists_ext (j : Unr p →+* R) (h : ∀ u : Unr p, ‖(u.1 : ℂ_[p])‖ < 1 → j u ∈ maximalIdeal R) : ∃ f : Witt p →+* R, ∀ u, f (Ints.unr u) = j u := by
  replace h (u : Unr p) (d : (p : Witt p) ∣ Ints.unr u) := h u (by
    rw [← Ints.e_unr (O := Witt p), Ints.norm_lt_iff]; exact Ideal.mem_of_dvd _ d (Ints.p_mem p _))
  have hp : (p : R) ∈ maximalIdeal R := by simpa only [map_natCast] using h p (by rw [map_natCast])
  have key (k : ℕ) : ∀ u : Unr p, (p : Witt p) ^ k ∣ Ints.unr u → j u ∈ maximalIdeal R ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro u d
      obtain ⟨q, v, e⟩ := periodic u
      have a := d.mul_right (Ints.unr (1 - u ^ (q + 1)))
      rw [← map_mul, e, map_mul, map_natCast, pow_succ', mul_dvd_mul_iff_left EF.Op.WittRing.irreducible.ne_zero] at a
      replace e := congrArg j e
      simp only [map_mul, map_sub, map_one, map_pow, map_natCast] at e
      rw [← Ideal.mul_unit_mem_iff_mem _ (isUnit_one_sub_self_of_mem_nonunits _ (Ideal.pow_mem_of_mem _ (h u ((dvd_pow_self _ k.succ_ne_zero).trans d)) (q + 1) q.succ_pos)), e, pow_succ']
      exact Ideal.mul_mem_mul hp (ih v a)
  have ex (k : ℕ) : ∃ f : Witt p →+* R ⧸ maximalIdeal R ^ k, ∀ u, f (Ints.unr u) = Ideal.Quotient.mk _ (j u) := by
    let q := (Ideal.Quotient.mk (.span {(p : Witt p) ^ k})).comp (Ints.unr (p := p))
    have s : Function.Surjective q := Ideal.Quotient.mk_surjective.forall.2 fun w => (dense k w).imp fun u ⟨y, e⟩ =>
      (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ⟨y, sub_eq_of_eq_add' e⟩)).symm
    obtain ⟨f, e⟩ : ∃ f : _ →+* _, f.comp q = (Ideal.Quotient.mk (maximalIdeal R ^ k)).comp j := ⟨_, q.liftOfSurjective_comp s ⟨(Ideal.Quotient.mk (maximalIdeal R ^ k)).comp j,
      fun u m => Ideal.Quotient.eq_zero_iff_mem.2 (key k u (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 m)))⟩⟩
    exact ⟨f.comp (Ideal.Quotient.mk _), RingHom.congr_fun e⟩
  choose f hf using ex
  refine ⟨IsAdicComplete.liftRingHom (maximalIdeal R) f fun {m n} l => RingHom.ext fun w => ?_, fun u => ?_⟩
  · obtain ⟨u, y, rfl⟩ := dense m w
    have : (p : R ⧸ maximalIdeal R ^ m) ^ m = 0 := by simpa using Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow hp m)
    simp [hf, this]
  refine (IsHausdorff.eq_iff_smodEq (I := maximalIdeal R)).2 fun k => ?_
  rw [smul_eq_mul, Ideal.mul_top]
  exact (IsAdicComplete.mk_liftRingHom ..).trans (hf k u)

theorem e_comp (f : Witt p →+* O) (h : ∀ u : Unr p, f (Ints.unr u) = Ints.unr u) : (Ints.e (p := p)).comp f = Ints.e := RingHom.ext fun w => by
  refine eq_of_norm_sub_le_zero (ge_of_tendsto' (by simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Ints.norm_p (p := p))).mul_const (1 + 1)) fun k => ?_)
  obtain ⟨u, y, rfl⟩ := dense k w
  simp only [RingHom.comp_apply, map_add, h, Ints.e_unr, map_mul, map_pow, map_natCast, add_sub_add_left_eq_sub, ← mul_sub, norm_mul, norm_pow]
  gcongr; exact norm_sub_le_of_le (Ints.norm_le _) (Ints.norm_le _)

variable [Algebra (Witt p) O] [Module.Finite (Witt p) O] {A : Type} [CommRing A] [Algebra (Witt p) A]

def sat (B : Subalgebra (Witt p) A) : Subalgebra (Witt p) A where
  carrier := {y | ∃ k : ℕ, p ^ k * y ∈ B}
  mul_mem' := fun ⟨k, a⟩ ⟨l, b⟩ => ⟨k + l, by convert mul_mem a b using 1; ring⟩
  add_mem' := fun ⟨k, a⟩ ⟨l, b⟩ => ⟨k + l, by convert add_mem (mul_mem (pow_mem (natCast_mem B p) l) a) (mul_mem (pow_mem (natCast_mem B p) k) b) using 1; ring⟩
  algebraMap_mem' _ := ⟨0, by simp⟩

theorem uniform [h : Module.Finite (Witt p) A] {B : Subalgebra (Witt p) A} (all : ∀ y, y ∈ sat B) : ∃ k : ℕ, ∀ y : A, p ^ k * y ∈ B := by
  obtain ⟨s, e⟩ := h.1
  choose k m using all
  refine ⟨s.sup k, fun y => (Submodule.span_le (p := B.toSubmodule.comap (.mulLeft _ ((p : A) ^ s.sup k)))).2 (fun x h => ?_) (e.ge (Submodule.mem_top (x := y)))⟩
  show (p : A) ^ _ * x ∈ B
  rw [← pow_sub_mul_pow _ (Finset.le_sup (f := k) h), mul_assoc]; exact mul_mem (pow_mem (natCast_mem B p) _) (m x)

theorem sub_finite (B : Subalgebra (Witt p) O) : Module.Finite (Witt p) B := .of_injective B.val.toLinearMap Subtype.val_injective

theorem dvd_pow {B : Subalgebra (Witt p) O} {x} (m : x ∈ B) (ne : x ≠ 0) : ∃ k : ℕ, ∃ y ∈ B, (p : O) ^ k = x * y := by
  have := Ints.isDomain p O; have := sub_finite B
  obtain ⟨w, n, d⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := Witt p) (⟨x, m⟩ : B)).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero (Subtype.coe_ne_coe.1 ne))
  obtain ⟨k, h⟩ := Ints.dvd_pow n (Ints.p_mem p _)
  obtain ⟨y, e⟩ := d.trans (map_dvd _ h)
  exact ⟨k, y, y.2, by simpa using congrArg Subtype.val e⟩

theorem exists_sat (f : A →ₐ[Witt p] O) : ∃ (V : Type) (_ : CommRing V) (_ : Algebra (Witt p) V) (m : A →ₐ[Witt p] V) (i : V →ₐ[Witt p] O), Function.Injective i ∧
    (∀ a, i (m a) = f a) ∧ (∀ y, y ∈ sat m.range) ∧ ∀ x y, i x ∣ i y → x ∣ y := by
  refine ⟨sat f.range, inferInstance, inferInstance, f.codRestrict (sat f.range) fun a => ⟨0, by simp⟩, (sat f.range).val, Subtype.val_injective, fun _ => rfl,
    fun ⟨y, k, a, e⟩ => ⟨k, a, Subtype.ext e⟩, fun x y ⟨z, (e : y.1 = x.1 * z)⟩ => ?_⟩
  by_cases h : x.1 = 0; · exact ⟨0, Subtype.ext (by simp [e, h])⟩
  obtain ⟨k, w, m, c⟩ := dvd_pow x.2 h
  obtain ⟨l, d⟩ := mul_mem m y.2
  exact ⟨⟨z, l + k, by rwa [pow_add, c, show (p : O) ^ l * (x.1 * w) * z = p ^ l * (w * y.1) by rw [e]; ring]⟩, Subtype.ext e⟩

theorem ew (w : Witt p) : Ints.e w = (w : ℂ_[p]) := by have := Fits.e_witt (O := Witt p) w; rwa [Algebra.algebraMap_self_apply] at this

theorem exists_norm [Fits p O] (sc : IsScal p (Witt p)) (f : A →ₐ[Witt p] O) : ∃ (V : Type) (_ : CommRing V) (_ : IsScal p V) (_ : Ints p V) (_ : Algebra (Witt p) V)
    (m : A →ₐ[Witt p] V) (i : V →ₐ[Witt p] O), Fits p V ∧ Module.Finite (Witt p) V ∧ (Ints.e (p := p)).comp i.toRingHom = Ints.e ∧ (∀ a, i (m a) = f a) ∧ ∀ y, y ∈ sat m.range := by
  have := Ints.isDomain p O; have := Ints.isDiscreteValuationRing_integers₂ p O
  obtain ⟨V, _, _, m, i, inj, e, s, dv⟩ := exists_sat f
  have : IsDomain V := inj.isDomain i
  have fin : Module.Finite (Witt p) V := .of_injective i.toLinearMap inj
  have : IsNoetherianRing V := .of_finite (Witt p) V
  have : ValuationRing V := ValuationRing.iff_dvd_total.2 ⟨fun x y => (ValuationRing.dvd_total _ _).imp (dv x y) (dv y x)⟩
  have fit (w : Witt p) : (Ints.e (p := p)).comp i.toRingHom (algebraMap _ V w) = w := by
    rw [RingHom.comp_apply, show i.toRingHom (algebraMap _ V w) = _ from i.commutes w, Fits.e_witt]
  have : Function.Injective ((Ints.e (p := p)).comp i.toRingHom) := by rw [RingHom.coe_comp]; exact .comp Ints.inj inj
  obtain ⟨_, I, he⟩ := Ints.exists_of_finite (O := Witt p) _ this fun w => by rw [fit, ew]
  rw [← he] at fit
  have c : (Ints.e (p := p)).comp (algebraMap (Witt p) V) = Ints.e := RingHom.ext fun w => by rw [RingHom.comp_apply, fit, ew]
  have := Ints.isLocalHom c; have := Ints.isDiscreteValuationRing_integers₂ p V; have := Ints.charZero p V
  have : IsAlgClosed (ResidueField V) := .of_ringEquiv _ _ (.ofBijective (ResidueField.map (algebraMap (Witt p) V))
    ⟨RingHom.injective _, fun x => (Ints.residue_onto c x).elim fun w e => ⟨residue _ w, e⟩⟩)
  exact ⟨V, inferInstance, { p_mem := Ints.p_mem p V }, I, inferInstance, m, i, ⟨fit⟩, fin, he.symm, e, s⟩

theorem exists_sep {f g : A →ₐ[Witt p] O} (ne : RingHom.ker f ≠ RingHom.ker g) : ∃ (k : ℕ) (a : A), f a = p ^ k ∧ g a = 0 := by
  have key {f g : A →ₐ[Witt p] O} (h : ¬ RingHom.ker g ≤ RingHom.ker f) : ∃ (k : ℕ) (a : A), f a = p ^ k ∧ g a = 0 := by
    obtain ⟨a, (m : g a = 0), n⟩ := Set.not_subset.1 h
    obtain ⟨k, _, ⟨b, rfl⟩, e⟩ := dvd_pow (f.mem_range_self a) n
    exact ⟨k, a * b, (map_mul ..).trans e.symm, by simp [m]⟩
  by_cases h : RingHom.ker g ≤ RingHom.ker f
  · obtain ⟨k, a, e, z⟩ := key fun l => ne (le_antisymm l h)
    exact ⟨k, p ^ k - a, by simp [e, z]⟩
  · exact key h

theorem exists_factor {V : Type} [CommRing V] [IsScal p V] [Algebra (Witt p) V] [Module.Finite (Witt p) V] (m : A →ₐ[Witt p] V) (s : ∀ y, y ∈ sat m.range)
    (f : A →ₐ[Witt p] O) (le : ∀ a, m a = 0 → f a = 0) : ∃ i : V →+* O, ∀ a, i (m a) = f a := by
  have := Ints.isDomain p O; have := Ints.isDiscreteValuationRing_integers₂ p O; have := Ints.charZero p O
  have eq {a b} (e : m a = m b) : f a = f b := by simpa [sub_eq_zero, e] using le (a - b)
  have p0 : (p : FractionRing O) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  replace s : ∀ y, ∃ (k : ℕ) (a : A), m a = p ^ k * y := s
  choose k a e using s
  have ex (y : V) : ∃ z : FractionRing O, ∀ (l : ℕ) b, m b = p ^ l * y → z = algebraMap O _ (f b) / p ^ l := ⟨algebraMap O _ (f (a y)) / p ^ k y, fun l b h => by
    rw [div_eq_div_iff (pow_ne_zero _ p0) (pow_ne_zero _ p0)]
    simpa using congrArg (algebraMap O (FractionRing O)) (@eq (a y * p ^ l) (b * p ^ k y) (by simp [e, h]; ring))⟩
  choose g hg using ex
  have gm (b : A) : g (m b) = algebraMap O _ (f b) := by simpa using hg (m b) 0 b (by simp)
  let G : V →ₐ[Witt p] FractionRing O := ⟨.mk' ⟨⟨g, by simpa using gm 1⟩, fun x y => show g _ = g x * g y by
      rw [hg x _ _ (e x), hg y _ _ (e y), hg _ (k x + k y) (a x * a y) (by simp [e]; ring)]; simp [pow_add, div_mul_div_comm]⟩
    fun x y => show g _ = g x + g y by
      rw [hg x _ _ (e x), hg y _ _ (e y), hg _ (k x + k y) (a x * p ^ k y + p ^ k x * a y) (by simp [e]; ring), div_add_div _ _ (pow_ne_zero _ p0) (pow_ne_zero _ p0)]; simp [pow_add],
    fun w => show g _ = _ by rw [← m.commutes, gm, f.commutes, ← IsScalarTower.algebraMap_apply]⟩
  choose i hi using fun y => IsIntegrallyClosed.isIntegral_iff.1 (((Algebra.IsIntegral.isIntegral (R := Witt p) y).map G).tower_top (A := O))
  have inj := IsFractionRing.injective O (FractionRing O)
  exact ⟨.mk' ⟨⟨i, inj (by simp only [hi, map_one])⟩, fun _ _ => inj (by simp only [hi, map_mul])⟩ fun _ _ => inj (by simp [hi]), fun b => inj ((hi _).trans (gm b))⟩
end TupleRing

variable {p R} in
theorem exists_tuples {j : L.Blk.Unr p →+* R} {mem : I → R →+* O} [∀ a, IsLocalHom (mem a)] (h : Members j mem) :
    ∃ (_ : Algebra (Witt p) R) (_ : Algebra (Witt p) O) (𝔱 : Tuples p R), Module.Finite (Witt p) R ∧ IsLocalHom (algebraMap (Witt p) R) ∧ Fits p O ∧
      (∀ u (w : Witt p), (w : ℂ_[p]) = u.1 → j u = algebraMap _ _ w) ∧
      ∀ a, ∃ (b : _) (i : 𝔱.O b →+* O), IsLocalHom i ∧ i.comp (algebraMap (Witt p) _) = algebraMap _ _ ∧ mem a = i.comp (𝔱.m b) := by
  obtain ⟨_, _, sc⟩ := exists_wittExtensionIntegers_witt p
  have := h.finite
  have un (a u) : mem a (j u) = Ints.unr u := RingHom.congr_fun (h.unr a) u
  have ew (w : Witt p) : Ints.e w = (w : ℂ_[p]) := Fits.e_witt (O := Witt p) w
  obtain ⟨a₀, -⟩ := not_forall.1 (mt (h.inj 1) one_ne_zero)
  obtain ⟨f, hf⟩ := TupleRing.exists_ext j fun u l k => (Ints.norm_lt_iff (p := p)).1 (by rwa [un, Ints.e_unr]) (k.map (mem a₀))
  have he (a) := TupleRing.e_comp ((mem a).comp f) fun u => by rw [RingHom.comp_apply, hf, un]
  let := f.toAlgebra; let := ((mem a₀).comp f).toAlgebra
  have fit : Fits p O := ⟨fun w => (Ints.e_map (he a₀) w).trans (ew w)⟩
  have : Module.Finite (Witt p) O := Ints.finite (he a₀)
  let M (a) : R →ₐ[Witt p] O := ⟨mem a, fun w => Ints.inj (p := p) ((Ints.e_map (he a) w).trans (Ints.e_map (he a₀) w).symm)⟩
  obtain ⟨J, _, σ, inj, su⟩ : ∃ (J : Type) (_ : Fintype J) (σ : J → I), (Function.Injective fun b => RingHom.ker (M (σ b))) ∧ ∀ a, ∃ b, RingHom.ker (M (σ b)) = RingHom.ker (M a) := by
    choose σ e using fun b : Set.range fun a => RingHom.ker (M a) => b.2
    exact ⟨_, .ofFinite _, σ, fun b c h => Subtype.ext ((e b).symm.trans (h.trans (e c))), fun a => ⟨_, e ⟨_, a, rfl⟩⟩⟩
  choose V _ _ _ _ m i _ _ ei im s using fun b => TupleRing.exists_norm sc (M (σ b))
  have ii (b) : Function.Injective (i b) := Ints.injective (ei b)
  have lo (b) : IsLocalHom (m b).toRingHom := ⟨fun r u => IsUnit.of_map (mem (σ b)) r (show IsUnit (M (σ b) r) from im b r ▸ u.map (i b))⟩
  replace su (a) : ∃ b, ∀ r, m b r = 0 → M a r = 0 := (su a).imp fun b e r z => e.le (show M (σ b) r = 0 by rw [← im, z, map_zero])
  have all (y : ∀ b, V b) : y ∈ TupleRing.sat (Pi.algHom _ _ m).range := by
    rw [← Finset.univ_sum_single y]
    refine sum_mem fun b _ => ?_
    choose k r e z using fun c : {c // b ≠ c} => TupleRing.exists_sep (inj.ne c.2)
    obtain ⟨l, t, (ht : m b t = _)⟩ := s b (y b)
    refine ⟨∑ c, k c + l, (∏ c, r c) * t, funext fun c => ii c (show i c (m c _) = _ from ?_)⟩
    rw [map_mul, map_mul, im, map_prod]
    obtain rfl | ne := eq_or_ne b c
    · simp [e, ht, pow_add, Finset.prod_pow_eq_pow_sum, mul_assoc]
    · rw [Finset.prod_eq_zero (Finset.mem_univ ⟨c, ne⟩) (by exact z ⟨c, ne⟩)]; simp [ne]
  obtain ⟨k, hk⟩ := TupleRing.uniform all
  refine ⟨‹_›, ‹_›, { J, O := V, m := fun b => (m b).toRingHom, witt := fun b => (m b).comp_algebraMap
                      inj := fun r z => h.inj r fun a => (su a).elim fun b e => e r (z b), isOpen := fun e => ?_ },
    .of_injective (Pi.algHom _ _ M).toLinearMap ((injective_iff_map_eq_zero _).2 fun r z => h.inj r (congrFun z)),
    ⟨fun w u => (Ints.isLocalHom (he a₀)).1 w (u.map (mem a₀))⟩, fit, fun u w e => (hf u).symm.trans (congrArg (a₂ := w) f (Ints.inj (p := p) (by rw [Ints.e_unr, ew, e]))), fun a => ?_⟩
  · have ex (b) : ∃ l : ℕ, maximalIdeal (V b) ^ l ≤ .span {(p : V b) ^ (e + k)} := Ideal.exists_pow_le_of_le_radical_of_fg
      (fun y h => (Ints.dvd_pow (pow_ne_zero (e + k) (Nat.cast_ne_zero.2 (NeZero.ne p))) h).imp fun _ => Ideal.mem_span_singleton.2) (IsNoetherian.noetherian _)
    choose l hl using ex
    refine ⟨Finset.univ.sup l, fun y h => ?_⟩
    choose z hz using fun b => Ideal.mem_span_singleton.1 (hl b (Ideal.pow_le_pow_right (Finset.le_sup (Finset.mem_univ b)) (h b)))
    obtain ⟨r, hr⟩ := hk z
    refine ⟨p ^ e * r, Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (show ¬ IsUnit (p : R) from fun u => Ints.p_mem p O (by simpa using u.map (mem a₀))) _), fun b => ?_⟩
    simp [hz, show m b r = p ^ k * z b from congrFun hr b, pow_add, mul_assoc]
  obtain ⟨b, le⟩ := su a
  obtain ⟨g, e⟩ := TupleRing.exists_factor (m b) (s b) (M a) le
  refine ⟨b, g, show IsLocalHom g from ⟨fun y u => by_contra fun n => ?_⟩, RingHom.ext fun w => ?_, RingHom.ext fun r => (e r).symm⟩
  · obtain ⟨l, d⟩ := Ints.dvd_pow (Nat.cast_ne_zero.2 (NeZero.ne p)) n
    exact Ints.p_mem p O (isUnit_of_dvd_unit (by simpa using map_dvd g d) (u.pow l))
  · have := e (algebraMap _ _ w); rwa [AlgHom.commutes, AlgHom.commutes] at this

end ArtinAllFields.EF.MC.TupleFiniteness
