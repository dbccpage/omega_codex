import Gln.GaussianModel.AllRanks.Complexes.RegularityCriteria
import Gln.GaussianModel.AllRanks.Complexes.Devissage
import Gln.GaussianModel.AllRanks.HodgeSign.Defs
import Gln.GaussianModel.AllRanks.Families.EulerCharacteristic
import Gln.GaussianModel.AllRanks.LefschetzLift.Defs

noncomputable section
namespace Grand
open CategoryTheory RamanujanBound RamanujanBound.Axes Toric Filter GradedComplexes
open Sign (IsEffective)
open Chow (ch chernCharacter_add chernCharacter_eq_sum)

variable {E E' : Type} [AddCommGroup E] [AddCommGroup E'] {D D' : Val E → ℝ} {Z : Set (Val E → ℝ)} {ζ : Chow E}

namespace GradedComplexes
variable (𝒜 : ToricAlg E) (X : Fan E)

open Classical in
def Fan.res : MvPolynomial (Val E → ℝ) ℝ →ₐ[ℝ] MvPolynomial X.G ℝ := MvPolynomial.aeval fun D => if h : D ∈ X.G then .X ⟨D, h⟩ else 0

def Fan.cls : MvPolynomial X.G ℝ →ₐ[ℝ] Chow E := MvPolynomial.aeval fun D => Chow.of D.1

@[simp] theorem Fan.res_X (h : D ∈ X.G) : X.res (.X D) = .X ⟨D, h⟩ := by simp [res, h]

@[simp] theorem Fan.cls_X (D : X.G) : X.cls (.X D) = Chow.of D.1 := MvPolynomial.aeval_X ..

theorem Fan.res_X_eq_zero_of_not_isToric (h : ¬IsToric D) : X.res (.X D) = 0 := by simp [res, mt (fun m => X.toric ⟨D, m⟩) h]

theorem eventually_cls_res (p) : ∀ᶠ X : Fan E in fine, X.cls (X.res p) = Chow.mk p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add _ _ a b => filter_upwards [a, b] with X a b using by simp only [map_add, a, b]
  | mul_X p D a =>
    by_cases t : IsToric D
    · filter_upwards [a, eventually_mem t] with X a m using by simp [a, m]
    · simp [Fan.res_X_eq_zero_of_not_isToric _ t, Chow.of_eq_zero_of_not_isToric t]

def eqns (Z : Set (Val E → ℝ)) : Set (Form (graded 𝒜 X.G)) := {y | ∃ D l, D.1 ∈ Z ∧ y = oneForm 𝒜 D l}

@[simp] theorem eqns_empty : eqns 𝒜 X ∅ = ∅ := by simp [eqns]

theorem eqns_single (m : D ∈ X.G) (l : 0 ≤ D) : eqns 𝒜 X {D} = {oneForm 𝒜 ⟨D, m⟩ l} :=
  Set.ext fun _ => ⟨by rintro ⟨_, _, rfl, e⟩; exact e, fun e => ⟨⟨D, m⟩, l, rfl, e⟩⟩

def preNull (Z : Set (Val E → ℝ)) : Ideal (MvPolynomial (Val E → ℝ) ℝ) where
  carrier := {p | ∀ᶠ X in fine, X.res p ∈ nullOn (axes 𝒜 X) (eqns 𝒜 X Z)}
  zero_mem' := by simp
  add_mem' a b := (Eventually.and a b).mono fun X h => map_add X.res .. ▸ add_mem h.1 h.2
  smul_mem' _ _ a := Eventually.mono a fun X h => by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ h

def nullAt (Z : Set (Val E → ℝ)) : Ideal (Chow E) := (preNull 𝒜 Z).map Chow.mk

variable {𝒜 X}

theorem prod_mem_nullOn {ι : Type*} (s : Finset ι) (y : ι → Form (graded 𝒜 X.G)) {Z} (h : (axes 𝒜 X).NoZero (Form.x '' (y '' s))) :
    ∏ i ∈ s, .X (y i).g ∈ nullOn (axes 𝒜 X) Z := by
  replace h := nullOn_mono (Set.subset_union_left (t := Z)) (mem_nullOn_of_noZero (ζ := 1) h)
  induction s using Finset.cons_induction generalizing Z with
  | empty => simpa using h
  | cons i s _ ih => rw [Finset.prod_cons]; exact X_mul_mem_nullOn (ih (by simpa [Set.image_insert_eq, Set.insert_union] using h))

theorem mk_mem_nullAt {p} : Chow.mk p ∈ nullAt 𝒜 Z ↔ ∀ᶠ X in fine, X.res p ∈ nullOn (axes 𝒜 X) (eqns 𝒜 X Z) := by
  refine ⟨fun h => ?_, fun h => Ideal.mem_map_of_mem _ h⟩
  obtain ⟨q, m, e⟩ := (Ideal.mem_map_iff_of_surjective _ Chow.mk_surjective).1 h
  refine ((preNull 𝒜 Z).sub_mem_iff_right m).1 (Ideal.span_le.2 ?_ (Ideal.Quotient.eq.1 e))
  rintro _ (a | ⟨a, b⟩ | φ | ⟨D, a, b, c⟩)
  · exact .of_forall fun X => by simp [X.res_X_eq_zero_of_not_isToric a]
  · filter_upwards [eventually_mem a, eventually_mem b] with X a b
    simpa [a, b, add_mem a b] using X_add_mem_nullOn (𝔸 := axes 𝒜 X) ⟨_, a⟩ ⟨_, b⟩
  · refine .of_forall fun X => (X.res_X (X.lin_mem φ)).symm ▸ ?_
    let y := unitForm 𝒜 ⟨_, X.lin_mem φ⟩ φ le_rfl
    simpa using prod_mem_nullOn {()} (fun _ => y) fun _ => ⟨0, mem_of_dvd (SetLike.one_mem_graded _) y.mem (Ideal.subset_span (by simp))
      (𝒜.unit_mem_full (φ := -φ) (by simp [y])) (by simp [y, ← AddChar.map_add_eq_mul])⟩
  · filter_upwards [eventually_all.2 fun i => eventually_mem (a i)] with X m
    simpa [m] using prod_mem_nullOn .univ (fun i => oneForm 𝒜 ⟨_, m i⟩ (b i)) (by simpa only [Finset.coe_univ, Set.image_univ] using noZero_of_apart 𝒜 X (⟨_, m ·⟩) b c)

theorem oneForm_mul {a b c : X.G} (p q r) (e : a + b = c) : oneForm 𝒜 a p * oneForm 𝒜 b q = oneForm 𝒜 c r :=
  form_ext e (Rees.ext (e ▸ (oneForm 𝒜 a p * oneForm 𝒜 b q).mem) (Rees.of_mem ..) (by simp))

theorem nullOn_le {Z Z'} (h : ∀ (R : Type) [Ring R] [BigLength R] (F : (axes 𝒜 X).Large R), (∀ y ∈ Z', F.Nil y) → ∀ y ∈ Z, F.Nil y) :
    nullOn (axes 𝒜 X) Z ≤ nullOn (axes 𝒜 X) Z' := fun _ k P ⟨R, a, b, c, F, f, n, e⟩ => k P ⟨R, a, b, c, F, f, h R F n, e⟩

theorem Fan.exists_deg (X : Fan E) (Y : Fan E') (f : E →+ E') (m : (fun v : Val E' => X.h.1 (v.comp f)) ∈ Y.G) :
    ∃ d : X.G →+ Y.G, ∀ D v, (d D).1 v = D.1 (v.comp f) :=
  ⟨.mk' (fun D => ⟨fun v => D.1 (v.comp f), let ⟨n, d⟩ := X.mem_iff.1 D.2; Y.mem_of_dominates (nsmul_mem m n) ⟨d.1.comp f, d.2.comp f⟩⟩) fun _ _ => rfl, fun _ _ => rfl⟩

theorem exists_axesMap {ℬ : ToricAlg E'} {f : E →+ E'} (φ : 𝒜.Hom ℬ f) {Y : Fan E'} (m : (fun v : Val E' => X.h.1 (v.comp f)) ∈ Y.G) :
    ∃ F : AxesMap (axes 𝒜 X) (axes ℬ Y), (∀ D v, (F.deg D).1 v = D.1 (v.comp f)) ∧ ∀ x, Rees.val _ (F.ring x) = φ.ring (Rees.val _ x) := by
  obtain ⟨d, w⟩ := X.exists_deg Y f m
  obtain ⟨ψ, mem, val⟩ : ∃ ψ : Rees (filt 𝒜 X.G) →+* Rees (filt ℬ Y.G), (∀ g, ∀ x ∈ graded 𝒜 X.G g, ψ x ∈ graded ℬ Y.G (d g)) ∧
      ∀ x, Rees.val _ (ψ x) = φ.ring (Rees.val _ x) := by
    refine ⟨Rees.lift _ (graded 𝒜 X.G) d (φ.ring.comp (Rees.val _)) fun g x m => ?_, Rees.lift_mem _ _ _ _ _, Rees.val_lift _ _ _ _ _⟩
    exact Submodule.iSup_induction _ (motive := (φ.ring · ∈ _)) (Rees.val_mem m) (fun P a m => le_full (N := ℬ.sec) (P.2.1.comp f)
      (fun _ => (P.2.2 _).trans (w ..).ge) (φ.map_mem P.2.1 m)) (by simp) fun _ _ a b => by rw [map_add]; exact add_mem a b
  have e i : ψ ((axes 𝒜 X).x i) = (unitForm ℬ (d X.h) (f (X.x i)) fun v => (X.le i (v.comp f)).trans (w ..).ge).x :=
    Rees.ext (mem _ _ (Rees.of_mem ..)) (Rees.of_mem ..) (by simp [val, φ.map_unit])
  exact ⟨⟨d, ψ, mem, fun i => e i ▸ Form.central _, exists_pow_mem' ℬ Y (d X.h) _ (fun v => (X.exists_eq (v.comp f)).imp fun _ e => e.trans (w ..).symm)
    fun i => Ideal.subset_span (Set.mem_range.2 ⟨i, e i⟩)⟩, w, val⟩

theorem map_mem_nullAt {ℬ : ToricAlg E'} {f : E →+ E'} (φ : 𝒜.Hom ℬ f) {p} (h : p ∈ nullOn (axes 𝒜 X) (eqns 𝒜 X Z)) :
    Chow.map f (X.cls p) ∈ nullAt ℬ ((fun D (v : Val E') => D (v.comp f)) '' Z) := by
  let u (D : X.G) (v : Val E') := D.1 (v.comp f)
  rw [show Chow.map f (X.cls p) = Chow.mk (p.rename u) from AlgHom.congr_fun (MvPolynomial.algHom_ext (f := (Chow.map f).comp X.cls)
    (g := Chow.mk.comp (MvPolynomial.rename u)) fun D => by simp [Chow.map_of f (X.toric D), u]) p, mk_mem_nullAt]
  filter_upwards [eventually_mem ((X.toric X.h).comp f)] with Y m
  obtain ⟨F, w, val⟩ := exists_axesMap φ m
  replace w D : u D = F.deg D := (funext (w D)).symm
  rw [show Y.res (p.rename u) = p.rename F.deg from AlgHom.congr_fun (MvPolynomial.algHom_ext (f := Y.res.comp (MvPolynomial.rename u)) fun D => by simp [w]) p]
  refine F.rename_mem_nullOn h ?_
  rintro _ ⟨D, l, k, rfl⟩
  exact ⟨_, ⟨F.deg D, le_of_le_of_eq (fun _ => l _) (w D), ⟨_, k, w D⟩, rfl⟩, rfl, Rees.ext (Rees.of_mem ..) (F.mem _ _ (Rees.of_mem ..)) (by simp [val])⟩

theorem cls_mem_nullAt {p} (h : p ∈ nullOn (axes 𝒜 X) (eqns 𝒜 X Z)) : X.cls p ∈ nullAt 𝒜 Z := by
  simpa using map_mem_nullAt (ℬ := 𝒜) (f := .id E) ⟨.id _, fun _ => rfl, fun _ => id⟩ h

variable (X) (χ : Chow E →ₗ[ℝ] ℝ)

def Fan.hilbert : PolyFun X.G := .mk (fun D => χ (ch D.1)) fun g => by
  have e (n) (z : Chow E) : (fwdDiff g)^[n] (fun D => χ (z * ch D.1)) = fun D => χ ((ch g.1 - 1) ^ n * z * ch D.1) := by
    induction n with
    | zero => simp
    | succ n ih => ext D; rw [Function.iterate_succ_apply', ih, fwdDiff, ← map_sub, AddSubgroup.coe_add, chernCharacter_add (X.toric _) (X.toric _)]; ring_nf
  obtain ⟨n, z⟩ := Chow.isNilpotent g.1
  have : Chow.of g.1 ∣ ch g.1 - 1 := by
    simpa [chernCharacter_eq_sum (pow_eq_zero_of_le n.le_succ z), Finset.sum_range_succ'] using Finset.dvd_sum fun k _ => dvd_smul_of_dvd _ (dvd_pow_self _ (Nat.succ_ne_zero k))
  exact ⟨n, by simpa [zero_dvd_iff.1 (z ▸ pow_dvd_pow_of_dvd this n), Pi.zero_def] using e n 1⟩

@[simp] theorem Fan.hilbert_apply (D) : X.hilbert χ D = χ (ch D.1) := rfl

theorem Fan.smul_hilbert (p : MvPolynomial X.G ℝ) : p • X.hilbert χ = X.hilbert (χ ∘ₗ .mulLeft ℝ (X.cls p)) := by
  induction p using MvPolynomial.induction_on generalizing χ with
  | C c => ext; simp [← Algebra.smul_def]
  | add _ _ a b => ext; simp [add_smul, a, b, add_mul]
  | mul_X p g ih =>
    suffices (.X g : MvPolynomial X.G ℝ) • X.hilbert χ = X.hilbert (χ ∘ₗ .mulLeft ℝ (Chow.of g.1)) by ext; simp [mul_smul, this, ih, mul_left_comm]
    obtain ⟨n, z⟩ := Chow.isNilpotent g.1
    ext a
    rw [PolyFun.X_smul_apply (p := ∑ j ∈ .range (n + 2), .monomial j ((j.factorial : ℝ)⁻¹ * χ (ch a.1 * Chow.of g.1 ^ j))) fun k => ?_]
    · simp [Polynomial.coeff_monomial, mul_comm]
    have e : Chow.of (k • g).1 = (k : ℝ) • Chow.of g.1 := (Chow.of_nsmul (X.toric g) k).trans (Nat.cast_smul_eq_nsmul ..).symm
    rw [hilbert_apply, AddSubgroup.coe_add, chernCharacter_add (X.toric _) (X.toric _), chernCharacter_eq_sum (D := (k • g).1) (n := n + 2) (by simp only [e, smul_pow]; simp [pow_add, z]), e]
    simp [Finset.mul_sum, Polynomial.eval_finsetSum, smul_pow, mul_assoc, mul_comm ((k : ℝ) ^ _)]

theorem Fan.eventually_polytope (g : X.G) : ∀ᶠ n : ℕ in atTop, IsPolytope (g + n • X.h).1 := by
  obtain ⟨k, d⟩ := X.mem_iff.1 g.2
  exact (eventually_ge_atTop k).mono fun n l => add_comm _ g ▸ (d.mono (H' := n • X.h.1) (by rw [sub_eq_add_neg, ← sub_nsmul _ l]; exact X.polytope.nsmul _)).1

end GradedComplexes

namespace ToricAlg
variable (𝒜 : ToricAlg E)

def null : Ideal (Chow E) := nullAt 𝒜 ∅

def nullOn (D : Val E → ℝ) : Ideal (Chow E) := nullAt 𝒜 {D}

def Lefschetz (χ : Chow E →ₗ[ℝ] ℝ) : Prop :=
  ∀ {s : ℕ} (τ : Fin s → E) {ϖ : E} {D D' φ q}, IsEffective D → IsEffective D' → D + D' = Sign.poles ϖ →
    (∏ j, Sign.fibre (τ j)) * (Sign.fibre ϖ * φ) ∈ 𝒜.null → (∏ j, Sign.fibre (τ j)) * q ∈ 𝒜.nullOn (D ⊓ D') →
      χ ((∏ j, Sign.fibre (τ j)) * (Chow.of D * q * φ)) = 0

variable {𝒜}

theorem null_le : 𝒜.null ≤ 𝒜.nullOn D := Ideal.map_mono fun _ h => Eventually.mono h fun _ h => nullOn_mono (by simp) h

theorem one_mem_nullOn (d : IsEffective D) {Q} (q : IsPolytope Q) (h : ∀ φ, lin φ ≤ Q → 𝒜.unit φ ∈ full 𝒜.sec (Q - D)) : 1 ∈ 𝒜.nullOn D := by
  rw [← map_one Chow.mk, nullOn, mk_mem_nullAt]
  filter_upwards [eventually_mem d.toric, eventually_mem q.toric] with X a b
  rw [eqns_single 𝒜 X a d.nonneg]
  exact mem_nullOn_of_noZero <| exists_pow_mem 𝒜 X ⟨Q, b⟩ q fun φ l =>
    mem_of_dvd (Rees.of_mem ..) (oneForm 𝒜 ⟨D, a⟩ d.nonneg).mem (Ideal.subset_span ⟨_, rfl, rfl⟩) (h φ l) (by simp)

theorem nullOn_anti (d : IsEffective D) (d' : IsEffective D') (l : D ≤ D') : 𝒜.nullOn D' ≤ 𝒜.nullOn D := Ideal.map_mono fun _ h => by
  filter_upwards [eventually_mem d.toric, eventually_mem d'.toric, h] with X a b h
  refine nullOn_le (fun R _ _ F => ?_) h
  simp only [eqns_single 𝒜 X a d.nonneg, eqns_single 𝒜 X b d'.nonneg, Set.mem_singleton_iff, forall_eq]
  exact (nil_of_dvd · ⟨_, (oneForm_mul (b := ⟨D', b⟩ - ⟨D, a⟩) _ (sub_nonneg.2 l) _ (add_sub_cancel ..)).symm⟩)

theorem mem_nullOn_add (d : IsEffective D) (d' : IsEffective D') (h : ζ ∈ 𝒜.nullOn D) (h' : ζ ∈ 𝒜.nullOn D') : ζ ∈ 𝒜.nullOn (D + D') := by
  obtain ⟨p, rfl⟩ := Chow.mk_surjective ζ
  rw [nullOn, mk_mem_nullAt] at *
  filter_upwards [eventually_mem d.toric, eventually_mem d'.toric, h, h', eventually_fineAxes 𝒜] with X a b h h' _
  rw [eqns_single 𝒜 X a d.nonneg] at h
  rw [eqns_single 𝒜 X b d'.nonneg] at h'
  rw [eqns_single 𝒜 X (add_mem a b) (add_nonneg d.nonneg d'.nonneg), ← oneForm_mul (a := ⟨D, a⟩) (b := ⟨D', b⟩) d.nonneg d'.nonneg _ (by rfl)]
  exact mem_nullOn_mul h h'

theorem mul_mem_null (d : IsEffective D) (h : ζ ∈ 𝒜.nullOn D) : Chow.of D * ζ ∈ 𝒜.null := by
  obtain ⟨p, rfl⟩ := Chow.mk_surjective ζ
  rw [← Chow.mk_X, ← map_mul, null, mk_mem_nullAt]
  filter_upwards [eventually_mem d.toric, mk_mem_nullAt.1 h] with X a h
  rw [map_mul, X.res_X a]
  exact X_mul_mem_nullOn (y := oneForm 𝒜 ⟨D, a⟩ d.nonneg) (by simpa [eqns_single 𝒜 X a d.nonneg] using h)

theorem mul_mem_nullOn (d : IsEffective D) (d' : IsEffective D') (h : ζ ∈ 𝒜.nullOn (D ⊓ D')) : Chow.of D * ζ ∈ 𝒜.nullOn D' := by
  obtain ⟨p, rfl⟩ := Chow.mk_surjective ζ
  rw [← Chow.mk_X, ← map_mul, nullOn, mk_mem_nullAt]
  filter_upwards [eventually_mem d.toric, eventually_mem d'.toric, eventually_mem (d.toric.inf d'.toric), mk_mem_nullAt.1 h] with X a b c h
  rw [map_mul, X.res_X a]
  refine X_mul_mem_nullOn (y := oneForm 𝒜 ⟨D, a⟩ d.nonneg) (nullOn_le (fun R _ _ F => ?_) h)
  simp only [eqns_single 𝒜 X c (le_inf d.nonneg d'.nonneg), eqns_single 𝒜 X b d'.nonneg, Set.forall_mem_insert, Set.mem_singleton_iff, forall_eq]
  refine fun n => nil_of_noZero (noZero_of_apart 𝒜 X (fun i => ![⟨D, a⟩, ⟨D', b⟩] i - ⟨_, c⟩) (by simp [Fin.forall_fin_two])
    fun v => by simpa [Fin.exists_fin_two, sub_eq_zero] using le_total ..) (Set.forall_mem_range.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
  · exact nil_of_dvd n.1 (oneForm_mul (𝒜 := 𝒜) (X := X) _ _ _ (add_sub_cancel ..)).symm.dvd
  · exact nil_of_dvd n.2 (oneForm_mul (𝒜 := 𝒜) (X := X) _ _ _ (add_sub_cancel ..)).symm.dvd

theorem Hom.map_mem_null {ℬ : ToricAlg E'} {f : E →+ E'} (φ : 𝒜.Hom ℬ f) (h : ζ ∈ 𝒜.null) : Chow.map f ζ ∈ ℬ.null := by
  obtain ⟨p, rfl⟩ := Chow.mk_surjective ζ
  obtain ⟨X, e, h⟩ := ((eventually_cls_res p).and (mk_mem_nullAt.1 h)).exists
  simpa [e, null] using map_mem_nullAt φ h

theorem Hom.map_mem_nullOn {ℬ : ToricAlg E'} {f : E →+ E'} (φ : 𝒜.Hom ℬ f) (h : ζ ∈ 𝒜.nullOn D) : Chow.map f ζ ∈ ℬ.nullOn fun v => D (v.comp f) := by
  obtain ⟨p, rfl⟩ := Chow.mk_surjective ζ
  obtain ⟨X, e, h⟩ := ((eventually_cls_res p).and (mk_mem_nullAt.1 h)).exists
  simpa [e, nullOn] using map_mem_nullAt φ h

namespace Sheaf
variable {R : Type} [Ring R] [BigLength R] (S : 𝒜.Sheaf R) (X : Fan E)

scoped instance (priority := 90) : Module 𝒜.A S.M := .compHom _ S.act
scoped instance : SMulCommClass 𝒜.A R S.M := ⟨fun a => (S.act a).map_smul⟩

abbrev mod (G : AddSubgroup (Val E → ℝ)) := toricMod 𝒜 S.sec G S.act_mem

theorem good (g : X.G) (p : IsPolytope g.1) : (axes 𝒜 X).Good (S.mod X.G) g := good_toricMod _ _ _ _ S.exact g (by simpa)

theorem full_sec (p : IsPolytope D) : full S.sec D = S.sec D := full_eq p fun _ q => S.exact.mono q p

abbrev complex : (axes 𝒜 X).Mod R := ⟨((axes 𝒜 X).of R).obj (S.mod X.G), fin_of_good (g := 0) fun n =>
  have p : IsPolytope (0 + n • X.h).1 := .add .zero (X.polytope.nsmul n)
  ⟨S.good X _ p, by have := S.finite p; rwa [← S.full_sec p] at this⟩⟩

theorem hilbert_complex [FineAxes (axes 𝒜 X)] : hilbert (S.complex X) = X.hilbert S.chi :=
  PolyFun.ext_ray X.h fun g => (X.eventually_polytope g).mono fun _ p =>
    (chi_of_good (S.good X _ p)).trans (by have := S.len_sec p; rwa [← S.full_sec p] at this)

theorem chi_null [Algebra ℚ R] (h : ζ ∈ 𝒜.null) : S.chi ζ = 0 := by
  obtain ⟨p, rfl⟩ := Chow.mk_surjective ζ
  obtain ⟨X, ⟨e, h⟩, _⟩ := (((eventually_cls_res p).and (mk_mem_nullAt.1 h)).and (eventually_fineAxes 𝒜)).exists
  simpa [hilbert_complex, X.smul_hilbert, e] using congr($(h _ (isClass_hilbert (S.complex X) (by simp))) 0)

end Sheaf

variable (𝒜) in
@[simps] def model (χ : Chow E →ₗ[ℝ] ℝ) (num : ∀ ζ ∈ 𝒜.null, χ ζ = 0) (h : 𝒜.Lefschetz χ) : Sign.Model E :=
  ⟨χ, 𝒜.null, 𝒜.nullOn, num _, fun _ => null_le, one_mem_nullOn ⟨.zero, le_rfl⟩ .zero fun _ l => 𝒜.unit_mem_full (by simpa using l),
    nullOn_anti, mem_nullOn_add, mul_mem_null, mul_mem_nullOn, h⟩

end ToricAlg
end Grand
