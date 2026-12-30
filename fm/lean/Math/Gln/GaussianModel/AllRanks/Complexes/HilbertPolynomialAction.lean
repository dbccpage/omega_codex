import Gln.GaussianModel.Ramanujan.Sheaf.Polynomial
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Ideal.Quotient.Operations

noncomputable section
namespace Grand
open Finset RamanujanBound.Hilbert
open MvPolynomial (X C aeval rename)

namespace GradedComplexes
open IsNilpotent
variable {A A' : Type*} [CommRing A] [Algebra ℚ A] [CommRing A'] [Algebra ℚ A'] {a b u v : A}

theorem exists_exp_eq (h : IsNilpotent a) : ∃ c, exp a = 1 + a * (1 + a * c) := by
  obtain ⟨n, h⟩ := h
  rw [exp_eq_sum (k := n + 1 + 1) (pow_eq_zero_of_le (by omega) h), sum_range_succ', sum_range_succ']
  refine ⟨∑ i ∈ range n, ((i + 1 + 1).factorial : ℚ)⁻¹ • a ^ i, ?_⟩
  simp only [mul_add, mul_sum, mul_smul_comm, ← pow_succ']
  simp; ring

theorem exp_inj (ha : IsNilpotent a) (hb : IsNilpotent b) (e : exp a = exp b) : a = b := by
  have n := (Commute.all ..).isNilpotent_add ha hb.neg
  obtain ⟨c, h⟩ := exists_exp_eq n
  rw [exp_add_of_commute (.all ..) ha hb.neg, e, exp_mul_exp_neg_self hb, left_eq_add] at h
  exact add_neg_eq_zero.1 (((Commute.all ..).isNilpotent_mul_right n).isUnit_one_add.mul_left_eq_zero.1 h)

theorem exists_log (h : IsNilpotent (u - 1)) : ∃ a, IsNilpotent a ∧ exp a = u := by
  obtain ⟨n, h⟩ := h
  replace h := pow_eq_zero_of_le n.lt_two_pow_self.le h
  induction n generalizing u with
  | zero => exact ⟨0, .zero, by rw [exp_zero]; linear_combination -h⟩
  | succ n ih =>
    have k : IsNilpotent (u - 1) := ⟨_, h⟩
    obtain ⟨c, e⟩ := exists_exp_eq k.neg
    obtain ⟨b, hb, w⟩ := ih (u := u * exp (-(u - 1))) <| by
      rw [show u * exp (-(u - 1)) - 1 = (u - 1) ^ 2 * (u * c - 1) by rw [e]; ring, mul_pow, ← pow_mul, ← pow_succ', h, zero_mul]
    exact ⟨_, (Commute.all ..).isNilpotent_add hb k, by rw [exp_add_of_commute (.all ..) hb k, w, mul_assoc, exp_neg_mul_exp_self k, mul_one]⟩

def nilLog (u : A) : A := Classical.epsilon fun a => IsNilpotent a ∧ exp a = u

theorem nilLog_spec (h : IsNilpotent (u - 1)) : IsNilpotent (nilLog u) ∧ exp (nilLog u) = u := Classical.epsilon_spec (exists_log h)

theorem nilLog_eq (h : IsNilpotent a) (e : exp a = u) : nilLog u = a :=
  have k := nilLog_spec (e ▸ isNilpotent_exp_sub_one h)
  exp_inj k.1 h (k.2.trans e.symm)

theorem nilLog_mul (h : IsNilpotent (u - 1)) (k : IsNilpotent (v - 1)) : nilLog (u * v) = nilLog u + nilLog v :=
  have a := nilLog_spec h
  have b := nilLog_spec k
  nilLog_eq ((Commute.all ..).isNilpotent_add a.1 b.1) (by rw [exp_add_of_commute (.all ..) a.1 b.1, a.2, b.2])

theorem map_nilLog (f : A →+* A') (h : IsNilpotent (u - 1)) : f (nilLog u) = nilLog (f u) :=
  have a := nilLog_spec h
  (nilLog_eq (a.1.map f) (by rw [← a.1.map_exp, a.2])).symm

variable {G : Type} [AddCommGroup G] {J J' : Ideal (AddMonoidAlgebra ℝ G)}

def Unipotent (J : Ideal (AddMonoidAlgebra ℝ G)) : Prop := ∀ g, diff g ∈ J.radical

theorem Unipotent.inf (h : Unipotent J) (k : Unipotent J') : Unipotent (J ⊓ J') := fun g => (J.radical_inf J').ge ⟨h g, k g⟩

theorem Unipotent.nil (h : Unipotent J) (g : G) : IsNilpotent (Ideal.Quotient.mk J (.single g 1) - 1) :=
  (h g).imp fun _ m => by simpa [diff] using Ideal.Quotient.eq_zero_iff_mem.2 m

def logMap (J : Ideal (AddMonoidAlgebra ℝ G)) : MvPolynomial G ℝ →ₐ[ℝ] AddMonoidAlgebra ℝ G ⧸ J :=
  aeval fun g => nilLog (Ideal.Quotient.mk J (.single g 1))

@[simp] theorem logMap_X (g : G) : logMap J (X g) = nilLog (Ideal.Quotient.mk J (.single g 1)) := MvPolynomial.aeval_X ..

theorem Unipotent.factor (h : Unipotent J) (l : J ≤ J') (ζ) : Ideal.Quotient.factor l (logMap J ζ) = logMap J' ζ :=
  AlgHom.congr_fun (MvPolynomial.algHom_ext (f := (Ideal.Quotient.factorₐ ℝ l).comp (logMap J)) fun g => by
    simpa using map_nilLog (Ideal.Quotient.factor l) (h.nil g)) ζ

theorem Unipotent.exists_eq (h : Unipotent J) (c) : ∃ ζ, Ideal.Quotient.mk J c = logMap J ζ := by
  induction c using AddMonoidAlgebra.induction_on with
  | of g =>
    obtain ⟨⟨n, z⟩, e⟩ := nilLog_spec (h.nil g)
    exact ⟨∑ k ∈ range n, (k.factorial : ℚ)⁻¹ • X g ^ k, e.symm.trans (by simp [exp_eq_sum z, map_rat_smul])⟩
  | add _ _ a b => obtain ⟨⟨x, a⟩, y, b⟩ := And.intro a b; exact ⟨x + y, by simp only [map_add, a, b]⟩
  | smul r _ a => obtain ⟨x, a⟩ := a; exact ⟨r • x, by rw [map_smul (logMap J), ← a]; rfl⟩

def ann (P : G → ℝ) : Ideal (AddMonoidAlgebra ℝ G) where
  carrier := {c | shifts G c P = 0}
  zero_mem' := by simp
  add_mem' := by simp +contextual
  smul_mem' := by simp +contextual

theorem mem_ann {P : G → ℝ} {c} : c ∈ ann P ↔ shifts G c P = 0 := .rfl

theorem unipotent_ann {P : G → ℝ} : Unipotent (ann P) ↔ ∀ g, ∃ n, (fwdDiff g)^[n] P = 0 := by simp only [iterate_eq]; rfl

theorem ann_le_shifts (c) (P : G → ℝ) : ann P ≤ ann (shifts G c P) := fun _ h => by rw [mem_ann] at *; rw [shifts_comm, h, map_zero]

theorem inf_le_ann (P Q : G → ℝ) : ann P ⊓ ann Q ≤ ann (P + Q) := fun _ => by simp +contextual [mem_ann]

variable (G) in
def polynomialFunctionSpace : Submodule ℝ (G → ℝ) where
  carrier := {P | Unipotent (ann P)}
  zero_mem' _ := ⟨0, by simp [mem_ann]⟩
  add_mem' a b g := Ideal.radical_mono (inf_le_ann ..) (Unipotent.inf a b g)
  smul_mem' _ _ h g := (h g).imp fun _ => by simp +contextual only [mem_ann, map_smul, smul_zero, implies_true]

end GradedComplexes

open GradedComplexes

def PolyFun (G : Type) [AddCommGroup G] : Type := polynomialFunctionSpace G

namespace PolyFun
variable {G G' : Type} [AddCommGroup G] [AddCommGroup G'] {P Q : PolyFun G} {ζ ξ : MvPolynomial G ℝ} {g a : G} {n : ℕ}

instance instAddCommGroup : AddCommGroup (PolyFun G) := inferInstanceAs (AddCommGroup (polynomialFunctionSpace G))
instance : Module ℝ (PolyFun G) := inferInstanceAs (Module ℝ (polynomialFunctionSpace G))
instance : FunLike (PolyFun G) G ℝ := ⟨Subtype.val, Subtype.val_injective⟩

def mk (f : G → ℝ) (h : ∀ g, ∃ n, (fwdDiff g)^[n] f = 0) : PolyFun G := ⟨f, unipotent_ann.2 h⟩

@[ext] theorem ext (h : ∀ a, P a = Q a) : P = Q := DFunLike.ext _ _ h
@[simp] theorem coe_mk (f : G → ℝ) (h) : ⇑(mk f h) = f := rfl
@[simp] theorem coe_zero : ⇑(0 : PolyFun G) = 0 := rfl
@[simp] theorem coe_add : ⇑(P + Q) = P + Q := rfl
@[simp] theorem coe_neg : ⇑(-P) = -P := rfl
@[simp] theorem coe_sub : ⇑(P - Q) = P - Q := rfl
@[simp] theorem coe_smul (c : ℝ) : ⇑(c • P) = c • ⇑P := rfl
@[simp] theorem coe_sum {ι : Type*} (s : Finset ι) (P : ι → PolyFun G) : ⇑(∑ i ∈ s, P i) = ∑ i ∈ s, ⇑(P i) := map_sum (polynomialFunctionSpace G).subtype P s

theorem unipotent (P : PolyFun G) : Unipotent (ann P) := P.2

theorem exists_iterate (P : PolyFun G) (g : G) : ∃ n, (fwdDiff g)^[n] P = 0 := unipotent_ann.1 P.2 g

@[irreducible] def act (ζ : MvPolynomial G ℝ) (P : PolyFun G) : PolyFun G :=
  ⟨shifts G (logMap (ann P) ζ).out P, fun g => Ideal.radical_mono (ann_le_shifts ..) (P.2 g)⟩

theorem coe_act {J c} (h : Unipotent J) (l : J ≤ ann P) (e : Ideal.Quotient.mk J c = logMap J ζ) : ⇑(act ζ P) = shifts G c P := by
  have := mem_ann.1 (Ideal.Quotient.eq.1 ((Ideal.Quotient.mk_out _).trans (e ▸ h.factor l ζ).symm))
  rw [map_sub] at this
  unfold act; exact sub_eq_zero.1 this

instance : Module (MvPolynomial G ℝ) (PolyFun G) :=
  letI : SMul (MvPolynomial G ℝ) (PolyFun G) := ⟨act⟩
  have e {J} (h : Unipotent J) (ζ) (P : PolyFun G) l := coe_act (P := P) h l (Ideal.Quotient.mk_out (logMap J ζ))
  .ofMinimalAxioms
    (fun ζ P Q => DFunLike.coe_injective <| show ⇑(act ζ (P + Q)) = act ζ P + act ζ Q by
      have u := P.unipotent.inf Q.unipotent
      rw [e u ζ P inf_le_left, e u ζ Q inf_le_right, e u ζ (P + Q) (inf_le_ann ..), coe_add, map_add])
    (fun ζ ξ P => DFunLike.coe_injective <| show ⇑(act (ζ + ξ) P) = act ζ P + act ξ P by
      rw [e P.2 ζ P le_rfl, e P.2 ξ P le_rfl, ← LinearMap.add_apply, ← map_add]
      exact coe_act P.2 le_rfl (by simp))
    (fun ζ ξ P => DFunLike.coe_injective <| show ⇑(act (ζ * ξ) P) = act ζ (act ξ P) by
      rw [e P.2 ζ _ (e P.2 ξ P le_rfl ▸ ann_le_shifts ..), e P.2 ξ P le_rfl, ← Module.End.mul_apply, ← map_mul]
      exact coe_act P.2 le_rfl (by simp))
    fun P => DFunLike.coe_injective <| (coe_act (c := 1) P.2 le_rfl (by simp)).trans (by simp)

theorem smul_eq {J c} (h : Unipotent J) (l : J ≤ ann P) (e : Ideal.Quotient.mk J c = logMap J ζ) : ⇑(ζ • P) = shifts G c P := coe_act h l e

theorem smul_eq_zero_iff : ζ • P = 0 ↔ logMap (ann P) ζ = 0 := by
  obtain ⟨c, e⟩ := Ideal.Quotient.mk_surjective (logMap (ann P) ζ)
  rw [← DFunLike.coe_fn_eq, smul_eq P.unipotent le_rfl e, ← e, Ideal.Quotient.eq_zero_iff_mem]; rfl

@[simp] theorem C_smul (c : ℝ) : (C c : MvPolynomial G ℝ) • P = c • P :=
  DFunLike.coe_injective <| (smul_eq (c := algebraMap _ _ c) P.unipotent le_rfl ((logMap _).commutes c).symm).trans (by rw [AlgHom.commutes]; rfl)

instance : IsScalarTower ℝ (MvPolynomial G ℝ) (PolyFun G) := .of_algebraMap_smul fun c _ => C_smul c

theorem X_add_smul (a b : G) : (X (a + b) : MvPolynomial G ℝ) • P = (X a + X b : MvPolynomial G ℝ) • P := by
  rw [← sub_eq_zero, ← sub_smul, smul_eq_zero_iff, map_sub, map_add, logMap_X, logMap_X, logMap_X,
    ← nilLog_mul (P.unipotent.nil a) (P.unipotent.nil b), ← map_mul, AddMonoidAlgebra.single_mul_single, mul_one, sub_self]

@[simps!] def derivs (P : PolyFun G) : G →+ PolyFun G := .mk' (fun g => (X g : MvPolynomial G ℝ) • P) fun a b => by rw [X_add_smul, add_smul]

theorem X_pow_smul_eq_zero : (X g ^ n : MvPolynomial G ℝ) • P = 0 ↔ (fwdDiff g)^[n] P = 0 := by
  obtain ⟨z, e⟩ := nilLog_spec (P.unipotent.nil g)
  obtain ⟨c, w⟩ := exists_exp_eq z
  rw [smul_eq_zero_iff, iterate_eq, ← mem_ann, ← Ideal.Quotient.eq_zero_iff_mem, map_pow, map_pow, logMap_X, diff, map_sub, map_one,
    sub_eq_of_eq_add' (e.symm.trans w), mul_pow, (((Commute.all ..).isNilpotent_mul_right z).isUnit_one_add.pow n).mul_left_eq_zero]

theorem exists_X_pow (P : PolyFun G) (g : G) : ∃ n, (X g ^ n : MvPolynomial G ℝ) • P = 0 := (P.exists_iterate g).imp fun _ => X_pow_smul_eq_zero.2

theorem taylor (z : (X g ^ n : MvPolynomial G ℝ) • P = 0) (a : G) :
    P (a + g) = ((∑ k ∈ range n, (k.factorial : ℝ)⁻¹ • X g ^ k : MvPolynomial G ℝ) • P) a := by
  rw [smul_eq_zero_iff, map_pow, logMap_X] at z
  rw [smul_eq (c := .single g 1) P.unipotent le_rfl, shifts_single]
  refine (nilLog_spec (P.unipotent.nil g)).2.symm.trans ?_
  simp only [IsNilpotent.exp_eq_sum z, map_sum, map_smul, map_pow, logMap_X, inv_natCast_smul_eq ℚ ℝ]

theorem X_smul_apply {p : Polynomial ℝ} (h : ∀ k : ℕ, P (a + k • g) = p.eval (k : ℝ)) : ((X g : MvPolynomial G ℝ) • P) a = p.coeff 1 := by
  obtain ⟨n, z⟩ := P.exists_X_pow g
  have e (k j : ℕ) : (X (k • g) ^ j : MvPolynomial G ℝ) • P = (k : ℝ) ^ j • (X g ^ j : MvPolynomial G ℝ) • P := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_smul, ← derivs_apply, map_nsmul, derivs_apply, ih, pow_succ', pow_succ', mul_smul, mul_smul, Nat.cast_smul_eq_nsmul,
        smul_comm (X g : MvPolynomial G ℝ) ((k : ℝ) ^ j)]
  obtain rfl : p = ∑ j ∈ range (2 + n), .monomial j ((j.factorial : ℝ)⁻¹ * ((X g ^ j : MvPolynomial G ℝ) • P) a) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.infinite_range_of_injective Nat.cast_injective).mono (Set.range_subset_iff.2 fun k => ?_))
    rw [Set.mem_ofPred_eq, ← h, taylor (n := 2 + n) (by rw [e, pow_add (X g), mul_smul, z, smul_zero, smul_zero])]
    simp [sum_smul, e, Polynomial.eval_finsetSum, mul_assoc, mul_comm ((k : ℝ) ^ _)]
  simp [Polynomial.coeff_monomial]; omega

def comap (d : G' →+ G) (g : G) : PolyFun G →ₗ[ℝ] PolyFun G' where
  toFun P := mk (fun a => P (d a + g)) fun b => (P.exists_iterate (d b)).imp fun n z => funext fun a => by
    simpa [fwdDiff_iter_eq_sum_shift, add_right_comm] using congrFun z (d a + g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem comap_apply (d : G' →+ G) (a) : comap d g P a = P (d a + g) := rfl

theorem exists_line (P : PolyFun G) (a g : G) : ∃ p : Polynomial ℝ, ∀ k : ℕ, P (a + k • g) = p.eval (k : ℝ) := by
  obtain ⟨n, z⟩ := P.exists_iterate g
  refine ⟨∑ j ∈ range n, ((fwdDiff g)^[j] P a / j.factorial) • descPochhammer ℝ j, fun k => ?_⟩
  rw [shift_eq_sum_fwdDiff_iter g P k a, Polynomial.eval_finsetSum]
  refine sum_congr_of_eq_on_inter (fun j _ l => by simp [iterate_of_le z (by simpa using l)]) (fun j _ l => ?_) fun j _ _ => ?_
  · simp [descPochhammer_eval_eq_descFactorial, show k < j by simpa using l]
  · simp [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]; field_simp

theorem smul_comap (d : G' →+ G) (g : G) (ζ : MvPolynomial G' ℝ) (P : PolyFun G) : ζ • comap d g P = comap d g (rename d ζ • P) := by
  induction ζ using MvPolynomial.induction_on generalizing P with
  | C c => simp
  | add _ _ a b => simp only [add_smul, map_add, a, b]
  | mul_X ζ b ih =>
    rw [map_mul, mul_smul, mul_smul, ← ih, MvPolynomial.rename_X]
    congr 1; ext a
    obtain ⟨p, e⟩ := P.exists_line (d a + g) (d b)
    exact (X_smul_apply fun k => by simp [← e, add_right_comm]).trans (X_smul_apply e).symm

def shift (g : G) : PolyFun G →ₗ[MvPolynomial G ℝ] PolyFun G where
  toFun := comap (.id G) g
  map_add' := map_add _
  map_smul' ζ P := by rw [RingHom.id_apply, smul_comap]; exact congr(comap _ g ($(MvPolynomial.rename_id_apply ζ) • P)).symm

@[simp] theorem shift_apply : shift g P a = P (a + g) := rfl

def delta (g : G) : PolyFun G →ₗ[MvPolynomial G ℝ] PolyFun G := shift g - 1

@[simp] theorem coe_delta : ⇑(delta g P) = fwdDiff g P := rfl

theorem exists_delta_eq (P : PolyFun G) (g : G) : ∃ ξ : MvPolynomial G ℝ, delta g P = ((1 - X g * ξ) * X g) • P := by
  obtain ⟨n, z⟩ := P.exists_X_pow g
  refine ⟨-∑ i ∈ range n, ((i + 1 + 1).factorial : ℝ)⁻¹ • X g ^ i, ?_⟩
  have : shift g P = _ := ext (taylor (n := n + 1 + 1) (by simp [pow_succ', mul_smul, z]))
  refine (congrArg₂ (· - ·) this (one_smul (MvPolynomial G ℝ) P).symm).trans ((sub_smul ..).symm.trans (congrArg (· • P) ?_))
  rw [sum_range_succ', sum_range_succ']
  simp only [mul_neg, sub_neg_eq_add, add_mul, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc, ← pow_succ', ← pow_succ]
  simp [add_comm]

theorem exists_X_smul_eq (P : PolyFun G) (g : G) : ∃ ξ : MvPolynomial G ℝ, (X g : MvPolynomial G ℝ) • P = (1 + ξ * X g) • delta g P := by
  obtain ⟨n, z⟩ := P.exists_X_pow g
  obtain ⟨ξ, e⟩ := P.exists_delta_eq g
  refine ⟨ξ * ∑ i ∈ range n, (X g * ξ) ^ i, ?_⟩
  rw [e, smul_smul, ← sub_eq_zero, ← sub_smul, ← smul_zero (X g ^ 2 * ξ ^ (n + 1)), ← z, smul_smul]
  congr 1; linear_combination (-X g ^ 2 * ξ) * geom_sum_mul_neg (X g * ξ) n

theorem ext_ray (h : G) (e : ∀ g, ∀ᶠ n : ℕ in .atTop, P (g + n • h) = Q (g + n • h)) : P = Q :=
  ext fun g => eq_of_ray (P.exists_iterate h).choose_spec (Q.exists_iterate h).choose_spec (e g)

end PolyFun
end Grand
