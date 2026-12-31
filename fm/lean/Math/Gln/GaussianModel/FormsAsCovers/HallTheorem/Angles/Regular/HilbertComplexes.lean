import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.Regular.KoszulComplex
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.Lagrange

noncomputable section

namespace FormsAsCovers.Hall.Angles.Regular

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Polynomial Finset

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {p q : ℝ[X]}

def jet (r : ℕ) : ℝ[X] →ₗ[ℝ] Jet r := .pi fun k => lcoeff ℝ 0 ∘ₗ derivative ^ k.1

theorem jet_apply (p : ℝ[X]) (k) : jet r p k = (derivative^[k] p).coeff 0 := by simp [jet, Module.End.pow_apply]

theorem der_jet (l : p.natDegree ≤ r) (k : ℕ) : (der ^ k : Jet r →L[ℝ] _) (jet r p) = jet r (derivative^[k] p) := funext fun i => by
  rw [der_pow, jet_apply, ← Function.iterate_add_apply]; split
  exacts [jet_apply .., by rw [iterate_derivative_eq_zero (by omega), coeff_zero]]

theorem jet_taylor (l : p.natDegree ≤ r) (a : ℝ) : jet r (taylor a p) = move a (jet r p) := by
  have : taylor a p = ∑ k ∈ range (r + 2), (a ^ k / k.factorial) • derivative^[k] p := Polynomial.funext fun x => by
    rw [taylor_eval, add_comm, ← taylor_eval, eval_eq_sum_range' (n := r + 2) (by rw [natDegree_taylor]; omega), eval_finsetSum]
    refine sum_congr rfl fun k _ => ?_
    rw [taylor_coeff, ← factorial_smul_hasseDeriv]; simp; field_simp
  rw [this, sum_range_succ', map_add, add_comm, map_sum, move]
  simp only [map_smul, ← der_jet l]
  simp [quot, smul_sum, smul_smul, pow_succ, div_mul_eq_mul_div, mul_comm a]

theorem eq_of_eval_intCast_eq (h : ∀ n : ℤ, p.eval (n : ℝ) = q.eval (n : ℝ)) : p = q :=
  eq_of_infinite_eval_eq _ _ ((Set.infinite_range_of_injective Int.cast_injective).mono (Set.range_subset_iff.2 h))

namespace Divisible

variable (d : Divisible 𝔸)

theorem exists_poly (X : 𝔸.Mod R) : ∃ p : ℝ[X], p.natDegree ≤ r ∧ ∀ a : ℚ, X.obj.chi (d.deg a) = p.eval (a : ℝ) := by
  obtain ⟨p, deg, val⟩ := exists_chi_poly (E := X) (a := 0)
  refine ⟨p, deg, fun a => ?_⟩
  obtain ⟨x, mem, no⟩ := d.sections (1 / a.den) (by positivity)
  generalize hg : d.deg (1 / a.den) = g at mem
  obtain ⟨c, h⟩ := koszul_induction mem no (P := fun k E => isFin _ E → ∃ c : ℕ → ℝ, ∀ n : ℤ, E.chi (n • g) = ∑ i ∈ range k, c i * Ring.choose (n : ℝ) i)
    (fun _ z _ => by simp [chi, Large.isZero_iff.1 z]) (fun k E C _ t ih f => by
      have fin := t.isExt.fin₃ f (KeepsFin.fin f)
      obtain ⟨c, h⟩ := ih fin
      have e (n : ℤ) : E.chi ((n + 1) • g) - ∑ i ∈ range k, c i * Ring.choose (n + 1 : ℝ) (i + 1) =
          E.chi (n • g) - ∑ i ∈ range k, c i * Ring.choose (n : ℝ) (i + 1) := by
        rw [show E.chi ((n + 1) • g) = chi ((𝔸.twist R g).obj E) (n • g) by simp [chi, add_smul], chi_add t.isExt f fin, h]
        simp only [Ring.choose_succ_succ, mul_add, sum_add_distrib]; ring
      refine ⟨(Nat.casesOn · (E.chi 0) c), fun n => ?_⟩
      simpa [sum_range_succ', sub_eq_iff_eq_add'] using Function.Periodic.int_mul_eq (c := 1)
        (f := fun n : ℤ => E.chi (n • g) - ∑ i ∈ range k, c i * Ring.choose (n : ℝ) (i + 1)) (by simpa using e) n) X.obj X.2
  obtain ⟨q, h⟩ : ∃ q : ℝ[X], ∀ n : ℤ, X.obj.chi (d.deg (n / a.den)) = q.eval (n : ℝ) := ⟨∑ i ∈ range (r + 1), C (c i / i.factorial) * descPochhammer ℝ i, fun n => by
    rw [← mul_one_div, ← zsmul_eq_mul, map_zsmul, hg]
    simp [h, eval_finsetSum, Ring.choose_eq_smul, ← aeval_eq_smeval, ← eval_map_algebraMap, div_eq_mul_inv, mul_assoc]⟩
  obtain rfl : p = q.comp (.X * C (a.den : ℝ)) := eq_of_eval_intCast_eq fun n => by
    rw [← val, zero_add, ← d.one, ← map_zsmul]; simpa using h (n * a.den)
  simpa [Rat.num_div_den, show (a * a.den : ℝ) = a.num from mod_cast a.mul_den_eq_num] using h a.num

variable (R) in
abbrev setting {L : ℚ} (pos : 0 < L) : Setting r where
  D := 𝔸.Mod R
  T a := FinPart.map (𝔸.twist R (d.deg (L * a)))
  add a b c e := have i := 𝔸.twistAdd R (d.deg (L * a)) (d.deg (L * b)) (d.deg (L * c)) (by rw [← e, mul_add, map_add])
    NatIso.ofComponents (fun X => ObjectProperty.isoMk _ (i.app X.obj)) fun f => ObjectProperty.hom_ext _ (i.hom.naturality f.hom)
  zero := have i : 𝔸.twist R (d.deg (L * 0)) ≅ 𝟭 _ := eqToIso (by simp) ≪≫ 𝔸.twistZero R
    NatIso.ofComponents (fun X => ObjectProperty.isoMk _ (i.app X.obj)) fun f => ObjectProperty.hom_ext _ (i.hom.naturality f.hom)
  span a a0 δ δ0 := by
    obtain ⟨ι, _, x, h⟩ := exists_sections (R := R) (d.deg.comp (.mulLeft L)) (fun a p => d.sections _ (mul_pos pos p)) δ0 a a0
    refine ⟨Fintype.card ι, fun i => ⟨fun X => ObjectProperty.homMk ((x ((Fintype.equivFin ι).symm i)).app X.obj),
      fun _ _ f => ObjectProperty.hom_ext _ ((x _).naturality f.hom)⟩, fun X Q q z far => ObjectProperty.hom_ext _ ?_⟩
    exact h q.hom ((Fintype.equivFin ι).symm.surjective.forall.2 fun i => congrArg (·.hom) (z i))
      fun b m j l => (FinPart.perp_iff.1 (far b m j l)).of_iso (FinPart.shiftIso ..) (.refl _)
  dies a t add := by
    have h {a} (p : 0 < a) {t : 𝔸.Mod R → ℝ} (add : TriAdditive t) := (d.sections (L * a) (mul_pos pos p)).elim fun _ k => iterate_difference_eq_zero k.1 k.2 add
    have e {a b c} (e : a + b = c) (X : 𝔸.Mod R) : (FinPart.map (𝔸.twist R b)).obj ((FinPart.map (𝔸.twist R a)).obj X) ≅ (FinPart.map (𝔸.twist R c)).obj X :=
      ObjectProperty.isoMk _ ((𝔸.twistAdd R a b c e).app X.obj)
    have z (X : 𝔸.Mod R) : (FinPart.map (𝔸.twist R 0)).obj X ≅ X := ObjectProperty.isoMk _ ((𝔸.twistZero R).app X.obj)
    obtain n | rfl | p := lt_trichotomy a 0
    · replace h := h (neg_pos.2 n) add
      generalize r + 1 = k at h ⊢
      induction k generalizing t with
      | zero => exact h
      | succ k ih =>
        refine ih _ ((add.comp (FinPart.map (𝔸.twist R (d.deg (L * a))))).sub add) (funext fun X => ?_)
        have key (k X) : (fun t X => t ((FinPart.map (𝔸.twist R (d.deg (L * -a)))).obj X) - t X)^[k] (fun X => t ((FinPart.map (𝔸.twist R (d.deg (L * a)))).obj X) - t X) X =
            -(fun t X => t ((FinPart.map (𝔸.twist R (d.deg (L * -a)))).obj X) - t X)^[k + 1] t ((FinPart.map (𝔸.twist R (d.deg (L * a)))).obj X) := by
          induction k generalizing X with
          | zero => exact (neg_sub ..).symm.trans (congrArg (fun x => -(x - _)) (add.iso (e (by simp) X ≪≫ z X)).symm)
          | succ k ih =>
            have add := Function.Iterate.rec (f := fun t X => t ((FinPart.map (𝔸.twist R (d.deg (L * -a)))).obj X) - t X) TriAdditive add (fun _ h => (h.comp _).sub h) (k + 1)
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (n := k + 1), ih, ih, add.iso (e rfl X ≪≫ (e (add_comm ..) X).symm)]; ring
        rw [key, h]; exact neg_zero
    · rw [mul_zero, map_zero, Function.iterate_succ_apply]; simp only [add.iso (z _), sub_self]
      exact Function.iterate_fixed (by simp) r
    · exact h p add
  χ X := jet r ((d.exists_poly X).choose.comp (C (L : ℝ) * .X))
  additive X Y Z t := by
    dsimp only; rw [← map_add, ← add_comp]; congr 2
    refine eq_of_eval_intCast_eq fun n => ?_
    rw [eval_add, ← Rat.cast_intCast]; simp only [← (d.exists_poly _).choose_spec.2]; exact chi_add (FinPart.isExt_iff.1 t) X.2 Z.2 _
  χ_twist a X := by
    rw [← jet_taylor (natDegree_comp_le.trans (by simpa [pos.ne'] using (d.exists_poly X).choose_spec.1))]
    refine congrArg _ (eq_of_eval_intCast_eq fun n => ?_)
    rw [← Rat.cast_intCast]
    simp only [taylor_eval, eval_comp, eval_mul, eval_C, eval_X, ← Rat.cast_add, ← Rat.cast_mul, ← (d.exists_poly _).choose_spec.2]
    simp [chi, mul_add]

theorem move_χ {L : ℚ} (pos : 0 < L) (X : 𝔸.Mod R) (n : ℕ) : move (n * (L : ℝ)⁻¹) ((d.setting R pos).χ X) 0 = X.obj.chi (n • 𝔸.h) := by
  obtain ⟨l, h⟩ := (d.exists_poly X).choose_spec
  rw [← d.one, ← map_nsmul, h]
  refine (congrFun (jet_taylor (natDegree_comp_le.trans (by simpa [pos.ne'] using l)) _) 0).symm.trans ?_
  simp [jet_apply, mul_left_comm, pos.ne']

variable (r) in
theorem exists_basis {L : ℚ} (pos : 0 < L) : ∃ v : Fin (r + 1) → Jet r, ∀ {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B]
    [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {𝔸 : Axes 𝒜 r} (d : Divisible 𝔸) {R : Type} [Ring R] [BigLength R] (X : 𝔸.Mod R),
    (d.setting R pos).χ X = ∑ n, X.obj.chi (n.1 • 𝔸.h) • v n := by
  refine ⟨fun n => jet r ((Lagrange.basis univ (fun n : Fin (r + 1) => (n : ℝ)) n).comp (C (L : ℝ) * .X)), fun {_ _ _} _ _ _ _ _ {_} _ {_} d _ _ _ X => ?_⟩
  obtain ⟨l, h⟩ := (d.exists_poly X).choose_spec
  refine (congrArg (fun p : ℝ[X] => jet r (p.comp _)) (Lagrange.eq_interpolate (s := univ) (v := fun n : Fin (r + 1) => (n : ℝ))
    (Nat.cast_injective.comp Fin.val_injective).injOn ((degree_le_of_natDegree_le l).trans_lt (by rw [card_fin]; exact_mod_cast r.lt_succ_self)))).trans ?_
  rw [Lagrange.interpolate_apply, Polynomial.sum_comp, map_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [← d.one, ← map_nsmul, h, ← smul_eq_C_mul, smul_comp, map_smul]; simp

end Divisible

end FormsAsCovers.Hall.Angles.Regular
