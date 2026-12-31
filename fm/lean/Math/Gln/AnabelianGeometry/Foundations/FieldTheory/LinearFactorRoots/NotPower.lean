import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MobiusKummerClass.AutomorphismDegree

noncomputable section

namespace PadicSections
namespace G
namespace LinearFactorNotPower

open ConstantAutomorphismDegree

variable {p : ℕ} [Fact p.Prime]

theorem transcendental_zmod_zz : Transcendental (ZMod p) (HE.ratFuncVariableInClosure (F := ZMod p)) := by
  have h1 : Transcendental (ZMod p) (RatFunc.X : RatFunc (ZMod p)) := by
    rw [← RatFunc.algebraMap_X]
    exact (transcendental_algebraMap_iff (RatFunc.algebraMap_injective (ZMod p))).mpr
      (Polynomial.transcendental_X (ZMod p))
  exact (transcendental_algebraMap_iff
    (algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))).injective).mpr h1

theorem common_m (t : Finset (HE.Cl (RatFunc (ZMod p))))
    (ht : ∀ x ∈ t, x ∈ HE.kSet (K := RatFunc (ZMod p)) p) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ x ∈ t, x ^ (p ^ m) = x := by
  classical
  choose n hn1 hnx using ht
  refine ⟨∏ x ∈ t.attach, n x.1 x.2, Finset.one_le_prod' (fun x _ => hn1 x.1 x.2), fun x hx => ?_⟩
  have h := pow_iter (n x hx) x (hnx x hx) (∏ y ∈ t.attach.erase ⟨x, hx⟩, n y.1 y.2)
  rw [← Finset.mul_prod_erase t.attach (fun y => n y.1 y.2) (Finset.mem_attach _ ⟨x, hx⟩)]
  exact h

section

variable (F₀ : IntermediateField (ZMod p) (HE.Cl (RatFunc (ZMod p)))) [Algebra.IsAlgebraic (ZMod p) F₀]

theorem transcendental_zz : Transcendental F₀ (HE.ratFuncVariableInClosure (F := ZMod p)) :=
  (Algebra.IsAlgebraic.transcendental_iff (ZMod p) F₀).mp transcendental_zmod_zz

theorem iota_hyp : nonZeroDivisors (Polynomial F₀) ≤ (nonZeroDivisors (HE.Cl (RatFunc (ZMod p)))).comap
    (Polynomial.eval₂RingHom (algebraMap F₀ (HE.Cl (RatFunc (ZMod p)))) (HE.ratFuncVariableInClosure (F := ZMod p))) := by
  intro P hP
  rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
  have hP0 : P ≠ 0 := nonZeroDivisors.ne_zero hP
  intro h
  exact transcendental_zz F₀ ⟨P, hP0, h⟩

def iota : RatFunc F₀ →+* HE.Cl (RatFunc (ZMod p)) :=
  RatFunc.liftRingHom (Polynomial.eval₂RingHom (algebraMap F₀ _) (HE.ratFuncVariableInClosure (F := ZMod p))) (iota_hyp F₀)

theorem iota_poly (P : Polynomial F₀) :
    iota F₀ (algebraMap (Polynomial F₀) (RatFunc F₀) P) = Polynomial.aeval (HE.ratFuncVariableInClosure (F := ZMod p)) P := by
  have h := RatFunc.liftRingHom_apply_div
    (Polynomial.eval₂RingHom (algebraMap F₀ (HE.Cl (RatFunc (ZMod p)))) (HE.ratFuncVariableInClosure (F := ZMod p)))
    (iota_hyp F₀) P 1
  rw [map_one, div_one, map_one, div_one] at h
  exact h

theorem mem_range_ratFunc (r : RatFunc (ZMod p)) :
    algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p))) r ∈ (iota F₀).fieldRange := by
  let S : Subfield (RatFunc (ZMod p)) :=
    (iota F₀).fieldRange.comap (algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p))))
  have hX : RatFunc.X ∈ S := by
    show algebraMap _ _ RatFunc.X ∈ (iota F₀).fieldRange
    refine ⟨algebraMap (Polynomial F₀) (RatFunc F₀) Polynomial.X, ?_⟩
    rw [iota_poly]
    simp [HE.ratFuncVariableInClosure]
  have hpoly : ∀ P : Polynomial (ZMod p), algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) P ∈ S := by
    intro P
    induction P using Polynomial.induction_on with
    | C a =>
      rw [← ZMod.natCast_zmod_val a, map_natCast, map_natCast]
      exact natCast_mem S _
    | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
    | monomial n a _ =>
      rw [map_mul, map_pow, RatFunc.algebraMap_X]
      refine mul_mem ?_ (mul_mem (pow_mem hX n) hX)
      rw [← ZMod.natCast_zmod_val a, map_natCast, map_natCast]
      exact natCast_mem S _
  have : r ∈ S := by
    rw [← RatFunc.num_div_denom r]
    exact div_mem (hpoly _) (hpoly _)
  exact this

theorem mem_range_F₀ (x : HE.Cl (RatFunc (ZMod p))) (hx : x ∈ F₀) : x ∈ (iota F₀).fieldRange := by
  refine ⟨algebraMap (Polynomial F₀) (RatFunc F₀) (Polynomial.C ⟨x, hx⟩), ?_⟩
  rw [iota_poly]
  simp

end

theorem intDegree_pow {K : Type} [Field K] (x : RatFunc K) (hx : x ≠ 0) (k : ℕ) :
    RatFunc.intDegree (x ^ k) = k * RatFunc.intDegree x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem X_sub_constant_ne_pow (c : HE.Cl (RatFunc (ZMod p))) (hc : c ∈ HE.kSet (K := RatFunc (ZMod p)) p) (q : ℕ)
    (hq : 2 ≤ q) (b : HE.Cl (RatFunc (ZMod p))) (hb : b ∈ HE.kz (F := ZMod p) p) :
    b ^ q ≠ HE.ratFuncVariableInClosure - c := by
  intro hbq
  classical
  haveI : CharP (HE.Cl (RatFunc (ZMod p))) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (HE.Cl (RatFunc (ZMod p)))).injective p
  obtain ⟨t, ht, hbt⟩ := IntermediateField.exists_finset_of_mem_adjoin hb
  obtain ⟨m, hm1, hm⟩ := common_m (insert c t) (by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hc
    · exact ht hx)
  let F₀ := FiniteSubfieldOfDegree (HE.Cl (RatFunc (ZMod p))) m
  haveI : Finite F₀ := (card_finiteSubfieldOfDegree _ m hm1).1
  haveI : FiniteDimensional (ZMod p) F₀ := Module.Finite.of_finite
  let R : IntermediateField (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p))) :=
    (iota F₀).fieldRange.toIntermediateField (mem_range_ratFunc F₀)
  have hbR : b ∈ R := (IntermediateField.adjoin_le_iff.mpr (fun x hx =>
    mem_range_F₀ F₀ x ((mem_finiteSubfieldOfDegree m x).2 (hm x (Finset.mem_insert_of_mem hx))))) hbt
  obtain ⟨β, hβ⟩ := hbR
  have hc0 : c ∈ F₀ := (mem_finiteSubfieldOfDegree m c).2 (hm c (Finset.mem_insert_self c t))
  have hβq : β ^ q = algebraMap (Polynomial F₀) (RatFunc F₀) (Polynomial.X - Polynomial.C ⟨c, hc0⟩) := by
    apply (iota F₀).injective
    rw [map_pow, hβ, hbq, iota_poly]
    simp [HE.ratFuncVariableInClosure]
  have hne : algebraMap (Polynomial F₀) (RatFunc F₀) (Polynomial.X - Polynomial.C ⟨c, hc0⟩) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (RatFunc.algebraMap_injective F₀)]
    exact Polynomial.X_sub_C_ne_zero _
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hβq
    exact hne hβq.symm
  have hdeg : (q : ℤ) * RatFunc.intDegree β = 1 := by
    rw [← intDegree_pow β hβ0 q, hβq, RatFunc.intDegree_polynomial, Polynomial.natDegree_X_sub_C]
    simp
  have := Int.eq_one_of_mul_eq_one_right (by positivity) hdeg
  omega

end LinearFactorNotPower
end G
end PadicSections
