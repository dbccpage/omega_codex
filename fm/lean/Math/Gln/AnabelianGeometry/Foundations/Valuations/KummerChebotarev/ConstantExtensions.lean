import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.KummerChebotarev.FiniteFieldModel
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.IsFunctionField

noncomputable section
namespace PadicSections
namespace G
open Polynomial

theorem natDegree_minpoly_le_finrank_ratFunc (p : ℕ) [Fact p.Prime]
    (L : IntermediateField (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p))))
    [FiniteDimensional (RatFunc (ZMod p)) L] (c : HE.Cl (RatFunc (ZMod p)))
    (hc : IsIntegral (ZMod p) c) (hcL : c ∈ L) :
    (minpoly (ZMod p) c).natDegree ≤ Module.finrank (RatFunc (ZMod p)) L := by
  have hK := (ratFunc_isFunctionField p).2.2
  have hci : IsIntegral (RatFunc (ZMod p)) c := Algebra.IsIntegral.isIntegral c
  have hdvd : minpoly (RatFunc (ZMod p)) c ∣ (minpoly (ZMod p) c).map (algebraMap (ZMod p) (RatFunc (ZMod p))) :=
    minpoly.dvd _ _ (by rw [aeval_map_algebraMap]; exact minpoly.aeval _ _)
  have hcoef : ∀ i, IsIntegral (ZMod p) ((minpoly (RatFunc (ZMod p)) c).coeff i) :=
    isIntegral_coeff_of_dvd _ _ (minpoly.monic hc) (minpoly.monic hci) hdvd
  have hlift : (minpoly (RatFunc (ZMod p)) c) ∈ Polynomial.lifts (algebraMap (ZMod p) (RatFunc (ZMod p))) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    exact hK _ (hcoef n).isAlgebraic
  obtain ⟨q, hq, hqd, hqm⟩ := lifts_and_natDegree_eq_and_monic hlift (minpoly.monic hci)
  have hq0 : aeval c q = 0 := by
    rw [← aeval_map_algebraMap (RatFunc (ZMod p)), hq]; exact minpoly.aeval _ _
  have h1 : (minpoly (ZMod p) c).natDegree ≤ q.natDegree :=
    natDegree_le_of_dvd (minpoly.dvd _ _ hq0) hqm.ne_zero
  have h2 : (minpoly (RatFunc (ZMod p)) c).natDegree ≤ Module.finrank (RatFunc (ZMod p)) L := by
    have := minpoly.natDegree_le (A := RatFunc (ZMod p)) (⟨c, hcL⟩ : L)
    rwa [IntermediateField.minpoly_eq] at this
  omega

end G
end PadicSections

namespace PadicSections
namespace G
open Polynomial

theorem pow_prime_pow_factorial_eq_self (p : ℕ) [Fact p.Prime] (c : HE.Cl (RatFunc (ZMod p)))
    (hc : IsIntegral (ZMod p) c) (d : ℕ) (hd : (minpoly (ZMod p) c).natDegree ≤ d) :
    c ^ (p ^ d.factorial) = c := by
  set F := IntermediateField.adjoin (ZMod p) ({c} : Set (HE.Cl (RatFunc (ZMod p))))
  have : FiniteDimensional (ZMod p) F := IntermediateField.adjoin.finiteDimensional hc
  have : Finite F := Module.finite_of_finite (ZMod p)
  let : Fintype F := Fintype.ofFinite F
  have hn := minpoly.natDegree_pos hc
  have hcard : Fintype.card F = p ^ (minpoly (ZMod p) c).natDegree := by
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card, IntermediateField.adjoin.finrank hc]
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hn hd
  have hmem : c ∈ F := IntermediateField.mem_adjoin_simple_self _ _
  have := FiniteField.pow_card_pow k (⟨c, hmem⟩ : F)
  rw [hcard, ← pow_mul, ← hk] at this
  exact congrArg Subtype.val this

end G
end PadicSections

namespace PadicSections
namespace G
open Polynomial

theorem algebraMap_ratFunc_mem_adjoin_X₃ (p : ℕ) [Fact p.Prime]
    (L : IntermediateField (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))) (r : RatFunc (ZMod p)) :
    algebraMap (RatFunc (ZMod p)) L r ∈ IntermediateField.adjoin (algebraicClosure (ZMod p) L).toSubfield
      {algebraMap (RatFunc (ZMod p)) L RatFunc.X} := by
  set E := IntermediateField.adjoin (algebraicClosure (ZMod p) L).toSubfield
      ({algebraMap (RatFunc (ZMod p)) L RatFunc.X} : Set L)
  have hx : algebraMap (RatFunc (ZMod p)) L RatFunc.X ∈ E := IntermediateField.mem_adjoin_simple_self _ _
  have hc : ∀ a : ZMod p, algebraMap (RatFunc (ZMod p)) L (algebraMap (ZMod p) (RatFunc (ZMod p)) a) ∈ E := by
    intro a
    rw [← IsScalarTower.algebraMap_apply]
    have hm : algebraMap (ZMod p) L a ∈ (algebraicClosure (ZMod p) L).toSubfield :=
      (algebraicClosure (ZMod p) L).algebraMap_mem a
    exact E.algebraMap_mem ⟨_, hm⟩
  have polarization_condition : ∀ q : (ZMod p)[X], algebraMap (RatFunc (ZMod p)) L (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) q) ∈ E := by
    intro q
    induction q using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add, map_add]; exact E.add_mem hf hg
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, RatFunc.algebraMap_X,
        RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
      exact E.mul_mem (hc a) (pow_mem hx n)
  induction r using RatFunc.induction_on with
  | f a b _ => rw [map_div₀]; exact E.div_mem (polarization_condition a) (polarization_condition b)

end G
end PadicSections

namespace PadicSections
namespace G
open Polynomial

theorem constant_extension_isFunctionField : ConstantExtensionIsFunctionField₂ := by
  classical
  intro p _ S _
  set L := IntermediateField.adjoin (RatFunc (ZMod p)) (S : Set (HE.Cl (RatFunc (ZMod p)))) with hLdef
  have : FiniteDimensional (RatFunc (ZMod p)) L :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  set I := algebraicClosure (ZMod p) L
  refine ⟨I.toSubfield, ?_, ?_⟩
  · set N := (Module.finrank (RatFunc (ZMod p)) L).factorial
    have hP : (X ^ (p ^ N) - X : (HE.Cl (RatFunc (ZMod p)))[X]) ≠ 0 :=
      FiniteField.X_pow_card_sub_X_ne_zero _ (Nat.one_lt_pow (Nat.factorial_ne_zero _) (Fact.out : p.Prime).one_lt)
    have hroot : ∀ x : I.toSubfield, ((x : L) : HE.Cl (RatFunc (ZMod p))) ∈
        (X ^ (p ^ N) - X : (HE.Cl (RatFunc (ZMod p)))[X]).roots.toFinset := by
      intro x
      have hxi : IsIntegral (ZMod p) (x : L) := x.2
      have hxc : IsIntegral (ZMod p) ((x : L) : HE.Cl (RatFunc (ZMod p))) :=
        hxi.map (IsScalarTower.toAlgHom (ZMod p) L (HE.Cl (RatFunc (ZMod p))))
      have := pow_prime_pow_factorial_eq_self p _ hxc _ (natDegree_minpoly_le_finrank_ratFunc p L _ hxc (x : L).2)
      have h' : ((x : L) : HE.Cl (RatFunc (ZMod p))) ^ (p ^ N) = (x : L) := this
      rw [Multiset.mem_toFinset, mem_roots hP, IsRoot.def, eval_sub, eval_pow, eval_X, h', sub_self]
    exact Finite.of_injective (fun x => (⟨_, hroot x⟩ : (X ^ (p ^ N) - X : (HE.Cl (RatFunc (ZMod p)))[X]).roots.toFinset))
      (fun a b h => by
        have h1 := congrArg Subtype.val h
        exact Subtype.ext (Subtype.ext h1))
  · have hrat := algebraMap_ratFunc_mem_adjoin_X₃ p L
    set ka := I.toSubfield
    set x := algebraMap (RatFunc (ZMod p)) L RatFunc.X with hxdef
    refine ⟨?_, ⟨x, ?_, ?_⟩, ?_⟩
    · let s : Finset L := insert x (S.attach.image
        (fun s => (⟨s.1, IntermediateField.subset_adjoin _ _ s.2⟩ : L)))
      refine ⟨s, eq_top_iff.mpr (fun y hT => ?_)⟩
      clear hT
      obtain ⟨y, hy⟩ := y
      induction hy using IntermediateField.adjoin_induction with
      | mem z hz =>
        exact IntermediateField.subset_adjoin _ _ (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨⟨z, hz⟩, Finset.mem_attach _ _, rfl⟩))
      | algebraMap r =>
        have hs : ({x} : Set L) ⊆ (s : Set L) := by simp [s]
        exact IntermediateField.adjoin.mono _ _ _ hs (hrat r)
      | add z w hz hw ihz ihw => exact add_mem ihz ihw
      | inv z hz ih => exact inv_mem ih
      | mul z w hz hw ihz ihw => exact mul_mem ihz ihw
    · have h1 : Transcendental (ZMod p) x := by
        rw [hxdef, transcendental_algebraMap_iff (algebraMap (RatFunc (ZMod p)) L).injective,
          ← RatFunc.algebraMap_X,
          transcendental_algebraMap_iff (IsFractionRing.injective (ZMod p)[X] (RatFunc (ZMod p)))]
        exact Polynomial.transcendental_X (ZMod p)
      exact h1.algebraicClosure
    · let E := IntermediateField.adjoin ka ({x} : Set L)
      let ψ : RatFunc (ZMod p) →+* E := (algebraMap (RatFunc (ZMod p)) L).codRestrict E hrat
      letI : Algebra (RatFunc (ZMod p)) E := ψ.toAlgebra
      haveI : IsScalarTower (RatFunc (ZMod p)) E L := IsScalarTower.of_algebraMap_eq (fun r => rfl)
      exact ⟨fun a => (Algebra.IsAlgebraic.isAlgebraic (R := RatFunc (ZMod p)) a).extendScalars ψ.injective⟩
    · intro a ha
      have h2 : a ∈ algebraicClosure I L := mem_algebraicClosure_iff.mpr ha
      rw [algebraicClosure.algebraicClosure_eq_bot] at h2
      obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.mp h2
      exact ⟨y, rfl⟩

end G
end PadicSections
