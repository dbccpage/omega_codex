import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusCorrespondence.ConjugateSecond
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.Statement

noncomputable section

namespace PadicSections
namespace G
namespace HE

open Polynomial

theorem exists_zmod_eq_of_pow_eq_self {L : Type} [Field L] (p : ℕ) [Fact p.Prime] (f : ZMod p →+* L) (x : L)
    (hx : x ^ p = x) : ∃ a : ZMod p, f a = x := by
  classical
  have hq : Fintype.card (ZMod p) = p := ZMod.card p
  have hr := FiniteField.roots_X_pow_card_sub_X (ZMod p)
  rw [hq] at hr
  have hmon : (X ^ p - X : (ZMod p)[X]).Monic :=
    monic_X_pow_sub (by rw [degree_X]; exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hdeg : (X ^ p - X : (ZMod p)[X]).natDegree = p :=
    FiniteField.X_pow_card_sub_X_natDegree_eq (ZMod p) (Fact.out : p.Prime).one_lt
  have hP := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon
    (by rw [hr, hdeg, Finset.card_val, Finset.card_univ, hq])
  have hE := congrArg (fun P => eval x (P.map f)) hP
  simp only [hr, Polynomial.map_sub, Polynomial.map_pow, map_X, eval_sub, eval_pow, eval_X,
    Polynomial.map_multiset_prod, Multiset.map_map] at hE
  rw [hx, sub_self] at hE
  rw [Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff] at hE
  obtain ⟨a, -, ha⟩ := Multiset.mem_map.1 hE
  refine ⟨a, ?_⟩
  simp only [Function.comp, Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C] at ha
  exact (sub_eq_zero.1 ha).symm

theorem pow_mem_algebraicConstants_and_map_pow {K : Type} [Field K] (p : ℕ) [Fact p.Prime] (D : Datum K)
    (e1 : D.Om → RatFuncZModClosure p) (he1 : IsConstantFieldEmbedding p D e1) (z : D.Om) (hz : z ^ p = z) :
    ∀ n : ℕ, z ^ n ∈ algebraicConstants p D ∧ e1 (z ^ n) = e1 z ^ n := by
  have hmem : ∀ n : ℕ, z ^ n ∈ algebraicConstants p D := fun n =>
    ⟨1, le_rfl, by rw [pow_one, ← pow_mul, mul_comm, pow_mul, hz]⟩
  intro n
  refine ⟨hmem n, ?_⟩
  induction n with
  | zero => simpa using he1.2.2.1
  | succ n ih =>
    rw [pow_succ, (he1.2.2.2 _ (hmem n) z (by simpa using hmem 1)).2, ih, pow_succ]

theorem fixing_primeField_eq_top {K : Type} [Field K] (p : ℕ) [Fact p.Prime] (D : Datum K)
    (e1 : D.Om → RatFuncZModClosure p) (he1 : IsConstantFieldEmbedding p D e1) : ConstantsFixingSubgroup₂ p D e1 (CkP p D) = ⊤ := by
  have hbot : IntermediateField.adjoin (RatFunc (ZMod p)) (e1 '' CkP p D) = ⊥ := by
    rw [IntermediateField.adjoin_eq_bot_iff]
    rintro _ ⟨z, hz, rfl⟩
    have hz' : z ^ p = z := hz
    have h1 := (pow_mem_algebraicConstants_and_map_pow p D e1 he1 z hz' p).2
    rw [hz'] at h1
    obtain ⟨a, ha⟩ := exists_zmod_eq_of_pow_eq_self p
      ((algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p)).comp (algebraMap (ZMod p) (RatFunc (ZMod p))))
      (e1 z) h1.symm
    rw [SetLike.mem_coe, IntermediateField.mem_bot]
    exact ⟨algebraMap (ZMod p) (RatFunc (ZMod p)) a, ha⟩
  unfold ConstantsFixingSubgroup₂
  rw [hbot, eq_top_iff]
  intro c _
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro y hy
  obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hy
  exact c.commutes r

end HE

theorem levelZeroConjRightStable_holds : LevelZeroConjRightStable := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t ht htc e1 he1 g x c hgx
  exact HE.partnerConjRightStable_holds p K D e1 t _ _ (g : HE.GK K) x hgx c
    (by rw [HE.fixing_primeField_eq_top p D e1 he1]; trivial)

end G
end PadicSections

end
