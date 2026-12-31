import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InductiveStep
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
set_option linter.style.haveILetI false
namespace BaseChangeAndInduction.Q
open CharactersWithLocalConditions AutomorphyLiftingStatement

variable {k k' : Fld} [NumberField k] [NumberField k']

def fib (h : k ≤ k') (v : AutomorphicTensorProduct.Pl k) : letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
    {w : AutomorphicTensorProduct.Pl k' // AutomorphicTensorProduct.und h w = v} ≃ v.asIdeal.primesOver (𝓞 k') :=
  letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
  { toFun := fun w => ⟨w.1.asIdeal, w.1.isPrime, ⟨((AutomorphicTensorProduct.placeBelow_eq_iff₃ h w.1 v).1 w.2).symm⟩⟩
    invFun := fun q => ⟨⟨q.1, q.2.1, fun e => v.ne_bot (by
        rw [q.2.2.over, e]
        exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 k) (𝓞 k')))⟩,
      (AutomorphicTensorProduct.placeBelow_eq_iff₃ _ _ _).2 q.2.2.over.symm⟩
    left_inv := fun w => rfl
    right_inv := fun q => rfl }

theorem finrank_eq (h : k ≤ k') : letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
    Module.finrank k k' = (Gal k').relIndex (Gal k) := by
  letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
  haveI : IsScalarTower ℚ k k' := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have a := Module.finrank_mul_finrank ℚ k k'
  have b := Subgroup.relIndex_mul_index (Gal_anti h)
  rw [WeilDeligneTheory.gal_index, WeilDeligneTheory.gal_index, ← a, mul_comm] at b
  exact (Nat.eq_of_mul_eq_mul_left Module.finrank_pos b).symm

theorem finrank_int (h : k ≤ k') : letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
    Module.finrank (𝓞 k) (𝓞 k') = (Gal k').relIndex (Gal k) := by
  letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
  rw [← finrank_eq h, IsFractionRing.finrank_eq (𝓞 k) k (𝓞 k') k']

theorem mem_primesOver (h : k ≤ k') {v : AutomorphicTensorProduct.Pl k} {P : Ideal Zb} [P.IsMaximal]
    (hP : P.under (𝓞 k) = v.asIdeal) : letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
    P.under (𝓞 k') ∈ v.asIdeal.primesOver (𝓞 k') := by
  letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
  exact ⟨Ideal.IsPrime.under _ _, ⟨by rw [← hP]; rfl⟩⟩

theorem exists_max (h : k ≤ k') {v : AutomorphicTensorProduct.Pl k} {q : Ideal (𝓞 k')}
    (hq : letI := (AutomorphicRepresentationsGL.incl h).toAlgebra; q ∈ v.asIdeal.primesOver (𝓞 k')) :
    ∃ P : Ideal Zb, P.IsMaximal ∧ P.under (𝓞 k') = q ∧ P.under (𝓞 k) = v.asIdeal := by
  letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
  have : q.IsMaximal := ((fib h v).symm ⟨q, hq⟩).1.isMaximal
  obtain ⟨P, hP, e⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) q
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective (𝓞 k') Zb)]; exact bot_le)
  refine ⟨P, hP, e, ?_⟩
  have := hq.2.over
  rw [this, ← e]; rfl

theorem split_ramificationIdx_inertiaDeg (h : k ≤ k') (v : AutomorphicTensorProduct.Pl k) : letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
    (AutomorphicTensorProduct.SplitIn h v ↔ ∀ q ∈ v.asIdeal.primesOver (𝓞 k'), q.ramificationIdx (𝓞 k) * q.inertiaDeg (𝓞 k) = 1) := by
  letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
  have : Fintype (v.asIdeal.primesOver (𝓞 k')) := (Algebra.QuasiFinite.finite_primesOver v.asIdeal).fintype
  have hs := Ideal.sum_ramification_inertia_eq_finrank (R := 𝓞 k) (S := 𝓞 k') v.asIdeal
  rw [finrank_int h] at hs
  have hc : {w | AutomorphicTensorProduct.und h w = v}.ncard = Fintype.card (v.asIdeal.primesOver (𝓞 k')) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]; exact Nat.card_congr (fib h v)
  unfold AutomorphicTensorProduct.SplitIn
  rw [hc, (relfinrank_eq h).1, ← hs, Fintype.card_eq_sum_ones, Finset.sum_eq_sum_iff_of_le fun q _ =>
    Nat.mul_pos (have := q.2.1; Ideal.ramificationIdx_pos q.1 (𝓞 k)) (have := q.2.1; Ideal.inertiaDeg_pos q.1 (𝓞 k))]
  exact ⟨fun H q hq => (H ⟨q, hq⟩ (Finset.mem_univ _)).symm, fun H q _ => (H q.1 q.2).symm⟩

theorem fd_eq (h : k ≤ k') (w : AutomorphicTensorProduct.Pl k') : letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
    AutomorphicTensorProduct.fd h w = w.asIdeal.inertiaDeg (𝓞 k) := by
  letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
  have : w.asIdeal.LiesOver (AutomorphicTensorProduct.und h w).asIdeal := ⟨((AutomorphicTensorProduct.placeBelow_eq_iff₃ h w _).1 rfl).symm⟩
  have h0 := (Ideal.absNorm_eq_zero_iff (I := (AutomorphicTensorProduct.und h w).asIdeal)).not.2 (AutomorphicTensorProduct.und h w).ne_bot
  have h1 := (Ideal.absNorm_eq_one_iff (I := (AutomorphicTensorProduct.und h w).asIdeal)).not.2 (AutomorphicTensorProduct.und h w).isPrime.ne_top
  unfold AutomorphicTensorProduct.fd
  rw [← Ideal.absNorm_pow_inertiaDeg (AutomorphicTensorProduct.und h w).asIdeal w.asIdeal]
  exact Nat.log_pow (by omega) _

theorem ramification_inertia_unramified_place (h : k ≤ k') (v : AutomorphicTensorProduct.Pl k) : letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
    (AutomorphicTensorProduct.UnrIn h v ↔ ∀ q ∈ v.asIdeal.primesOver (𝓞 k'), q.ramificationIdx (𝓞 k) = 1) := by
  letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
  have : Fintype (v.asIdeal.primesOver (𝓞 k')) := (Algebra.QuasiFinite.finite_primesOver v.asIdeal).fintype
  let f' : ↥{w | AutomorphicTensorProduct.und h w = v} ≃ v.asIdeal.primesOver (𝓞 k') := fib h v
  have : Fintype ↥{w | AutomorphicTensorProduct.und h w = v} := Fintype.ofEquiv _ f'.symm
  have hs := Ideal.sum_ramification_inertia_eq_finrank (R := 𝓞 k) (S := 𝓞 k') v.asIdeal
  rw [finrank_int h] at hs
  have e1 : (∑ᶠ w ∈ {w | AutomorphicTensorProduct.und h w = v}, AutomorphicTensorProduct.fd h w) = ∑ q : v.asIdeal.primesOver (𝓞 k'), q.1.inertiaDeg (𝓞 k) := by
    rw [← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype]
    exact Fintype.sum_equiv f' _ _ fun w => fd_eq h w.1
  unfold AutomorphicTensorProduct.UnrIn
  rw [e1, (relfinrank_eq h).1, ← hs, Finset.sum_eq_sum_iff_of_le fun q _ =>
    Nat.le_mul_of_pos_left _ (have := q.2.1; Ideal.ramificationIdx_pos q.1 (𝓞 k))]
  constructor
  · intro H q hq
    have := hq.1
    exact Nat.mul_right_cancel (Ideal.inertiaDeg_pos q (𝓞 k)) ((H ⟨q, hq⟩ (Finset.mem_univ _)).symm.trans (one_mul _).symm)
  · intro H q _
    rw [H q.1 q.2, one_mul]

theorem splitIn_iff (h : k ≤ k') (v : AutomorphicTensorProduct.Pl k) : AutomorphicTensorProduct.SplitIn h v ↔
    ∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 k) = v.asIdeal → Dec P ⊓ Gal k ≤ Gal k' := by
  letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
  haveI : IsScalarTower k k' Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [split_ramificationIdx_inertiaDeg h v]
  constructor
  · intro H P _ hP
    have := (CharactersWithLocalConditions.dict k k' P).2.1 (mul_eq_one.1 (H _ (mem_primesOver h hP)))
    rwa [galoisFixingSubgroupOfAlgebra_eq_gal, galoisFixingSubgroupOfAlgebra_eq_gal] at this
  · intro H q hq
    obtain ⟨P, hP, rfl, e⟩ := exists_max h hq
    exact mul_eq_one.2 ((CharactersWithLocalConditions.dict k k' P).2.2 (by rw [galoisFixingSubgroupOfAlgebra_eq_gal, galoisFixingSubgroupOfAlgebra_eq_gal]; exact H P hP e))

theorem inertia_inf_le_of_unramifiedIn (h : k ≤ k') {v : AutomorphicTensorProduct.Pl k} (hu : AutomorphicTensorProduct.UnrIn h v) {P : Ideal Zb} [P.IsMaximal]
    (hP : P.under (𝓞 k) = v.asIdeal) : Ine P ⊓ Gal k ≤ Gal k' := by
  letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
  haveI : IsScalarTower k k' Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := (CharactersWithLocalConditions.dict k k' P).1.1 ((ramification_inertia_unramified_place h v).1 hu _ (mem_primesOver h hP))
  rwa [galoisFixingSubgroupOfAlgebra_eq_gal, galoisFixingSubgroupOfAlgebra_eq_gal] at this

end BaseChangeAndInduction.Q
