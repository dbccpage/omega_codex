import Mathlib

namespace PadicSections.G.FreeT1Grp

open Finset
open scoped commutatorElement

theorem exists_central_comm {r k : ℕ} (hr : r.Prime) {P : Type} [Group P] [Fintype P]
    (hcard : Fintype.card P = r ^ k) (hnc : ¬ ∀ a b : P, a * b = b * a) :
    ∃ z ∈ Subgroup.center P ⊓ commutator P, z ≠ 1 := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  have hP : IsPGroup r P := IsPGroup.of_card (n := k) (by rw [Nat.card_eq_fintype_card, hcard])
  set N := commutator P with hN
  have hNn : N.Normal := by rw [hN]; infer_instance
  have hNbot : N ≠ ⊥ := by
    intro h
    apply hnc
    intro a b
    have hmem : ⁅a, b⁆ ∈ commutator P := by
      rw [commutator_def]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
    rw [← hN, h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hmem
    exact hmem
  have hNp : IsPGroup r N := hP.to_subgroup N
  have hdvd : r ∣ Nat.card N := by
    have hnt : Nontrivial N := by
      rw [Subgroup.nontrivial_iff_ne_bot]; exact hNbot
    obtain ⟨j, hj0, hj⟩ := hNp.nontrivial_iff_card.mp hnt
    rw [hj]; exact dvd_pow_self _ (ne_of_gt hj0)
  have hCp : IsPGroup r (ConjAct P) := hP.of_equiv ConjAct.toConjAct
  obtain ⟨b, hb, hb1⟩ := hCp.exists_fixed_point_of_prime_dvd_card_of_fixed_point N hdvd
    (a := (1 : N)) (by
      rw [MulAction.mem_fixedPoints]
      intro g
      exact smul_one g)
  refine ⟨b, Subgroup.mem_inf.2 ⟨?_, b.2⟩, fun h => hb1 (Subtype.ext h.symm)⟩
  rw [Subgroup.mem_center_iff]
  intro g
  rw [MulAction.mem_fixedPoints] at hb
  have := congrArg Subtype.val (hb (ConjAct.toConjAct g))
  rw [ConjAct.Subgroup.val_conj_smul, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct] at this
  calc g * b = g * b * g⁻¹ * g := by group
    _ = b * g := by rw [this]

end PadicSections.G.FreeT1Grp
