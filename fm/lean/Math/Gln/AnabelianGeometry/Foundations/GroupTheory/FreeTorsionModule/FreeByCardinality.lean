import Mathlib

namespace PadicSections
namespace G

theorem card_zmod_prime_pow_prime_torsion (l e : ℕ) (hl : l.Prime) (he : 1 ≤ e) :
    Nat.card {z : ZMod (l ^ e) // l • z = 0} = l := by
  classical
  have hn : l ^ e ≠ 0 := pow_ne_zero _ hl.ne_zero
  have : NeZero (l ^ e) := ⟨hn⟩
  have hg : addOrderOf (((l ^ (e - 1) : ℕ) : ZMod (l ^ e))) = l := by
    rw [ZMod.addOrderOf_coe _ hn, Nat.gcd_eq_right (pow_dvd_pow l (Nat.sub_le e 1))]
    obtain ⟨m, rfl⟩ : ∃ m, e = m + 1 := ⟨e - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ, Nat.mul_div_cancel_left _ (pow_pos hl.pos m)]
  apply le_antisymm
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    convert IsAddCyclic.card_nsmul_eq_zero_le (α := ZMod (l ^ e)) hl.pos
  · set g : ZMod (l ^ e) := ((l ^ (e - 1) : ℕ) : ZMod (l ^ e))
    have hlg : l • g = 0 := by
      have h0 := addOrderOf_nsmul_eq_zero g
      rwa [hg] at h0
    have hmem : ∀ x ∈ AddSubgroup.zmultiples g, l • x = 0 := by
      intro x hx
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
      rw [smul_comm, hlg, smul_zero]
    calc l = Nat.card (AddSubgroup.zmultiples g) := by rw [Nat.card_zmultiples, hg]
      _ ≤ _ := by
        let f : AddSubgroup.zmultiples g → {z : ZMod (l ^ e) // l • z = 0} :=
          fun x => ⟨x.1, hmem x.1 x.2⟩
        refine Nat.card_le_card_of_injective f ?_
        intro x y h
        exact Subtype.ext (Subtype.mk.inj h)

end G
end PadicSections

namespace PadicSections
namespace G

theorem nonempty_addEquiv_pi_zmod_of_card (A : Type) [AddCommGroup A] [Finite A] (l c d : ℕ) (hl : l.Prime)
    (hk : ∀ x : A, (l ^ c) • x = 0) (hA : Nat.card A = l ^ (c * d))
    (h1 : Nat.card {x : A // l • x = 0} = l ^ d) :
    Nonempty (A ≃+ (Fin d → ZMod (l ^ c))) := by
  classical
  obtain ⟨ι, fι, p, hp, e, ⟨φ⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite A
  have hne : ∀ i, p i ^ e i ≠ 0 := fun i => pow_ne_zero _ (hp i).ne_zero
  have _ : ∀ i, NeZero (p i ^ e i) := fun i => ⟨hne i⟩
  let ψ : A ≃+ (∀ i, ZMod (p i ^ e i)) :=
    φ.trans (DirectSum.linearEquivFunOnFintype ℤ ι (fun i => ZMod (p i ^ e i))).toAddEquiv
  have hdiv : ∀ i, p i ^ e i ∣ l ^ c := by
    intro i
    have h0 := congrArg (fun y => y i) (congrArg ψ (hk (ψ.symm (Pi.single i 1))))
    simp only [map_nsmul, AddEquiv.apply_symm_apply, map_zero, Pi.smul_apply, Pi.single_eq_same,
      Pi.zero_apply, nsmul_eq_mul, mul_one] at h0
    exact (ZMod.natCast_eq_zero_iff _ _).mp (by exact_mod_cast h0)
  have hpl : ∀ i, e i ≠ 0 → p i = l := fun i hi =>
    (Nat.prime_dvd_prime_iff_eq (hp i) hl).mp
      ((hp i).dvd_of_dvd_pow ((dvd_pow_self (p i) hi).trans (hdiv i)))
  have hec : ∀ i, e i ≠ 0 → e i ≤ c := fun i hi =>
    (Nat.pow_dvd_pow_iff_le_right hl.one_lt).mp (hpl i hi ▸ hdiv i)
  let S := {i : ι // e i ≠ 0}
  let res : (∀ i, ZMod (p i ^ e i)) →+ (∀ i : S, ZMod (p i.1 ^ e i.1)) :=
    { toFun := fun x i => x i.1, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hres : Function.Bijective res := by
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · funext i
      by_cases hi : e i = 0
      · have h1' : p i ^ e i = 1 := by rw [hi, pow_zero]
        have hx := lt_of_lt_of_eq (ZMod.val_lt (x i)) h1'
        have hy := lt_of_lt_of_eq (ZMod.val_lt (y i)) h1'
        exact ZMod.val_injective _ (by omega)
      · exact congrArg (fun z => z ⟨i, hi⟩) hxy
    · refine ⟨fun i => if h : e i ≠ 0 then y ⟨i, h⟩ else 0, ?_⟩
      funext i
      show (if h : e i.1 ≠ 0 then y ⟨i.1, h⟩ else 0) = y i
      exact dif_pos i.2
  let cast : (∀ i : S, ZMod (p i.1 ^ e i.1)) ≃+ (∀ i : S, ZMod (l ^ e i.1)) :=
    AddEquiv.piCongrRight fun i => (ZMod.ringEquivCongr (by rw [hpl i.1 i.2])).toAddEquiv
  let χ : A ≃+ (∀ i : S, ZMod (l ^ e i.1)) := (ψ.trans (AddEquiv.ofBijective res hres)).trans cast
  have hcardA : Nat.card A = l ^ (∑ i : S, e i.1) := by
    rw [Nat.card_congr χ.toEquiv, Nat.card_pi]
    simp only [Nat.card_zmod]
    rw [Finset.prod_pow_eq_pow_sum]
  have htors : Nat.card {x : A // l • x = 0} = l ^ Fintype.card S := by
    have e1 : {x : A // l • x = 0} ≃ ∀ i : S, {z : ZMod (l ^ e i.1) // l • z = 0} :=
      ((Equiv.subtypeEquiv χ.toEquiv (fun x => by
        show l • x = 0 ↔ l • χ x = 0
        rw [← map_nsmul, AddEquivClass.map_eq_zero_iff]) :
          {x : A // l • x = 0} ≃ {y : ∀ i : S, ZMod (l ^ e i.1) // l • y = 0})).trans
      ((Equiv.subtypeEquivRight (fun y => by
        show l • y = 0 ↔ ∀ i, l • y i = 0
        exact ⟨fun h i => congrFun h i, fun h => funext h⟩)).trans Equiv.subtypePiEquivPi)
    rw [Nat.card_congr e1, Nat.card_pi,
      Finset.prod_congr rfl (fun i _ => card_zmod_prime_pow_prime_torsion l (e i.1) hl (Nat.one_le_iff_ne_zero.mpr i.2)),
      Finset.prod_const, Finset.card_univ]
  have hS : Fintype.card S = d := Nat.pow_right_injective hl.two_le (htors.symm.trans h1)
  have hsum : ∑ i : S, e i.1 = ∑ _i : S, c := by
    rw [Finset.sum_const, Finset.card_univ, hS, smul_eq_mul, mul_comm]
    exact Nat.pow_right_injective hl.two_le (hcardA.symm.trans hA)
  have hall : ∀ i : S, e i.1 = c := fun i =>
    (Finset.sum_eq_sum_iff_of_le (fun i _ => hec i.1 i.2)).mp hsum i (Finset.mem_univ _)
  exact ⟨χ.trans ((AddEquiv.piCongrRight fun i =>
    (ZMod.ringEquivCongr (by rw [hall i])).toAddEquiv).trans
    (RingEquiv.piCongrLeft (fun _ => ZMod (l ^ c)) (Fintype.equivFinOfCardEq hS)).toAddEquiv)⟩

end G
end PadicSections
