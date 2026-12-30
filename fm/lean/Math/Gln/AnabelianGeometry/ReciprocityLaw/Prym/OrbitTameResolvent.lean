import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Orbit.Tame

theorem coeff_eq_zero {ι A k : Type} [Fintype ι] [Monoid A] [Field k] (χ : ι → A →* k) (c : ι → k)
    (i : ι) (hi : ∀ j, χ j = χ i → j = i) (h : ∀ a, ∑ j, c j * χ j a = 0) : c i = 0 := by
  have := linearIndependent_iff.1 (linearIndependent_monoidHom A k) (∑ j, .single (χ j) (c j))
    (funext fun a => by simpa using h a)
  replace := DFunLike.congr_fun this (χ i)
  rwa [Finsupp.finsetSum_apply, Fintype.sum_eq_single i fun j hj =>
    Finsupp.single_eq_of_ne' (mt (hi j) hj), Finsupp.single_eq_same] at this

variable {G F : Type} [Group G] [Field F] [MulSemiringAction G F] (χ : G →* F)
  (hχ : ∀ g h : G, g • χ h = χ h) (R : Subring F) (hχR : ∀ g, χ g ∈ R)
  (hR : ∀ g : G, ∀ a ∈ R, g • a ∈ R)
include hχ hχR hR

theorem exists_unit_eigenvector (H : Subgroup G) [H.FiniteIndex] (hH : H ≤ χ.ker)
    (U : ValuationSubring F) (hU : ∀ a ∈ R, a ∈ U)
    (hfree : ∀ g : G, (∀ a ∈ R, (∀ h ∈ H, h • a = a) → U.valuation (g • a - a) < 1) → g ∈ H) :
    ∃ z ∈ R, U.valuation z = 1 ∧ ∀ g : G, g • z = χ g * z := by
  have := Fintype.ofFinite (G ⧸ H)
  let A := R ⊓ FixedPoints.subring F H
  let reduce : R →+* IsLocalRing.ResidueField U :=
    (IsLocalRing.residue U).comp (R.subtype.codRestrict U fun a => hU a a.2)
  have hreduce (a : R) : reduce a = 0 ↔ U.valuation a < 1 :=
    (IsLocalRing.residue_eq_zero_iff _).trans (U.valuation_lt_one_iff _)
  let move (g : G) : A →+* R :=
    ((MulSemiringAction.toRingHom G F g).comp A.subtype).codRestrict R fun a => hR g a a.2.1
  let χ' : G →* R := χ.codRestrict R hχR
  have hout (g : G) (a : A) : (g : G ⧸ H).out • a.1 = g • a.1 ∧ χ (g : G ⧸ H).out⁻¹ = χ g⁻¹ := by
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul H g
    rw [e, mul_smul, mul_inv_rev, map_mul, hH (inv_mem h.2), one_mul]
    exact ⟨congrArg _ (a.2.2 h), rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, reduce (∑ q : G ⧸ H, χ' q.out⁻¹ * move q.out a) ≠ 0 := by
    by_contra! hzero
    refine (((Group.isUnit _).map χ').map reduce).ne_zero (coeff_eq_zero
      (fun q : G ⧸ H => (reduce.comp (move q.out)).toMonoidHom) (fun q => reduce (χ' q.out⁻¹))
      (1 : G) (fun q hq => ?_) fun a => by simpa using hzero a)
    rw [← q.out_eq', QuotientGroup.eq, mul_one]
    refine inv_mem (hfree _ fun a ha hfix => ?_)
    let b : A := ⟨a, ha, fun h => hfix h h.2⟩
    have : U.valuation (q.out • a - ((1 : G) : G ⧸ H).out • b.1) < 1 :=
      (hreduce (move _ b - move _ b)).1 ((map_sub ..).trans (sub_eq_zero.2 congr($hq b)))
    rwa [(hout 1 b).1, one_smul] at this
  refine ⟨_, Subtype.prop _, ((U.valuation_le_one_iff _).2 (hU _ (Subtype.prop _))).eq_of_not_lt
    (mt (hreduce _).2 ha), fun g => ?_⟩
  rw [AddSubmonoidClass.coe_finsetSum, Finset.smul_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (MulAction.toPerm g) _ _ (QuotientGroup.mk_surjective.forall.2 fun h => ?_)
  change g • (χ (h : G ⧸ H).out⁻¹ * (h : G ⧸ H).out • a.1) =
    χ g * (χ (↑(g * h) : G ⧸ H).out⁻¹ * (↑(g * h) : G ⧸ H).out • a.1)
  rw [(hout _ a).1, (hout _ a).1, (hout _ a).2, (hout _ a).2, smul_mul', hχ, mul_smul, ← mul_assoc,
    mul_comm (χ g), ← map_mul, mul_inv_rev, inv_mul_cancel_right]

theorem exists_eigenvector (N : Subfield F) [Algebra.IsAlgebraic N F]
    (hN : ∀ g : G, ∀ a ∈ N, g • a = a) {J : Type} [Finite J] (b : J → F) (hb : ∀ j, b j ∈ R)
    (hker : ∀ g : G, (∀ j, g • b j = b j) → χ g = 1) :
    ∃ z ∈ R, z ≠ 0 ∧ ∀ g : G, g • z = χ g * z := by
  have : (⨅ j, MulAction.stabilizer G (b j)).FiniteIndex := Subgroup.finiteIndex_iInf fun j => by
    refine ⟨MulAction.index_stabilizer G (b j) ▸ Set.ncard_ne_zero_of_mem
      (MulAction.mem_orbit_self _) (((minpoly N (b j)).rootSet_finite F).subset ?_)⟩
    rintro _ ⟨g, rfl⟩
    exact Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _),
      minpoly.aeval_algHom N ⟨MulSemiringAction.toRingHom G F g, fun a => hN g a a.2⟩ _⟩
  obtain ⟨z, hz, hunit, h⟩ := exists_unit_eigenvector χ hχ R hχR hR
    (⨅ j, MulAction.stabilizer G (b j)) (fun g hg => hker g (Subgroup.mem_iInf.1 hg)) ⊤
    (fun _ _ => trivial) fun g hg => Subgroup.mem_iInf.2 fun j => sub_eq_zero.1 <|
      ((⊤ : ValuationSubring F).mem_nonunits_iff_or.1
        (hg _ (hb j) fun h hh => Subgroup.mem_iInf.1 hh j)).resolve_right (· trivial)
  exact ⟨z, hz, fun e => by simp [e] at hunit, h⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Orbit.Tame
