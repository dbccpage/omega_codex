import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.DecompositionGroups.DecompositionFieldKey

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Imm)
open NumberField IsDedekindDomain
noncomputable section
set_option autoImplicit false

theorem dn_key : dn_Key_Cut := by
  intro k _ _ v K _ _ w Ω _ _ ι hw hι L _ _ _
  classical
  letI := IsIntegralClosure.MulSemiringAction (𝓞 k) k L (𝓞 L)
  let L0 := dn_L0 hι
  let H : Subgroup (L ≃ₐ[k] L) := L0.fixingSubgroup.map (AlgEquiv.restrictNormalHom L)
  let e : 𝓞 L →+* Kb k := (algebraMap L (Kb k)).comp (algebraMap (𝓞 L) L)
  let R : Subring (𝓞 L) :=
    { carrier := {x | ∀ h : H, h • x = x}
      mul_mem' := fun {a b} ha hb h => by rw [smul_mul', ha h, hb h]
      one_mem' := fun h => smul_one h
      add_mem' := fun {a b} ha hb h => by rw [smul_add, ha h, hb h]
      zero_mem' := fun h => smul_zero h
      neg_mem' := fun {a} ha h => by rw [smul_neg, ha h] }
  haveI : Algebra.IsInvariant R (𝓞 L) H := ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  haveI : SMulCommClass H R (𝓞 L) := ⟨fun h r x => by
    change h • ((r : 𝓞 L) * x) = (r : 𝓞 L) * (h • x)
    rw [smul_mul', r.2 h]⟩
  have hfix : ∀ r : R, e r ∈ L0 := fun r => by
    rw [← InfiniteGalois.fixedField_fixingSubgroup L0, IntermediateField.mem_fixedField_iff]
    intro δ hδ
    have h1 := r.2 ⟨_, Subgroup.mem_map_of_mem _ hδ⟩
    have h2 := congrArg (algebraMap (𝓞 L) L) h1
    change algebraMap (𝓞 L) L (galRestrict (𝓞 k) k L (𝓞 L) (AlgEquiv.restrictNormalHom L δ) r) = _ at h2
    rw [algebraMap_galRestrict_apply] at h2
    have h3 := AlgEquiv.restrictNormal_commutes δ L (algebraMap (𝓞 L) L r)
    change δ (algebraMap L (Kb k) (algebraMap (𝓞 L) L r)) = algebraMap L (Kb k) (algebraMap (𝓞 L) L r)
    rw [← h3]
    exact congrArg (algebraMap L (Kb k)) h2
  have hc : ∀ r : R, ∃ c : K, algebraMap K Ω c = ι (e r) ∧ w c ≤ 1 := fun r => by
    obtain ⟨c, hc⟩ := (dn_mem_L0 hι _).1 (hfix r)
    refine ⟨c, hc, dn_le_one hw c ?_⟩
    have h1 : IsIntegral ℤ (ι (e r)) :=
      (((r : 𝓞 L).isIntegral_coe.map (algebraMap L (Kb k)).toIntAlgHom)).map ι.toIntAlgHom
    rw [← hc] at h1
    exact (isIntegral_algHom_iff (algebraMap K Ω).toIntAlgHom (algebraMap K Ω).injective).1 h1
  let Q0 : Ideal R :=
    { carrier := {r | ∃ c : K, algebraMap K Ω c = ι (e r) ∧ w c < 1}
      add_mem' := fun {a b} ⟨c, hc1, hc2⟩ ⟨d, hd1, hd2⟩ =>
        ⟨c + d, by rw [map_add, hc1, hd1, Subring.coe_add, map_add, map_add], w.map_add_lt hc2 hd2⟩
      zero_mem' := ⟨0, by simp, by simp⟩
      smul_mem' := fun s {a} ⟨c, hc1, hc2⟩ => by
        obtain ⟨d, hd1, hd2⟩ := hc s
        refine ⟨d * c, ?_, ?_⟩
        · rw [map_mul, hc1, hd1, smul_eq_mul, Subring.coe_mul, map_mul, map_mul]
        · rw [map_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_left' hd2) hc2 }
  have hQ0 : Q0.IsPrime := by
    refine ⟨?_, ?_⟩
    · rw [Ideal.ne_top_iff_one]
      rintro ⟨c, hc1, hc2⟩
      rw [Subring.coe_one, map_one, map_one, ← map_one (algebraMap K Ω)] at hc1
      rw [(algebraMap K Ω).injective hc1, map_one] at hc2
      exact lt_irrefl _ hc2
    · rintro a b ⟨c, hc1, hc2⟩
      obtain ⟨d, hd1, hd2⟩ := hc a
      obtain ⟨f, hf1, hf2⟩ := hc b
      have : c = d * f := (algebraMap K Ω).injective (by
        rw [hc1, map_mul, hd1, hf1, Subring.coe_mul, map_mul, map_mul])
      rw [this, map_mul] at hc2
      by_cases h : w d < 1
      · exact Or.inl ⟨d, hd1, h⟩
      · right
        refine ⟨f, hf1, ?_⟩
        have hd : w d = 1 := le_antisymm hd2 (not_lt.1 h)
        rwa [hd, one_mul] at hc2
  let θ0 : 𝓞 k →+* R :=
    { toFun := fun a => ⟨algebraMap (𝓞 k) (𝓞 L) a, fun h => by
        change galRestrict (𝓞 k) k L (𝓞 L) h.1 (algebraMap (𝓞 k) (𝓞 L) a) = _
        exact AlgEquiv.commutes _ a⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b) }
  have he : ∀ a : 𝓞 k, e (θ0 a) = algebraMap k (Kb k) (algebraMap (𝓞 k) k a) := fun a => by
    change algebraMap L (Kb k) (algebraMap (𝓞 L) L (algebraMap (𝓞 k) (𝓞 L) a)) = _
    rw [← IsScalarTower.algebraMap_apply (𝓞 k) (𝓞 L) L, IsScalarTower.algebraMap_apply (𝓞 k) k L,
      ← IsScalarTower.algebraMap_apply k L (Kb k)]
  have hθ0 : ∀ a : 𝓞 k, θ0 a ∈ Q0 ↔ a ∈ v.asIdeal := fun a => by
    have h1 : ι (e (θ0 a)) = algebraMap K Ω (algebraMap k K (algebraMap (𝓞 k) k a)) := by rw [he, hι]
    rw [← v.valuation_lt_one_iff_mem (K := k), ← hw.1]
    change (∃ c : K, algebraMap K Ω c = ι (e (θ0 a)) ∧ w c < 1) ↔ _
    constructor
    · rintro ⟨c, hc1, hc2⟩
      rw [h1] at hc1
      rwa [(algebraMap K Ω).injective hc1] at hc2
    · intro h
      exact ⟨_, h1.symm, h⟩
  have hsurj : Function.Surjective ((Ideal.Quotient.mk Q0).comp θ0) := by
    intro q
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨c, hc1, hc2⟩ := hc r
    obtain ⟨a, ha⟩ := hw.2 c hc2
    refine ⟨a, ?_⟩
    rw [RingHom.comp_apply, Ideal.Quotient.eq]
    refine ⟨algebraMap k K (algebraMap (𝓞 k) k a) - c, ?_, ?_⟩
    · rw [AddSubgroupClass.coe_sub, map_sub e, map_sub ι, map_sub (algebraMap K Ω), hc1, he, hι]
    · rw [Valuation.map_sub_swap]
      exact ha
  have hker : RingHom.ker ((Ideal.Quotient.mk Q0).comp θ0) = v.asIdeal := by
    ext a
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, hθ0]
  have hcard0 : Nat.card (R ⧸ Q0) = Nat.card (𝓞 k ⧸ v.asIdeal) := by
    rw [← hker]
    exact (Nat.card_congr (RingHom.quotientKerEquivOfSurjective hsurj).toEquiv).symm
  haveI : Algebra.IsIntegral R (𝓞 L) := Algebra.IsInvariant.isIntegral R (𝓞 L) H
  obtain ⟨Q, -, hQp, hQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral Q0 (⊥ : Ideal (𝓞 L))
    (Ideal.comap_bot_le_of_injective _ Subtype.val_injective)
  haveI := hQp
  have hunder : Q.under (𝓞 k) = v.asIdeal := by
    ext a
    rw [← hθ0, ← hQ]
    exact Iff.rfl
  have hQne : Q ≠ ⊥ := by
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    intro hb
    rw [← hunder, hb, Ideal.mem_comap, Ideal.mem_bot] at ha
    exact ha0 (FaithfulSMul.algebraMap_injective (𝓞 k) (𝓞 L) (ha.trans (map_zero _).symm))
  haveI : Finite (𝓞 L ⧸ Q) := Ideal.finiteQuotientOfFreeOfNeBot Q hQne
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant R H Q
  obtain ⟨δ, hδ, hres⟩ := Subgroup.mem_map.1 σ.2
  refine ⟨Q, hQp, hunder, δ, by rw [decompositionGroup_eq_fixingSubgroup hι]; exact hδ, fun x => ?_⟩
  have h1 := hσ x
  have hcard : Nat.card (R ⧸ Q.under R) = Nat.card (𝓞 k ⧸ Q.under (𝓞 k)) := by
    rw [hunder, ← hcard0]
    exact congrArg (fun I : Ideal R => Nat.card (R ⧸ I)) hQ
  rw [hcard] at h1
  change galRestrict (𝓞 k) k L (𝓞 L) (AlgEquiv.restrictNormalHom L δ) x - _ ∈ Q
  rw [hres]
  exact h1

end
end AbsoluteGrothendieck.GenusZeroProLGluing
