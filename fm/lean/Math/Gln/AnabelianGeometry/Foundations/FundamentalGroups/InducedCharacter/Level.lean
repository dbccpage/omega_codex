import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InducedCharacter.SumStatement

noncomputable section

namespace PadicSections
namespace G

private lemma card_ker_unitsMap_prime_pow (l b : ℕ) (hl : l.Prime) (hb : 1 ≤ b) :
    Nat.card (ZMod.unitsMap (dvd_pow_self l (by omega : b ≠ 0))).ker = l ^ (b - 1) := by
  have : NeZero (l ^ b) := ⟨pow_ne_zero _ hl.ne_zero⟩
  have : NeZero l := ⟨hl.ne_zero⟩
  have hs := ZMod.unitsMap_surjective (m := l ^ b) (n := l) (dvd_pow_self l (by omega : b ≠ 0))
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (ZMod.unitsMap (dvd_pow_self l (by omega : b ≠ 0))).ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hs).toEquiv] at h1
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := (ZMod l)ˣ),
    ZMod.card_units_eq_totient, ZMod.card_units_eq_totient, Nat.totient_prime_pow hl (by omega),
    Nat.totient_prime hl] at h1
  have hpos : 0 < l - 1 := by have := hl.two_le; omega
  rw [mul_comm] at h1
  exact (Nat.eq_of_mul_eq_mul_left hpos h1).symm

theorem levelOfIndexPrimeTo_holds : LevelOfIndexPrimeTo := by
  intro p l hp hl hpl ka K _ _ _ _ _ _ D hR _ _ _ m _ _ _ _ _ r hr
  obtain ⟨hrp, hrl, b, hb, hrb⟩ := hr
  obtain ⟨-, hOm, -, -, -⟩ := hR
  obtain ⟨-, -, -, -, -, -, hKmono, hKfd, -, z, hz0, hz⟩ := hOm
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : NeZero (l : K) := ⟨fun h => hpl ((Nat.prime_dvd_prime_iff_eq hp.out hl).mp
    ((CharP.cast_eq_zero_iff K p l).mp h))⟩
  have hb0 : b ≠ 0 := by omega
  have : NeZero (l ^ b) := ⟨pow_ne_zero _ hl.ne_zero⟩
  have : Fact (1 < l ^ b) := ⟨Nat.one_lt_pow hb0 hl.one_lt⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (HE.Cl K) (l ^ b)
  set χ := hζ.autToPow K with hχ
  have hA : ∀ g : HE.GK K, g ∈ (HE.adjRoots (K := K) l b).fixingSubgroup ↔ χ g = 1 := by
    intro g
    constructor
    · intro hg
      have h1 : g ζ = ζ := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg ζ
        (IntermediateField.subset_adjoin _ _ hζ.pow_eq_one)
      have h2 : ζ ^ (χ g : ZMod (l ^ b)).val = ζ ^ 1 := by
        rw [hχ, hζ.autToPow_spec K g, h1, pow_one]
      have h3 := hζ.pow_inj (ZMod.val_lt _) (Fact.out : 1 < l ^ b) h2
      apply Units.ext
      rw [← ZMod.natCast_zmod_val (χ g : ZMod (l ^ b)), h3, Nat.cast_one, Units.val_one]
    · intro hg
      have hle : HE.adjRoots (K := K) l b ≤ IntermediateField.fixedField χ.ker := by
        refine IntermediateField.adjoin_le_iff.mpr ?_
        intro x hx
        rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
        intro h hh
        obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one (show x ^ (l ^ b) = 1 from hx)
        rw [map_pow, ← hζ.autToPow_spec K h, ← hχ, MonoidHom.mem_ker.mp hh, Units.val_one,
          ZMod.val_one, pow_one]
      exact (IntermediateField.le_iff_le _ _).mp hle (MonoidHom.mem_ker.mpr hg)
  have : FiniteDimensional K (D.Km m) := (hKfd m).1
  have hSfin : ({x : HE.Cl K | x ^ (l ^ b) = 1}).Finite := by
    refine (Polynomial.nthRootsFinset (l ^ b) (1 : HE.Cl K)).finite_toSet.subset ?_
    intro x hx
    exact (Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero (NeZero.ne _)) 1).mpr hx
  have : Finite ({x : HE.Cl K | x ^ (l ^ b) = 1}) := hSfin.to_subtype
  have : FiniteDimensional K (HE.adjRoots (K := K) l b) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  have hopen : IsOpen ((HE.GLa l D m b : Subgroup (HE.GK K)) : Set (HE.GK K)) :=
    IntermediateField.fixingSubgroup_isOpen (D.Km m ⊔ HE.adjRoots (K := K) l b)
  have hker : (HE.GLa l D m b).comap (D.Km m).fixingSubgroup.subtype =
      (χ.comp (D.Km m).fixingSubgroup.subtype).ker := by
    ext g
    simp only [Subgroup.mem_comap, MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype]
    show (g : HE.GK K) ∈ (D.Km m ⊔ HE.adjRoots (K := K) l b).fixingSubgroup ↔ _
    rw [IntermediateField.fixingSubgroup_sup, Subgroup.mem_inf, ← hA]
    exact ⟨fun h => h.2, fun h => ⟨g.2, h⟩⟩
  have hU : (χ.comp (D.Km m).fixingSubgroup.subtype).range ≤
      (ZMod.unitsMap (dvd_pow_self l hb0)).ker := by
    rintro _ ⟨g, rfl⟩
    rw [MonoidHom.mem_ker]
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype]
    obtain ⟨w, hw0, hw⟩ : ∃ w ∈ D.Km 0, IsPrimitiveRoot w l := by
      by_cases h2 : l = 2
      · rw [if_pos h2] at hz
        refine ⟨z ^ 2, pow_mem hz0 2, ?_⟩
        have := hz.pow_of_dvd (by norm_num : (2:ℕ) ≠ 0) (by norm_num : 2 ∣ 4)
        rw [h2]; simpa using this
      · rw [if_neg h2] at hz; exact ⟨z, hz0, hz⟩
    have hwm : w ∈ D.Km m := hKmono (Nat.zero_le m) hw0
    have hgw : (g : HE.GK K) w = w :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).mp g.2 w hwm
    obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one (show w ^ (l ^ b) = 1 by
      obtain ⟨c, hc⟩ := dvd_pow_self l hb0; rw [hc, pow_mul, hw.pow_eq_one, one_pow])
    have h1 : w ^ (χ g : ZMod (l ^ b)).val = w ^ 1 := by
      rw [pow_one]
      conv_rhs => rw [← hgw]
      rw [← hj, map_pow, hχ, ← hζ.autToPow_spec K, ← pow_mul, ← pow_mul, mul_comm]
    have hfo : IsOfFinOrder w := isOfFinOrder_iff_pow_eq_one.mpr ⟨l, hl.pos, hw.pow_eq_one⟩
    have h2 := hfo.pow_eq_pow_iff_modEq.mp h1
    rw [← hw.eq_orderOf] at h2
    apply Units.ext
    simp only [ZMod.unitsMap, Units.coe_map, MonoidHom.coe_coe, Units.val_one]
    rw [← ZMod.natCast_zmod_val (χ g : ZMod (l ^ b)), map_natCast, ← Nat.cast_one,
      ZMod.natCast_eq_natCast_iff]
    exact h2
  refine ⟨m, b, le_rfl, hb, hrb, ?_, ?_, ?_⟩
  · show (D.Km m ⊔ HE.adjRoots (K := K) l b).fixingSubgroup ≤ _
    rw [IntermediateField.fixingSubgroup_sup]; exact inf_le_left
  · refine ⟨?_, ?_⟩
    · exact hopen.preimage continuous_subtype_val
    · rw [hker]; infer_instance
  · rw [hker, Subgroup.index_ker]
    intro hdiv
    have h1 := dvd_trans hdiv (Subgroup.card_dvd_of_le hU)
    rw [card_ker_unitsMap_prime_pow l b hl hb] at h1
    have h2 := hrp.dvd_of_dvd_pow h1
    exact hrl ((Nat.prime_dvd_prime_iff_eq hrp hl).mp h2)

end G
end PadicSections

end
