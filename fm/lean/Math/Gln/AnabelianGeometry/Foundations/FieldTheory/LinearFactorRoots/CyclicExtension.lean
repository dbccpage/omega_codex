import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.LinearFactorRoots.NotPower
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MobiusKummerClass.Lemmas

noncomputable section

namespace PadicSections
namespace G
namespace LinearFactorKummerExtension

open ConstantAutomorphismDegree LinearFactorNotPower Polynomial

variable {p : ℕ} [Fact p.Prime]

theorem val_pow_one {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (x : Γ) (n : ℕ) (hn : n ≠ 0)
    (h : x ^ n = 1) : x = 1 := by
  rcases lt_trichotomy x 1 with hx | hx | hx
  · exact absurd h (pow_lt_one₀ zero_le' hx hn).ne
  · exact hx
  · exact absurd h (one_lt_pow₀ hx hn).ne'

theorem val_eq_one {K : Type} [Field K] (w : ValuationSubring K) (x : K) (h1 : ¬ w.valuation x < 1)
    (h2 : ¬ w.valuation x⁻¹ < 1) : w.valuation x = 1 := by
  rw [not_lt] at h1 h2
  rw [map_inv₀] at h2
  have hx0 : w.valuation x ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one h1)
  have h3 : w.valuation x ≤ 1 := by
    by_contra h
    push_neg at h
    have := inv_lt_one_of_one_lt₀ h
    exact absurd h2 (not_le.mpr this)
  exact le_antisymm h3 h1

theorem kSet_of_pow_one (u : HE.Cl (RatFunc (ZMod p))) (q : ℕ) (hq : 0 < q) (hu : u ^ q = 1) :
    u ∈ HE.kSet (K := RatFunc (ZMod p)) p := by
  haveI : CharP (HE.Cl (RatFunc (ZMod p))) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (HE.Cl (RatFunc (ZMod p)))).injective p
  rw [kSet_iff]
  exact ⟨X ^ q - 1, monic_X_pow_sub_C 1 hq.ne', by simp [hu]⟩

theorem inert_fix (c : HE.Cl (RatFunc (ZMod p))) (q : ℕ) (hq : 0 < q)
    (w₀ : ValuationSubring (HE.Cl (RatFunc (ZMod p))))
    (hv : w₀.valuation (HE.ratFuncVariableInClosure (F := ZMod p) - c) = 1) (g : HE.GK (RatFunc (ZMod p)))
    (hgz : g (HE.ratFuncVariableInClosure (F := ZMod p) - c) = HE.ratFuncVariableInClosure - c) (hg : HE.InertAt g w₀)
    (r : HE.Cl (RatFunc (ZMod p))) (hr : r ^ q = HE.ratFuncVariableInClosure - c) : g r = r := by
  haveI : CharP (HE.Cl (RatFunc (ZMod p))) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (HE.Cl (RatFunc (ZMod p)))).injective p
  have hvr : w₀.valuation r = 1 := by
    apply val_pow_one _ q hq.ne'
    rw [← map_pow, hr, hv]
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hvr
  have hrw : r ∈ w₀ := (w₀.valuation_le_one_iff r).mp hvr.le
  set u := g r / r with hu
  have hgr : g r = u * r := by rw [hu, div_mul_cancel₀ _ hr0]
  have hu1 : u ^ q = 1 := by
    have : (g r) ^ q = r ^ q := by rw [← map_pow, hr, hgz]
    rw [hgr, mul_pow] at this
    exact (mul_eq_right₀ (pow_ne_zero q hr0)).mp this
  by_contra hne
  have hu_ne : u - 1 ≠ 0 := by
    intro h
    apply hne
    rw [hgr, sub_eq_zero.mp h, one_mul]
  have huk : u ∈ HE.kSet (K := RatFunc (ZMod p)) p := kSet_of_pow_one u q hq hu1
  have hu1k : u - 1 ∈ HE.kSet (K := RatFunc (ZMod p)) p := by
    rw [kSet_iff] at huk ⊢
    exact huk.sub isIntegral_one
  obtain ⟨n, hn, hun⟩ := hu1k
  have hp : p.Prime := Fact.out
  have hpn : 1 < p ^ n := Nat.one_lt_pow (by omega) hp.one_lt
  have h1 : (u - 1) ^ (p ^ n - 1) = 1 := by
    have : (u - 1) ^ (p ^ n - 1) * (u - 1) = 1 * (u - 1) := by
      rw [← pow_succ, Nat.sub_add_cancel hpn.le, hun, one_mul]
    exact mul_right_cancel₀ hu_ne this
  have hv1 : w₀.valuation (u - 1) = 1 := by
    apply val_pow_one _ (p ^ n - 1) (by omega)
    rw [← map_pow, h1, map_one]
  have := hg.2 r hrw
  rw [hgr, show u * r - r = (u - 1) * r by ring, map_mul, hv1, hvr, one_mul] at this
  exact lt_irrefl _ this

theorem chosenElement_mem_constantExtension : HE.ratFuncVariableInClosure (F := ZMod p) ∈ HE.kz (F := ZMod p) p :=
  IntermediateField.algebraMap_mem _ _

theorem a_mem (c : HE.Cl (RatFunc (ZMod p))) (hc : c ∈ HE.kSet (K := RatFunc (ZMod p)) p) :
    HE.ratFuncVariableInClosure (F := ZMod p) - c ∈ HE.kz (F := ZMod p) p :=
  sub_mem chosenElement_mem_constantExtension (IntermediateField.subset_adjoin _ _ hc)

abbrev LinearFactorRootPolynomial (c : HE.Cl (RatFunc (ZMod p))) (hc : c ∈ HE.kSet (K := RatFunc (ZMod p)) p) (q : ℕ) :
    Polynomial (HE.kz (F := ZMod p) p) :=
  X ^ q - C ⟨_, a_mem c hc⟩

theorem mem_rootSet_linearFactorRootPolynomial (c : HE.Cl (RatFunc (ZMod p))) (hc : c ∈ HE.kSet (K := RatFunc (ZMod p)) p)
    (q : ℕ) (hq : 0 < q) (r : HE.Cl (RatFunc (ZMod p))) :
    r ∈ (LinearFactorRootPolynomial c hc q).rootSet (HE.Cl (RatFunc (ZMod p))) ↔ r ^ q = HE.ratFuncVariableInClosure - c := by
  have hne : LinearFactorRootPolynomial c hc q ≠ 0 := X_pow_sub_C_ne_zero hq _
  rw [mem_rootSet_of_ne hne]
  simp [LinearFactorRootPolynomial, sub_eq_zero]

abbrev LinearFactorRootField (c : HE.Cl (RatFunc (ZMod p))) (hc : c ∈ HE.kSet (K := RatFunc (ZMod p)) p) (q : ℕ) :
    IntermediateField (HE.kz (F := ZMod p) p) (HE.Cl (RatFunc (ZMod p))) :=
  IntermediateField.adjoin _ ((LinearFactorRootPolynomial c hc q).rootSet (HE.Cl (RatFunc (ZMod p))))

theorem Eq_props (c : HE.Cl (RatFunc (ZMod p))) (hc : c ∈ HE.kSet (K := RatFunc (ZMod p)) p) (q : ℕ)
    (hq : q.Prime) (hqp : q ≠ p) :
    FiniteDimensional (HE.kz (F := ZMod p) p) (LinearFactorRootField c hc q) ∧
    IsGalois (HE.kz (F := ZMod p) p) (LinearFactorRootField c hc q) ∧
    Group.IsSolvable ((LinearFactorRootField c hc q) ≃ₐ[HE.kz (F := ZMod p) p] (LinearFactorRootField c hc q)) ∧
    Module.finrank (HE.kz (F := ZMod p) p) (LinearFactorRootField c hc q) = q := by
  have hp : p.Prime := Fact.out
  haveI : CharP (HE.Cl (RatFunc (ZMod p))) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (HE.Cl (RatFunc (ZMod p)))).injective p
  haveI hspl : IsSplittingField (HE.kz (F := ZMod p) p) (LinearFactorRootField c hc q) (LinearFactorRootPolynomial c hc q) :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have hirr : Irreducible (LinearFactorRootPolynomial c hc q) := by
    apply X_pow_sub_C_irreducible_of_prime hq
    intro b hb
    apply X_sub_constant_ne_pow c hc q hq.two_le b b.2
    simpa using congrArg Subtype.val hb
  haveI : NeZero (q : HE.Cl (RatFunc (ZMod p))) := ⟨by
    intro h
    rw [CharP.cast_eq_zero_iff _ p] at h
    exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp h).symm⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (HE.Cl (RatFunc (ZMod p))) q
  have hζk : ζ ∈ HE.kz (F := ZMod p) p :=
    IntermediateField.subset_adjoin _ _ (kSet_of_pow_one ζ q hq.pos hζ.pow_eq_one)
  have hne : (primitiveRoots q (HE.kz (F := ZMod p) p)).Nonempty :=
    ⟨⟨ζ, hζk⟩, (mem_primitiveRoots hq.pos).mpr ((IsPrimitiveRoot.coe_submonoidClass_iff).mp hζ)⟩
  haveI : NeZero q := ⟨hq.ne_zero⟩
  refine ⟨Polynomial.IsSplittingField.finiteDimensional _ (LinearFactorRootPolynomial c hc q),
    isGalois_of_isSplittingField_X_pow_sub_C hne hirr _, ?_,
    finrank_of_isSplittingField_X_pow_sub_C hne hirr _⟩
  haveI := isCyclic_of_isSplittingField_X_pow_sub_C hne hirr (LinearFactorRootField c hc q)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (LinearFactorRootField c hc q) ≃ₐ[HE.kz (F := ZMod p) p] (LinearFactorRootField c hc q))
  refine Group.isSolvable_of_comm (fun x y => ?_)
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg y)
  exact (Commute.zpow_zpow_self g i j).eq

end LinearFactorKummerExtension
end G
end PadicSections
