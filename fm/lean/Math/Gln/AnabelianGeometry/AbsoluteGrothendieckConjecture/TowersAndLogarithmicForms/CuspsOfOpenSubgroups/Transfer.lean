import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CuspsOfOpenSubgroups.ProcyclicOrbits
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.CrossedProductTowers.CP
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights MulAction

noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F]

theorem inv_mul_mul_pow_eq_inv_mul_pow_mul (a g : F) (n : ℕ) : (a⁻¹ * g * a) ^ n = a⁻¹ * g ^ n * a := by
  have := conj_pow (a := a⁻¹) (b := g) (i := n)
  rwa [inv_inv] at this

theorem isPeriodicPt_smul_coset_iff_conj_pow_mem (V : Subgroup F) (g a : F) (n : ℕ) :
    Function.IsPeriodicPt (g • · : F ⧸ V → F ⧸ V) n (a : F ⧸ V) ↔ a⁻¹ * g ^ n * a ∈ V := by
  show (g • · : F ⧸ V → F ⧸ V)^[n] (a : F ⧸ V) = a ↔ _
  rw [smul_iterate]
  show g ^ n • (a : F ⧸ V) = a ↔ _
  rw [MulAction.Quotient.smul_coe, QuotientGroup.eq]
  constructor
  · intro h
    have := V.inv_mem h
    simpa [mul_assoc] using this
  · intro h
    have := V.inv_mem h
    simpa [mul_assoc] using this

theorem relIndex_zpow (V : Subgroup F) [Finite (F ⧸ V)] (h : F) :
    V.relIndex (Subgroup.zpowers h) = Function.minimalPeriod (h • · : F ⧸ V → F ⧸ V) ((1 : F) : F ⧸ V) := by
  classical
  rw [@MulAction.minimalPeriod_eq_card F (F ⧸ V) _ h _ _ (Fintype.ofFinite _)]
  have hs : stabilizer (Subgroup.zpowers h) ((1 : F) : F ⧸ V) = V.subgroupOf (Subgroup.zpowers h) := by
    ext z
    rw [MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf]
    show (z : F) • ((1 : F) : F ⧸ V) = ((1 : F) : F ⧸ V) ↔ _
    rw [MulAction.Quotient.smul_coe, QuotientGroup.eq]
    simp
  have h2 := MulAction.index_stabilizer (Subgroup.zpowers h) ((1 : F) : F ⧸ V)
  rw [hs] at h2
  rw [Subgroup.relIndex, h2, ← Nat.card_coe_set_eq]
  convert (@Nat.card_eq_fintype_card _ (Fintype.ofFinite _))

theorem minimalPeriod_smul_coset_eq_relIndex_cyc (V : Subgroup F) [Finite (F ⧸ V)] (hV : IsOpen (V : Set F)) (g a : F) :
    Function.minimalPeriod (g • · : F ⧸ V → F ⧸ V) (a : F ⧸ V) = V.relIndex (Cyc (a⁻¹ * g * a)) := by
  rw [relIndex_cyc_eq_relIndex_zpowers _ V hV, relIndex_zpow]
  apply Nat.dvd_antisymm
  · rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, isPeriodicPt_smul_coset_iff_conj_pow_mem]
    have := (isPeriodicPt_smul_coset_iff_conj_pow_mem V (a⁻¹ * g * a) 1 _).1 (Function.isPeriodicPt_minimalPeriod _ _)
    simp only [inv_one, one_mul, mul_one, inv_mul_mul_pow_eq_inv_mul_pow_mul] at this
    exact this
  · rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, isPeriodicPt_smul_coset_iff_conj_pow_mem]
    have := (isPeriodicPt_smul_coset_iff_conj_pow_mem V g a _).1 (Function.isPeriodicPt_minimalPeriod _ _)
    simp only [inv_one, one_mul, mul_one, inv_mul_mul_pow_eq_inv_mul_pow_mul]
    exact this

def isHomToMultiplicative {V : Subgroup F} {l : F → ℤ_[p]} (hl : IsHom p V l) : V →* Multiplicative ℤ_[p] where
  toFun u := Multiplicative.ofAdd (l u)
  map_one' := by simp [AbsoluteGrothendieck.SecondMomentDistributions.MM.isHom_map_one₂ p hl]
  map_mul' u v := by simp only [Subgroup.coe_mul, hl.2 _ u.2 _ v.2, ofAdd_add]

abbrev zpowersCosetOrbits (V : Subgroup F) (g : F) : Type := Quotient (orbitRel (Subgroup.zpowers g) (F ⧸ V))

instance fintypeProcyclicOrbits (V : Subgroup F) [Finite (F ⧸ V)] (g : F) : Fintype (zpowersCosetOrbits V g) := Fintype.ofFinite _

def cosetOrbitRepresentativeInv {V : Subgroup F} {g : F} (q : zpowersCosetOrbits V g) : F := (q.out.out)⁻¹

theorem transfer_apply_formula_orbits (V : Subgroup F) [Finite (F ⧸ V)] (hV : IsOpen (V : Set F)) {l : F → ℤ_[p]}
    (hl : IsHom p V l) (g : F) :
    haveI : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    Multiplicative.toAdd (MonoidHom.transfer (isHomToMultiplicative p hl) g) =
      ∑ q : zpowersCosetOrbits V g, l ((cosetOrbitRepresentativeInv q * g * (cosetOrbitRepresentativeInv q)⁻¹) ^ V.relIndex (Cyc (cosetOrbitRepresentativeInv q * g * (cosetOrbitRepresentativeInv q)⁻¹))) := by
  haveI : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  rw [MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot, toAdd_prod]
  refine Finset.sum_congr rfl fun q _ => ?_
  have e1 : ((q.out.out : F) : F ⧸ V) = q.out := QuotientGroup.out_eq' _
  have hm := minimalPeriod_smul_coset_eq_relIndex_cyc V hV g q.out.out
  rw [e1] at hm
  simp only [isHomToMultiplicative, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, cosetOrbitRepresentativeInv, inv_inv]
  rw [hm, inv_mul_mul_pow_eq_inv_mul_pow_mul]

end
end
end AbsoluteGrothendieck.CrossedProductTowers.CP
