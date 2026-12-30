import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFrobeniusCriterion.OnlyIfReduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFrobeniusCriterion.LocalGenusZeroData
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CompositeValuation.Frobenius

noncomputable section

namespace PadicSections
namespace G
namespace ResidueNormPower

open B HR GenusZeroSpecialisation

section Ker

variable {G : Type} [Group G] {E : Type} [Group E] [TopologicalSpace E]
  {E' : Type} [Group E'] [TopologicalSpace E']

def psK (π : E →* G) (π' : E' →* G) (Ps : E ≃ₜ* E') (hpi : ∀ e, π' (Ps e) = π e) : π.ker ≃ₜ* π'.ker where
  toFun x := ⟨Ps x, MonoidHom.mem_ker.2 (by rw [hpi]; exact MonoidHom.mem_ker.1 x.2)⟩
  invFun y := ⟨Ps.symm y, MonoidHom.mem_ker.2 (by
    rw [← hpi, ContinuousMulEquiv.apply_symm_apply]; exact MonoidHom.mem_ker.1 y.2)⟩
  left_inv x := Subtype.ext (Ps.symm_apply_apply x)
  right_inv y := Subtype.ext (Ps.apply_symm_apply y)
  map_mul' x y := Subtype.ext (map_mul Ps (x : E) (y : E))
  continuous_toFun := (Ps.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (Ps.symm.continuous.comp continuous_subtype_val).subtype_mk _

theorem coe_kerEquivOfCompatible (π : E →* G) (π' : E' →* G) (Ps : E ≃ₜ* E') (hpi : ∀ e, π' (Ps e) = π e) (x : π.ker) :
    ((psK π π' Ps hpi x : π'.ker) : E') = Ps x := rfl

theorem coe_kerEquivOfCompatible_symm (π : E →* G) (π' : E' →* G) (Ps : E ≃ₜ* E') (hpi : ∀ e, π' (Ps e) = π e)
    (y : π'.ker) : (((psK π π' Ps hpi).symm y : π.ker) : E) = Ps.symm y := rfl

end Ker

variable {K : Type} [Field K]

theorem nrm_pow [NumberField K] (u : ValuationSubring (HE.Cl K)) (g : HE.GK K) (hF : HE.FrobAt g u) :
    ∃ p N : ℕ, p.Prime ∧ 1 ≤ N ∧ GenusZeroNumberField.nrm u = p ^ N ∧ CharP (ClosureResidueField u) p := by
  set R := IsLocalRing.ResidueField (HE.below u)
  have hq0 : Nat.card R ≠ 0 := by
    intro h0
    have h := hF.2 0 u.zero_mem
    rw [h0, map_zero, pow_zero, zero_sub, Valuation.map_neg, map_one] at h
    exact lt_irrefl _ h
  have : Finite R := Nat.finite_of_card_ne_zero hq0
  have : Fintype R := Fintype.ofFinite R
  obtain ⟨n, hp, hn⟩ := FiniteField.card R (ringChar R)
  have hpR : ((ringChar R : ℕ) : R) = 0 := ringChar.Nat.cast_ringChar
  set p := ringChar R with hpd
  have hpu : ((p : ℕ) : ClosureResidueField u) = 0 := by
    by_contra hl0
    have hlu : IsUnit ((p : ℕ) : u) := by
      by_contra hnu
      apply hl0
      rw [← map_natCast (IsLocalRing.residue u) p]
      exact (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 hnu)
    obtain ⟨v, hv⟩ := hlu
    have hvl : (((v⁻¹ : uˣ) : u) : HE.Cl K) * ((p : ℕ) : HE.Cl K) = 1 := by
      have := congrArg (fun x : u => (x : HE.Cl K)) v.inv_mul
      simpa [hv] using this
    have hK0 : ((p : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have hinv : ((p : ℕ) : K)⁻¹ ∈ HE.below u := by
      change algebraMap K (HE.Cl K) ((p : ℕ) : K)⁻¹ ∈ u
      rw [map_inv₀, map_natCast, ← eq_inv_of_mul_eq_one_left hvl]
      exact ((v⁻¹ : uˣ) : u).2
    have hlb : IsUnit ((p : ℕ) : HE.below u) := by
      refine IsUnit.of_mul_eq_one ⟨((p : ℕ) : K)⁻¹, hinv⟩ ?_
      apply Subtype.ext
      simp [hK0]
    have hlR : ((p : ℕ) : R) ≠ 0 := by
      rw [← map_natCast (IsLocalRing.residue (HE.below u)) p]
      intro h0
      exact ((IsLocalRing.mem_maximalIdeal _).1 ((IsLocalRing.residue_eq_zero_iff _).1 h0)) hlb
    exact hlR hpR
  refine ⟨p, n, hp, n.2, ?_, (CharP.charP_iff_prime_eq_zero hp).2 hpu⟩
  show Nat.card R = _
  rw [Nat.card_eq_fintype_card, hn]

end ResidueNormPower
end G
end PadicSections
