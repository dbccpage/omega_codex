import Mathlib

namespace PadicSections
namespace G
namespace TransferNormalSubgroup

open MulAction

variable {X : Type} [Group X] {H : Subgroup X} [hH : H.Normal]

theorem fixed {h : X} (hh : h ∈ H) (x : X ⧸ H) : h • x = x := by
  induction x using QuotientGroup.induction_on with
  | H d =>
    rw [MulAction.Quotient.smul_mk, QuotientGroup.eq]
    have : (h * d)⁻¹ * d = d⁻¹ * h⁻¹ * d⁻¹⁻¹ := by group
    rw [smul_eq_mul, this]
    exact hH.conj_mem _ (H.inv_mem hh) _

theorem zpowers_smul_quotient_eq_self {g : X} (hg : g ∈ H) (z : Subgroup.zpowers g) (x : X ⧸ H) : z • x = x := by
  show (z : X) • x = x
  exact fixed ((Subgroup.zpowers_le.2 hg) z.2) x

theorem out_one {g : X} (hg : g ∈ H) :
    (Quotient.mk (orbitRel (Subgroup.zpowers g) (X ⧸ H)) 1).out = 1 := by
  set q₀ := Quotient.mk (orbitRel (Subgroup.zpowers g) (X ⧸ H)) 1
  have h1 : (orbitRel (Subgroup.zpowers g) (X ⧸ H)) q₀.out 1 :=
    Quotient.exact (Quotient.out_eq q₀)
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at h1
  obtain ⟨z, hz⟩ := h1
  rw [← hz, zpowers_smul_quotient_eq_self hg]

theorem transfer_normal [H.FiniteIndex] {A : Type} [CommGroup A] (ϕ : H →* A) (g : X) (hg : g ∈ H)
    [Fintype (Quotient (orbitRel (Subgroup.zpowers g) (X ⧸ H)))] :
    MonoidHom.transfer ϕ g = ∏ q : Quotient (orbitRel (Subgroup.zpowers g) (X ⧸ H)),
      ϕ ⟨q.out.out⁻¹ * g * q.out.out, hH.conj_mem' _ hg _⟩ := by
  rw [MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot]
  refine Fintype.prod_congr _ _ (fun q => ?_)
  have hmp : Function.minimalPeriod (g • ·) q.out = 1 :=
    Function.minimalPeriod_eq_one_iff_isFixedPt.2 (fixed hg q.out)
  congr 1
  ext
  show q.out.out⁻¹ * g ^ Function.minimalPeriod (g • ·) q.out * q.out.out = _
  rw [hmp, pow_one]

end TransferNormalSubgroup
end G
end PadicSections
