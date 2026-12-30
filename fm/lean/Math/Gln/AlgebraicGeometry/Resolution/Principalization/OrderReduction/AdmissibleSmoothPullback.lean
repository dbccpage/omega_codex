import Mathlib
import Gln.AlgebraicGeometry.Resolution.Charts.CoordChart
import Gln.AlgebraicGeometry.Resolution.Coordinates.ChartGeom
import Gln.AlgebraicGeometry.Resolution.Coordinates.EtaleCoords
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Coordinates.SmoothDivisorChart
import Gln.AlgebraicGeometry.Resolution.Derivations.DivisorLocal
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Derivations.OrderComap
import Gln.AlgebraicGeometry.Resolution.MaximalContact.AdmissibleHypersurface
import Gln.AlgebraicGeometry.Resolution.MaximalContact.BalancedInvariant
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.BlowupBookkeeping
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StepTwoBaseChange

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

def SmoothDivisorSmoothPullback : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (P Y : Scheme.{u})
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (g : Y ⟶ P) [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    (D : P.IdealSheafData), IsSmoothDivisor p D → IsSmoothDivisor (g ≫ p) (D.comap g)

private theorem restrictIdeal_comap_eq_comap_restrictIdeal {P Y : Scheme.{u}} (g : Y ⟶ P)
    (I : P.IdealSheafData) {U : P.Opens} {V : Y.Opens} {f : V.toScheme ⟶ U.toScheme}
    (hf : f ≫ U.ι = V.ι ≫ g) :
    restrictIdeal (I.comap g) V = (restrictIdeal I U).comap f := by
  rw [restrictIdeal_eq, restrictIdeal_eq, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, hf]

private theorem restrictIdeal_comap_mono {P Y : Scheme.{u}} (g : Y ⟶ P)
    {I J : P.IdealSheafData} {U : P.Opens}
    (hle : restrictIdeal I U ≤ restrictIdeal J U) (V : Y.Opens) (hV : V ≤ g ⁻¹ᵁ U) :
    restrictIdeal (I.comap g) V ≤ restrictIdeal (J.comap g) V := by
  have hf : (Y.homOfLE hV ≫ (g ∣_ U)) ≫ U.ι = V.ι ≫ g := by
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι]
  rw [restrictIdeal_comap_eq_comap_restrictIdeal g I hf,
    restrictIdeal_comap_eq_comap_restrictIdeal g J hf]
  exact Scheme.IdealSheafData.comap_mono _ hle

theorem IsAdmissibleHypersurface.isSmoothDivisor {k : Type u} [Field k] [CharZero k]
    {P : Scheme.{u}} {p : P ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] {A : P.IdealSheafData} {μ : ℕ}
    {H : P.IdealSheafData} (h : IsAdmissibleHypersurface k p A μ H) :
    IsSmoothDivisor p H := by
  refine isSmoothDivisor_of_chartAt H ?_
  intro x
  obtain ⟨U, hU, hxU, hcase⟩ := h x
  rcases hcase with ⟨-, htop⟩ | ⟨n, c, j, hHU, -⟩
  · obtain ⟨U', m, hxU', hU'U, -, ⟨c'⟩⟩ := exists_etaleChart_subset p x U hxU
    exact ⟨U', hxU', m, c', Or.inl (restrictIdeal_eq_top_of_le H hU'U htop)⟩
  · exact ⟨U, hxU, n, c, Or.inr ⟨j, hHU⟩⟩

theorem IsAdmissibleHypersurface.comap_of_charts {k : Type u} [Field k] [CharZero k]
    {P Y : Scheme.{u}} {p : P ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (g : Y ⟶ P) [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)] {A : P.IdealSheafData} {μ : ℕ}
    {H : P.IdealSheafData} (h : IsAdmissibleHypersurface k p A μ H) (hμ : 1 ≤ μ)
    (hcharts : ∀ y : Y, y ∈ (H.comap g).support →
      ∃ (V : Y.Opens) (n : ℕ) (c : EtaleChart (g ≫ p) V n) (j : Fin n),
        y ∈ V ∧ restrictIdeal (H.comap g) V = c.coordIdeal {j}) :
    IsAdmissibleHypersurface k (g ≫ p) (A.comap g) μ (H.comap g) := by
  intro y
  by_cases hy : y ∈ (H.comap g).support
  · obtain ⟨V, n, c, j, hyV, hHV⟩ := hcharts y hy
    have hx : g.base y ∈ H.support := (Scheme.IdealSheafData.mem_support_comap ..).mp hy
    obtain ⟨U, hU, hxU, hcase⟩ := h (g.base y)
    have hle : restrictIdeal H U ≤ restrictIdeal (maxContactIdeal k p A μ) U := by
      rcases hcase with ⟨-, htop⟩ | ⟨n₀, c₀, j₀, hHU, hmc⟩
      · exact absurd hx (not_mem_support_of_restrictIdeal_eq_top H U htop _ hxU)
      · rw [hHU]
        exact hmc
    have hyVU : y ∈ (V ⊓ g ⁻¹ᵁ U : Y.Opens) := ⟨hyV, hxU⟩
    obtain ⟨V', hV'aff, hyV', hV'le⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens hyVU
    have hV'V : V' ≤ V := le_trans hV'le inf_le_left
    have hV'U : V' ≤ g ⁻¹ᵁ U := le_trans hV'le inf_le_right
    have heq : restrictIdeal (H.comap g) V' = (c.restrict hV'V).coordIdeal {j} :=
      restrictIdeal_coordIdeal_of_le hV'V c (H.comap g) {j} hHV
    refine ⟨V', hV'aff, hyV', Or.inr ⟨n, c.restrict hV'V, j, heq, ?_⟩⟩
    have hgoal : (c.restrict hV'V).coordIdeal {j} ≤
        restrictIdeal (maxContactIdeal k (g ≫ p) (A.comap g) μ) V' := by
      rw [← heq, maxContactIdeal_comap k p g A μ]
      exact restrictIdeal_comap_mono g hle V' hV'U
    exact hgoal
  · have hWopen : IsOpen (((H.comap g).support : Set ↥Y)ᶜ) :=
      (H.comap g).support.2.isOpen_compl
    obtain ⟨V, hVaff, hyV, hVW⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
        (show y ∈ (⟨((H.comap g).support : Set ↥Y)ᶜ, hWopen⟩ : Y.Opens) from hy)
    refine ⟨V, hVaff, hyV, Or.inl ⟨?_, ?_⟩⟩
    · rw [Set.disjoint_left]
      intro z hz hzV
      have hz2 := hz
      rw [coSupport_comap k p g A μ] at hz2
      have hz3 : g.base z ∈ H.support := h.coSupport_subset_support hμ hz2
      have hz4 : z ∈ (H.comap g).support := (Scheme.IdealSheafData.mem_support_comap ..).mpr hz3
      exact (hVW hzV) hz4
    · refine (Hironaka.restrictIdeal_eq_top_iff_forall_notMem_support _ _).mpr ?_
      intro z hzV
      exact hVW hzV

theorem IsAdmissibleHypersurface.comap_of_smoothDivisorPullback {k : Type u} [Field k]
    [CharZero k] {P Y : Scheme.{u}} {p : P ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p] (g : Y ⟶ P)
    [AlgebraicGeometry.Smooth g] [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    {A : P.IdealSheafData} {μ : ℕ} {H : P.IdealSheafData}
    (hdiv : SmoothDivisorSmoothPullback.{u})
    (hH : IsSmoothDivisor p H)
    (h : IsAdmissibleHypersurface k p A μ H) (hμ : 1 ≤ μ) :
    IsAdmissibleHypersurface k (g ≫ p) (A.comap g) μ (H.comap g) := by
  refine IsAdmissibleHypersurface.comap_of_charts g h hμ ?_
  intro y hy
  obtain ⟨V, m, c, j, hyV, heq⟩ :=
    exists_chart_smoothDivisor_eq_coordIdeal_singleton (g ≫ p) (H.comap g)
      (hdiv k P Y p g H hH) y hy
  exact ⟨V, m, c, j, hyV, heq⟩

theorem smoothAdmissiblePullback_of_smoothDivisorPullback
    (hdiv : SmoothDivisorSmoothPullback.{u}) : StepTwoBaseChange₂.SmoothAdmissiblePullback.{u} := by
  intro k hk hk0 P p hsp hfp Y g hsg hfg A μ hμ H hH
  exact IsAdmissibleHypersurface.comap_of_smoothDivisorPullback g hdiv
    (IsAdmissibleHypersurface.isSmoothDivisor hH) hH hμ

end Hironaka

end
