import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.CompletenessStatement
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisModel.Defs

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem wittCoefficients_isUnit_or_dvd_and_residue_map (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) (hR1 : R1) :
    (¬ IsUnit (p : WittRingOfSource X om) ∧ ∀ x : WittRingOfSource X om, IsUnit x ∨ (p : WittRingOfSource X om) ∣ x) ∧
    ∃ φ : WittRingOfSource X om →+* X.k, Function.Surjective φ ∧ RingHom.ker φ = Ideal.span {(p : WittRingOfSource X om)} := by
  haveI : Finite X.k := hX.1
  haveI : CharP X.k p := hX.2.1
  obtain ⟨h1, -, φ, hφ, hk, -⟩ := hR1 p X.k om
  exact ⟨h1, φ, hφ, hk⟩

theorem isLocalRing_wittCoefficients (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) (hR1 : R1) :
    IsLocalRing (WittRingOfSource X om) := by
  obtain ⟨⟨hpu, hd⟩, -⟩ := wittCoefficients_isUnit_or_dvd_and_residue_map X hX om hR1
  refine IsLocalRing.of_nonunits_add ?_
  intro a b ha hb hu
  have hpa : (p : WittRingOfSource X om) ∣ a := (hd a).resolve_left ha
  have hpb : (p : WittRingOfSource X om) ∣ b := (hd b).resolve_left hb
  exact hpu (isUnit_of_dvd_unit (dvd_add hpa hpb) hu)

theorem isLocalRing_Wkk_succ (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) (hR1 : R1) (κ : ℕ) :
    IsLocalRing (Wkk X om (κ + 1)) := by
  haveI := isLocalRing_wittCoefficients X hX om hR1
  obtain ⟨⟨hpu, -⟩, -⟩ := wittCoefficients_isUnit_or_dvd_and_residue_map X hX om hR1
  haveI : Nontrivial (Wkk X om (κ + 1)) := Ideal.Quotient.nontrivial_iff.mpr (by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact fun h => hpu ((isUnit_pow_iff (Nat.succ_ne_zero κ)).mp h))
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

theorem exists_surjective_truncatedWitt_ker_eq_span_p (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) (hR1 : R1) (κ : ℕ) :
    ∃ ψ : Wkk X om (κ + 1) →+* X.k, Function.Surjective ψ ∧
      RingHom.ker ψ = Ideal.span {Ideal.Quotient.mk _ (p : WittRingOfSource X om)} := by
  obtain ⟨-, φ, hφ, hk⟩ := wittCoefficients_isUnit_or_dvd_and_residue_map X hX om hR1
  have hp0 : φ (p : WittRingOfSource X om) = 0 := by
    rw [← RingHom.mem_ker, hk]; exact Ideal.mem_span_singleton_self _
  have H : ∀ a ∈ Ideal.span {(p : WittRingOfSource X om) ^ (κ + 1)}, φ a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
    simp [hp0]
  have H' : Ideal.span {(p : WittRingOfSource X om) ^ (κ + 1)} ≤ RingHom.ker φ := fun a ha => H a ha
  refine ⟨Ideal.Quotient.lift _ φ H', ?_, ?_⟩
  · exact Ideal.Quotient.lift_surjective_of_surjective _ _ hφ
  · rw [Ideal.ker_quotient_lift, hk, Ideal.map_span, Set.image_singleton]

theorem maximalIdeal_truncatedWitt_eq_span_p (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) (hR1 : R1) (κ : ℕ)
    [IsLocalRing (Wkk X om (κ + 1))] :
    IsLocalRing.maximalIdeal (Wkk X om (κ + 1)) = Ideal.span {Ideal.Quotient.mk _ (p : WittRingOfSource X om)} := by
  obtain ⟨ψ, hψ, hk⟩ := exists_surjective_truncatedWitt_ker_eq_span_p X hX om hR1 κ
  rw [← hk]
  exact (IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ψ hψ)).symm

theorem nonempty_residueField_truncatedWitt_equiv (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) (hR1 : R1) (κ : ℕ)
    [IsLocalRing (Wkk X om (κ + 1))] :
    Nonempty (IsLocalRing.ResidueField (Wkk X om (κ + 1)) ≃+* X.k) := by
  obtain ⟨ψ, hψ, hk⟩ := exists_surjective_truncatedWitt_ker_eq_span_p X hX om hR1 κ
  have hm : IsLocalRing.maximalIdeal (Wkk X om (κ + 1)) = RingHom.ker ψ := by
    rw [hk]; exact maximalIdeal_truncatedWitt_eq_span_p X hX om hR1 κ
  exact ⟨(Ideal.quotEquivOfEq hm).trans (RingHom.quotientKerEquivOfSurjective hψ)⟩

end Hzk
end G
end PadicSections
