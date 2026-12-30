import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialsAlongCorrespondence.RegularityFromUniformizer
import Gln.AnabelianGeometry.Foundations.Curves.DerivationReduction.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.DerivationReduction.Statement
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Main04
import Gln.AnabelianGeometry.Foundations.Curves.PlaceSpecialization.RelativeMain
import Gln.AnabelianGeometry.Foundations.Curves.RationalModel.Main
import Gln.AnabelianGeometry.Foundations.Curves.RationalPlaces.Values
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.ConstantField

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace UniformizerDerivationRegular

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem cl_k0 {p : ℕ} (hU : IsUniversalDomain p K k Ω) : IsAlgClosedFiniteTrdeg (k0 K k Ω) := by
  obtain ⟨-, hcl, -, -⟩ := hU
  have h := BaseAlgebraicClosureImage.k0_cl (K := K) (k := k) (Ω := Ω) hcl.isAlgebraic hcl.isAlgClosed
  exact ⟨h.1, by rw [show Algebra.trdeg K (k0 K k Ω) = 0 from h.2]; exact Cardinal.aleph0_pos⟩

theorem av_const_mul {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C)
    (δ : C.F → C.F) (X : C.Dv) (γ : C.CurvePlace₂ → C.F) (h : C.F) (c : Ω) :
    Δ.av (fun q => algebraMap Ω C.F c * δ q) 0 X γ h = c * Δ.av δ 0 X γ h := by
  have hrs0 : ∀ V : C.CurvePlace₂, Δ.rs V 0 = 0 := fun V => by
    have := residue_smul_add hp hU hC Δ V 1 0 0
    rw [one_smul, add_zero, one_mul] at this
    linear_combination (-1 : Ω) * this
  unfold CoordinateDerivation₂.av
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun V _ => ?_
  have := FormValueLinearity.formValue_smul_add₂ hp hU hC Δ δ 0 X γ c h 0
  have e := residue_smul_add hp hU hC Δ V c ((δ (γ V) - Finsupp.single C.inf 0 V * Δ.dr (γ V)) / γ V * h) 0
  rw [add_zero, hrs0, add_zero] at e
  rw [← e, Algebra.smul_def]
  simp only [Finsupp.single_zero, Finsupp.coe_zero, Pi.zero_apply, zero_mul, sub_zero]
  ring_nf

theorem deriv_div_deriv_uniformizer_mem_of_regular (hKa0 : KodairaSpencerStatement) (hDe2 : DerivationStatementTwo) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C' : Cv K Ω}
    (hC' : C'.IsCurveModel) (Δ' : CoordinateDerivation₂ C') {U : C'.CurvePlace₂} {τ : C'.F} (hτ : τ ∈ C'.FunctionSubfieldOver (k0 K k Ω)) {b : Ω}
    (hu : B.IsUnif U (τ - algebraMap Ω C'.F b)) (hd : Δ'.dr τ ≠ 0) :
    ∀ q ∈ C'.FunctionSubfieldOver (k0 K k Ω), q ∈ U.1 → Δ'.dr q / Δ'.dr τ ∈ U.1 := by
  have hdr : ∀ f ∈ C'.FunctionSubfieldOver (k0 K k Ω), Δ'.dr f ∈ C'.FunctionSubfieldOver (k0 K k Ω) :=
    ((hDe2 p K k Ω hp hU C' hC' Δ').2.2.2 (k0 K k Ω)).2
  have hD0 : DerOn (k0 K k Ω).toSubfield (fun _ : Ω => (0 : Ω)) := fun a _ b _ =>
    ⟨zero_mem _, by ring, by ring⟩
  have hL : IsDerivationLiftToFunctions C' (k0 K k Ω) (fun _ => 0) (fun g => Δ'.dr g / Δ'.dr τ) := by
    refine ⟨fun a ha b' hb => ⟨div_mem (hdr a ha) (hdr τ hτ), ?_, ?_⟩, fun a _ => ?_⟩
    · dsimp only; rw [map_add, add_div]
    · dsimp only; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; field_simp
    · dsimp only; rw [Derivation.map_algebraMap, zero_div, map_zero]
  have h4 := (hKa0 p K k Ω hp hU C' hC' Δ' (k0 K k Ω) _ hD0).2.2.2.1 _ τ U b hL hτ hu
    (by rw [div_self hd]; exact U.1.one_mem)
  exact h4

end UniformizerDerivationRegular

end PadicSections.G.Mv
