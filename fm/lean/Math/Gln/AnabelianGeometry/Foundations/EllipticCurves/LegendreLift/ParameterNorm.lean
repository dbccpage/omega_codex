import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreLift.PullbackMap
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section U2A
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ]
  {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ}

theorem norm_lift_parameter_eq_one (E : El P b a ε) : ‖(E.la : ℂ_[l])‖ = 1 ∧ ‖(E.la : ℂ_[l]) - 1‖ = 1 := by
  obtain ⟨-, hSs, -, -, ⟨c, hcj, hcr⟩, -⟩ := E.ok
  have hOk := hSs.1
  have hloc : IsLocalHom b.r := b.ok.1.2.2
  have hmem := b.ok.2.2.1
  have hunit : ∀ d : b.O, b.r d ≠ 0 → ‖b.j (d : Ω)‖ = 1 := by
    intro d hd
    obtain ⟨u, hu⟩ := isUnit_of_map_unit b.r d (Ne.isUnit hd)
    have e1 : ‖b.j ((u : b.O) : Ω)‖ ≤ 1 := (hmem _).1 (u : b.O).2
    have e2 : ‖b.j (((u⁻¹ : b.Oˣ) : b.O) : Ω)‖ ≤ 1 := (hmem _).1 (u⁻¹ : b.Oˣ).1.2
    have e3 : ‖b.j ((u : b.O) : Ω)‖ * ‖b.j (((u⁻¹ : b.Oˣ) : b.O) : Ω)‖ = 1 := by
      rw [← norm_mul, ← map_mul, ← MulMemClass.coe_mul, Units.mul_inv, OneMemClass.coe_one, map_one, norm_one]
    rw [← hu]
    nlinarith [norm_nonneg (b.j ((u : b.O) : Ω)), norm_nonneg (b.j (((u⁻¹ : b.Oˣ) : b.O) : Ω)),
      mul_nonneg (norm_nonneg (b.j ((u : b.O) : Ω))) (sub_nonneg.2 e2)]
  refine ⟨by rw [← hcj]; exact hunit c (by rw [hcr]; exact hOk.2.1), ?_⟩
  have := hunit (c - 1) (by rw [map_sub, map_one, hcr]; exact sub_ne_zero.2 hOk.2.2)
  have e : b.j ((c - 1 : b.O) : Ω) = b.j c - 1 := by simp
  rwa [e, hcj] at this

theorem norm_le_rho_of_norm_lt_one (P : HeightTwoPeriodRing k ρ f R) (c : ℂ_[l]) (hc : c ∈ k.1) (h : ‖c‖ < 1) : ‖c‖ ≤ ρ :=
  ((P.cs ⟨c, hc⟩).2.2.2.1) h
end U2A

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem legendreLift_pullback_of_steps (hL : LegendreLiftExists) (hP : ChordMapOnCovers) (hF : CoverMapCommutesFrobenius) (hM : TiltCoverMapIsPullback) (hN2 : N2) (hN4 : N4) : U2 := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U i u x y hx hy hσ hu hNc hi'
  obtain ⟨x', y', e, hx', hy', hSh⟩ := hL l f r k ρ R Ω κ F P b a ε E M τ S X i u x y hx hy hσ hu hNc hi'
  obtain ⟨hl2, -, -, -, -, -, -⟩ := E.ok
  have hρ0 : 0 ≤ ρ := le_trans (inv_nonneg.2 (Nat.cast_nonneg l)) P.ul.2.2.1
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  obtain ⟨hla1, hla2⟩ := norm_lift_parameter_eq_one E
  obtain ⟨hxA, hyA, hnx, hny, hEq, hco⟩ := hSh
  have h2 : ‖(2 : ℂ_[l])‖ = 1 := norm_two_eq_one_of_residue_ne_zero b (E.ok.2.1.1.1)
  obtain ⟨φ, hφ1, hφ2⟩ := hP r (IntegerSubring₃ k) ℂ_[l] S.K S.D S.C E.la.1 x' y' e ρ inferInstance hρ0 hρ1 h2 hla1 hla2 hxA hyA hnx hny hEq
    (fun j n hn => norm_le_rho_of_norm_lt_one P _ ((hco j).1 n).1 (((hco j).1 n).2.2.1 hn))
    (fun j n hn => norm_le_rho_of_norm_lt_one P _ ((hco j).1 n).2.1 (((hco j).1 n).2.2.2 hn))
    (fun j hj => (hco j).2 hj)
  have hSh' : IsModelMapWithOrders E S x' y' e := ⟨hxA, hyA, hnx, hny, hEq, hco⟩
  obtain ⟨J', hUp⟩ := exists_linearMap_up hN2 hN4 E S x' y' e ρ hρ0 hρ1 φ hφ1 hφ2
  exact ⟨x', y', e, J', hx', hy', hSh', hUp, fun z => ⟨hF l f r k ρ R Ω κ P b a ε E S x' y' e J' hSh' hUp z,
    fun n => hM l f r k ρ R Ω κ F B P b a ε E Y M τ S X U i u x y hx hy hσ hu hNc hi' x' y' e J' hx' hy' hSh' hUp z n⟩⟩

end PadicSections.G.LocalCurveModels
