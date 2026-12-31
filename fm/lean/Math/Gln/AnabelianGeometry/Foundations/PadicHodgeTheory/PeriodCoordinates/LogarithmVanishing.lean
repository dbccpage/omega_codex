import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodCoordinates.UnitClassExists
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodCoordinates.SecondDifferenceClass
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodCoordinates.SecondDifferenceVanishing
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodCoordinates.LinearRelation
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PicardGaloisEquivariance.Part04
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PicardGaloisEquivariance.EquivariantMapVanishing
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodCoordinates.SecondDifference
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section Gen
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {k : FinitePadicSubfield l} {r f : ℕ} {ρ : ℝ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {τ : Au l → ConstantPreservingAut₃ Ω F}

theorem polarSecondDifference_log_one_add_eq_zero (hKz : PeriodRangeStatement) (hN1 : N1) (hN2 : N2) (hN3 : N3) (hL3 : L3) (hW1 : W1) (hDiv : PadicSections.V.Pic0DivisibleCharZeroOrAlgOverFinite)
    (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (ζ : S.K ≃+* S.K) (s : Module.End ℚ_[l] S.Z) (V : Submodule ℚ_[l] S.Z)
    (hZt : AutomorphismActsOnCover S ζ s) (hTz : ∀ z, S.at z 0 = 0 → s z - z ∈ V) {m : ℕ} (p : Fin m → PolarIndex r) (c : Fin m → k.1)
    (hc : ∀ v ∈ V, ∑ i, P.al (c i) * S.V.lg (p i) v = 0) (k₀ : FinitePadicSubfield l) (hkk : k.1 ≤ k₀.1)
    (hM' : ∀ (σ σ' : Au l) (x : Pic Ω F), IsIsometryFixingField k₀ σ' → Pic.push (τ σ') x - x ∈ M.SameComponentClasses ∧
      (IsInertiaElement₄ k₀ σ → x ∈ M.SameComponentClasses → Pic.push (τ σ) x - x ∈ M.SameDiscClasses))
    (σ : Au l) (hσ : IsInertiaElement₄ k₀ σ) (q : PolarIndex r) (hq : q ∈ S.D.Γ) (d : ℂ_[l]) (hd : IsAlgebraic ℚ_[l] d) (hd1 : ‖d‖ < 1) :
    PolarSecondDifference S ζ p c σ (⟨hσ.1.1, fun a ha => hσ.1.2 a (hkk ha)⟩)
      (lo l (1 + S.C.c d * DiscMonomial₂ S q.1 (-(q.2 + 1 : ℤ)))) = 0 := by
  have hσk : IsIsometryFixingField k σ := ⟨hσ.1.1, fun a ha => hσ.1.2 a (hkk ha)⟩
  have hσ'0 := galois_fixing_symm σ hσ.1
  have hA : IsAlgClosed Ω := X.pl.1.1.ff.1
  have hFF : IsFunField Ω F := X.pl.1.1.ff.2.1
  obtain ⟨hU, x, hx, hxu⟩ := exists_class_eq_one_add_discMonomial hN1 hW1 S X q hq d hd hd1
  obtain ⟨ys, hys, hys0⟩ := picClassIsSystemLevel_of_picDivisible hDiv l Ω κ F b M hA hFF x hx 0
  subst hys0
  let T : Pic Ω F →+ Pic Ω F :=
    (Pic.push (τ σ) - AddMonoidHom.id _).comp (Pic.push (τ σ.symm) - AddMonoidHom.id _)
  have hT' : ∀ v, T v = Pic.push (τ σ) (Pic.push (τ σ.symm) v - v) - (Pic.push (τ σ.symm) v - v) := fun v => rfl
  have hyp305 : ∀ v, T v ∈ M.SameDiscClasses := fun v => by
    rw [hT']; exact (hM' σ σ.symm _ hσ'0).2 hσ (hM' σ σ.symm v hσ'0).1
  have hYsy : (fun i => T (ys i)) ∈ CompatibleDivisionSequences l (Pic Ω F) := mem_Sy_of_nsmul_succ_sub_eq_zero _ fun i => by
    rw [← map_nsmul, ← map_sub, nsmul_succ_sub_eq_zero_of_mem_Sy ys hys i, map_zero]
  obtain ⟨z'', hz''⟩ := exists_picardSequenceMapsTo_of_sameDiscClasses S X _ hYsy fun i => hyp305 (ys i)
  have hW := sum_period_coordinates_sub_eq_zero hKz hN1 hN2 S X ζ s V hZt hTz p c hc _ (fun i => hyp305 (ys i)) z'' hz''
  obtain ⟨h0, e0⟩ := hz'' 0
  have hunit : IsUnit (1 + S.C.c d * DiscMonomial₂ S q.1 (-(q.2 + 1 : ℤ))) := by
    obtain ⟨v, -, hv, -⟩ := (hN1 S.K S.C.toCe).1 _ hU
    exact isUnit_iff_exists_inv.2 ⟨v, hv⟩
  have hio := class_eq_second_difference hN1 S X σ hσk (ys 0) hx _ hunit hxu (hyp305 (ys 0))
  have hz0 := e0.trans hio
  have h3 := second_difference_log_eq_zero hN1 hN3 hL3 S ζ s hZt p c σ hσk z'' _ hU hz0 hW
  exact h3
end Gen
end PadicSections.G.LocalCurveModels
