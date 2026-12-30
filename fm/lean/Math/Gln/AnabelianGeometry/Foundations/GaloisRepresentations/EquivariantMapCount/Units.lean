import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantMapCount.DataStatements
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)
theorem isUnit_of_sq_eq_intCast {l : ℕ} [Fact l.Prime] {W : Type} [AddCommGroup W] [Module ℚ_[l] W] (A : Module.End ℚ_[l] W) (c : ℤ) (hc0 : c ≠ 0)
    (hc : A ^ 2 = (c : Module.End ℚ_[l] W)) : IsUnit A := by
  have e : A * A = (c : ℚ_[l]) • (1 : Module.End ℚ_[l] W) := by
    rw [← pow_two, hc]; ext z; simp [Module.End.intCast_apply, Int.cast_smul_eq_zsmul]
  have hc1 : (c : ℚ_[l]) ≠ 0 := by exact_mod_cast hc0
  refine ⟨⟨A, ((c : ℚ_[l])⁻¹) • A, ?_, ?_⟩, rfl⟩
  · rw [mul_smul_comm, e, smul_smul, inv_mul_cancel₀ hc1, one_smul]
  · rw [smul_mul_assoc, e, smul_smul, inv_mul_cancel₀ hc1, one_smul]

theorem mapCountUnits_holds : ExistsQuaternionUnits := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hSc hR V0 hV0 io0 g0 hio hg0
  obtain ⟨-, hQu, hrel⟩ := Y.tt
  obtain ⟨-, -, hanti', ⟨m, n, hm0, hn0, hm', hn'⟩, -⟩ := hQu
  have key : ∀ (A C : Module.End ℚ_[l] E.toSv.Z), (∀ z j, Y.β (A z) j = Y.β (C z) j) → A = C :=
    fun A C h => LinearMap.ext fun z => Y.be.1 (funext fun j => h z j)
  have hanti : Y.I 0 * Y.I 1 = -(Y.I 1 * Y.I 0) := key _ _ fun z j => by
    have h := congrArg (fun f : AddMonoid.End _ => f (Y.β z j)) hanti'
    simp only [Module.End.mul_apply, LinearMap.neg_apply, map_neg, Pi.neg_apply, hrel]
    exact h.trans rfl
  have hsq : ∀ (s : Fin 2) (c : ℤ), Y.I' s * Y.I' s = (c : AddMonoid.End _) → Y.I s ^ 2 = (c : Module.End ℚ_[l] E.toSv.Z) := by
    intro s c hc
    apply key
    intro z j
    have h := congrArg (fun f : AddMonoid.End _ => f (Y.β z j)) hc
    simp only [pow_two, Module.End.mul_apply, hrel, Module.End.intCast_apply, map_zsmul, Pi.smul_apply]
    simpa using h
  have h0 := hsq 0 m hm'
  have h1 := hsq 1 n hn'
  exact ⟨isUnit_of_sq_eq_intCast _ m hm0 h0, isUnit_of_sq_eq_intCast _ n hn0 h1, hanti, m, n, h0, h1⟩
end PadicSections.G.LocalCurveModels
