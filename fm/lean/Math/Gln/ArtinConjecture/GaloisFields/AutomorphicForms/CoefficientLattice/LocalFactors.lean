import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CoefficientLattice.UnitaryInvolution
import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.UnitaryGroupProperties
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

open NumberField IsDedekindDomain
open AutomorphyLiftingStatement (Ql conjPlace)
open LocalLiftingRing (Cf OE)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.CoefficientPlaceEmbedding

section jwl
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AutomorphyLiftingStatement.AdConj k} {S : Finset (Pl k)}

theorem localProjection_localInclusion₅ (F : DefiniteUnitaryGroup.Frame N B C S) (w : Pl k) (hw : w ∉ S) (hc : conjPlace k w ≠ w) (z : GLv (Fin N) w) :
    DefiniteUnitaryGroup.splitPlaceProjection C (F.ψ w hw) (ArtinGalois.DC.jw F w hw z) = z := by
  unfold ArtinGalois.DC.jw
  rw [dif_pos hc]
  have spec := Classical.choose_spec ((DefiniteUnitaryGroup.tFacts N k B C S F).iota w hc)
  show Units.map (F.ψ w hw).toRingEquiv.toRingHom.toMonoidHom (DefiniteUnitaryGroup.prG C w (Classical.choose
    ((DefiniteUnitaryGroup.tFacts N k B C S F).iota w hc) (Units.map (F.ψ w hw).symm.toRingEquiv.toRingHom.toMonoidHom z))) = z
  rw [spec.2.2.1]
  apply Units.ext
  simp

theorem placeProjection_localInclusion_of_ne (F : DefiniteUnitaryGroup.Frame N B C S) (w : Pl k) (hw : w ∉ S) (hc : conjPlace k w ≠ w) (u : Pl k) (hu1 : u ≠ w)
    (hu2 : u ≠ conjPlace k w) (z : GLv (Fin N) w) : DefiniteUnitaryGroup.prG C u (ArtinGalois.DC.jw F w hw z) = 1 := by
  unfold ArtinGalois.DC.jw
  rw [dif_pos hc]
  have spec := Classical.choose_spec ((DefiniteUnitaryGroup.tFacts N k B C S F).iota w hc)
  have hm : Classical.choose ((DefiniteUnitaryGroup.tFacts N k B C S F).iota w hc)
      (Units.map (F.ψ w hw).symm.toRingEquiv.toRingHom.toMonoidHom z) ∈ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w := by
    have h0 : Classical.choose ((DefiniteUnitaryGroup.tFacts N k B C S F).iota w hc)
        (Units.map (F.ψ w hw).symm.toRingEquiv.toRingHom.toMonoidHom z) ∈
        (Classical.choose ((DefiniteUnitaryGroup.tFacts N k B C S F).iota w hc)).range := ⟨_, rfl⟩
    rw [spec.2.1] at h0
    exact h0
  unfold DefiniteUnitaryGroup.LocalUnitarySubgroup₂ at hm
  exact (Subgroup.mem_iInf.1 hm u |> Subgroup.mem_iInf.1) ⟨hu1, hu2⟩
end jwl


section fac
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AutomorphyLiftingStatement.AdConj k} {S : Finset (Pl k)}

theorem factor_w0 {p : ℕ} [hp : Fact p.Prime] (F : DefiniteUnitaryGroup.Frame N B C S) (w₀ : Pl k) (h₀ : w₀ ∉ S)
    (hc0 : conjPlace k w₀ ≠ w₀) (h1 : (p : 𝓞 k) ∈ w₀.asIdeal) (h2 : (p : 𝓞 k) ∉ w₀.asIdeal ^ 2)
    (ι : Ql p ≃+* ℂ) {d : ℕ} {ξ0 : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ} {a : Fin N → ℤ} {X : GL (Fin d) ℂ}
    (hX : WeylLatticeCondition ι ξ0 a X) (ha : ∀ r, a (Fin.rev r) = -a r) (fl : Prop) [Decidable fl]
    (w : Pl k) (hw : w ∉ S) (ex : w.adicCompletion k →+* Ql p) (hex : ∀ x, Valued.v x ≤ 1 ↔ ‖ex x‖ ≤ 1)
    (hw0 : w = w₀) (kk : ℕ) (x y : GLv (Fin N) w₀) (hx : x ∈ SymplecticTransfer.IntegralGLSubgroup w₀ (Fin N)) (hy : y ∈ SymplecticTransfer.IntegralGLSubgroup w₀ (Fin N))
    (i j : Fin d) :
    ‖mu ι (tw fl ξ0) X (Matrix.GeneralLinearGroup.map ex
      (DefiniteUnitaryGroup.splitPlaceProjection C (F.ψ w hw) (ArtinGalois.DC.jw F w₀ h₀ (x * (UnitaryTraceFormula.tk w₀ N kk)⁻¹ * y)))) i j‖ ≤
      ∏ r : Fin N, ((p : ℝ) ^ (if (r : ℕ) < kk then (1 : ℤ) else 0)) ^ a r := by
  subst hw0
  rw [localProjection_localInclusion₅ F w hw hc0, map_mul (Matrix.GeneralLinearGroup.map ex), map_mul (Matrix.GeneralLinearGroup.map ex)]
  unfold UnitaryTraceFormula.tk SymplecticTransfer.tμ
  rw [map_diagonal_inv]
  refine (mu_bound ι hX ha _ ?_ fl _ _ (int_integralGLSubgroup ex hex x hx) (int_integralGLSubgroup ex hex y hy) i j).trans (le_of_eq ?_)
  · intro r r' hrr'
    have hle := Fin.le_def.1 hrr'
    simp only [norm_u w h1 h2 ex hex]
    exact zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_lt.le) (by split_ifs <;> omega)
  · exact Finset.prod_congr rfl fun r _ => by rw [norm_u w h1 h2 ex hex]

theorem factor_other {p : ℕ} [hp : Fact p.Prime] (F : DefiniteUnitaryGroup.Frame N B C S) (w₀ : Pl k) (h₀ : w₀ ∉ S)
    (hc0 : conjPlace k w₀ ≠ w₀) (ι : Ql p ≃+* ℂ) {d : ℕ} (ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ) (X : GL (Fin d) ℂ)
    (w : Pl k) (hw : w ∉ S) (ex : w.adicCompletion k →+* Ql p) (hw1 : w ≠ w₀) (hw2 : w ≠ conjPlace k w₀)
    (z : GLv (Fin N) w₀) (i j : Fin d) :
    ‖mu ι ξ X (Matrix.GeneralLinearGroup.map ex (DefiniteUnitaryGroup.splitPlaceProjection C (F.ψ w hw) (ArtinGalois.DC.jw F w₀ h₀ z))) i j‖ ≤ 1 := by
  rw [(DefiniteUnitaryGroup.iw_eq_one_iff_prG_eq_one _).2 (placeProjection_localInclusion_of_ne F w₀ h₀ hc0 w hw1 hw2 z), map_one, map_one, Matrix.one_apply]
  split_ifs <;> simp
end fac

end ArtinGaloisProofs.CoefficientPlaceEmbedding
