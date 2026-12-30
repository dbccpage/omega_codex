import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ContinuationRules.Support
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ContinuationRules.Twist
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.ContinuationTwist.TwistRing
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ContinuationTwist.RulesTwistExt
open _root_.ArtinAllFields _root_.ArtinAllFields.EF _root_.ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa
open ArtinSoluble.L.Loc (Curve Model Z2)
open _root_.ArtinAllFields.EF.Op (mu)
open scoped MC
open MC (𝕆)
open ArtinAllFieldsProofs.ContinuationTwist.RulesTwistTwo (exists_T mc_T here_T edge_T small')
set_option linter.unusedSectionVars false
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {R : Type}
  [CommRing R] [IsCNL R] [PComplete p R] [Algebra (Z2 p) R] {𝒯 : Torus K} {F : Model 𝔈 K} {s : Bool}

theorem ext_twist {φ φ' : GL (Fin N) K → R} (c : ContinuationRules.Cen F φ) (c' : ContinuationRules.Cen F φ') (su' : φ'.support ⊆ Vec.cpt K N) (η : 𝒯.G →* Rˣ)
    (hη : ∀ g, (η g).1 - 1 ∈ maximalIdeal R) (hφ' : φ' = ContinuationRules.twistByDetCharacter 𝒯.S φ η) {Θ : MC.𝔸 R 𝒯.G} (e : 𝒯.Ext F s φ Θ) :
    ∃ (e' : 𝒯.Ext F s φ' (MC.tw η Θ)) (v : 𝒯.E.𝔸 R), IsUnit v ∧
      (∀ α, 𝒯.E.twist η hη (mu F s 𝒯.S R (algebraMap R _ ∘ φ) α) = v * mu F s 𝒯.S R (algebraMap R _ ∘ φ') α) ∧
      e'.m.edge e'.θ = 𝒯.E.spec (algebraMap R (𝕆 R)) (Ring.inverse v) *
        𝒯.E.twist ((Units.map (algebraMap R (𝕆 R)).toMonoidHom).comp η) (small' hη) (e.m.edge e.θ) := by
  obtain ⟨v, vu, hv⟩ := c.exists_twist s 𝒯.S hη
  subst hφ'
  obtain ⟨T, hT⟩ := exists_T (E := 𝒯.E) hη
  obtain ⟨m, θ, u, un, su, vec, rfl⟩ := e
  obtain ⟨⟨m', θy, uy, uny, suy, vecy, -⟩⟩ := ContinuationRules.ext_zero 𝒯 s c' su'
  have hm : m' = m := ContinuationRules.maps_eq _ _
  subst m'
  have vec' (α) : 𝒯.atInf m (EF.Op.meas F s 𝒯.S R α) (ContinuationRules.twistByDetCharacter 𝒯.S φ η) (·.det) =
      (MC.tw η u * m.mc (m.here v)) * m.mc (m.here (mu F s 𝒯.S R (algebraMap R _ ∘ ContinuationRules.twistByDetCharacter 𝒯.S φ η) α)) := by
    have h1 := ArtinAllFieldsProofs.ContinuationTwist.RulesTwistAtInf.tw_atInf m ((EF.Op.isMeas F s N 𝒯.S R).dist α) c.cont
      Matrix.GeneralLinearGroup.continuous_det η hη
    have h2 : (fun y : GL (Fin N) K => ((η (𝒯.S.π y.det))⁻¹ : Rˣ).1 * φ y) = ContinuationRules.twistByDetCharacter 𝒯.S φ η := by
      funext y; simp only [ContinuationRules.twistByDetCharacter, map_inv]
    rw [← h2, ← h1, vec α, map_mul, ← mc_T hη 𝒯.d_eq m hT, ← here_T hη m hT, hv α, map_mul, map_mul, h2, mul_assoc]
  have map_universalComponent_eq : uy = MC.tw η u * m.mc (m.here v) := by
    obtain ⟨α, ua⟩ := EF.Op.mu_unit F s 𝒯.S R c'.cont su' (g := 1) (c'.one ▸ isUnit_one)
    exact (ua.map (m.mc.comp m.here)).mul_left_injective ((vecy α).symm.trans (vec' α))
  refine ⟨⟨m, m.here (Ring.inverse v) * T θ, uy, uny, suy, vecy, ?_⟩, v, vu, hv, ?_⟩
  · rw [map_universalComponent_eq, map_mul, map_mul, mc_T hη 𝒯.d_eq m hT]
    have : m.mc (m.here v) * m.mc (m.here (Ring.inverse v)) = 1 := by
      rw [← map_mul, ← map_mul, Ring.mul_inverse_cancel v vu, map_one, map_one]
    linear_combination (-(MC.tw η u * MC.tw η (m.mc θ))) * this
  · show m.edge (m.here (Ring.inverse v) * T θ) = _
    rw [map_mul, Two.Maps.edge_here 𝒯.d_eq, edge_T hη m hT]

end ArtinAllFieldsProofs.ContinuationTwist.RulesTwistExt
