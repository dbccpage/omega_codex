import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.ClosedForms.EndomorphismKillingEta
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.ClosedForms.ArithmeticTorsor
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.Statement

namespace AbsoluteGrothendieck.W80.Clo
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.W72 AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.W72.Eta

noncomputable section

section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X}

theorem exists_radius_near_classes_eqv_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) (z : PtAtEveryPrime M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y y', z.Cl y → z.Cl y' → ‖y' - y‖ < ε → Eqv z.β y y' := by
  obtain ⟨-, ⟨c0, c00, hl⟩, hβ, ⟨XX, hX⟩, -⟩ := hC X M z
  have hi : ∀ a, z.β a = 0 → a = 0 := fun a h => et_inj_atEveryPrime z c00 hl (h.trans (et_zero_atEveryPrime z).symm)
  have hcont := (continuous_and_exists_norm_lower_bound z.G.io_norm hβ hi).1
  obtain ⟨ε, ε0, hε⟩ := exists_pos_eqv_of_norm_sub_lt₂ hcont (fun i : Fin XX.card => (XX.equivFin.symm i : z.G.CC))
  refine ⟨ε, ε0, fun y y' hy hy' hd => ?_⟩
  obtain ⟨x0, hx0, a, rfl⟩ := hX.2.2 y hy
  obtain ⟨x1, hx1, b, rfl⟩ := hX.2.2 y' hy'
  have h4 := hε (XX.equivFin ⟨x0, hx0⟩) (XX.equivFin ⟨x1, hx1⟩) (a - b) (by
    simp only [Equiv.symm_apply_apply, et_sub_atEveryPrime]
    convert hd using 2
    ring)
  simp only [Equiv.symm_apply_apply] at h4
  exact et_trans_atEveryPrime z (et_symm_atEveryPrime z ⟨a, rfl⟩) (et_trans_atEveryPrime z h4 ⟨b, rfl⟩)

end

theorem commutingEndomorphismReduction_holds_atEveryPrime (p : ℕ) [Fact p.Prime] : CommutingEndomorphismReductionAtEveryPrime p := by
  intro hEx hH hC hFl hAr X M z x e H hx hHo hcomm hη σ hσ
  obtain ⟨-, ⟨c0, c00, hl⟩, -, -, -, -, -, ⟨U, hU, hm⟩, hlast⟩ := hC X M z
  obtain ⟨ε, ε0, hnear⟩ := exists_radius_near_classes_eqv_atEveryPrime hC z
  obtain ⟨-, act, -, -, -, hP, -⟩ := ((hEx.2.2.2 X).2.2 M).2.2.2.2 z
  obtain ⟨L, x0, F, hL, A, res, ρ, P, -, hAU, hA0, hres, hρ, hcn, hco, hPP, hEq, hab⟩ :=
    exists_arithmetic_form_torsor_cocycle₅_atEveryPrime hEx hAr GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ GaussFieldAbelConverse.axFixedFieldsTwistedInvariants_holds₂_atEveryPrime z c00 hl x (U ⊓ H) (hU.1.inter hHo) ε0
      fun σ' u hu hσ' h1 => hnear x _ hx (by rw [PtAtEveryPrime.Cl, hm σ' u hu.1 hσ']; exact hx) h1
  have hcm : ∀ (τ : isometricAutFixing A.H) (b : M.B), e (ρ (res τ) b) = ρ (res τ) (e b) := by
    intro τ b
    obtain ⟨v, hv, rfl⟩ := hP.2.2.2.1 b
    obtain ⟨w, hw, hw'⟩ := hP.2.2.2.1 (e (M.ab v))
    have hu := hAU (res τ).2
    rw [(hab (res τ) ⟨_, hA0 (res τ).2⟩ rfl v hv).2, ← hw', (hab (res τ) ⟨_, hA0 (res τ).2⟩ rfl w hw).2]
    exact (hcomm ⟨_, hA0 (res τ).2⟩ hu.2 v hv w hw hw').symm
  have hco' := cocycle_map_of_equivariant A res ρ P hco e hcm
  have hG : z.G.IsContinuousHomOnOpenSubgroup (z.P x) := (hlast x hx).1
  obtain ⟨-, -, -, hlin, -⟩ := (hH _ M.h z.G).2.1 _ hG
  obtain ⟨hG', hlin'⟩ := hlin M.h e
  have hmul : ∀ τ1 τ2 : isometricAutFixing L, e (z.P x (fixingAutInclusion₂ (baseField_le_of_genOver hL) τ1 * fixingAutInclusion₂ (baseField_le_of_genOver hL) τ2)) =
      e (z.P x (fixingAutInclusion₂ (baseField_le_of_genOver hL) τ1)) + e (z.P x (fixingAutInclusion₂ (baseField_le_of_genOver hL) τ2)) := fun τ1 τ2 => by
    rw [et_P_mul_atEveryPrime z (et_inj_atEveryPrime z c00 hl) (hEq τ1) (hEq τ2), map_add]
  have hHom := hom_comp_fixingAutInclusion (baseField_le_of_genOver hL) hG' hmul
  obtain ⟨⟨D, hD⟩, h3⟩ := (hH _ M.h z.G).2.2 _ _ _ hL
  have h4 := (h3 _ (fun σ => e (z.P x σ)) (fun _ => rfl) hHom).2 D hD
  have hK := (GaussFieldAbelConverse.eigenvectorSumsEqKernel_holds₂_atEveryPrime p z.G.CC (z.G.ext hL) A res _ D M.h ρ (fun τ => e (P τ)) (two_le_prime_of_ctx_atEveryPrime X) hres
    (isKummerData_ext hEx.1 hL).1 hD hρ hcn hco').1 (fun i k => by
      have h5 := h4 i k
      rw [hlin' i k] at h5
      have h6 : ∑ i', z.G.zp (e (Pi.single i' 1) i) * z.G.hy (z.P x) i' k = 0 := hη i k
      rw [h6, zero_mul] at h5
      have e7 : GaussFieldAbelConverse.geometricComponent A (fun τ => e (P τ)) i = fun τ => e (z.P x (fixingAutInclusion₂ (baseField_le_of_genOver hL) τ)) i :=
        funext fun τ => by simp only [GaussFieldAbelConverse.geometricComponent, hPP τ]
      rw [e7]
      exact h5.symm)
  let W' : Subgroup z.G.De := (MulAction.stabilizer (RingAut z.G.CC) x0).comap (isometricAutFixing z.G.FF).subtype
  have h5 := (hFl.1 _ z.G W' ⟨{x0}, fun s hs => Finset.mem_singleton.mp hs ▸
    ⟨F, hL.1.ne_zero, fun n => (hL.2.1 n).1, hL.2.2.1⟩, fun τ hτ => hτ x0 (Finset.mem_singleton_self _)⟩).1
  obtain ⟨n, n0, -, hn⟩ := Subgroup.exists_pow_mem_of_index_ne_zero h5 σ
  have h6 : ∀ a ∈ L, (σ ^ n).1 a = a := fun a ha => by
    rw [hL.2.2.2.2] at ha
    exact RingHom.eqOn_field_closure (f := ((σ ^ n).1 : z.G.CC →+* z.G.CC)) (g := RingHom.id _)
      (fun b hb => hb.elim ((σ ^ n).2.2 b) fun e' => e' ▸ hn) ha
  have h7 : e (z.P x (σ ^ n)) = 0 :=
    (congrArg e (hPP ⟨(σ ^ n).1, (σ ^ n).2.1, h6⟩)).symm.trans (hK _)
  have h8 : ∀ m : ℕ, z.P x (σ ^ m) = m • z.P x σ := fun m => by
    induction m with
    | zero => exact et_inj_atEveryPrime z c00 hl (by
        rw [zero_smul, et_zero_atEveryPrime, pow_zero, et_P_atEveryPrime z (et_St_atEveryPrime z x).one_mem]
        exact sub_self x)
    | succ m ih =>
      rw [pow_succ, succ_nsmul, ← ih]
      exact et_P_mul_atEveryPrime z (et_inj_atEveryPrime z c00 hl) ((et_St_atEveryPrime z x).pow_mem hσ m) hσ
  have h9 : n • e (z.P x σ) = 0 := by rw [← map_nsmul, ← h8, h7]
  exact (smul_eq_zero.mp h9).resolve_left n0.ne'

end

end AbsoluteGrothendieck.W80.Clo
