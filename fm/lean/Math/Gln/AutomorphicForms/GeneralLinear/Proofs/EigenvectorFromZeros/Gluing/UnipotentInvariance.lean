import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Gluing.UnipotentComparison

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GluingUnipotentInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros

theorem main : AdelicBasicFactsHold → AdelicAnalysis.St_cmp → St_inv → St_swap → St_dens → SeriesGluingCompatibility :=
    fun _ hc hi sw dens k _ _ m X hB cB AB b g₁ g₂ κ o1 o2 n e => by
  have C := hc k (m + 1)
  have I := hi k m X hB
  have k1 : ∀ u ∈ X.S, gv u κ = gv u (rat (col m b)) := fun u hu => by
    have := congrArg (gv u) e
    rw [map_mul, map_mul, o1 u hu, o2 u hu, mul_one, one_mul] at this; exact this.symm
  let T : G k (m + 1) → G k (m + 1) := fun g => rat (col m b) * g * κ⁻¹
  have Tc : Continuous T := (continuous_const.mul continuous_id).mul continuous_const
  have To : ∀ g, Ofs X.S g → Ofs X.S (T g) := fun g h u hu => by
    show gv u (_ * _ * _) = 1
    rw [map_mul, map_mul, map_inv, h u hu, k1 u hu, mul_one, mul_inv_cancel]
  have sub : ∀ g : G k (m + 1), Ofs X.S g → g ∈ SmallerGroupLocus X.S := fun g h u hu => ⟨1, by rw [h u hu, map_one]⟩
  have T1 : T g₁ = g₂ := by
    show _ * _ * _ = _
    rw [e, mul_inv_cancel_right]
  let E : Set (G k (m + 1)) := {g | Ofs X.S g ∧ X.B g = X.B (T g)}
  have nbE : (𝓝[E] g₁).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_iff_nhds.2 fun U hU => by
    obtain ⟨r, y, g', κ', gU, og, hy, n', e'⟩ := dens k m X.S X.M g₁ hB.md o1 U hU
    exact ⟨g', gU, og, core C sw X hB I AB hy og (To g' og) n n' e' (by
      show _ = _ * _ * _ * _
      rw [inv_mul_cancel_right])⟩)
  have l1 : Tendsto X.B (𝓝[E] g₁) (𝓝 (X.B g₁)) := (cB g₁ (sub _ o1)).mono_left (nhdsWithin_mono _ fun g hg => sub g hg.1)
  have l2 : Tendsto (fun g => X.B (T g)) (𝓝[E] g₁) (𝓝 (X.B (T g₁))) :=
    (cB (T g₁) (sub _ (To _ o1))).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨Tc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun g hg => sub _ (To g hg.1)⟩)
  rw [← T1]
  exact tendsto_nhds_unique (l1.congr' (eventually_nhdsWithin_of_forall fun g hg => hg.2)) l2

end GeneralLinearForms.Proofs₂.GluingUnipotentInvariance
