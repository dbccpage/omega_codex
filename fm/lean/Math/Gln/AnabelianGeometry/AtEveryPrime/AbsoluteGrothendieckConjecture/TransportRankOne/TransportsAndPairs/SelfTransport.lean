import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.SelfTransport
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.InnerTransport

namespace AbsoluteGrothendieck.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_self_transport_conj_atEveryPrime (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (v : X.F) (hv : v ∈ M.V) (δ : z.G.De) :
    ∃ t : TrAtEveryPrime z z, t.y.Conj v ∧ t.N = 1 ∧ (∀ x, t.γ x = δ.1 x) ∧ ∀ x, t.map x = δ.1 x + z.β (M.ab v) := by
  obtain ⟨-, -, act, c, up, U, hP, -, -⟩ := M.ex
  have hw : ∀ j, ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ X.H0 ∧
      isCyclotomicEigenHom p X.ρ M.V H 1 (fun w : M.V => form (z.c j) (M.ab w)) := fun j => z.c_wt j
  choose Hj hHo hHle hE using hw
  refine ⟨⟨innerConjugationSymmetryAtEveryPrime p M v hv, 1, innerConjugationSymmetry_lattice_one_atEveryPrime p M z v hv, δ.1,
    norm_De_apply p z.G δ, fun a => ?_, fun j => ?_,
    fun j => form (z.c j) (M.ab v), ⟨act.G ⊓ ⨅ j, Hj j, ?_, fun τ hτ j => ?_⟩⟩,
    ⟨rfl, fun w _ => rfl⟩, rfl, fun x => rfl, fun x => ?_⟩
  · show δ.1 (z.G.io a) = z.G.io ((1 : padicAbsGaloisGroup p) • a)
    rw [De_apply_io]
    exact congrArg z.G.io (one_smul (padicAbsGaloisGroup p) a).symm
  · rw [De_apply_theta]
    simp [Matrix.one_apply, apply_ite z.G.io]
  · rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact act.G_open.inter (isOpen_iInter_of_finite hHo)
  · have hτG : τ ∈ act.G := (Subgroup.mem_inf.1 hτ).1
    have hτj : τ ∈ Hj j := Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 hτ).2 j
    have h0 : τ ∈ X.H0 := hP.1 hτG
    have hρv : X.ρ ⟨τ, h0⟩ v ∈ M.V := (hP.2.1 ⟨τ, h0⟩ hτG v).2 hv
    have hu : (innerConjugationSymmetryAtEveryPrime p M v hv).u τ = v⁻¹ * X.ρ ⟨τ, h0⟩ v := by simp [innerConjugationSymmetryAtEveryPrime, h0]
    have hab : M.ab (v⁻¹ * X.ρ ⟨τ, h0⟩ v) = -M.ab v + M.ab (X.ρ ⟨τ, h0⟩ v) := by
      funext i
      have h1 := (hP.2.2.1 i).2 _ (M.V.inv_mem hv) _ hρv
      have h2 := isHom_map_inv₅ p (hP.2.2.1 i) hv
      simp only at h1 h2
      rw [Pi.add_apply, Pi.neg_apply, h1, h2]
    have hE' := (hE j).2 ⟨τ, h0⟩ hτj ⟨v, hv⟩ hρv
    simp only at hE'
    show form (z.c j) (M.ab ((innerConjugationSymmetryAtEveryPrime p M v hv).u τ)) = _
    rw [hu, hab, form_map_add, form_map_neg, hE']
    have hc : (rankOneBaseCp p).ι ((inertiaCyclotomicChar p τ ^ (1 : ℤ) : ℤ_[p]ˣ) : ℤ_[p]) = chi p (τ : padicAbsGaloisGroup p) := by
      rw [zpow_one]; rfl
    rw [hc]
    show _ = chi p (τ : padicAbsGaloisGroup p) * (τ : padicAbsGaloisGroup p) • form (z.c j) (M.ab v) - form (z.c j) (M.ab v)
    have hs : (τ : padicInertiaSubgroup p) • form (z.c j) (M.ab v) = (τ : padicAbsGaloisGroup p) • form (z.c j) (M.ab v) := rfl
    rw [hs]
    ring
  · show z.G.io (chi p 1) * δ.1 (x + ∑ j, z.G.θ j * z.G.io (form (z.c j) (M.ab v))) = _
    rw [chi_map_one₂, map_one, one_mul, map_add, map_sum]
    simp only [map_mul, De_apply_io, De_apply_theta]
    rfl

end

end AbsoluteGrothendieck.TransportRankOne.Pair
