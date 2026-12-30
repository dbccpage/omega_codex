import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.StableLattices.StableBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.StableLattices.PulledBackForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.StableLattices.GaussFieldEmbedding

namespace AbsoluteGrothendieck.W72.Sex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_common_open_form_equivariant₂ {X : Ctx p} {A : Arith X} {M' : Mod X} {U1 : Subgroup (padicAbsGaloisGroup p)}
    (hU1 : IsOpen (U1 : Set (padicAbsGaloisGroup p))) {N : ℕ} (c : Fin N → Fin M'.h → ℂ_[p])
    (hc : ∀ l, isAlgebraicFormOnOpen A M' U1 (c l)) :
    ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ U ≤ U1 ∧ ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U →
      ∀ v ∈ M'.V, ∀ l, form (c l) (M'.ab (A.ρ1 u v)) = chi p u * (u : padicAbsGaloisGroup p) • form (c l) (M'.ab v) := by
  classical
  suffices H : ∀ s : Finset (Fin N), ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ U ≤ U1 ∧
      ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U → ∀ v ∈ M'.V, ∀ l ∈ s,
        form (c l) (M'.ab (A.ρ1 u v)) = chi p u * (u : padicAbsGaloisGroup p) • form (c l) (M'.ab v) by
    obtain ⟨U, hU, hUl, hUe⟩ := H Finset.univ
    exact ⟨U, hU, hUl, fun u hu v hv l => hUe u hu v hv l (Finset.mem_univ l)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨U1, hU1, le_rfl, fun u _ v _ l hl => absurd hl (Finset.notMem_empty l)⟩
  | insert a s ha ih =>
    obtain ⟨U, hU, hUl, hUe⟩ := ih
    obtain ⟨Ua, hUa, -, hUae⟩ := hc a
    refine ⟨U ⊓ Ua, hU.inter hUa, inf_le_left.trans hUl, fun u hu v hv l hl => ?_⟩
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact hUae u (Subgroup.mem_inf.mp hu).2 v hv
    · exact hUe u (Subgroup.mem_inf.mp hu).1 v hv l hl

theorem chi_padicAbsGaloisGroup_one : chi p (1 : padicAbsGaloisGroup p) = 1 := by
  simp [chi]

end
end AbsoluteGrothendieck.W72.Sex
