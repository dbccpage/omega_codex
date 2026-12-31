import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.Pairs.TwistedInvariants
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.TwistedInvariants
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.StableLattices.LatticeConjugation

namespace AbsoluteGrothendieck.W80.Ps
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.W72

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem tate_eq_zero_of_chi_mul_smul_eq_self_atEveryPrime (hp : 2 ≤ p) (H : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (c : ℂ_[p])
    (hc : ∀ τ ∈ H, chi p (τ : padicAbsGaloisGroup p) * (τ : padicAbsGaloisGroup p) • c = c) : c = 0 := by
  have hp3 : 2 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    omega
  refine AbsoluteGrothendieck.GaussFieldAbelConverse.Ch.eq_zero_of_tateTwist_invariant_atEveryPrime hp3 H hH (m := 1) one_ne_zero c fun u hu => ?_
  rw [zpow_one]
  exact hc u hu

section
variable {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M)

def ps_f_atEveryPrime (w : X.F) : Fin (M.d + 1) → ℂ_[p] := fun j => form (z.c j) (M.ab w)

theorem ps_f_mul_atEveryPrime {v w : X.F} (hv : v ∈ M.V) (hw : w ∈ M.V) : ps_f_atEveryPrime z (v * w) = ps_f_atEveryPrime z v + ps_f_atEveryPrime z w := by
  funext j
  simp only [ps_f_atEveryPrime, Sex.isHom_apply_mul (Sex.isHom_and_surjective_abelianisation_atEveryPrime M).1 hv hw, Eta.et_form_add, Pi.add_apply]

theorem ps_f_conj_atEveryPrime {v w : X.F} (hv : v ∈ M.V) (hw : w ∈ M.V) : ps_f_atEveryPrime z (v * w * v⁻¹) = ps_f_atEveryPrime z w := by
  funext j
  simp only [ps_f_atEveryPrime, Sex.isHom_apply_conj₂ (Sex.isHom_and_surjective_abelianisation_atEveryPrime M).1 hv hw]

theorem ps_beta_atEveryPrime (w : X.F) : z.β (M.ab w) = ps_Th z.G (ps_f_atEveryPrime z w) := rfl

theorem ps_ind_atEveryPrime (la : Fin (M.d + 1) → ℂ_[p]) (h : ∀ w ∈ M.V, ∑ j, la j * ps_f_atEveryPrime z w j = 0) : la = 0 := by
  funext j
  refine Fintype.linearIndependent_iff.mp z.c_ind la ?_ j
  funext i
  obtain ⟨w, hw, e⟩ := (Sex.isHom_and_surjective_abelianisation_atEveryPrime M).2 (Pi.single i 1)
  have h1 := h w hw
  have h2 : ∀ j, ps_f_atEveryPrime z w j = z.c j i := by
    intro j
    simp only [ps_f_atEveryPrime, e, form]
    rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hl
      simp [Pi.single_eq_of_ne hl]
    · simp
  simpa [h2, Finset.sum_apply] using h1

theorem ps_uniq_atEveryPrime {N N' : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]} (l : Fin (M.d + 1))
    (h : ∀ w ∈ M.V, N.mulVec (ps_f_atEveryPrime z w) l = N'.mulVec (ps_f_atEveryPrime z w) l) (j : Fin (M.d + 1)) : N l j = N' l j := by
  have h1 := ps_ind_atEveryPrime z (fun j => N l j - N' l j) fun w hw => by
    have h2 := h w hw
    simp only [Matrix.mulVec, dotProduct] at h2
    simp only [sub_mul, Finset.sum_sub_distrib, h2, sub_self]
  exact sub_eq_zero.mp (congrFun h1 j)

end

end

end AbsoluteGrothendieck.W80.Ps
