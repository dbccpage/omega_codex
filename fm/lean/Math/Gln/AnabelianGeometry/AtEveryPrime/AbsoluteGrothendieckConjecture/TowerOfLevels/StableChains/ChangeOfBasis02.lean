import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.StableChains.ChangeOfBasis02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.StableChains.TwistedFormWeight


namespace AbsoluteGrothendieck.LevelTower.ScAtEveryPrime
open AbsoluteGrothendieck.LevelTower.Sc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
open AbsoluteGrothendieck.LevelTower.Dc AbsoluteGrothendieck.LevelTower.Nl
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem sc_wt_of {M : ModAtEveryPrime X} (c : Fin M.h → ℂ_[p]) (U : Subgroup (padicAbsGaloisGroup p)) (hU : IsOpen (U : Set (padicAbsGaloisGroup p)))
    (h : ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U → ∀ v ∈ M.V,
      form c (M.ab (A.ρ1 u v)) = chi p u * (u : padicAbsGaloisGroup p) • form c (M.ab v)) : M.FormHasWeight 1 c := by
  refine ⟨(U ⊓ A.G1).comap (padicInertiaSubgroup p).subtype, (hU.inter A.G1_open).preimage continuous_subtype_val,
    fun τ hτ => (A.mem τ).2 hτ.2, sc_form_hom M c, fun τ hτ u hu => ?_⟩
  have h1 := h ⟨((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p), hτ.2⟩ hτ.1 u u.2
  rw [A.res τ _ rfl] at h1
  rw [zpow_one]
  exact h1

theorem sc_change {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (hz : z.Alg A) (P : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p])
    (hP : IsUnit P.det) (U : Subgroup (padicAbsGaloisGroup p)) (hU : IsOpen (U : Set (padicAbsGaloisGroup p)))
    (hfix : ∀ u ∈ U, ∀ i j, u • P i j = P i j) :
    ∃ (c : Fin (M.d + 1) → Fin M.h → ℂ_[p]) (h1 : ∀ j, M.FormHasWeight 1 (c j)) (h2 : LinearIndependent ℂ_[p] c),
      (∀ i, c i = ∑ j, P i j • z.c j) ∧ (⟨c, h1, h2, z.G⟩ : PtAtEveryPrime M).Alg A := by
  obtain ⟨U', hU', hl⟩ := hz
  have key : ∀ i, ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U ⊓ U' → ∀ v ∈ M.V,
      form (∑ j, P i j • z.c j) (M.ab (A.ρ1 u v)) =
        chi p u * (u : padicAbsGaloisGroup p) • form (∑ j, P i j • z.c j) (M.ab v) := fun i u hu v hv => by
    simp only [form_sum_smul₅, (hl u hu.2 v hv).2, padicAbsGalois_smul_sum, padicAbsGalois_smul_mul₂, hfix _ hu.1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  refine ⟨fun i => ∑ j, P i j • z.c j, fun i => sc_wt_of _ (U ⊓ U') (hU.inter hU') (key i), ?_, fun i => rfl,
    U ⊓ U', hU.inter hU', fun u hu v hv => ⟨(hl u hu.2 v hv).1, fun i => key i u hu v hv⟩⟩
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  have h3 : g ᵥ* P = 0 := funext (Fintype.linearIndependent_iff.1 z.c_ind (g ᵥ* P) (by
    rw [← hg]
    simp only [Matrix.vecMul, dotProduct, Finset.sum_smul, Finset.smul_sum, mul_smul]
    exact Finset.sum_comm))
  have h4 := congrArg (· ᵥ* P⁻¹) h3
  simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv P hP, Matrix.vecMul_one, Matrix.zero_vecMul] at h4
  exact congrFun h4

end

end AbsoluteGrothendieck.LevelTower.ScAtEveryPrime
