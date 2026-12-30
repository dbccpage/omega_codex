import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.TowersToLine.LatticeAlgebraicityScaling
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.GaussPointClasses


section

namespace AbsoluteGrothendieck.WeakMarkings.U.W77.ScAtEveryPrime
open AbsoluteGrothendieck.WeakMarkings.U.W77.Sc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.WeakMarkings.U.L0
  AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem sc_alg_smul_atEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M : ModAtEveryPrime X} (z z' : PtAtEveryPrime M) (t : Fin (M.d + 1) → ℂ_[p])
    (ht : ∀ l (σ : padicAbsGaloisGroup p), σ • t l = t l) (hc : ∀ l, z'.c l = t l • z.c l) (h : (L0.GaussPoint₂AtEveryPrime.AlgAtEveryPrime z) A) :
    (L0.GaussPoint₂AtEveryPrime.AlgAtEveryPrime z') A := by
  obtain ⟨U, hU, hU2⟩ := h
  refine ⟨U, hU, fun u hu v hv => ⟨(hU2 u hu v hv).1, fun j => ?_⟩⟩
  have h7 : ∀ a b : ℂ_[p], (u : padicAbsGaloisGroup p) • (a * b) = (u : padicAbsGaloisGroup p) • a * (u : padicAbsGaloisGroup p) • b :=
    fun a b => smul_mul' (u : padicAbsGaloisGroup p) a b
  rw [hc, form_smul, form_smul, (hU2 u hu v hv).2 j, h7, ht]
  ring

theorem sc_alg_scale_atEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (J : Set (Fin (M.d + 1))) (N : ℕ)
    (h : (L0.GaussPoint₂AtEveryPrime.AlgAtEveryPrime z) A) : (L0.GaussPoint₂AtEveryPrime.AlgAtEveryPrime (z.scale J N)) A := by
  classical
  refine sc_alg_smul_atEveryPrime z _ (fun l => if l ∈ J then (1 : ℂ_[p]) else (p : ℂ_[p]) ^ N) (fun _ σ => ?_)
    (fun l => rfl) h
  split_ifs
  · exact smul_one σ
  · exact sc_fix_pow σ N

end

end AbsoluteGrothendieck.WeakMarkings.U.W77.ScAtEveryPrime

end
