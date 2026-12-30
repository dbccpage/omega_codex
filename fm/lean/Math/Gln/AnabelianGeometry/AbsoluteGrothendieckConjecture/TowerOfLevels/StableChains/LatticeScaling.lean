import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement02

namespace AbsoluteGrothendieck.LevelTower.Sc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem sc_alg_smul {X : Ctx p} {A : Arith X} {M : Mod X} (z z' : Pt M) (t : Fin (M.d + 1) → ℂ_[p])
    (ht : ∀ l (σ : padicAbsGaloisGroup p), σ • t l = t l) (hc : ∀ l, z'.c l = t l • z.c l) (h : z.Alg A) :
    z'.Alg A := by
  obtain ⟨U, hU, hU2⟩ := h
  refine ⟨U, hU, fun u hu v hv => ⟨(hU2 u hu v hv).1, fun j => ?_⟩⟩
  have h7 : ∀ a b : ℂ_[p], (u : padicAbsGaloisGroup p) • (a * b) = (u : padicAbsGaloisGroup p) • a * (u : padicAbsGaloisGroup p) • b :=
    fun a b => smul_mul' (u : padicAbsGaloisGroup p) a b
  rw [hc, form_smul, form_smul, (hU2 u hu v hv).2 j, h7, ht]
  ring

theorem sc_fix_pow (σ : padicAbsGaloisGroup p) (N : ℕ) : σ • ((p : ℂ_[p]) ^ N) = (p : ℂ_[p]) ^ N :=
  (smul_pow' σ _ _).trans (congrArg (· ^ N) (map_natCast (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ) p))

theorem sc_alg_scale {X : Ctx p} {A : Arith X} {M : Mod X} (z : Pt M) (J : Set (Fin (M.d + 1))) (N : ℕ)
    (h : z.Alg A) : (z.scale J N).Alg A := by
  classical
  refine sc_alg_smul z _ (fun l => if l ∈ J then (1 : ℂ_[p]) else (p : ℂ_[p]) ^ N) (fun _ σ => ?_)
    (fun l => rfl) h
  split_ifs
  · exact smul_one σ
  · exact sc_fix_pow σ N

theorem sc_alg_sc {X : Ctx p} {A : Arith X} {M : Mod X} (z : Pt M) (e : Fin (M.d + 1) → ℕ)
    (h : z.Alg A) : (sc z e).Alg A :=
  sc_alg_smul z _ (fun l => (p : ℂ_[p]) ^ e l) (fun _ σ => sc_fix_pow σ _) (fun l => rfl) h


end
end AbsoluteGrothendieck.LevelTower.Sc
