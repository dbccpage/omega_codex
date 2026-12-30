import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.GaloisAction.VertexAndFlag
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.GaloisAction.VertexTransport

namespace AbsoluteGrothendieck.NodalSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g k : ℕ} {α β : Fin g → (⊤ : Subgroup π.ker)}
  {G : CuspidalGraphOfGroups π.ker k 0} {ε : ℕ → Qb p} {C : Cvs G} {h : Fin (G.r + 1) → ℤ_[p]ˣ}

theorem ac_dat (hI : In p) (hIs : ExtensionIsoFromTowers₂ p) (hS : Stab_Cut p) (hp : p ≠ 2)
    (hH : IsCyclotomicSurfaceExtension p π α β) (hG : G.Good p (nl π.ker) g) (hN : Nodes π (nl π.ker) G.c) (hε : CurveSurfaceGroup.Eps p ε) (hC : HasCurveVertexStabilisers C ε h) (s : Γ) :
    ∃ (I : CuspidalGraphOfGroups.Iso G G) (a : Fin (G.r + 1) → E),
      (∀ e : E, π e = s → G.NatBy p G (MulAut.conjNormal e) (chE π e) I) ∧ Legs I ∧
      (∀ v : Fin (G.r + 1), π (a v) = s) ∧
      (∀ (v : Fin (G.r + 1)) (b : FlagAtVertex G v), ∃ d ∈ G.D (I.σ v),
        IsPadicPower₄ p (G.y (as_tau I v b).1) (chE π (a v)) (d⁻¹ * MulAut.conjNormal (a v) (G.y b.1) * d)) ∧
      ∀ v : Fin (G.r + 1), h (I.σ v) = h v ∧ ∃ A : (C v).M ≃+* (C (I.σ v)).M, ac_Mu C (a v) v (I.σ v) A ∧
        (∀ (b : FlagAtVertex G v) (z : (C v).M), z ∈ ((C v).b b).1 ↔ A z ∈ ((C (I.σ v)).b (as_tau I v b)).1) ∧
        ∀ B : (C v).M ≃+* (C (I.σ v)).M, CarriesVertexGroupInducing C (a v) v (I.σ v) B → B = A := by
  refine (hH.2.2.1 s).elim fun e0 he0 => ?_
  refine ((hS hp Γ E π g α β k G hH hG hN).2.1 e0).elim fun I hI0 => ?_
  refine hI0.2.1.elim fun f h0 => ?_
  have e2 : ∀ c z : π.ker, (MulAut.conjNormal (((c⁻¹ : π.ker) : E) * e0) : MulAut π.ker) z =
      c⁻¹ * (MulAut.conjNormal e0 : MulAut π.ker) z * c := fun c z => by
    rw [map_mul, MulAut.mul_apply, conjNormal_coe_ker_apply₂, inv_inv]
  have hy : ∀ (v : Fin (G.r + 1)) (b : FlagAtVertex G v), ∃ d ∈ G.D (I.σ v), IsPadicPower₄ p (G.y (as_tau I v b).1)
      (chE π ((((f v)⁻¹ : π.ker) : E) * e0))
      (d⁻¹ * MulAut.conjNormal ((((f v)⁻¹ : π.ker) : E) * e0) (G.y b.1) * d) := fun v b => by
    obtain ⟨b, rfl⟩ := b
    refine (h0.2 b).imp fun d hd => ⟨hd.1, ?_⟩
    have e1 : chE π ((((f (G.vx b))⁻¹ : π.ker) : E) * e0) = chE π e0 := by unfold chE; rw [ac_pi_mul]
    have := hd.2
    rw [mul_inv_rev, mul_assoc d⁻¹, ← mul_assoc _ (f (G.vx b)) d, mul_assoc d⁻¹] at this
    rw [e1, e2]
    exact this
  refine ⟨I, fun v => (((f v)⁻¹ : π.ker) : E) * e0, fun e he => ac_nat (he.trans he0.symm) hI0.2.1, hI0.1,
    fun v => (ac_pi_mul _ _).trans he0, hy, fun v => ?_⟩
  exact exists_unique_vertex_field_equiv hI hIs hS hp hH hG hN hε hC _ (fun d => (h0.1 v d).trans (by rw [e2])) (as_tau I v) (hy v)

end
end AbsoluteGrothendieck.NodalSurfaceGroup
