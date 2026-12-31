import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.GaloisAction.LocalTransport

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n} {ε : ℕ → Qb p} {C : Cvs G} {h : Fin (G.r + 1) → ℤ_[p]ˣ}

omit [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] in
theorem ac_nat {e e0 : E} (he : π e = π e0) {I : CuspidalGraphOfGroups.Iso G G}
    (H : G.NatBy p G (MulAut.conjNormal e0) (chE π e0) I) : G.NatBy p G (MulAut.conjNormal e) (chE π e) I := by
  obtain ⟨c, rfl⟩ : ∃ c : π.ker, e = (c : E) * e0 :=
    ⟨⟨e * e0⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]⟩, by simp⟩
  obtain ⟨f, h1, h2⟩ := H
  have e1 : chE π ((c : E) * e0) = chE π e0 := by unfold chE; rw [he]
  have e2 : ∀ a z : π.ker, (c * a)⁻¹ * (MulAut.conjNormal ((c : E) * e0) : MulAut π.ker) z * (c * a) =
      a⁻¹ * (MulAut.conjNormal e0 : MulAut π.ker) z * a := fun a z => by
    rw [map_mul, MulAut.mul_apply, conjNormal_coe_ker_apply₂]
    group
  refine ⟨fun v => c * f v, fun v d => (h1 v d).trans (by rw [e2]), fun b => (h2 b).imp fun d hd => ⟨hd.1, ?_⟩⟩
  rw [e1, mul_assoc c, e2]
  exact hd.2

theorem ac_dat (hI : In p) (hIs : ExtensionIsoFromTowers₂ p) (hS : Stab_Cut p) (hp : p ≠ 2)
    (hH : Hyp p π α β x) (hG : G.Good p x g) (hN : Nodes π x G.c) (hε : CurveSurfaceGroup.Eps p ε) (hC : HasCurveVertexStabilisers C ε h) (s : Γ) :
    ∃ (I : CuspidalGraphOfGroups.Iso G G) (a : Fin (G.r + 1) → E),
      (∀ e : E, π e = s → G.NatBy p G (MulAut.conjNormal e) (chE π e) I) ∧ Legs I ∧
      (∀ v : Fin (G.r + 1), π (a v) = s) ∧
      (∀ (v : Fin (G.r + 1)) (b : FlagAtVertex G v), ∃ d ∈ G.D (I.σ v),
        IsPadicPower₄ p (G.y (as_tau I v b).1) (chE π (a v)) (d⁻¹ * MulAut.conjNormal (a v) (G.y b.1) * d)) ∧
      ∀ v : Fin (G.r + 1), h (I.σ v) = h v ∧ ∃ A : (C v).M ≃+* (C (I.σ v)).M, ac_Mu C (a v) v (I.σ v) A ∧
        (∀ (b : FlagAtVertex G v) (z : (C v).M), z ∈ ((C v).b b).1 ↔ A z ∈ ((C (I.σ v)).b (as_tau I v b)).1) ∧
        ∀ B : (C v).M ≃+* (C (I.σ v)).M, CarriesVertexGroupInducing C (a v) v (I.σ v) B → B = A := by
  refine (hH.2.2.1 s).elim fun e0 he0 => ?_
  refine ((hS hp Γ E π g n α β x k G hH hG hN).2.1 e0).elim fun I hI0 => ?_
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
  exact exists_unique_vertex_transport hI hIs hS hp hH hG hN hε hC _ (fun d => (h0.1 v d).trans (by rw [e2])) (as_tau I v) (hy v)

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
