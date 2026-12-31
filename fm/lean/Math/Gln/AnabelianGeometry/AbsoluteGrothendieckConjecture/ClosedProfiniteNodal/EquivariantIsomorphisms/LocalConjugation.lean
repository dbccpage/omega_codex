import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalDataIntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.EquivariantIsomorphisms.LocalConjugation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.EquivariantIsomorphisms.ActionOnCurves
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.InducedIsomorphisms.FlagNormalisers

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (IsCompatiblePrimitiveRootSystem₃)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll NoInclusionsBetweenVertexGroups)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n} {ε : ℕ+ → Qb p} {C : Cvs G} {h : Fin (G.r + 1) → ProfiniteInt₂ˣ}
  {E' : Type} [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
  [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E'] {π' : E' →* Γ} {g' k' : ℕ} {α' β' : Fin g' → π'.ker}
  {x' : Fin n → π'.ker} {G' : CuspidalGraphOfGroups π'.ker k' n} {C' : Cvs G'} {h' : Fin (G'.r + 1) → ProfiniteInt₂ˣ}

theorem exists_local_conj_intertwining_graphFixing (hIs : NodalCurveGraphOfGroups.ExtensionIsoFromTowers p) (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsClosedSurfaceGroupExtension p π α β x) (hG : Nod p π x g G) (hH' : IsClosedSurfaceGroupExtension p π' α' β' x') (hG' : Nod p π' x' g' G')
    (hε : IsCompatiblePrimitiveRootSystem₃ ε) (hC : IsCurveStabilizerProfinite C ε h) (hC' : IsCurveStabilizerProfinite C' ε h') {δ : GraphFieldBijection C C'} (hq : δ.Eqv) (hk : π.ker ≤ E1 G)
    (T : ∀ v : Fin (G.r + 1), Fx (C v).π ≃+* Fx (C' (δ.I.σ v)).π) (Θ : ∀ v : Fin (G.r + 1), VertexStabiliser₂ G v ≃* VertexStabiliser₂ G' (δ.I.σ v))
    (ho : ∀ v : Fin (G.r + 1), (C v).OverT (C' (δ.I.σ v)) (δ.ψ v) (T v))
    (hc : ∀ (v : Fin (G.r + 1)) (e : VertexStabiliser₂ G v), (C v).ConjugatesAction (C' (δ.I.σ v)) (T v) e (Θ v e))
    (Ψ : E1 G ≃* E1 G') (q : Fin (G.r + 1) → π'.ker) (hπ : ∀ e : E1 G, π' (Ψ e) = π e)
    (hΨ : ∀ (v : Fin (G.r + 1)) (γ : VertexStabiliser₂ G v) (e : E1 G), (e : E) = γ → (Ψ e : E') = q v * Θ v γ * (q v : E')⁻¹)
    (s : E) (v : Fin (G.r + 1)) : ∃ y : E', π' y = π s ∧ ∀ γ γ1 : E1 G, (γ : E) ∈ VertexStabiliser₂ G v →
      (γ1 : E) = s * γ * s⁻¹ → (Ψ γ1 : E') = y * Ψ γ * y⁻¹ := by
  refine (exists_curve_move_of_element hIs hS hp hH hG hε hC s v).elim fun a c => c.elim fun w c => c.elim fun A c0 => ?_
  have m := curve_move_properties₂ hIs hS hp hH hG hε hC c0.2
  refine (hq a v w A c0.2).elim fun e' c => c.elim fun A' c1 => ?_
  have m' := curve_move_properties₂ hIs hS hp hH' hG' hε hC' c1.2.1
  refine m.2.1.elim fun TA tA => m'.2.1.elim fun TB tB => ?_
  have o1 : (C v).OverT (C' (δ.I.σ w)) (A.trans (δ.ψ w)) (TA.trans (T w)) :=
    tower_over_trans tA.1 (ho w) fun z => RingEquiv.trans_apply _ _ z
  have o2 : (C v).OverT (C' (δ.I.σ w)) (A.trans (δ.ψ w)) ((T v).trans TB) :=
    tower_over_trans (ho v) tB.1 fun z => (RingEquiv.trans_apply _ _ z).trans (c1.2.2 z)
  refine (galois_exists_conj_of_tower_isos_over (hC' _) o2 o1).elim fun c hc1 => ?_
  have q1 : π' c = 1 := Subtype.ext hc1.1
  have q2 : π' (q v) = 1 := (q v).2
  have q3 : π' (q w) = 1 := (q w).2
  have q4 : s * a⁻¹ ∈ π.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, c0.1, mul_inv_cancel]
  have q5 : π' (Ψ ⟨_, hk q4⟩) = 1 := (hπ _).trans q4
  refine ⟨Ψ ⟨_, hk q4⟩ * (q w * c * e' * (q v : E')⁻¹), ?_, fun γ γ1 hγ h1 => ?_⟩
  · simp only [map_mul, map_inv, q1, q2, q3, q5, c1.1, c0.1, one_mul, inv_one, mul_one]
  · have n1 := (m.1 γ).1 hγ
    have n2 := (m'.1 _).1 (Θ v ⟨γ, hγ⟩).2
    have e1 := congrArg Subtype.val (hc1.2 ⟨γ, hγ⟩ (Θ w ⟨_, n1⟩) ⟨_, n2⟩
      (tower_conj_trans (tA.2 ⟨γ, hγ⟩ ⟨_, n1⟩ rfl) (hc w _)) (tower_conj_trans (hc v _) (tB.2 _ ⟨_, n2⟩ rfl)))
    change _ = (c : E') * (e' * Θ v ⟨γ, hγ⟩ * e'⁻¹) * (c : E')⁻¹ at e1
    have e2 : γ1 = ⟨_, hk q4⟩ * ⟨_, n1.1⟩ * ⟨_, hk q4⟩⁻¹ := Subtype.ext (by
      rw [h1]
      change _ = s * a⁻¹ * (a * γ * a⁻¹) * (s * a⁻¹)⁻¹
      group)
    rw [e2, map_mul, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
      hΨ w ⟨_, n1⟩ ⟨_, n1.1⟩ rfl, hΨ v ⟨γ, hγ⟩ γ rfl, e1]
    group

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
