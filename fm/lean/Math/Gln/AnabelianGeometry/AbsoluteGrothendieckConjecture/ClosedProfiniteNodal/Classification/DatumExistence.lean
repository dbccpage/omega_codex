import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Classification.DatumExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.InducedIsomorphisms.VertexCurve
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.ClassificationStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.Assembly.WithoutLegs

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (IsCompatiblePrimitiveRootSystem₃)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n} {ε : ℕ+ → Qb p} {C : Cvs G} {h : Fin (G.r + 1) → ProfiniteInt₂ˣ}

theorem flagStabiliser_le_vertexStabiliser₂ (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsClosedSurfaceGroupExtension p π α β x) (hG : Nod p π x g G)
    {v : Fin (G.r + 1)} (b : FlagAtVertex G v) : St G b.1 ≤ VertexStabiliser₂ G v := by
  obtain ⟨b, rfl⟩ := b
  exact ((hS hp Γ E π g n α β x k G (isClosedSurfaceGroupExtension_transfer hH) hG).2.2.2.2.2.2.2.1 b).2.1

theorem curve_action_eq_of_proj_eq₃ (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsClosedSurfaceGroupExtension p π α β x) (hG : Nod p π x g G)
    (hC : IsCurveStabilizerProfinite C ε h) {v : Fin (G.r + 1)} {γ γ' : VertexStabiliser₂ G v} (e : π γ = π γ') (z : (C v).M) :
    (C v).a γ z = (C v).a γ' z := by
  have h1 : ((γ * γ'⁻¹ : VertexStabiliser₂ G v) : E) ∈ VertexStabiliser₂ G v ⊓ π.ker := Subgroup.mem_inf.2 ⟨(γ * γ'⁻¹).2, by
    rw [MonoidHom.mem_ker, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, e, mul_inv_cancel]⟩
  rw [((hS hp Γ E π g n α β x k G (isClosedSurfaceGroupExtension_transfer hH) hG).2.2.2.2.2.2.1 v).2.2] at h1
  obtain ⟨d, hd, e1⟩ := h1
  have h3 : inc G v ⟨d, hd⟩ = γ * γ'⁻¹ := Subtype.ext e1
  have h2 : γ = inc G v ⟨d, hd⟩ * γ' := by rw [h3, inv_mul_cancel_right]
  exact (congrArg (fun a => (C v).a a z) h2).trans (action_iota_mul_eq_action (hC v) _ γ' z)

theorem exists_mem_flagStabiliser_proj_eq (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsClosedSurfaceGroupExtension p π α β x) (hG : Nod p π x g G)
    (h1 : E1 G = ⊤) (b : GraphFlag k n) (σ : Γ) : ∃ γ ∈ St G b, π γ = σ := by
  obtain ⟨e, rfl⟩ := hH.2.2.1 σ
  have h2 : π e ∈ (St G b).map π := by
    rw [((hS hp Γ E π g n α β x k G (isClosedSurfaceGroupExtension_transfer hH) hG).2.2.2.2.2.2.2.1 b).2.2.1, h1]
    exact ⟨e, trivial, rfl⟩
  exact h2

theorem proj_vertexStabiliser_surjective (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsClosedSurfaceGroupExtension p π α β x) (hG : Nod p π x g G)
    (h1 : E1 G = ⊤) (v : Fin (G.r + 1)) : Function.Surjective (π.comp (VertexStabiliser₂ G v).subtype) := fun σ => by
  obtain ⟨e, rfl⟩ := hH.2.2.1 σ
  have h2 : π e ∈ (VertexStabiliser₂ G v).map π := by
    rw [((hS hp Γ E π g n α β x k G (isClosedSurfaceGroupExtension_transfer hH) hG).2.2.2.2.2.2.1 v).2.1, h1]
    exact ⟨e, trivial, rfl⟩
  obtain ⟨a, ha, e1⟩ := h2
  exact ⟨⟨a, ha⟩, e1⟩

theorem graphFixingExtensionHasDatum_of_parameterKummerCocycle (hS : Stab_Cut p) (hV : Crv_Cut p) (hCn : Con_Cut) (hK : NodalCurveGraphOfGroups.KummerCocycleProperties p) (hT : EdgeThicknessClassStatement p) :
    GraphFixingExtensionHasDatum p := by
  classical
  intro hp Γ E _ _ _ _ _ _ π g α β k S A ε h0 hG0 h1 hε
  have hH := NodalAlternative.isClosedSurfaceGroupExtension_of_hypB h0
  have hG := NodalAlternative.nod_of_leglessNodalConclusion hG0
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  refine ⟨(hCn _ k 0 S A _ rfl hG0.1 hG.1 hG.2.2.2.1).1, ?_⟩
  obtain ⟨C, h, hC⟩ := hV hS hp Γ E π g 0 α β _ k _ ε (isClosedSurfaceGroupExtension_transfer hH) hG hε
  have hcE := compactSpace_vertexStabiliser_nodal hS hp hH hG
  have hs := proj_vertexStabiliser_surjective hS hp hH hG h1
  choose X ψ hX hψ using fun v => exists_curve_descent_of_action_eq (pr := π.comp (VertexStabiliser₂ A.gr v).subtype) (hC v)
    (hH.2.1.comp continuous_subtype_val) (hs v) fun γ γ' e => curve_action_eq_of_proj_eq₃ hS hp hH hG hC e
  choose s hs' using fun v (b : FlagAtVertex A.gr v) => (kummer_cocycle_continuousOn_and_mul hK hS hp hH hG hε hC b).1
  have key : ∀ e : Fin k, ∃ θ : Γ → ProfiniteInt₂, IsCyclotomicCocycleProfinite θ ∧
      IsThicknessClass C ε h (S.ft e) (S.fo e) (A.t e) (s _ (S.ft e)) (s _ (S.fo e)) fun γ : E => θ (π γ) := fun e => by
    obtain ⟨-, -, -, t4, -, t6⟩ := hT hp Γ E π g 0 α β _ k _ ε C h hH hG hε hC _ _ (S.ft e) (S.fo e) (A.t e)
      ⟨e, Or.inl ⟨rfl, rfl, rfl⟩⟩
    obtain ⟨⟨θ, hθ⟩, t7⟩ := t6 _ _ (hs' _ (S.ft e)) (hs' _ (S.fo e))
    obtain ⟨a1, a2, a3, -⟩ := t7 θ hθ
    obtain ⟨θ', b1, b2⟩ := exists_cyclotomicCocycle_descent hH.2.1 ((hS hp Γ E π g 0 α β _ k _ (isClosedSurfaceGroupExtension_transfer hH) hG).2.2.2.2.2.2.2.1 (S.ft e).1).1
      (exists_mem_flagStabiliser_proj_eq hS hp hH hG h1 _) a1 a2 fun d hd e1 => by
        have m : d ∈ St A.gr (S.ft e).1 ⊓ π.ker := Subgroup.mem_inf.2 ⟨hd, e1⟩
        rw [t4] at m
        obtain ⟨d, m, rfl⟩ := m
        exact a3 d m
    obtain ⟨O1, O2, κ1, κ2, c1, c2, c3, c4, c5⟩ := hθ
    exact ⟨θ', b1, O1, O2, κ1, κ2, c1, c2, c3, c4, fun γ γ' m e1 => (b2 _ m).trans (c5 γ γ' m e1)⟩
  choose θ hθ1 hθ2 using key
  refine ⟨C, ⟨X, h, fun v b => ψ v (s v b), θ⟩, ⟨hX, fun e => ⟨parameter_map_of_related (hψ _) (hs _) (hs' _ _),
    parameter_map_of_related (hψ _) (hs _) (hs' _ _), hθ1 e⟩⟩, hC, ψ, hψ, fun e => ?_⟩
  have := hθ2 e
  rw [← (ψ _).symm_apply_apply (s _ (S.ft e)), ← (ψ _).symm_apply_apply (s _ (S.fo e))] at this
  exact this

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
