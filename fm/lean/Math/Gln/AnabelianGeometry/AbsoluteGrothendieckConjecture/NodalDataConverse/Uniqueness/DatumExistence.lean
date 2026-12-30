import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.Uniqueness.CocycleDescent

namespace AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb chi)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {F B J : Type} [Group F] [Group B] {C : Cv p F B J} {X : MarkedFunctionFieldAction p Γ J}
  {pr : B →* Γ} {ψ : C.M ≃+* X.M} {c : J}

theorem parameter_symm_of_related (h : IdentifiesCurve C X pr ψ) {s : X.M} (hs : X.Par c s) : C.Par c (ψ.symm s) :=
  ⟨as_unif ψ.symm (fun z => by rw [h.2.2, RingEquiv.apply_symm_apply]) hs.1,
    fun e => ψ.injective (by rw [h.2.1, RingEquiv.apply_symm_apply, hs.2])⟩

theorem parameter_map_of_related (h : IdentifiesCurve C X pr ψ) (hp : Function.Surjective pr) {s : C.M} (hs : C.Par c s) : X.Par c (ψ s) :=
  ⟨as_unif ψ (h.2.2 c) hs.1, fun σ => by
    obtain ⟨e, rfl⟩ := hp σ
    rw [← h.2.1, hs.2]⟩
end

variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n} {ε : ℕ → Qb p} {C : Cvs G} {h : Fin (G.r + 1) → ℤ_[p]ˣ}

theorem flag_stabilizer_surjects (hS : Stab_Cut p) (hp : p ≠ 2) (hH : Hyp p π α β x) (hG : G.Good p x g) (hN : Nodes π x G.c)
    (h1 : E1 G = ⊤) (b : GraphFlag k n) (σ : Γ) : ∃ γ ∈ St G b, π γ = σ := by
  obtain ⟨e, rfl⟩ := hH.2.2.1 σ
  have h2 : π e ∈ (St G b).map π := by
    rw [((hS hp Γ E π g n α β x k G hH hG hN).2.2.2.2.2.2.1 b).2.2.1, h1]
    exact ⟨e, trivial, rfl⟩
  exact h2

theorem vertex_stabilizer_surjective (hS : Stab_Cut p) (hp : p ≠ 2) (hH : Hyp p π α β x) (hG : G.Good p x g) (hN : Nodes π x G.c)
    (h1 : E1 G = ⊤) (v : Fin (G.r + 1)) : Function.Surjective (π.comp (VertexStabiliser₂ G v).subtype) := fun σ => by
  obtain ⟨e, rfl⟩ := hH.2.2.1 σ
  have h2 : π e ∈ (VertexStabiliser₂ G v).map π := by
    rw [((hS hp Γ E π g n α β x k G hH hG hN).2.2.2.2.2.1 v).2.1, h1]
    exact ⟨e, trivial, rfl⟩
  obtain ⟨a, ha, e1⟩ := h2
  exact ⟨⟨a, ha⟩, e1⟩

theorem markedExtensionHasNodalDatum_of_graphRigidity (hS : Stab_Cut p) (hV : GraphVertexProperties p) (hK : KummerCocycleProperties p) (hT : EdgeThicknessClass₃ p) : MarkedExtensionHasNodalDatum p := by
  classical
  intro hp Γ E _ _ _ _ _ _ π g n α β x k S A ε hH hG hN h1 hε
  refine ⟨⟨hH.2.2.2.2.1.1, fun v => (hG.1.1 v).2.1.2.1, fun W h0 hW v => ?_⟩, ?_⟩
  · have q := hG.2.2.1 (fun v _ => if v ∈ W then 1 else 0) (fun v => IsLocallyConstant.const _) (fun _ _ _ _ => rfl)
      (fun e _ => if_congr (hW e) rfl rfl) 0 v 1 1
    by_contra hv
    rw [if_pos h0, if_neg hv] at q
    exact one_ne_zero q
  obtain ⟨C, h, hC⟩ := (hV hp Γ E π g n α β x k _ ε hH hG hN hε).2.2.2.1
  have hcE := compactSpace_vertexStabiliser₃ hS hp hH hG hN
  have hs := vertex_stabilizer_surjective hS hp hH hG hN h1
  choose X ψ hX hψ using fun v => exists_descended_functionFieldAction (pr := π.comp (VertexStabiliser₂ A.gr v).subtype) (hC v)
    (hH.2.1.comp continuous_subtype_val) (hs v) fun γ γ' e => vertex_action_eq_of_map_eq hS hp hH hG hN hC e
  choose s hs' using fun v (b : FlagAtVertex A.gr v) => (kummer_cocycle_at_flag hK hS hp hH hG hN hε hC b).1
  have key : ∀ e : Fin k, ∃ θ : Γ → ℤ_[p], Coc θ ∧
      IsThicknessCharacter C ε h (S.ft e) (S.fo e) (A.t e) (s _ (S.ft e)) (s _ (S.fo e)) fun γ : E => θ (π γ) := fun e => by
    obtain ⟨-, -, -, t4, -, t6⟩ := hT hp Γ E π g n α β x k _ ε C h hH hG hN hε hC _ _ (S.ft e) (S.fo e) (A.t e)
      ⟨e, Or.inl ⟨rfl, rfl, rfl⟩⟩
    obtain ⟨⟨θ, hθ⟩, t7⟩ := t6 _ _ (hs' _ (S.ft e)) (hs' _ (S.fo e))
    obtain ⟨a1, a2, a3, -⟩ := t7 θ hθ
    obtain ⟨θ', b1, b2⟩ := exists_descended_cocycle hH.2.1 ((hS hp Γ E π g n α β x k _ hH hG hN).2.2.2.2.2.2.1 (S.ft e).1).1
      (flag_stabilizer_surjects hS hp hH hG hN h1 _) a1 a2 fun d hd e1 => by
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
end AbsoluteGrothendieck.NodalDataConverse
