import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Defs

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProPTreeDecomposition MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def Adm {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {g n k : ℕ} (α β : Fin g → F)
    (x : Fin n → F) (c : Fin k → F) : Prop := ∀ (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
    [TotallyDisconnectedSpace D] (G : ℕ) (A B : Fin G → (⊤ : Subgroup D))
    (i i' : F →* D) (r : D →* F) (t : Fin n → D) (c0 : Fin n), Dbl p x A B i i' r t c0 →
    (n = 1 → ∀ l l' : D → ℤ_[p], IsHom p ⊤ l → IsHom p ⊤ l' → (∀ z : F, l (i' z) = 0) →
        om p A B l l' = ∑ j : Fin g, (l (i (α j)) * l' (i (β j)) - l (i (β j)) * l' (i (α j)))) →
    orthogonalProcyclicHypotheses p G A B (Fam i i' x c)

def PT_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (m k : ℕ) (D : Fin m → Subgroup F) (vo vt : Fin k → Fin m)
    (yo yt t : Fin k → F) (ho : ∀ e : Fin k, yo e ∈ D (vo e)) (ht : ∀ e : Fin k, yt e ∈ D (vt e)), ProP p F →
    (∀ v : Fin m, IsClosed (D v : Set F)) → (∀ e : Fin k, t e * yo e * (t e)⁻¹ * yt e = 1) →
    (∀ v : Fin m, ∃ e : Fin k, vo e = v ∨ vt e = v) →
    (∀ b : Fin m → F → ZMod p, (∀ v : Fin m, IsLocallyConstant (b v)) →
      (∀ (v : Fin m) (f : F), ∀ d ∈ D v, b v (f * d) = b v f) →
      (∀ (e : Fin k) (f : F), b (vo e) (f * t e) = b (vt e) f) → ∀ (v v' : Fin m) (f f' : F), b v f = b v' f') →
    (∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ (φ : ∀ v : Fin m, D v →* P) (s : Fin k → P),
      (∀ v : Fin m, IsLocallyConstant (φ v)) →
      (∀ e : Fin k, s e * φ _ ⟨yo e, ho e⟩ * (s e)⁻¹ * φ _ ⟨yt e, ht e⟩ = 1) →
      ∃ (ψ : F →* P) (q : Fin m → P), IsLocallyConstant ψ ∧
        (∀ (v : Fin m) (d : D v), ψ d = q v * φ v d * (q v)⁻¹) ∧
        ∀ e : Fin k, ψ (t e) = q (vt e) * s e * (q (vo e))⁻¹) →
    ∃ (V : Type) (_ : TopologicalSpace V) (_ : CompactSpace V) (_ : T2Space V) (_ : TotallyDisconnectedSpace V)
      (_ : MulAction F V) (_ : ContinuousSMul F V) (o t' : procyclicCosetSpace yt → V) (w : Fin m → V), isProfiniteTreeModP p yt V o t' ∧
      (∀ v : Fin m, stabilizer F (w v) = D v) ∧ (∀ a : V, ∃ (v : Fin m) (f : F), f • w v = a) ∧
      (∀ (v v' : Fin m) (f : F), f • w v = w v' → v = v') ∧
      ∀ e : Fin k, o (baseEdge yt e) = t e • w (vo e) ∧ t' (baseEdge yt e) = w (vt e)
def RN_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (k : ℕ) (c : Fin k → F) (V : Type) [TopologicalSpace V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V]
    [MulAction F V] [ContinuousSMul F V]
    (o t : procyclicCosetSpace c → V), ProP p F → isProfiniteTreeModP p c V o t → isReducedTree c V o t → NoPartIsCoboundary p c o t
def EdgeClassIsoMapsStabilisers : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F)
    (V : Type) [TopologicalSpace V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V]
    [MulAction F V] [ContinuousSMul F V] (o t : procyclicCosetSpace c → V) (F' : Type) [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F']
    [TotallyDisconnectedSpace F'] (k' : ℕ) (c' : Fin k' → F')
    (V' : Type) [TopologicalSpace V'] [CompactSpace V'] [T2Space V'] [TotallyDisconnectedSpace V']
    [MulAction F' V'] [ContinuousSMul F' V'] (o' t' : procyclicCosetSpace c' → V') (φ : F ≃* F') (ε : Fin k ≃ Fin k'), ProP p F → SurfSys p ⊤ g a b →
    isProfiniteTreeModP p c V o t → (∀ s : Fin k, MaxCyc (c s)) → NoPartIsCoboundary p c o t → isProfiniteTreeModP p c' V' o' t' → Continuous φ →
    (∀ s : Fin k, ConjCyc (c' (ε s)) (φ (c s))) → ∀ v : V, ∃ v' : V', ∀ z ∈ stabilizer F v, φ z • v' = v'
def Lim_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (k n : ℕ) (G : CuspidalGraphOfGroups F k n), G.Pres p → G.IsProPPresentation p
def Rig_Cut : Prop := p ≠ 2 → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F) (k : ℕ) (G : CuspidalGraphOfGroups F k n), ProP p F → MarkSys p α β x →
    G.Str p x → G.Cls x → G.Conn p → G.Pres p → G.Rig
def Pre_Cut : Prop := PT_Cut p → EdgeClassIsoMapsStabilisers p → p ≠ 2 → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F) (k : ℕ) (c : Fin k → F), ProP p F →
    MarkSys p α β x → (∀ e : Fin k, MaxCyc (c e) ∧ c e ∉ Cusp x) →
    (∀ e e' : Fin k, e ≠ e' → ¬ ConjCyc (c e) (c e')) → Adm p α β x c →
    ∃ G : CuspidalGraphOfGroups F k n, G.Str p x ∧ G.Conn p ∧ G.Cnt g ∧ ∀ e : Fin k, ConjCyc (c e) (G.c e)
def Pres_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F) (k : ℕ) (G : CuspidalGraphOfGroups F k n), ProP p F → MarkSys p α β x →
    G.Str p x → G.Conn p → G.Cnt g → G.Pres p
def Mark_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F) (k : ℕ) (G : CuspidalGraphOfGroups F k n), ProP p F → MarkSys p α β x →
    G.Str p x → G.Conn p → G.Cnt g → G.IsProPPresentation p →
    ∃ G' : CuspidalGraphOfGroups F k n, G'.Str p x ∧ G'.Conn p ∧ G'.Cnt g ∧ G'.IsMarkedGraph p x ∧ ∀ e : Fin k, Cyc (G'.c e) = Cyc (G.c e)
def Ell_Cut : Prop := PT_Cut p → RN_Cut p → EdgeClassIsoMapsStabilisers p → p ≠ 2 → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F)
    (F' : Type) [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F']
    [TotallyDisconnectedSpace F'] (g' : ℕ) (α' β' : Fin g' → F') (x' : Fin n → F') (k k' : ℕ) (G : CuspidalGraphOfGroups F k n) (G' : CuspidalGraphOfGroups F' k' n)
    (φ : F ≃* F') (u : ℤ_[p]ˣ) (ε : Fin k ≃ Fin k'), ProP p F → MarkSys p α β x → MarkSys p α' β' x' →
    G.Good p x g → G'.Good p x' g' → Continuous φ → MkBy p x x' φ u →
    (∀ e : Fin k, ConjCyc (G'.c (ε e)) (φ (G.c e))) →
    ∀ v : Fin (G.r + 1), ∃ (w : Fin (G'.r + 1)) (f : F'), ∀ d ∈ G.D v, f⁻¹ * φ d * f ∈ G'.D w
def GraphOfGroupsFunctoriality : Prop := p ≠ 2 → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F)
    (F' : Type) [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F']
    [TotallyDisconnectedSpace F'] (g' : ℕ) (α' β' : Fin g' → F') (x' : Fin n → F') (k k' : ℕ) (G : CuspidalGraphOfGroups F k n) (G' : CuspidalGraphOfGroups F' k' n)
    (φ : F ≃* F') (u : ℤ_[p]ˣ), ProP p F → MarkSys p α β x → MarkSys p α' β' x' →
    G.Good p x g → G'.Good p x' g' → Continuous φ → MkBy p x x' φ u →
    (∀ e : Fin k, ∃ e' : Fin k', ConjCyc (G'.c e') (φ (G.c e))) →
    (∀ e' : Fin k', ∃ e : Fin k, ConjCyc (G'.c e') (φ (G.c e))) → ∃ I : CuspidalGraphOfGroups.Iso G G', Legs I ∧ G.NatBy p G' φ u I
def Nodes_Cut : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), Hyp p π α β x →
    ∃ (k : ℕ) (c : Fin k → π.ker), (∀ e : Fin k, MaxCyc (c e) ∧ c e ∉ Cusp x) ∧
      (∀ e e' : Fin k, e ≠ e' → ¬ ConjCyc (c e) (c e')) ∧ Nodes π x c ∧ Adm p α β x c
def Zero_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (n : ℕ) (x : Fin n → F) (k : ℕ) (G : CuspidalGraphOfGroups F k n) (I : CuspidalGraphOfGroups.Iso G G),
    G.Str p x → G.Conn p → G.Cnt 0 → Legs I → I.σ = Equiv.refl _ ∧ I.τ = Equiv.refl _

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
