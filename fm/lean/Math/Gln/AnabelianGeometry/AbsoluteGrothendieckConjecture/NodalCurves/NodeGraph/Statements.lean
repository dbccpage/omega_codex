import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.GraphOfGroupsStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.Assembly.Main

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProPTreeDecomposition MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def characterRankOfType : Prop := ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (g n : ℕ)
    (α β : Fin g → H) (y : Fin n → H), MarkSys p α β y →
    Module.finrank (ZMod p) (locallyConstantHomsZMod p H) + 1 = 2 * g + n

def pre_DeltaS : Prop := PT_Cut p → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F),
    ProP p F → MarkSys p α β x → ∀ (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [CompactSpace D] [T2Space D] [TotallyDisconnectedSpace D] (G : ℕ) (A B : Fin G → (⊤ : Subgroup D))
    (i i' : F →* D) (r : D →* F) (t : Fin n → D) (c0 : Fin n), Dbl p x A B i i' r t c0 →
    ∀ (H : Subgroup D) (s s' : D), IsClosed (H : Set D) → (∀ z ∈ H, ∃ u : F, z = s * i u * s⁻¹) →
      (∀ z ∈ H, ∃ u : F, z = s' * i' u * s'⁻¹) → ∃ (b : Fin n) (w : D), H ≤ Cyc (w * i (x b) * w⁻¹)

def graphOfGroupsFromDouble : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (g n k : ℕ) (x : Fin n → F) (c : Fin k → F) (R : ℕ)
    (I : Fin R → Prop) (S : Fin R → Subgroup F) (gv nv : Fin R → ℕ) 
    (α β : ∀ ω : Fin R, Fin (gv ω) → S ω)
    (y : ∀ ω : Fin R, Fin (nv ω) → S ω)
    (ωs : Fin (n + (k + k)) × Bool → Fin R) (a : Fin (n + (k + k)) × Bool → F)
    (σ : Fin R → Fin R) (m : Fin R → F), 1 ≤ n →
    (∀ ω : Fin R, IsClosed (S ω : Set F) ∧ MarkSys p (α ω) (β ω) (y ω) ∧
      ∃ φ : Fin (nv ω) ≃ {f : Fin (n + (k + k)) × Bool // ωs f = ω}, ∀ e : Fin (nv ω), ∃ u ∈ S ω,
        Cyc (y ω e : F) =
        Cyc (u * ((a (φ e))⁻¹ * Fam (MonoidHom.id F) (MonoidHom.id F) x c (φ e).1.1 * a (φ e)) * u⁻¹)) →
    (∀ f : Fin (n + (k + k)) × Bool,
      (a f)⁻¹ * Fam (MonoidHom.id F) (MonoidHom.id F) x c f.1 * a f ∈ S (ωs f)) →
    (∀ (j : Fin k) (s : Bool), I (ωs (Fin.natAdd n (Fin.castAdd k j), s)) ∧
      ¬ I (ωs (Fin.natAdd n (Fin.natAdd k j), s))) →
    (∀ b : Fin n, I (ωs (Fin.castAdd (k + k) b, false)) ↔ ¬ I (ωs (Fin.castAdd (k + k) b, true))) →
    (∀ ω : Fin R, σ (σ ω) = ω ∧ (I (σ ω) ↔ ¬ I ω)) →
    (∀ ω : Fin R, ¬ I ω → ∀ d : F, d ∈ S ω ↔ (m ω)⁻¹ * d * m ω ∈ S (σ ω)) →
    (∑ ω : Fin R, gv ω) + (n + (k + k)) + 1 = 2 * g + n - 1 + R →
    (∀ j : Fin k, ∃ sw : Bool, ∀ s : Bool,
      σ (ωs (Fin.natAdd n (Fin.natAdd k j), s)) = ωs (Fin.natAdd n (Fin.castAdd k j), xor sw s) ∧
      (a (Fin.natAdd n (Fin.castAdd k j), xor sw s))⁻¹ * a (Fin.natAdd n (Fin.natAdd k j), s) *
        m (ωs (Fin.natAdd n (Fin.natAdd k j), s)) ∈ S (ωs (Fin.natAdd n (Fin.castAdd k j), xor sw s))) →
    (∀ (b : Fin n) (s : Bool), ¬ I (ωs (Fin.castAdd (k + k) b, s)) →
      σ (ωs (Fin.castAdd (k + k) b, s)) = ωs (Fin.castAdd (k + k) b, !s) ∧
      (a (Fin.castAdd (k + k) b, !s))⁻¹ * a (Fin.castAdd (k + k) b, s) * m (ωs (Fin.castAdd (k + k) b, s)) ∈
        S (ωs (Fin.castAdd (k + k) b, !s))) →
    (∀ bb : Fin R → F → ZMod p, (∀ ω : Fin R, IsLocallyConstant (bb ω)) →
      (∀ (ω : Fin R) (z : F), ∀ d ∈ S ω, bb ω (z * d) = bb ω z) →
      (∀ (s : Fin (n + (k + k))) (z : F),
        bb (ωs (s, false)) (z * a (s, false)) = bb (ωs (s, true)) (z * a (s, true))) →
      ∀ (ω ω' : Fin R) (z z' : F), bb ω z = bb ω' z') →
    ∃ G : CuspidalGraphOfGroups F k n, G.Str p x ∧ G.Conn p ∧ G.Cnt g ∧ ∀ e : Fin k, ConjCyc (c e) (G.c e)

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
